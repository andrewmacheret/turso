//! Generates a Quint module from Rust code annotated with `#[quint(...)]`.
//!
//! The extractor parses the Rust files with syn and executes the bodies of the annotated
//! functions symbolically. Each `#[quint(action)]` function becomes one Quint action. Callees
//! that are marked `#[quint(inline)]` are inlined. The generated text is a function of the Rust
//! source only, so `cargo run -p quint-extract -- FILES > model/wal_gen.qnt` reproduces it.
//!
//! Attribute vocabulary:
//! - struct `state`: its fields marked `var` are Quint state variables named `Struct_field`.
//!   Fields whose type is another `state` struct are followed. Other fields are abstracted away.
//! - struct `state, per_conn`: as `state`, but each variable is a map from connection to value.
//! - struct `record`: a Quint record type; fields marked `skip` are dropped.
//! - struct `newtype`: a tuple struct with one field that the model represents as that field.
//!   Its methods marked `inline` are inlined on places of the struct type.
//! - enum `sum`: a Quint sum type with variants `Enum_Variant`.
//! - field `var`, `var, init = "<rust expr>"`, `skip`, `dyn_impl = "<Type>"`.
//! - fn `action`, `ret`, `inline`, `opaque`, `args(p = "<rust expr>")`, `nondet(p = "<quint set>")`.
//! - fn `abstract(spec = "<quint expr>", body_hash = "<hash>")`: the extractor does not read the
//!   body. It emits `pure def Type_fn(params) = spec` after a `// ABSTRACT file:line` comment,
//!   and a call becomes a call of that def. When the body hash differs, the run fails.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use syn::{
    BinOp, Block, Expr, FnArg, Item, Lit, Member, Pat, RangeLimits, Signature, Stmt, Type, UnOp,
};

#[derive(Default, Clone, Debug)]
struct QAttr {
    flags: BTreeSet<String>,
    kv: BTreeMap<String, String>,
    args: BTreeMap<String, String>,
    nondet: BTreeMap<String, String>,
}

impl QAttr {
    fn has(&self, f: &str) -> bool {
        self.flags.contains(f)
    }
}

fn qattr(attrs: &[syn::Attribute]) -> Option<QAttr> {
    let mut out = None;
    for a in attrs {
        if !a.path().is_ident("quint") {
            continue;
        }
        let mut q = QAttr::default();
        if let syn::Meta::List(_) = &a.meta {
            a.parse_nested_meta(|m| {
                let name = m.path.get_ident().expect("simple name").to_string();
                if name == "abstract" {
                    q.flags.insert(name);
                    m.parse_nested_meta(|mm| {
                        let k = mm.path.get_ident().expect("abstract key").to_string();
                        let v: syn::LitStr = mm.value()?.parse()?;
                        q.kv.insert(k, v.value());
                        Ok(())
                    })
                } else if name == "args" || name == "nondet" {
                    m.parse_nested_meta(|mm| {
                        let k = mm.path.get_ident().expect("param name").to_string();
                        let v: syn::LitStr = mm.value()?.parse()?;
                        if name == "args" {
                            q.args.insert(k, v.value());
                        } else {
                            q.nondet.insert(k, v.value());
                        }
                        Ok(())
                    })
                } else if m.input.peek(syn::Token![=]) {
                    let v: syn::LitStr = m.value()?.parse()?;
                    q.kv.insert(name, v.value());
                    Ok(())
                } else {
                    q.flags.insert(name);
                    Ok(())
                }
            })
            .unwrap_or_else(|e| panic!("bad #[quint] attribute: {e}"));
        }
        out = Some(q);
    }
    out
}

struct FieldDef {
    name: String,
    ty: Type,
    qa: QAttr,
}

struct StructDef {
    qa: QAttr,
    fields: Vec<FieldDef>,
    line: usize,
    file: String,
}

struct FnDef {
    qa: Option<QAttr>,
    sig: Signature,
    block: Block,
    self_ty: String,
    line: usize,
    file: String,
}

#[derive(Default)]
struct Model {
    structs: BTreeMap<String, StructDef>,
    struct_order: Vec<String>,
    /// enum name -> variants (name, payload type)
    enums: BTreeMap<String, Vec<(String, Option<Type>)>>,
    enum_order: Vec<String>,
    fns: HashMap<(String, String), FnDef>,
    trait_defaults: HashMap<(String, String), FnDef>,
    /// "Enum_Variant.field" -> the `dyn_impl` type of that named variant field.
    variant_dyn: HashMap<String, String>,
    /// "Enum_Variant" -> the name of the `#[quint(payload)]` field of that named variant.
    variant_payload: HashMap<String, String>,
    impls_of: HashMap<String, Vec<String>>,
    /// const name -> (value, declared type)
    consts: HashMap<String, (Expr, String)>,
}

/// Name of the type after references and transparent wrappers are removed.
fn tyname(t: &Type) -> String {
    match t {
        Type::Reference(r) => tyname(&r.elem),
        Type::Paren(p) => tyname(&p.elem),
        Type::Array(a) => format!("[{}]", tyname(&a.elem)),
        Type::Tuple(t) if t.elems.is_empty() => "()".into(),
        Type::Tuple(_) => "tuple".into(),
        Type::TraitObject(o) => {
            for b in &o.bounds {
                if let syn::TypeParamBound::Trait(t) = b {
                    return format!("dyn {}", t.path.segments.last().unwrap().ident);
                }
            }
            "dyn".into()
        }
        Type::Path(p) => {
            let seg = p.path.segments.last().unwrap();
            let name = seg.ident.to_string();
            if matches!(
                name.as_str(),
                "Arc" | "Box" | "RwLock" | "SpinLock" | "Mutex"
            ) {
                if let syn::PathArguments::AngleBracketed(a) = &seg.arguments {
                    if let Some(syn::GenericArgument::Type(inner)) = a.args.first() {
                        return tyname(inner);
                    }
                }
            }
            name
        }
        Type::Slice(_) => "Vec".into(),
        _ => "?".into(),
    }
}

/// The type inside the transparent wrappers that `tyname` removes.
fn unwrap_ty(t: &Type) -> &Type {
    match t {
        Type::Reference(r) => unwrap_ty(&r.elem),
        Type::Paren(p) => unwrap_ty(&p.elem),
        Type::Path(p)
            if matches!(
                p.path.segments.last().unwrap().ident.to_string().as_str(),
                "Arc" | "Box" | "RwLock" | "SpinLock" | "Mutex"
            ) =>
        {
            generic_arg(t).map(unwrap_ty).unwrap_or(t)
        }
        _ => t,
    }
}

/// True for `x.read()`, `x.write()` or `x.lock()`: a lock guard, which is a place.
fn is_guard(e: &Expr) -> bool {
    matches!(e, Expr::MethodCall(mc)
        if mc.args.is_empty() && matches!(mc.method.to_string().as_str(), "read" | "write" | "lock"))
}

/// Rust type name that keeps the type argument of Option, Result and IOResultOr, so
/// that the payload of a value of that type has a type too.
fn rty(t: &Type) -> String {
    let t = unwrap_ty(t);
    let n = tyname(t);
    if matches!(n.as_str(), "Option" | "Result" | "IOResultOr" | "Vec") {
        if let Some(a) = generic_arg(t) {
            return format!("{n}<{}>", rty(a));
        }
    }
    n
}

/// Rust type name of a field: `tyname`, but an Option keeps its type argument, so that the
/// payload of a field place has a type too.
fn fty(t: &Type) -> String {
    let n = tyname(t);
    if n == "Option" || n == "Vec" {
        rty(t)
    } else {
        n
    }
}

/// The indices (among the typed parameters) of the `&mut` parameters of a fn.
fn mut_params(sig: &Signature) -> Vec<usize> {
    sig.inputs
        .iter()
        .filter_map(|a| match a {
            FnArg::Typed(t) => Some(t),
            FnArg::Receiver(_) => None,
        })
        .enumerate()
        .filter(|(_, t)| matches!(&*t.ty, Type::Reference(r) if r.mutability.is_some()))
        .map(|(i, _)| i)
        .collect()
}

/// The type argument of a type name that `rty` made.
fn inner_ty(t: &str) -> Option<String> {
    let i = t.find('<')?;
    t[i + 1..].strip_suffix('>').map(String::from)
}

fn generic_arg(t: &Type) -> Option<&Type> {
    if let Type::Slice(s) = t {
        return Some(&s.elem);
    }
    if let Type::Path(p) = t {
        if let syn::PathArguments::AngleBracketed(a) = &p.path.segments.last()?.arguments {
            if let Some(syn::GenericArgument::Type(inner)) = a.args.first() {
                return Some(inner);
            }
        }
    }
    None
}

fn array_len(t: &Type) -> Option<usize> {
    match t {
        Type::Array(a) => match &a.len {
            Expr::Lit(l) => match &l.lit {
                Lit::Int(i) => i.base10_parse().ok(),
                _ => None,
            },
            _ => None,
        },
        Type::Reference(r) => array_len(&r.elem),
        _ => None,
    }
}

/// The element type of a list type `Vec<T>`. The model holds a Vec of records as a Quint
/// `List[T]`.
fn list_elem(n: &str) -> Option<String> {
    n.strip_prefix("Vec<")?.strip_suffix('>').map(String::from)
}

/// A set of integers, such as a set of page ids. The model holds it as a Quint `Set[int]`.
fn is_set_ty(n: &str) -> bool {
    matches!(n, "RoaringBitmap" | "HashSet" | "BTreeSet")
}

fn is_int_ty(n: &str) -> bool {
    matches!(
        n,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "usize"
            | "i32"
            | "i64"
            | "isize"
            | "AtomicU32"
            | "AtomicU64"
            | "AtomicUsize"
            | "NonZeroUsize"
    )
}

impl Model {
    fn load(&mut self, file: &str) {
        let src = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{file}: {e}"));
        let ast = syn::parse_file(&src).unwrap_or_else(|e| panic!("{file}: {e}"));
        for item in ast.items {
            self.item(item, file);
        }
    }

    fn item(&mut self, item: Item, file: &str) {
        match item {
            Item::Struct(s) => {
                let Some(qa) = qattr(&s.attrs) else { return };
                let name = s.ident.to_string();
                let fields = s
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| FieldDef {
                        name: f
                            .ident
                            .as_ref()
                            .map_or_else(|| i.to_string(), |n| n.to_string()),
                        ty: f.ty.clone(),
                        qa: qattr(&f.attrs).unwrap_or_default(),
                    })
                    .collect();
                let line = s.ident.span().start().line;
                self.struct_order.push(name.clone());
                self.structs.insert(
                    name,
                    StructDef {
                        qa,
                        fields,
                        line,
                        file: file.into(),
                    },
                );
            }
            Item::Enum(e) => {
                let Some(qa) = qattr(&e.attrs) else { return };
                if !qa.has("sum") {
                    return;
                }
                let name = e.ident.to_string();
                let vs = e
                    .variants
                    .iter()
                    .map(|v| {
                        if let syn::Fields::Named(nf) = &v.fields {
                            for fd in &nf.named {
                                if qattr(&fd.attrs).is_some_and(|a| a.has("payload")) {
                                    self.variant_payload.insert(
                                        format!("{name}_{}", v.ident),
                                        fd.ident.as_ref().unwrap().to_string(),
                                    );
                                }
                                if let Some(imp) =
                                    qattr(&fd.attrs).and_then(|a| a.kv.get("dyn_impl").cloned())
                                {
                                    let fname = fd.ident.as_ref().unwrap();
                                    self.variant_dyn
                                        .insert(format!("{name}_{}.{fname}", v.ident), imp);
                                }
                            }
                        }
                        let payload = match &v.fields {
                            syn::Fields::Unnamed(u) if u.unnamed.len() == 1 => {
                                Some(u.unnamed[0].ty.clone())
                            }
                            syn::Fields::Named(nf) => nf
                                .named
                                .iter()
                                .find(|fd| qattr(&fd.attrs).is_some_and(|a| a.has("payload")))
                                .map(|fd| fd.ty.clone()),
                            _ => None,
                        };
                        (v.ident.to_string(), payload)
                    })
                    .collect();
                self.enum_order.push(name.clone());
                self.enums.insert(name, vs);
            }
            Item::Impl(imp) => {
                let ty = tyname(&imp.self_ty);
                if let Some((_, tr, _)) = &imp.trait_ {
                    let tr = tr.segments.last().unwrap().ident.to_string();
                    self.impls_of.entry(ty.clone()).or_default().push(tr);
                }
                for ii in imp.items {
                    match ii {
                        syn::ImplItem::Fn(f) => {
                            let line = f.sig.ident.span().start().line;
                            let key = (ty.clone(), f.sig.ident.to_string());
                            let def = FnDef {
                                qa: qattr(&f.attrs),
                                sig: f.sig,
                                block: f.block,
                                self_ty: ty.clone(),
                                line,
                                file: file.into(),
                            };
                            // Prefer the annotated definition when cfg variants collide.
                            if def.qa.is_some() || !self.fns.contains_key(&key) {
                                self.fns.insert(key, def);
                            }
                        }
                        syn::ImplItem::Const(c) => {
                            self.consts
                                .insert(format!("{ty}::{}", c.ident), (c.expr, tyname(&c.ty)));
                        }
                        _ => {}
                    }
                }
            }
            Item::Trait(t) => {
                let tr = t.ident.to_string();
                for ti in t.items {
                    if let syn::TraitItem::Fn(f) = ti {
                        if let Some(block) = f.default {
                            let line = f.sig.ident.span().start().line;
                            self.trait_defaults.insert(
                                (tr.clone(), f.sig.ident.to_string()),
                                FnDef {
                                    qa: qattr(&f.attrs),
                                    sig: f.sig,
                                    block,
                                    self_ty: format!("dyn {tr}"),
                                    line,
                                    file: file.into(),
                                },
                            );
                        }
                    }
                }
            }
            Item::Const(c) => {
                self.consts
                    .insert(c.ident.to_string(), (*c.expr, tyname(&c.ty)));
            }
            Item::Fn(f) => {
                let Some(qa) = qattr(&f.attrs) else { return };
                let line = f.sig.ident.span().start().line;
                let key = (String::new(), f.sig.ident.to_string());
                self.fns.insert(
                    key,
                    FnDef {
                        qa: Some(qa),
                        sig: f.sig,
                        block: *f.block,
                        self_ty: String::new(),
                        line,
                        file: file.into(),
                    },
                );
            }
            _ => {}
        }
    }

    fn is_state(&self, ty: &str) -> bool {
        self.structs.get(ty).is_some_and(|s| s.qa.has("state"))
    }

    fn is_record(&self, ty: &str) -> bool {
        self.structs.get(ty).is_some_and(|s| s.qa.has("record"))
    }

    /// The field type of a `newtype` struct.
    fn newtype_inner(&self, ty: &str) -> Option<&Type> {
        let s = self.structs.get(ty).filter(|s| s.qa.has("newtype"))?;
        assert_eq!(s.fields.len(), 1, "newtype {ty} must have one field");
        Some(&s.fields[0].ty)
    }

    fn find_fn(&self, ty: &str, m: &str) -> Option<&FnDef> {
        if let Some(f) = self.fns.get(&(ty.to_string(), m.to_string())) {
            return Some(f);
        }
        for tr in self.impls_of.get(ty).into_iter().flatten() {
            if let Some(f) = self.trait_defaults.get(&(tr.clone(), m.to_string())) {
                return Some(f);
            }
        }
        None
    }

    /// Quint type of a Rust type, or None if the type is abstracted away.
    fn qty(&self, t: &Type) -> Option<String> {
        let t = unwrap_ty(t);
        let n = tyname(t);
        if is_int_ty(&n) {
            return Some("int".into());
        }
        match n.as_str() {
            "bool" | "AtomicBool" => return Some("bool".into()),
            "()" => return Some("int".into()),
            "LimboError" => return Some("str".into()),
            n if is_set_ty(n) => return Some("Set[int]".into()),
            "Vec" => {
                let e = generic_arg(t)?;
                return if self.is_record(&tyname(e)) {
                    Some(format!("List[{}]", tyname(e)))
                } else {
                    None
                };
            }
            "Option" | "Result" | "IOResultOr" => {
                let inner = generic_arg(t)
                    .map(|a| self.qty(a))
                    .unwrap_or(Some("int".into()))?;
                return Some(format!("{{ tag: str, v: {inner} }}"));
            }
            _ => {}
        }
        if let Type::Array(a) = t {
            return Some(format!("int -> {}", self.qty(&a.elem)?));
        }
        if let Some(inner) = self.newtype_inner(&n) {
            return self.qty(inner);
        }
        if self.enums.contains_key(&n) || self.is_record(&n) {
            return Some(n);
        }
        None
    }

    fn default_q(&self, t: &Type) -> String {
        let t = unwrap_ty(t);
        let n = tyname(t);
        if let Some(inner) = self.newtype_inner(&n) {
            return self.default_q(inner);
        }
        if is_int_ty(&n) || n == "()" {
            return "0".into();
        }
        match n.as_str() {
            "bool" | "AtomicBool" => "false".into(),
            "LimboError" => "\"\"".into(),
            // The model keeps a completion only as the pending I/O of the connection.
            "Completion" => "0".into(),
            n if is_set_ty(n) => "Set()".into(),
            "Vec" => "List()".into(),
            "Option" | "Result" | "IOResultOr" => {
                let inner = generic_arg(t)
                    .map(|a| self.default_q(a))
                    .unwrap_or("0".into());
                format!("{{ tag: \"None\", v: {inner} }}")
            }
            _ => {
                if let Some(vs) = self.enums.get(&n) {
                    let (v, p) = &vs[0];
                    match p {
                        Some(p) => format!("{n}_{v}({})", self.default_q(p)),
                        None => format!("{n}_{v}"),
                    }
                } else if let Some(s) = self.structs.get(&n) {
                    let fs: Vec<String> = s
                        .fields
                        .iter()
                        .filter(|f| !f.qa.has("skip"))
                        .map(|f| format!("{}: {}", f.name, self.default_q(&f.ty)))
                        .collect();
                    format!("{{ {} }}", fs.join(", "))
                } else {
                    panic!("no default value for type {n}")
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
struct VarPlace {
    name: String,
    idx: Vec<String>,
    /// Rust type of the place after indexing.
    ty: String,
    /// Record fields below the indexed place.
    path: Vec<String>,
}

#[derive(Clone, Debug)]
enum Val {
    /// A Quint expression with an optional Rust type name.
    Q(String, Option<String>),
    Str(String),
    Unit,
    Opaque,
    Var(VarPlace),
    /// A path into a `state` struct.
    Obj(String),
    Variant(String, Option<Box<Val>>),
    Rec(String, Vec<(String, Val)>),
    Tuple(Vec<Val>),
    Range(Box<Val>, Box<Val>, bool),
    Closure(Box<syn::ExprClosure>),
}

impl PartialEq for Val {
    fn eq(&self, o: &Val) -> bool {
        format!("{self:?}") == format!("{o:?}")
    }
}

/// The pending I/O of the connection, a variable of the fs model.
fn io_place() -> VarPlace {
    VarPlace {
        name: "io".into(),
        idx: vec![],
        ty: "Io".into(),
        path: vec![],
    }
}

fn q(s: impl Into<String>) -> Val {
    Val::Q(s.into(), None)
}

#[derive(Clone)]
struct Path {
    conds: Vec<String>,
    st: BTreeMap<String, String>,
    locals: Vec<Vec<(String, Val)>>,
}

impl Path {
    fn lookup(&self, n: &str) -> Option<Val> {
        for s in self.locals.iter().rev() {
            for (k, v) in s.iter().rev() {
                if k == n {
                    return Some(v.clone());
                }
            }
        }
        None
    }

    fn bind(&mut self, n: &str, v: Val) {
        self.locals.last_mut().unwrap().push((n.into(), v));
    }

    fn assign(&mut self, n: &str, v: Val) {
        for s in self.locals.iter_mut().rev() {
            for (k, slot) in s.iter_mut().rev() {
                if k == n {
                    *slot = v;
                    return;
                }
            }
        }
        panic!("assignment to unknown local {n}");
    }
}

#[derive(Clone, Debug)]
enum Out {
    V(Val),
    Ret(Val),
    Brk,
    Cont,
}

type Res = Vec<(Path, Out)>;

/// The variables that a pattern binds.
type Bindings = Vec<(String, Val)>;
/// The bindings of a pattern match, or None when the pattern does not match.
type Binds = Option<Bindings>;

struct VarInfo {
    qty: String,
    rust_ty: Type,
    per_conn: bool,
    init: Option<String>,
    /// Initial value as a Quint expression, for a variable that no Rust field holds.
    qinit: Option<String>,
}

struct Ex<'a> {
    m: &'a Model,
    vars: &'a BTreeMap<String, VarInfo>,
    binds: Vec<String>,
    nondets: Vec<String>,
    asserts: Vec<String>,
    /// Enabling conditions of the action: a path that reaches an `env` fn, or that fails the
    /// `guard` of the action, is not a step of the action.
    guards: Vec<String>,
    tmp: usize,
    self_ty: Vec<String>,
    /// Rust return type (as `rty` writes it) of each inlined fn that runs.
    ret_ty: Vec<Option<String>>,
    ctx: String,
    /// Quint expression -> name of the `val` that holds it.
    hoisted: HashMap<String, String>,
    /// Quint expression -> bit range [lo, hi) that holds all of its set bits.
    bits: HashMap<String, (u32, u32)>,
    /// Depth of the set loops that run now. A `val` outside the fold of a set loop cannot
    /// see the variables of the fold, so `hoist` makes no `val` inside one.
    in_fold: usize,
}

fn is_simple(e: &str) -> bool {
    e.chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '"' || c == '-')
        || (e.ends_with(".get(c)")
            && e[..e.len() - 7]
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_'))
}

fn and_all(cs: &[String]) -> String {
    match cs.len() {
        0 => "true".into(),
        1 => cs[0].clone(),
        _ => format!("and {{ {} }}", cs.join(", ")),
    }
}

fn not(c: &str) -> String {
    match c {
        "true" => "false".into(),
        "false" => "true".into(),
        _ => format!("not({c})"),
    }
}

/// How much type information a value carries: a Quint expression has a full type, and each
/// level of `Some`/`Ok` payload adds one level.
fn info_depth(v: &Val) -> usize {
    match v {
        Val::Q(..) => 100,
        Val::Variant(c, Some(p)) if c == "Some" || c == "Ok" => 1 + info_depth(p),
        Val::Variant(..) => 0,
        _ => 1,
    }
}

/// Width in bits of an unsigned integer type.
fn width(ty: &str) -> Option<u32> {
    match ty {
        "u8" => Some(8),
        "u16" => Some(16),
        "u32" | "AtomicU32" => Some(32),
        "u64" | "usize" | "AtomicU64" | "AtomicUsize" | "NonZeroUsize" => Some(64),
        _ => None,
    }
}

fn pow2(k: u32) -> String {
    (1i128 << k).to_string()
}

fn val_ty(v: &Val) -> Option<String> {
    match v {
        Val::Q(_, t) => t.clone(),
        _ => None,
    }
}

/// True if the statement is compiled only with `cfg(debug_assertions)`. The model follows a
/// release build.
fn debug_only(s: &Stmt) -> bool {
    let attrs: &[syn::Attribute] = match s {
        Stmt::Local(l) => &l.attrs,
        Stmt::Macro(m) => &m.attrs,
        Stmt::Expr(e, _) => match e {
            Expr::Block(x) => &x.attrs,
            Expr::If(x) => &x.attrs,
            Expr::Call(x) => &x.attrs,
            Expr::MethodCall(x) => &x.attrs,
            Expr::Macro(x) => &x.attrs,
            Expr::Assign(x) => &x.attrs,
            _ => &[],
        },
        Stmt::Item(_) => &[],
    };
    attrs.iter().any(|a| {
        a.path().is_ident("cfg")
            && matches!(&a.meta, syn::Meta::List(l) if l.tokens.to_string() == "debug_assertions")
    })
}

fn int_lit(v: &Val) -> Option<i128> {
    match v {
        Val::Q(s, _) => s.parse().ok(),
        _ => None,
    }
}

impl<'a> Ex<'a> {
    fn fail(&self, msg: impl std::fmt::Display) -> ! {
        panic!("quint-extract: in {}: {msg}", self.ctx)
    }

    fn hoist(&mut self, e: String) -> String {
        if is_simple(&e) {
            return e;
        }
        // The expressions are pure, so one `val` can stand for each copy of an expression.
        if let Some(n) = self.hoisted.get(&e) {
            return n.clone();
        }
        if self.in_fold > 0 {
            return format!("({e})");
        }
        let n = format!("t{}", self.tmp);
        self.tmp += 1;
        self.binds.push(format!("val {n} = {e}"));
        if let Some(b) = self.bits.get(&e).copied() {
            self.bits.insert(n.clone(), b);
        }
        self.hoisted.insert(e, n.clone());
        n
    }

    fn nondet(&mut self) -> String {
        let n = format!("nd{}", self.nondets.len());
        self.nondets
            .push(format!("nondet {n} = oneOf(Set(true, false))"));
        n
    }

    fn assert(&mut self, p: &Path, cond: String) {
        if cond == "true" {
            return;
        }
        let pc = and_all(&p.conds);
        let a = if pc == "true" {
            cond
        } else {
            format!("({pc}) implies ({cond})")
        };
        let a = self.hoist(a);
        self.asserts.push(a);
    }

    /// Remove the path from the action: the action is enabled only when its conditions do
    /// not hold.
    fn block(&mut self, p: &Path) -> Res {
        let c = and_all(&p.conds);
        let g = if c == "true" {
            "false".to_string()
        } else {
            not(&c)
        };
        self.guards.push(g);
        vec![]
    }

    fn base(&self, name: &str) -> String {
        let vi = &self.vars[name];
        if vi.per_conn {
            format!("{name}.get(c)")
        } else {
            name.to_string()
        }
    }

    fn read_var(&mut self, p: &Path, vp: &VarPlace) -> String {
        let mut cur =
            p.st.get(&vp.name)
                .cloned()
                .unwrap_or_else(|| self.base(&vp.name));
        for i in &vp.idx {
            cur = format!("mget({cur}, {i})");
        }
        for f in &vp.path {
            cur = format!("{cur}.{f}");
        }
        cur
    }

    fn write_var(&mut self, p: &mut Path, vp: &VarPlace, v: String) {
        let v = self.hoist(v);
        if !vp.path.is_empty() {
            assert!(vp.idx.is_empty(), "field path below an index");
            let cur =
                p.st.get(&vp.name)
                    .cloned()
                    .unwrap_or_else(|| self.base(&vp.name));
            let mut new = v;
            for i in (0..vp.path.len()).rev() {
                let mut at = cur.clone();
                for f in &vp.path[..i] {
                    at = format!("{at}.{f}");
                }
                new = format!("{at}.with(\"{}\", {new})", vp.path[i]);
            }
            let new = self.hoist(new);
            p.st.insert(vp.name.clone(), new);
            return;
        }
        let new = if vp.idx.is_empty() {
            v
        } else {
            assert_eq!(vp.idx.len(), 1, "nested indexing");
            let cur =
                p.st.get(&vp.name)
                    .cloned()
                    .unwrap_or_else(|| self.base(&vp.name));
            self.hoist(format!("{cur}.put({}, {v})", vp.idx[0]))
        };
        p.st.insert(vp.name.clone(), new);
    }

    /// True if a place of this Rust type is read on use (it is not an atomic, a newtype or an
    /// array).
    fn plain(&self, ty: &str) -> bool {
        !(ty.starts_with("Atomic") || self.m.newtype_inner(ty).is_some() || ty.starts_with('['))
    }

    fn rv(&mut self, p: &Path, v: Val) -> Val {
        match v {
            Val::Var(vp) if self.plain(&vp.ty) => {
                let e = self.read_var(p, &vp);
                Val::Q(e, Some(vp.ty))
            }
            v => v,
        }
    }

    fn q_text(&mut self, v: &Val, dflt: Option<&str>) -> Option<String> {
        Some(match v {
            Val::Q(e, _) => e.clone(),
            Val::Str(s) => format!("\"{s}\""),
            Val::Unit => "0".into(),
            Val::Tuple(vs) => {
                let es: Option<Vec<String>> = vs.iter().map(|v| self.q_text(v, None)).collect();
                format!("({})", es?.join(", "))
            }
            Val::Rec(t, _) => return self.q_text_typed(v, &t.clone()),
            Val::Variant(c, pl) => {
                let pq = match pl {
                    Some(p) => Some(self.q_text(p, None)?),
                    None => None,
                };
                let d = dflt.unwrap_or("0").to_string();
                match c.as_str() {
                    "Some" | "Ok" => format!("{{ tag: \"{c}\", v: {} }}", pq.unwrap_or(d)),
                    "None" => format!("{{ tag: \"None\", v: {d} }}"),
                    "Err" => format!("{{ tag: {}, v: {d} }}", pq.unwrap_or("\"Err\"".into())),
                    _ => match pq {
                        Some(pq) => format!("{c}({pq})"),
                        None => c.clone(),
                    },
                }
            }
            _ => return None,
        })
    }

    /// Quint text of `v`, a value of Rust type `ty` (as `rty` writes it). A std variant
    /// without a payload gets the default value of its payload type.
    fn q_text_typed(&mut self, v: &Val, ty: &str) -> Option<String> {
        match v {
            Val::Variant(c, pl) if matches!(c.as_str(), "Some" | "Ok" | "None" | "Err") => {
                let inner = inner_ty(ty);
                let d = match &inner {
                    Some(i) => self.default_by_name(i),
                    None => "0".into(),
                };
                Some(match c.as_str() {
                    "Some" | "Ok" => {
                        let pq = match (pl, &inner) {
                            (Some(p), Some(i)) => self.q_text_typed(p, i)?,
                            (Some(p), None) => self.q_text(p, None)?,
                            (None, _) => d,
                        };
                        format!("{{ tag: \"{c}\", v: {pq} }}")
                    }
                    "None" => format!("{{ tag: \"None\", v: {d} }}"),
                    _ => {
                        let tag = match pl {
                            Some(p) => self.q_text(p, None)?,
                            None => "\"Err\"".into(),
                        };
                        format!("{{ tag: {tag}, v: {d} }}")
                    }
                })
            }
            Val::Rec(t, fs) => {
                let ftys: Vec<(String, String)> = self
                    .m
                    .structs
                    .get(t)
                    .map(|sd| {
                        sd.fields
                            .iter()
                            .map(|f| (f.name.clone(), rty(&f.ty)))
                            .collect()
                    })
                    .unwrap_or_default();
                let mut parts = vec![];
                for (k, fv) in fs {
                    let q = match ftys.iter().find(|(n, _)| n == k) {
                        Some((_, ft)) => self.q_text_typed(fv, &ft.clone())?,
                        None => self.q_text(fv, None)?,
                    };
                    parts.push(format!("{k}: {q}"));
                }
                Some(format!("{{ {} }}", parts.join(", ")))
            }
            _ => self.q_text(v, None),
        }
    }

    fn default_by_name(&self, ty: &str) -> String {
        let t: Type = syn::parse_str(ty).unwrap_or_else(|e| self.fail(format!("type {ty}: {e}")));
        self.m.default_q(&t)
    }

    /// Quint text of `v`. A std variant without a payload borrows its default payload from
    /// `like`, a value of the same type, so that every branch of a merge has one Quint type.
    fn q_text_like(&mut self, v: &Val, like: Option<&Val>) -> Option<String> {
        let Val::Variant(c, pl) = v else {
            return self.q_text(v, None);
        };
        if !matches!(c.as_str(), "Some" | "Ok" | "None" | "Err") {
            return self.q_text(v, None);
        }
        let lp = match like {
            Some(Val::Variant(lc, Some(x))) if lc == "Some" || lc == "Ok" => Some((**x).clone()),
            Some(Val::Q(e, _)) => Some(q(format!("{e}.v"))),
            _ => None,
        };
        let d = match &lp {
            Some(x) => self.q_text(x, None)?,
            None => "0".into(),
        };
        Some(match (c.as_str(), pl) {
            ("Some" | "Ok", Some(p)) => {
                format!(
                    "{{ tag: \"{c}\", v: {} }}",
                    self.q_text_like(p, lp.as_ref())?
                )
            }
            ("Some" | "Ok", None) => format!("{{ tag: \"{c}\", v: {d} }}"),
            ("None", _) => format!("{{ tag: \"None\", v: {d} }}"),
            (_, Some(e)) => format!("{{ tag: {}, v: {d} }}", self.q_text(e, None)?),
            (_, None) => format!("{{ tag: \"Err\", v: {d} }}"),
        })
    }

    /// `v` as a Quint value of Rust type `ty` when `v` is a std variant (Some, None, Ok, Err).
    /// The payload of a variant then gets its default from `ty`, so that all values of the
    /// type have one Quint type.
    fn typed_std(&mut self, v: Val, ty: Option<&str>) -> Val {
        let (Val::Variant(c, _), Some(t)) = (&v, ty) else {
            return v;
        };
        if !matches!(c.as_str(), "Some" | "Ok" | "None" | "Err") {
            return v;
        }
        match self.q_text_typed(&v, t) {
            Some(e) => Val::Q(e, Some(t.to_string())),
            None => v,
        }
    }

    /// The Rust type name of a value, when the value knows it.
    fn val_ty(&self, v: &Val) -> Option<String> {
        match v {
            Val::Q(_, Some(t)) | Val::Rec(t, _) => Some(t.clone()),
            Val::Variant(c, Some(p)) if c == "Some" => Some(format!("Option<{}>", self.val_ty(p)?)),
            Val::Variant(c, Some(p)) if c == "Ok" => Some(format!("Result<{}>", self.val_ty(p)?)),
            Val::Variant(c, _) => self
                .m
                .enums
                .keys()
                .find(|e| c.starts_with(&format!("{e}_")))
                .cloned(),
            _ => None,
        }
    }

    /// Merge values that flow from disjoint paths: `if c0 then v0 else if c1 then v1 ... else vn`.
    fn merge_vals(&mut self, cs: &[String], vs: &[Val]) -> Option<Val> {
        if vs.iter().all(|v| *v == vs[0]) {
            return Some(vs[0].clone());
        }
        if vs.iter().any(|v| matches!(v, Val::Opaque)) {
            return Some(Val::Opaque);
        }
        if let Val::Variant(c0, _) = &vs[0] {
            if vs
                .iter()
                .all(|v| matches!(v, Val::Variant(c, _) if c == c0))
            {
                let pls: Vec<Option<Val>> = vs
                    .iter()
                    .map(|v| match v {
                        Val::Variant(_, p) => p.as_deref().cloned(),
                        _ => unreachable!(),
                    })
                    .collect();
                if pls.iter().all(|p| p.is_some()) {
                    let pls: Vec<Val> = pls.into_iter().map(|p| p.unwrap()).collect();
                    let m = self.merge_vals(cs, &pls)?;
                    return Some(Val::Variant(c0.clone(), Some(Box::new(m))));
                }
            }
        }
        if let Val::Tuple(t0) = &vs[0] {
            if vs
                .iter()
                .all(|v| matches!(v, Val::Tuple(t) if t.len() == t0.len()))
            {
                let mut out = vec![];
                for i in 0..t0.len() {
                    let col: Vec<Val> = vs
                        .iter()
                        .map(|v| match v {
                            Val::Tuple(t) => t[i].clone(),
                            _ => unreachable!(),
                        })
                        .collect();
                    out.push(self.merge_vals(cs, &col)?);
                }
                return Some(Val::Tuple(out));
            }
        }
        let mut ty = None;
        let mut std_ty = None;
        let like = vs.iter().max_by_key(|v| info_depth(v)).cloned();
        for v in vs {
            match v {
                Val::Q(_, Some(t)) => ty = Some(t.clone()),
                Val::Rec(t, _) => ty = Some(t.clone()),
                Val::Variant(c, _) if matches!(c.as_str(), "Some" | "None") => {
                    std_ty.get_or_insert("Option");
                }
                Val::Variant(c, _) if matches!(c.as_str(), "Ok" | "Err") => {
                    std_ty = Some("Result");
                }
                Val::Variant(c, _) => {
                    let e = self
                        .m
                        .enums
                        .keys()
                        .find(|e| c.starts_with(&format!("{e}_")));
                    ty = e.cloned();
                }
                _ => {}
            }
        }
        if let Some(t) = std_ty {
            // Keep the payload type when one of the values knows it, so that a method call
            // on the payload of the merged value finds its impl.
            ty = vs
                .iter()
                .filter_map(|v| self.val_ty(v))
                .find(|t| t.contains('<'))
                .or(Some(t.into()));
        }
        let mut qs = vec![];
        for v in vs {
            qs.push(self.q_text_like(v, like.as_ref())?);
        }
        let mut acc = qs.last().unwrap().clone();
        for i in (0..qs.len() - 1).rev() {
            acc = format!("if ({}) {} else {}", cs[i], qs[i], acc);
        }
        Some(Val::Q(self.hoist(acc), ty))
    }

    /// Merge paths with the same kind of outcome into one path per kind.
    fn merge(&mut self, res: Res) -> Res {
        if res.len() <= 1 {
            return res;
        }
        let mut groups: Vec<(u8, Vec<(Path, Out)>)> = vec![];
        for (p, o) in res {
            let k = match &o {
                Out::V(_) => 0,
                Out::Ret(_) => 1,
                Out::Brk => 2,
                Out::Cont => 3,
            };
            match groups.iter_mut().find(|g| g.0 == k) {
                Some(g) => g.1.push((p, o)),
                None => groups.push((k, vec![(p, o)])),
            }
        }
        let mut out = vec![];
        for (_, g) in groups {
            match self.merge_group(&g) {
                Some(m) => out.push(m),
                None => out.extend(g),
            }
        }
        out
    }

    fn merge_group(&mut self, g: &[(Path, Out)]) -> Option<(Path, Out)> {
        if g.len() == 1 {
            return Some(g[0].clone());
        }
        let mut k = 0;
        'outer: loop {
            for (p, _) in g {
                if p.conds.len() <= k || p.conds[k] != g[0].0.conds[k] {
                    break 'outer;
                }
            }
            k += 1;
        }
        let cs: Vec<String> = g.iter().map(|(p, _)| and_all(&p.conds[k..])).collect();
        let cs: Vec<String> = cs.into_iter().map(|c| self.hoist(c)).collect();
        let mut np = g[0].0.clone();
        np.conds.truncate(k);
        // The group may not cover every path that leaves the common prefix (for example,
        // the paths that took a `break`). Keep the disjunction, so that the merged path stays
        // disjoint from the paths outside the group.
        let complementary = cs.len() == 2 && (cs[1] == not(&cs[0]) || cs[0] == not(&cs[1]));
        if !complementary && !cs.iter().any(|c| c == "true") {
            let d = self.hoist(format!("or {{ {} }}", cs.join(", ")));
            np.conds.push(d);
        }
        let keys: BTreeSet<String> = g.iter().flat_map(|(p, _)| p.st.keys().cloned()).collect();
        for key in keys {
            let vs: Vec<Val> = g
                .iter()
                .map(|(p, _)| q(p.st.get(&key).cloned().unwrap_or_else(|| self.base(&key))))
                .collect();
            let Val::Q(e, _) = self.merge_vals(&cs, &vs)? else {
                return None;
            };
            np.st.insert(key, e);
        }
        for (si, scope) in g[0].0.locals.iter().enumerate() {
            for (li, (name, _)) in scope.iter().enumerate() {
                let mut vs = vec![];
                for (p, _) in g {
                    let s = p.locals.get(si)?;
                    let (n2, v2) = s.get(li)?;
                    if n2 != name || s.len() != scope.len() {
                        return None;
                    }
                    vs.push(v2.clone());
                }
                np.locals[si][li].1 = self.merge_vals(&cs, &vs)?;
            }
            for (p, _) in g {
                if p.locals.len() != g[0].0.locals.len() {
                    return None;
                }
            }
        }
        let out = match &g[0].1 {
            Out::V(_) | Out::Ret(_) => {
                let rt = match &g[0].1 {
                    Out::Ret(_) => self.ret_ty.last().cloned().flatten(),
                    _ => None,
                };
                let vs: Vec<Val> = g
                    .iter()
                    .map(|(_, o)| match o {
                        Out::V(v) | Out::Ret(v) => self.typed_std(v.clone(), rt.as_deref()),
                        _ => unreachable!(),
                    })
                    .collect();
                let v = self.merge_vals(&cs, &vs)?;
                if matches!(g[0].1, Out::V(_)) {
                    Out::V(v)
                } else {
                    Out::Ret(v)
                }
            }
            o => o.clone(),
        };
        Some((np, out))
    }

    fn cond_of(&mut self, v: &Val) -> String {
        match v {
            Val::Q(e, _) => e.clone(),
            Val::Opaque => self.nondet(),
            _ => self.fail(format!("not a condition: {v:?}")),
        }
    }

    /// Submit the I/O `op` on `file`: the connection must have no pending I/O.
    fn submit_io(&mut self, mut p: Path, op: &str, file: &str, arg: &str, pages: &str) -> Path {
        let cur = self.read_var(&p, &io_place());
        self.assert(&p, format!("({cur}.st == \"none\")"));
        self.write_var(
            &mut p,
            &io_place(),
            format!(
                "{{ op: \"{op}\", file: \"{file}\", arg: {arg}, pages: {pages}, st: \"pending\" }}"
            ),
        );
        p
    }

    fn fork(&mut self, p: Path, c: &str) -> (Option<Path>, Option<Path>) {
        match c {
            "true" => (Some(p), None),
            "false" => (None, Some(p)),
            _ => {
                let c = self.hoist(c.to_string());
                let mut a = p.clone();
                a.conds.push(c.clone());
                let mut b = p;
                b.conds.push(not(&c));
                (Some(a), Some(b))
            }
        }
    }

    /// Evaluate expressions in order; a path that leaves early keeps its outcome.
    fn ev_all(&mut self, p: Path, es: &[&Expr]) -> Vec<(Path, Result<Vec<Val>, Out>)> {
        let mut states = vec![(p, Ok(vec![]))];
        for e in es {
            let mut next = vec![];
            for (p, r) in states {
                match r {
                    Err(o) => next.push((p, Err(o))),
                    Ok(vals) => {
                        for (p2, o) in self.ev(p, e) {
                            match o {
                                Out::V(v) => {
                                    let v = self.rv(&p2, v);
                                    let mut vs = vals.clone();
                                    vs.push(v);
                                    next.push((p2, Ok(vs)));
                                }
                                o => next.push((p2, Err(o))),
                            }
                        }
                    }
                }
            }
            states = next;
        }
        states
    }

    fn with_vals(
        &mut self,
        p: Path,
        es: &[&Expr],
        mut f: impl FnMut(&mut Self, Path, Vec<Val>) -> Res,
    ) -> Res {
        let mut out = vec![];
        for (p, r) in self.ev_all(p, es) {
            match r {
                Err(o) => out.push((p, o)),
                Ok(vs) => out.extend(f(self, p, vs)),
            }
        }
        out
    }

    fn ev1(&mut self, p: &mut Path, e: &Expr) -> Val {
        let mut r = self.ev(p.clone(), e);
        if r.len() != 1 {
            self.fail(format!("expression forks: {}", quote::quote!(#e)));
        }
        let (np, o) = r.pop().unwrap();
        *p = np;
        match o {
            Out::V(v) => v,
            _ => self.fail("expression leaves early"),
        }
    }

    fn resolve_self(&self, s: &str) -> String {
        if s == "Self" {
            self.self_ty.last().cloned().unwrap_or_default()
        } else {
            s.to_string()
        }
    }

    fn path_segs(&self, path: &syn::Path) -> Vec<String> {
        let mut v: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        if let Some(f) = v.first_mut() {
            *f = self.resolve_self(f);
        }
        v
    }

    fn const_val(&mut self, name: &str) -> Option<Val> {
        match name {
            "u32::MAX" => return Some(q("4294967295")),
            "u64::MAX" | "usize::MAX" => return Some(q("18446744073709551615")),
            _ => {}
        }
        let (e, ty) = self.m.consts.get(name)?.clone();
        let mut p = Path {
            conds: vec![],
            st: BTreeMap::new(),
            locals: vec![vec![]],
        };
        Some(match self.ev1(&mut p, &e) {
            Val::Q(x, None) if is_int_ty(&ty) => Val::Q(x, Some(ty)),
            v => v,
        })
    }

    fn path_val(&mut self, p: &Path, path: &syn::Path) -> Val {
        let segs = self.path_segs(path);
        if segs.len() == 1 {
            let n = &segs[0];
            if let Some(v) = p.lookup(n) {
                return v;
            }
            if n == "None" {
                return Val::Variant("None".into(), None);
            }
            if let Some(v) = self.const_val(n) {
                return v;
            }
            self.fail(format!("unknown name {n}"));
        }
        let ty = &segs[segs.len() - 2];
        let last = &segs[segs.len() - 1];
        if self
            .m
            .enums
            .get(ty)
            .is_some_and(|vs| vs.iter().any(|(vn, _)| vn == last))
        {
            return Val::Variant(format!("{ty}_{last}"), None);
        }
        if let Some(v) = self.const_val(&format!("{ty}::{last}")) {
            return v;
        }
        Val::Str(format!("{ty}_{last}"))
    }

    fn binop(&mut self, op: &BinOp, a: Val, b: Val) -> Val {
        if let (Some(x), Some(y)) = (int_lit(&a), int_lit(&b)) {
            let r = match op {
                BinOp::Add(_) => Some((x + y).to_string()),
                BinOp::Sub(_) => Some((x - y).to_string()),
                BinOp::Eq(_) => Some((x == y).to_string()),
                BinOp::Ne(_) => Some((x != y).to_string()),
                BinOp::Lt(_) => Some((x < y).to_string()),
                BinOp::Le(_) => Some((x <= y).to_string()),
                BinOp::Gt(_) => Some((x > y).to_string()),
                BinOp::Ge(_) => Some((x >= y).to_string()),
                _ => None,
            };
            if let Some(r) = r {
                return q(r);
            }
            let ty = val_ty(&a).or_else(|| val_ty(&b));
            let wrap = |r: i128| match ty.as_deref().and_then(width) {
                Some(w) => r & ((1i128 << w) - 1),
                None => r,
            };
            let r = match op {
                BinOp::BitAnd(_) => Some(x & y),
                BinOp::BitOr(_) => Some(x | y),
                BinOp::BitXor(_) => Some(x ^ y),
                BinOp::Shl(_) if (0..64).contains(&y) => Some(wrap(x << y)),
                BinOp::Shr(_) if (0..64).contains(&y) => Some(x >> y),
                _ => None,
            };
            if let Some(r) = r {
                return Val::Q(r.to_string(), ty);
            }
        }
        if matches!(a, Val::Opaque) || matches!(b, Val::Opaque) {
            return Val::Opaque;
        }
        match op {
            BinOp::BitAnd(_) => {
                if let Some(m) = int_lit(&b) {
                    return self.bit_and(&a, m);
                }
                if let Some(m) = int_lit(&a) {
                    return self.bit_and(&b, m);
                }
                self.fail(format!("`&` without a constant mask: {a:?} & {b:?}"));
            }
            BinOp::BitOr(_) => return self.bit_or(&a, &b),
            BinOp::Shl(_) | BinOp::Shr(_) => {
                let k = int_lit(&b).unwrap_or_else(|| self.fail("shift by a non-constant"));
                let k = u32::try_from(k).unwrap_or_else(|_| self.fail("negative shift"));
                return if matches!(op, BinOp::Shl(_)) {
                    self.shl(&a, k)
                } else {
                    self.shr(&a, k)
                };
            }
            _ => {}
        }
        let ty = match &a {
            Val::Q(_, t) => t.clone(),
            _ => None,
        };
        let x = self
            .q_text(&a, None)
            .unwrap_or_else(|| self.fail(format!("operand {a:?}")));
        let y = self
            .q_text(&b, None)
            .unwrap_or_else(|| self.fail(format!("operand {b:?}")));
        let (s, arith) = match op {
            BinOp::Add(_) => ("+", true),
            BinOp::Sub(_) => ("-", true),
            BinOp::Mul(_) => ("*", true),
            BinOp::Eq(_) => ("==", false),
            BinOp::Ne(_) => ("!=", false),
            BinOp::Lt(_) => ("<", false),
            BinOp::Le(_) => ("<=", false),
            BinOp::Gt(_) => (">", false),
            BinOp::Ge(_) => (">=", false),
            _ => self.fail(format!("unsupported operator {}", quote::quote!(#op))),
        };
        Val::Q(format!("({x} {s} {y})"), if arith { ty } else { None })
    }

    /// Bit range [lo, hi) that holds all set bits of `v`.
    fn bits_of(&self, v: &Val) -> Option<(u32, u32)> {
        if let Some(n) = int_lit(v) {
            return match n {
                0 => Some((0, 0)),
                n if n > 0 => Some((n.trailing_zeros(), 128 - n.leading_zeros())),
                _ => None,
            };
        }
        let Val::Q(e, t) = v else { return None };
        self.bits
            .get(e)
            .copied()
            .or_else(|| t.as_deref().and_then(width).map(|w| (0, w)))
    }

    fn with_bits(&mut self, e: String, ty: Option<String>, b: (u32, u32)) -> Val {
        if b.0 >= b.1 {
            return Val::Q("0".into(), ty);
        }
        self.bits.insert(e.clone(), b);
        Val::Q(e, ty)
    }

    fn known_bits(&self, v: &Val, op: &str) -> (u32, u32) {
        self.bits_of(v)
            .unwrap_or_else(|| self.fail(format!("`{op}` on a value of unknown width: {v:?}")))
    }

    /// `x & mask` for a mask with contiguous bits [lo, hi): `x % 2^hi - x % 2^lo`.
    fn bit_and(&mut self, x: &Val, mask: i128) -> Val {
        let ty = val_ty(x);
        if mask == 0 {
            return Val::Q("0".into(), ty);
        }
        let lo = mask.trailing_zeros();
        let hi = 128 - mask.leading_zeros();
        if mask < 0 || mask.count_ones() != hi - lo {
            self.fail(format!(
                "`&` with a mask that is not one range of bits: {mask}"
            ));
        }
        let (xlo, xhi) = self.known_bits(x, "&");
        let e = self.q_text(x, None).unwrap();
        let a = if hi < xhi {
            format!("({e} % {})", pow2(hi))
        } else {
            e.clone()
        };
        let r = if lo > xlo {
            format!("({a} - ({e} % {}))", pow2(lo))
        } else {
            a
        };
        self.with_bits(r, ty, (lo.max(xlo), hi.min(xhi)))
    }

    /// `a | b` for operands with disjoint bit ranges, or with one operand that is one bit.
    fn bit_or(&mut self, a: &Val, b: &Val) -> Val {
        let ty = val_ty(a).or_else(|| val_ty(b));
        let (ba, bb) = (self.known_bits(a, "|"), self.known_bits(b, "|"));
        if ba.0 >= ba.1 {
            return b.clone();
        }
        if bb.0 >= bb.1 {
            return a.clone();
        }
        let (ea, eb) = (self.q_text(a, None).unwrap(), self.q_text(b, None).unwrap());
        if ba.1 <= bb.0 || bb.1 <= ba.0 {
            return self.with_bits(
                format!("({ea} + {eb})"),
                ty,
                (ba.0.min(bb.0), ba.1.max(bb.1)),
            );
        }
        let one_bit = |v: &Val| {
            int_lit(v)
                .filter(|n| n.count_ones() == 1)
                .map(|n| n.trailing_zeros())
        };
        let (e, xb, k) = match (one_bit(a), one_bit(b)) {
            (_, Some(k)) => (ea, ba, k),
            (Some(k), _) => (eb, bb, k),
            _ => self.fail(format!("`|` of values that may share bits: {a:?} | {b:?}")),
        };
        let bit = if k == 0 {
            format!("({e} % 2)")
        } else {
            format!("(({e} / {}) % 2)", pow2(k))
        };
        let r = format!("({e} + (if ({bit} == 0) {} else 0))", pow2(k));
        self.with_bits(r, ty, (xb.0.min(k), xb.1.max(k + 1)))
    }

    fn shr(&mut self, x: &Val, k: u32) -> Val {
        let (lo, hi) = self.known_bits(x, ">>");
        if k == 0 {
            return x.clone();
        }
        let e = self.q_text(x, None).unwrap();
        self.with_bits(
            format!("({e} / {})", pow2(k)),
            val_ty(x),
            (lo.saturating_sub(k), hi.saturating_sub(k)),
        )
    }

    fn shl(&mut self, x: &Val, k: u32) -> Val {
        let ty = val_ty(x);
        let w = ty
            .as_deref()
            .and_then(width)
            .unwrap_or_else(|| self.fail(format!("`<<` on {x:?}, whose type has no width")));
        let (lo, hi) = self.known_bits(x, "<<");
        if k == 0 || lo >= hi {
            return x.clone();
        }
        let e = self.q_text(x, None).unwrap();
        if hi + k <= w {
            self.with_bits(format!("({e} * {})", pow2(k)), ty, (lo + k, hi + k))
        } else {
            self.with_bits(
                format!("(({e} * {}) % {})", pow2(k), pow2(w)),
                ty,
                ((lo + k).min(w), w),
            )
        }
    }

    /// The model value of pending I/O: `None`, or the unit value when the current function
    /// returns `IOResultOr<()>`, because `Done(())` is the unit value there too.
    fn pending_io(&self) -> Val {
        match self.ret_ty.last() {
            Some(Some(t)) if t == "IOResultOr<()>" => Val::Unit,
            _ => Val::Variant("None".into(), None),
        }
    }

    fn ev_block(&mut self, p: Path, b: &Block) -> Res {
        let mut p = p;
        p.locals.push(vec![]);
        let mut cur: Res = vec![(p, Out::V(Val::Unit))];
        for (i, s) in b.stmts.iter().enumerate() {
            if debug_only(s) {
                continue;
            }
            let last = i + 1 == b.stmts.len();
            let mut next = vec![];
            for (p, o) in cur {
                if !matches!(o, Out::V(_)) {
                    next.push((p, o));
                    continue;
                }
                next.extend(self.ev_stmt(p, s, last));
            }
            if std::env::var("QX_DEBUG").is_ok_and(|d| d == self.ctx) {
                eprintln!("stmt {} -> {} paths", quote::quote!(#s), next.len());
            }
            cur = self.merge(next);
        }
        for (p, _) in cur.iter_mut() {
            p.locals.pop();
        }
        cur
    }

    fn ev_stmt(&mut self, p: Path, s: &Stmt, last: bool) -> Res {
        match s {
            Stmt::Local(l) => {
                let Some(init) = &l.init else {
                    self.fail("let without init")
                };
                let mut out = vec![];
                for (p, o) in self.ev(p, &init.expr) {
                    let v = match o {
                        Out::V(v) if is_guard(&init.expr) => v,
                        Out::V(v) => self.rv(&p, v),
                        o => {
                            out.push((p, o));
                            continue;
                        }
                    };
                    if matches!(l.pat, Pat::Wild(_)) {
                        out.extend(self.drop_val(p, &v));
                        continue;
                    }
                    for (p, m) in self.pmatch(p, &l.pat, &v) {
                        match m {
                            Some(bs) => {
                                let mut p = p;
                                for (k, v) in bs {
                                    p.bind(&k, v);
                                }
                                out.push((p, Out::V(Val::Unit)));
                            }
                            None => {
                                let Some((_, div)) = &init.diverge else {
                                    self.fail("refutable let without else")
                                };
                                for (p, o) in self.ev(p, div) {
                                    if matches!(o, Out::V(_)) {
                                        self.fail("let-else block does not diverge");
                                    }
                                    out.push((p, o));
                                }
                            }
                        }
                    }
                }
                out
            }
            Stmt::Expr(e, semi) => {
                let r = self.ev(p, e);
                if semi.is_some() || !last {
                    r.into_iter()
                        .map(|(p, o)| match o {
                            Out::V(_) => (p, Out::V(Val::Unit)),
                            o => (p, o),
                        })
                        .collect()
                } else {
                    r
                }
            }
            Stmt::Macro(m) => self.ev_macro(p, &m.mac),
            Stmt::Item(_) => vec![(p, Out::V(Val::Unit))],
        }
    }

    fn ev_macro(&mut self, p: Path, mac: &syn::Macro) -> Res {
        let name = mac.path.segments.last().unwrap().ident.to_string();
        match name.as_str() {
            "panic" | "unreachable" => {
                self.assert(&p, "false".into());
                vec![]
            }
            "turso_assert" => {
                let cond = mac
                    .parse_body_with(|input: syn::parse::ParseStream| {
                        let e: Expr = input.parse()?;
                        let _: proc_macro2::TokenStream = input.parse()?;
                        Ok(e)
                    })
                    .unwrap_or_else(|e| self.fail(e));
                self.with_vals(p, &[&cond], |s, p, vs| {
                    if let Val::Q(c, _) = &vs[0] {
                        let c = c.clone();
                        s.assert(&p, c);
                    }
                    vec![(p, Out::V(Val::Unit))]
                })
            }
            "matches" => {
                let (e, pat) = mac
                    .parse_body_with(|input: syn::parse::ParseStream| {
                        let e: Expr = input.parse()?;
                        let _: syn::Token![,] = input.parse()?;
                        let pat = Pat::parse_multi_with_leading_vert(input)?;
                        let _: Option<syn::Token![,]> = input.parse()?;
                        Ok((e, pat))
                    })
                    .unwrap_or_else(|e| self.fail(e));
                self.with_vals(p, &[&e], |s, p, vs| {
                    s.pmatch(p, &pat, &vs[0])
                        .into_iter()
                        .map(|(p, m)| (p, Out::V(q(m.is_some().to_string()))))
                        .collect()
                })
            }
            // The I/O is pending: the step returns `Done(None)` in the model, and the caller runs it
            // again after an environment action completes the I/O.
            "io_yield_one" => vec![(
                p,
                Out::Ret(Val::Variant("Ok".into(), Some(Box::new(self.pending_io())))),
            )],
            // IOResult::IO is not in the model, so the macro is the `?` operator.
            "return_if_io" => {
                let e: Expr = mac.parse_body().unwrap_or_else(|e| self.fail(e));
                let t: Expr = syn::parse_quote!(#e?);
                self.ev(p, &t)
            }
            "trace" | "debug" | "info" | "warn" | "error" | "turso_debug_assert" | "instrument" => {
                vec![(p, Out::V(Val::Unit))]
            }
            _ => self.fail(format!("unsupported macro {name}!")),
        }
    }

    fn ev(&mut self, p: Path, e: &Expr) -> Res {
        match e {
            Expr::Lit(l) => vec![(p, Out::V(self.lit(&l.lit)))],
            Expr::Paren(x) => self.ev(p, &x.expr),
            Expr::Group(x) => self.ev(p, &x.expr),
            Expr::Reference(x) => self.ev(p, &x.expr),
            Expr::Cast(x) => self.ev_cast(p, x),
            Expr::Path(x) => {
                let v = self.path_val(&p, &x.path);
                vec![(p, Out::V(v))]
            }
            Expr::Tuple(t) => {
                if t.elems.is_empty() {
                    return vec![(p, Out::V(Val::Unit))];
                }
                let es: Vec<&Expr> = t.elems.iter().collect();
                self.with_vals(p, &es, |_, p, vs| vec![(p, Out::V(Val::Tuple(vs)))])
            }
            Expr::Field(f) => {
                let mut out = vec![];
                for (p, o) in self.ev(p, &f.base) {
                    match o {
                        Out::V(v) => {
                            let v = self.rv(&p, v);
                            let r = self.field(v, &f.member);
                            let r = self.rv(&p, r);
                            out.push((p, Out::V(r)));
                        }
                        o => out.push((p, o)),
                    }
                }
                out
            }
            Expr::Index(ix) => self.with_vals(p, &[&ix.expr, &ix.index], |s, p, vs| {
                let r = match (&vs[0], &vs[1]) {
                    (Val::Var(vp), Val::Q(i, _)) => {
                        let mut vp = vp.clone();
                        vp.idx.push(i.clone());
                        vp.ty = vp
                            .ty
                            .trim_start_matches('[')
                            .trim_end_matches(']')
                            .to_string();
                        Val::Var(vp)
                    }
                    (Val::Opaque, _) => Val::Opaque,
                    (a, b) => s.fail(format!("unsupported index {a:?}[{b:?}]")),
                };
                vec![(p, Out::V(r))]
            }),
            Expr::Range(r) => {
                let (Some(a), Some(b)) = (&r.start, &r.end) else {
                    self.fail("open range outside of a loop")
                };
                let incl = matches!(r.limits, RangeLimits::Closed(_));
                self.with_vals(p, &[a, b], |_, p, vs| {
                    vec![(
                        p,
                        Out::V(Val::Range(
                            Box::new(vs[0].clone()),
                            Box::new(vs[1].clone()),
                            incl,
                        )),
                    )]
                })
            }
            Expr::Unary(u) => self.with_vals(p, &[&u.expr], |s, p, vs| {
                let v = vs[0].clone();
                let r = match (&u.op, &v) {
                    (UnOp::Deref(_), _) => v,
                    (_, Val::Opaque) => Val::Opaque,
                    (UnOp::Not(_), Val::Q(_, Some(t)))
                        if int_lit(&v).is_some() && width(t).is_some() =>
                    {
                        let w = width(t).unwrap();
                        Val::Q(
                            (((1i128 << w) - 1) ^ int_lit(&v).unwrap()).to_string(),
                            Some(t.clone()),
                        )
                    }
                    (UnOp::Not(_), Val::Q(_, None)) if int_lit(&v).is_some() => {
                        s.fail("`!` on an integer literal of unknown width")
                    }
                    (UnOp::Not(_), _) => {
                        let c = s.cond_of(&v);
                        q(not(&c))
                    }
                    (UnOp::Neg(_), Val::Q(x, t)) => Val::Q(
                        if x.parse::<i128>().is_ok() {
                            format!("-{x}")
                        } else {
                            format!("(-{x})")
                        },
                        t.clone(),
                    ),
                    _ => s.fail("unsupported unary operator"),
                };
                vec![(p, Out::V(r))]
            }),
            Expr::Binary(b) => match b.op {
                BinOp::AddAssign(_) | BinOp::SubAssign(_) => {
                    let n = match &*b.left {
                        Expr::Path(lp) if lp.path.get_ident().is_some() => {
                            lp.path.get_ident().unwrap().to_string()
                        }
                        _ => self.fail("compound assignment to a non-local"),
                    };
                    let op: BinOp = if matches!(b.op, BinOp::AddAssign(_)) {
                        BinOp::Add(Default::default())
                    } else {
                        BinOp::Sub(Default::default())
                    };
                    self.with_vals(p, &[&b.left, &b.right], |s, mut p, vs| {
                        let r = s.binop(&op, vs[0].clone(), vs[1].clone());
                        p.assign(&n, r);
                        vec![(p, Out::V(Val::Unit))]
                    })
                }
                BinOp::And(_) | BinOp::Or(_) => {
                    let is_and = matches!(b.op, BinOp::And(_));
                    let mut out = vec![];
                    for (p, o) in self.ev(p, &b.left) {
                        let v = match o {
                            Out::V(v) => self.rv(&p, v),
                            o => {
                                out.push((p, o));
                                continue;
                            }
                        };
                        let c = self.cond_of(&v);
                        let (t, f) = self.fork(p, &c);
                        let (cont, short) = if is_and { (t, f) } else { (f, t) };
                        if let Some(sp) = short {
                            out.push((sp, Out::V(q((!is_and).to_string()))));
                        }
                        if let Some(cp) = cont {
                            for (p, o) in self.ev(cp, &b.right) {
                                match o {
                                    Out::V(v) => {
                                        let v = self.rv(&p, v);
                                        let c = self.cond_of(&v);
                                        out.push((p, Out::V(q(c))));
                                    }
                                    o => out.push((p, o)),
                                }
                            }
                        }
                    }
                    out
                }
                _ => self.with_vals(p, &[&b.left, &b.right], |s, p, vs| {
                    let r = s.binop(&b.op, vs[0].clone(), vs[1].clone());
                    vec![(p, Out::V(r))]
                }),
            },
            Expr::Block(b) => self.ev_block(p, &b.block),
            Expr::If(i) => {
                let mut out = vec![];
                let branches: Vec<(Path, bool, Bindings)> = match &*i.cond {
                    Expr::Let(l) => {
                        let mut v = vec![];
                        for (p, o) in self.ev(p, &l.expr) {
                            match o {
                                Out::V(x) => {
                                    let x = self.rv(&p, x);
                                    for (p, m) in self.pmatch(p, &l.pat, &x) {
                                        match m {
                                            Some(bs) => v.push((p, true, bs)),
                                            None => v.push((p, false, vec![])),
                                        }
                                    }
                                }
                                o => out.push((p, o)),
                            }
                        }
                        v
                    }
                    c => {
                        let mut v = vec![];
                        for (p, o) in self.ev(p, c) {
                            match o {
                                Out::V(x) => {
                                    let x = self.rv(&p, x);
                                    let c = self.cond_of(&x);
                                    let (t, f) = self.fork(p, &c);
                                    if let Some(t) = t {
                                        v.push((t, true, vec![]));
                                    }
                                    if let Some(f) = f {
                                        v.push((f, false, vec![]));
                                    }
                                }
                                o => out.push((p, o)),
                            }
                        }
                        v
                    }
                };
                for (mut p, taken, bs) in branches {
                    if taken {
                        p.locals.push(bs);
                        let mut r = self.ev_block(p, &i.then_branch);
                        for (p, _) in r.iter_mut() {
                            p.locals.pop();
                        }
                        out.extend(r);
                    } else if let Some((_, eb)) = &i.else_branch {
                        out.extend(self.ev(p, eb));
                    } else {
                        out.push((p, Out::V(Val::Unit)));
                    }
                }
                self.merge(out)
            }
            Expr::Match(m) => {
                let mut out = vec![];
                for (p, o) in self.ev(p, &m.expr) {
                    let v = match o {
                        Out::V(v) => self.rv(&p, v),
                        o => {
                            out.push((p, o));
                            continue;
                        }
                    };
                    let mut pending = vec![p];
                    for arm in &m.arms {
                        let mut next = vec![];
                        for p in pending {
                            for (p, mm) in self.pmatch(p, &arm.pat, &v) {
                                let Some(bs) = mm else {
                                    next.push(p);
                                    continue;
                                };
                                let mut p = p;
                                p.locals.push(bs);
                                let mut r = if let Some((_, g)) = &arm.guard {
                                    let gv = self.ev1(&mut p, g);
                                    let c = self.cond_of(&gv);
                                    let (t, f) = self.fork(p, &c);
                                    if let Some(mut f) = f {
                                        f.locals.pop();
                                        next.push(f);
                                    }
                                    match t {
                                        Some(t) => self.ev(t, &arm.body),
                                        None => vec![],
                                    }
                                } else {
                                    self.ev(p, &arm.body)
                                };
                                for (p, _) in r.iter_mut() {
                                    p.locals.pop();
                                }
                                out.extend(r);
                            }
                        }
                        pending = next;
                    }
                    // A constant value that matches no arm means that the extractor built
                    // a wrong value: Rust matches are exhaustive.
                    if matches!(v, Val::Variant(..)) && !pending.is_empty() {
                        self.fail(format!("no match arm for {v:?}"));
                    }
                }
                self.merge(out)
            }
            Expr::Return(r) => match &r.expr {
                None => vec![(p, Out::Ret(Val::Unit))],
                Some(x) => self.with_vals(p, &[x], |_, p, vs| vec![(p, Out::Ret(vs[0].clone()))]),
            },
            Expr::Break(_) => vec![(p, Out::Brk)],
            Expr::Continue(_) => vec![(p, Out::Cont)],
            Expr::ForLoop(f) => self.ev_for(p, f),
            Expr::While(w) => self.ev_while(p, w),
            Expr::Macro(m) => self.ev_macro(p, &m.mac),
            Expr::Try(t) => {
                let mut out = vec![];
                for (p, o) in self.ev(p, &t.expr) {
                    let v = match o {
                        Out::V(v) => self.rv(&p, v),
                        o => {
                            out.push((p, o));
                            continue;
                        }
                    };
                    let ok = match &v {
                        Val::Variant(c, _) if c == "Some" || c == "None" => "Some",
                        Val::Q(_, Some(t)) if t == "Option" || t.starts_with("Option<") => "Some",
                        _ => "Ok",
                    };
                    for (p, pl, matched) in self.ctor_test(p, &v, ok) {
                        if matched {
                            out.push((p, Out::V(pl)));
                        } else if ok == "Some" {
                            out.push((p, Out::Ret(Val::Variant("None".into(), None))));
                        } else {
                            let err = match &v {
                                Val::Variant(_, Some(e)) => (**e).clone(),
                                Val::Q(e, _) => q(format!("{e}.tag")),
                                // The error of an opaque call: the model does not know which.
                                _ => Val::Str("Err".into()),
                            };
                            out.push((
                                p,
                                Out::Ret(Val::Variant("Err".into(), Some(Box::new(err)))),
                            ));
                        }
                    }
                }
                out
            }
            Expr::Assign(a) => {
                let mut out = vec![];
                if let Expr::Path(lp) = &*a.left {
                    let n = lp.path.get_ident().unwrap().to_string();
                    return self.with_vals(p, &[&a.right], |_, mut p, vs| {
                        p.assign(&n, vs[0].clone());
                        vec![(p, Out::V(Val::Unit))]
                    });
                }
                let (base, member) = match &*a.left {
                    Expr::Field(f) => (&*f.base, Some(&f.member)),
                    Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => (&*u.expr, None),
                    l => self.fail(format!("assignment to {}", quote::quote!(#l))),
                };
                let mut pairs = vec![];
                for (p, o) in self.ev(p, base) {
                    let bv = match o {
                        Out::V(v) => v,
                        o => {
                            out.push((p, o));
                            continue;
                        }
                    };
                    for (p, o) in self.ev(p, &a.right) {
                        match o {
                            Out::V(v) => {
                                let v = self.rv(&p, v);
                                pairs.push((p, vec![bv.clone(), v]));
                            }
                            o => out.push((p, o)),
                        }
                    }
                }
                for (p, vs) in pairs {
                    let local = match (base, member) {
                        (Expr::Path(bp), Some(Member::Named(fname))) => bp
                            .path
                            .get_ident()
                            .filter(|_| matches!(vs[0], Val::Rec(..) | Val::Q(..)))
                            .map(|i| (i.to_string(), fname.to_string())),
                        _ => None,
                    };
                    if let Some((n, fname)) = local {
                        let new = match &vs[0] {
                            Val::Rec(t, fs) => Val::Rec(
                                t.clone(),
                                fs.iter()
                                    .map(|(k, fv)| {
                                        (
                                            k.clone(),
                                            if *k == fname {
                                                vs[1].clone()
                                            } else {
                                                fv.clone()
                                            },
                                        )
                                    })
                                    .collect(),
                            ),
                            Val::Q(e, t) => {
                                let v = self
                                    .q_text(&vs[1], None)
                                    .unwrap_or_else(|| self.fail("store of opaque value"));
                                Val::Q(self.hoist(format!("{e}.with(\"{fname}\", {v})")), t.clone())
                            }
                            _ => unreachable!(),
                        };
                        let mut p = p;
                        p.assign(&n, new);
                        out.push((p, Out::V(Val::Unit)));
                        continue;
                    }
                    let place = match member {
                        Some(m) => self.field(vs[0].clone(), m),
                        None => vs[0].clone(),
                    };
                    let mut p = p;
                    match place {
                        Val::Opaque => {}
                        // The assignment drops the old value of an Option place.
                        Val::Var(vp) if vp.ty.starts_with("Option<") => {
                            let v = self
                                .q_text_typed(&vs[1], &vp.ty)
                                .unwrap_or_else(|| self.fail("store of opaque value"));
                            let old = self.read_var(&p, &vp);
                            let old = Val::Q(self.hoist(old), Some(vp.ty.clone()));
                            for (mut p, o) in self.drop_val(p, &old) {
                                if matches!(o, Out::V(_)) {
                                    self.write_var(&mut p, &vp, v.clone());
                                    out.push((p, Out::V(Val::Unit)));
                                } else {
                                    out.push((p, o));
                                }
                            }
                            continue;
                        }
                        Val::Var(vp) if self.plain(&vp.ty) => {
                            let v = self
                                .q_text(&vs[1], None)
                                .unwrap_or_else(|| self.fail("store of opaque value"));
                            self.write_var(&mut p, &vp, v);
                        }
                        pl => self.fail(format!("assignment to {pl:?}")),
                    }
                    out.push((p, Out::V(Val::Unit)));
                }
                out
            }
            Expr::Closure(c) => vec![(p, Out::V(Val::Closure(Box::new(c.clone()))))],
            Expr::Struct(s) => self.ev_struct(p, s),
            Expr::Call(c) => self.ev_call(p, c),
            Expr::MethodCall(mc) => self.ev_method(p, mc),
            Expr::Let(_) => self.fail("let expression outside of if"),
            _ => self.fail(format!("unsupported expression: {}", quote::quote!(#e))),
        }
    }

    /// `x as T` for an unsigned integer type T: a value that may not fit in T is reduced
    /// modulo 2^width(T).
    fn ev_cast(&mut self, p: Path, x: &syn::ExprCast) -> Res {
        let target = tyname(&x.ty);
        let Some(w) = width(&target) else {
            return self.ev(p, &x.expr);
        };
        let mut out = vec![];
        for (p, o) in self.ev(p, &x.expr) {
            let v = match o {
                Out::V(v) => self.rv(&p, v),
                o => {
                    out.push((p, o));
                    continue;
                }
            };
            let r = match (&v, int_lit(&v)) {
                (_, Some(n)) if n >= 0 => {
                    Val::Q((n & ((1i128 << w) - 1)).to_string(), Some(target.clone()))
                }
                (Val::Q(e, _), None) => match self.bits_of(&v) {
                    Some((lo, hi)) if hi <= w => {
                        self.with_bits(e.clone(), Some(target.clone()), (lo, hi))
                    }
                    _ if w < 64 => {
                        self.with_bits(format!("({e} % {})", pow2(w)), Some(target.clone()), (0, w))
                    }
                    _ => Val::Q(e.clone(), Some(target.clone())),
                },
                _ => v,
            };
            out.push((p, Out::V(r)));
        }
        out
    }

    fn lit(&self, l: &Lit) -> Val {
        match l {
            Lit::Int(i) => {
                let sfx = i.suffix();
                Val::Q(
                    i.base10_digits().to_string(),
                    (!sfx.is_empty()).then(|| sfx.to_string()),
                )
            }
            Lit::Bool(b) => q(b.value.to_string()),
            Lit::Str(s) => Val::Str(s.value()),
            _ => self.fail("unsupported literal"),
        }
    }

    fn field(&mut self, base: Val, m: &Member) -> Val {
        let name = match m {
            Member::Named(i) => i.to_string(),
            Member::Unnamed(i) => {
                return match base {
                    Val::Tuple(vs) => vs[i.index as usize].clone(),
                    Val::Var(vp) if i.index == 0 && self.m.newtype_inner(&vp.ty).is_some() => {
                        let ty = tyname(self.m.newtype_inner(&vp.ty).unwrap());
                        Val::Var(VarPlace { ty, ..vp })
                    }
                    Val::Opaque => Val::Opaque,
                    _ => self.fail("tuple field on non-tuple"),
                }
            }
        };
        match base {
            Val::Opaque => Val::Opaque,
            Val::Obj(ty) => {
                let sd = self
                    .m
                    .structs
                    .get(&ty)
                    .unwrap_or_else(|| self.fail(format!("no struct {ty}")));
                let f = sd
                    .fields
                    .iter()
                    .find(|f| f.name == name)
                    .unwrap_or_else(|| self.fail(format!("no field {ty}.{name}")));
                if f.qa.has("skip") {
                    return Val::Opaque;
                }
                if f.qa.has("var") {
                    let vt = tyname(&f.ty);
                    return Val::Var(VarPlace {
                        name: format!("{ty}_{name}"),
                        idx: vec![],
                        ty: if vt == "Vec" { rty(&f.ty) } else { vt },
                        path: vec![],
                    });
                }
                if let Some(imp) = f.qa.kv.get("dyn_impl") {
                    return Val::Obj(imp.clone());
                }
                // A file of the fs model.
                if let Some(file) = f.qa.kv.get("file") {
                    return Val::Str(file.clone());
                }
                let ft = tyname(&f.ty);
                if self.m.is_state(&ft) {
                    Val::Obj(ft)
                } else {
                    Val::Opaque
                }
            }
            Val::Rec(_, fs) => fs
                .iter()
                .find(|(k, _)| *k == name)
                .map(|(_, v)| v.clone())
                .unwrap_or(Val::Opaque),
            Val::Q(e, ty) => {
                let fty = ty.as_ref().and_then(|t| self.m.structs.get(t)).map(|sd| {
                    sd.fields
                        .iter()
                        .find(|f| f.name == name)
                        .map(|f| (f.qa.has("skip"), fty(&f.ty)))
                });
                match fty {
                    Some(Some((true, _))) => Val::Opaque,
                    Some(Some((false, t))) => Val::Q(format!("{e}.{name}"), Some(t)),
                    _ => Val::Q(format!("{e}.{name}"), None),
                }
            }
            Val::Var(vp) if vp.idx.is_empty() && self.m.is_record(&vp.ty) => {
                let sd = &self.m.structs[&vp.ty];
                let f = sd
                    .fields
                    .iter()
                    .find(|f| f.name == name)
                    .unwrap_or_else(|| self.fail(format!("no field {}.{name}", vp.ty)));
                if f.qa.has("skip") {
                    return Val::Opaque;
                }
                let mut path = vp.path.clone();
                path.push(name);
                Val::Var(VarPlace {
                    ty: fty(&f.ty),
                    path,
                    ..vp
                })
            }
            v => self.fail(format!("field {name} of {v:?}")),
        }
    }

    fn ev_struct(&mut self, p: Path, s: &syn::ExprStruct) -> Res {
        let segs = self.path_segs(&s.path);
        if segs.len() == 2
            && self
                .m
                .enums
                .get(&segs[0])
                .is_some_and(|vs| vs.iter().any(|(vn, _)| *vn == segs[1]))
        {
            let ctor = format!("{}_{}", segs[0], segs[1]);
            let pf = self.m.variant_payload.get(&ctor).cloned();
            let fv = s
                .fields
                .iter()
                .find(|fv| matches!(&fv.member, Member::Named(i) if Some(i.to_string()) == pf));
            let Some(fv) = fv else {
                return vec![(p, Out::V(Val::Variant(ctor, None)))];
            };
            return self.with_vals(p, &[&fv.expr], move |_, p, vs| {
                vec![(
                    p,
                    Out::V(Val::Variant(ctor.clone(), Some(Box::new(vs[0].clone())))),
                )]
            });
        }
        let ty = segs.last().unwrap().clone();
        let Some(sd) = self.m.structs.get(&ty) else {
            self.fail(format!("struct literal of {ty}"))
        };
        let kept: Vec<String> = sd
            .fields
            .iter()
            .filter(|f| !f.qa.has("skip"))
            .map(|f| f.name.clone())
            .collect();
        let mut names = vec![];
        let mut exprs: Vec<Expr> = vec![];
        for fv in &s.fields {
            let Member::Named(n) = &fv.member else {
                self.fail("tuple struct literal")
            };
            let n = n.to_string();
            if kept.contains(&n) {
                names.push(n);
                exprs.push(fv.expr.clone());
            }
        }
        if let Some(r) = &s.rest {
            exprs.push((**r).clone());
        }
        let refs: Vec<&Expr> = exprs.iter().collect();
        let has_rest = s.rest.is_some();
        self.with_vals(p, &refs, |sx, p, vs| {
            let mut fields = vec![];
            for k in &kept {
                if let Some(i) = names.iter().position(|n| n == k) {
                    fields.push((k.clone(), vs[i].clone()));
                } else if has_rest {
                    let base = vs.last().unwrap().clone();
                    let f = sx.field(
                        base,
                        &Member::Named(syn::Ident::new(k, proc_macro2::Span::call_site())),
                    );
                    fields.push((k.clone(), f));
                } else {
                    sx.fail(format!("missing field {k}"));
                }
            }
            vec![(p, Out::V(Val::Rec(ty.clone(), fields)))]
        })
    }

    fn ev_call(&mut self, p: Path, c: &syn::ExprCall) -> Res {
        let Expr::Path(fp) = &*c.func else {
            self.fail("call of non-path")
        };
        let segs = self.path_segs(&fp.path);
        let args: Vec<&Expr> = c.args.iter().collect();
        let joined = segs.join("::");
        match joined.as_str() {
            "Some" | "Ok" | "Err" => {
                let ctor = joined.clone();
                return self.with_vals(p, &args, move |_, p, vs| {
                    vec![(
                        p,
                        Out::V(Val::Variant(ctor.clone(), Some(Box::new(vs[0].clone())))),
                    )]
                });
            }
            "NonZeroUsize::new" => {
                return self.with_vals(p, &args, |_, p, vs| {
                    vec![(
                        p,
                        Out::V(Val::Variant("Some".into(), Some(Box::new(vs[0].clone())))),
                    )]
                })
            }
            "drop" => return vec![(p, Out::V(Val::Unit))],
            "IOResult::Done" => return self.ev(p, args[0]),
            // Pending I/O is `Done(None)` in the model, as for io_yield_one. The I/O itself is
            // already submitted, so the completions are not evaluated.
            "IOResult::IO" => return vec![(p, Out::V(self.pending_io()))],
            "std::mem::replace" | "mem::replace" => {
                let Expr::Reference(r) = args[0] else {
                    self.fail("mem::replace of a non-reference")
                };
                let place = &*r.expr;
                let val = args[1];
                let asg: Expr = syn::parse_quote!(#place = #val);
                let mut out = vec![];
                for (p, o) in self.ev(p, place) {
                    let old = match o {
                        Out::V(v) => self.rv(&p, v),
                        o => {
                            out.push((p, o));
                            continue;
                        }
                    };
                    for (p, o) in self.ev(p, &asg) {
                        let o = match o {
                            Out::V(_) => Out::V(old.clone()),
                            o => o,
                        };
                        out.push((p, o));
                    }
                }
                return out;
            }
            _ => {}
        }
        let is_variant = segs.len() == 2
            && self
                .m
                .enums
                .get(&segs[0])
                .is_some_and(|vs| vs.iter().any(|(vn, _)| *vn == segs[1]));
        if is_variant {
            let ctor = format!("{}_{}", segs[0], segs[1]);
            return self.with_vals(p, &args, move |_, p, vs| {
                let pl = if vs.is_empty() {
                    None
                } else {
                    Some(Box::new(vs[0].clone()))
                };
                vec![(p, Out::V(Val::Variant(ctor.clone(), pl)))]
            });
        }
        if segs.len() == 1 && self.m.fns.contains_key(&(String::new(), joined.clone())) {
            return self.call_fn(p, "", &joined, None, &args);
        }
        // A free fn called through its module, such as `sqlite3_ondisk::begin_sync`.
        if segs.len() == 2
            && segs[0].starts_with(|c: char| c.is_ascii_lowercase())
            && self.m.fns.contains_key(&(String::new(), segs[1].clone()))
        {
            return self.call_fn(p, "", &segs[1].clone(), None, &args);
        }
        if segs.len() != 2 {
            self.fail(format!("call of {joined}"));
        }
        let (ty, name) = (segs[0].clone(), segs[1].clone());
        self.call_fn(p, &ty, &name, None, &args)
    }

    fn call_fn(&mut self, p: Path, ty: &str, name: &str, recv: Option<Val>, args: &[&Expr]) -> Res {
        let m = self.m;
        let Some(f) = m.find_fn(ty, name) else {
            self.fail(format!("no fn {ty}::{name}"))
        };
        let Some(qa) = &f.qa else {
            self.fail(format!(
                "call of {ty}::{name} ({}:{}), which has no #[quint] attribute",
                f.file, f.line
            ))
        };
        if qa.has("opaque") {
            return vec![(p, Out::V(Val::Opaque))];
        }
        // Hand-written environment actions model this fn, so an action that calls it is not
        // enabled on this path.
        if qa.has("env") {
            return self.block(&p);
        }
        // An I/O submission: the fs model holds the pending I/O of the connection until an
        // environment action completes it.
        if let Some(op) = qa.kv.get("io") {
            let op = op.clone();
            let fparam = qa
                .kv
                .get("io_file")
                .cloned()
                .unwrap_or_else(|| self.fail(format!("{ty}::{name}: io without io_file")));
            // `io_file` names the parameter that holds the file, or else the file itself.
            let fi = f
                .sig
                .inputs
                .iter()
                .filter(|a| matches!(a, FnArg::Typed(_)))
                .position(|a| matches!(a, FnArg::Typed(t) if matches!(&*t.pat, Pat::Ident(pi) if pi.ident == fparam)));
            let is_result =
                matches!(&f.sig.output, syn::ReturnType::Type(_, t) if tyname(t) == "Result");
            let poll = qa.has("io_poll");
            // `io_arg` and `io_pages` name the parameters that hold the argument and the page
            // set of the I/O.
            let param = |k: &str| {
                qa.kv.get(k).map(|n| {
                    f.sig
                        .inputs
                        .iter()
                        .filter(|a| matches!(a, FnArg::Typed(_)))
                        .position(|a| matches!(a, FnArg::Typed(t) if matches!(&*t.pat, Pat::Ident(pi) if pi.ident == n)))
                        .unwrap_or_else(|| panic!("{ty}::{name}: no parameter {n} for {k}"))
                })
            };
            let (ai, pi) = (param("io_arg"), param("io_pages"));
            return self.with_vals(p, args, move |s, p, vs| {
                let mut q = |i: Option<usize>, d: &str| match i {
                    None => d.to_string(),
                    Some(i) => match s.rv(&p, vs[i].clone()) {
                        Val::Q(e, _) => e,
                        v => s.fail(format!("io_arg or io_pages is not a Quint value: {v:?}")),
                    },
                };
                let (arg, pages) = (q(ai, "0"), q(pi, "Set()"));
                let fixed = Val::Str(fparam.clone());
                let fv = fi.map_or(&fixed, |i| &vs[i]);
                let Val::Str(file) = fv else {
                    s.fail(format!("io file is not a #[quint(file)] field: {fv:?}"))
                };
                let file = file.clone();
                // `io_poll`: the fn returns Ok(None) when the I/O that it submitted in an earlier
                // step completed, and else submits the I/O and returns Ok(Some(_)). The check
                // reads the I/O state before the step consumed it.
                if poll {
                    let done = format!("(io.get(c).op == \"{op}\" and io.get(c).st == \"ok\")");
                    let (pd, ps) = s.fork(p, &done);
                    let mut out = vec![];
                    if let Some(pd) = pd {
                        let none = Val::Variant("None".into(), None);
                        out.push((pd, Out::V(Val::Variant("Ok".into(), Some(Box::new(none))))));
                    }
                    if let Some(ps) = ps {
                        let some = Val::Variant("Some".into(), Some(Box::new(Val::Opaque)));
                        let ps = s.submit_io(ps, &op, &file, &arg, &pages);
                        out.push((ps, Out::V(Val::Variant("Ok".into(), Some(Box::new(some))))));
                    }
                    return out;
                }
                let p = s.submit_io(p, &op, &file, &arg, &pages);
                let r = if is_result {
                    Val::Variant("Ok".into(), Some(Box::new(Val::Opaque)))
                } else {
                    Val::Opaque
                };
                vec![(p, Out::V(r))]
            });
        }
        if qa.has("abstract") {
            let (qname, ps) = abstract_sig(m, f);
            let ret_ty = match &f.sig.output {
                syn::ReturnType::Type(_, t) => Some(tyname(t)),
                _ => None,
            };
            let typed: Vec<String> = f
                .sig
                .inputs
                .iter()
                .filter_map(|a| match a {
                    FnArg::Typed(t) => match &*t.pat {
                        Pat::Ident(pi) => Some(pi.ident.to_string()),
                        _ => None,
                    },
                    FnArg::Receiver(_) => None,
                })
                .collect();
            return self.with_vals(p, args, move |s, p, vs| {
                let qs: Vec<String> = ps
                    .iter()
                    .map(|(pn, _)| {
                        let i = typed.iter().position(|t| t == pn).unwrap();
                        s.q_text(&vs[i], None)
                            .unwrap_or_else(|| s.fail(format!("{qname}: opaque argument {pn}")))
                    })
                    .collect();
                vec![(
                    p,
                    Out::V(Val::Q(
                        format!("{qname}({})", qs.join(", ")),
                        ret_ty.clone(),
                    )),
                )]
            });
        }
        let self_ty = f.self_ty.clone();
        let sig = f.sig.clone();
        let block = f.block.clone();
        let r = self.with_vals(p, args, move |s, p, vs| {
            s.inline(p, &self_ty, &sig, &block, recv.clone(), vs)
        });
        // A `&mut` parameter is a local of the inlined fn: write its final value back to the
        // place that the caller passed.
        let places: Vec<(usize, Expr)> = mut_params(&f.sig)
            .into_iter()
            .map(|i| {
                let e = match args[i] {
                    Expr::Reference(r) => (*r.expr).clone(),
                    e => e.clone(),
                };
                (i, e)
            })
            .collect();
        let mut out = r;
        for (i, place) in places {
            let tmp = syn::Ident::new(&format!("__qmut{i}"), proc_macro2::Span::call_site());
            let asg: Expr = match &place {
                Expr::Path(_) => syn::parse_quote!(#place = #tmp),
                _ => syn::parse_quote!(*#place = #tmp),
            };
            let mut next = vec![];
            for (p, o) in out {
                match o {
                    Out::V(v) => next.extend(self.ev(p, &asg).into_iter().map(|(p, o)| match o {
                        Out::V(_) => (p, Out::V(v.clone())),
                        o => (p, o),
                    })),
                    o => next.push((p, o)),
                }
            }
            out = next;
        }
        out
    }

    fn inline(
        &mut self,
        p: Path,
        self_ty: &str,
        sig: &Signature,
        block: &Block,
        recv: Option<Val>,
        vs: Vec<Val>,
    ) -> Res {
        let saved = p.locals.clone();
        let mut p = p;
        let mut scope = vec![];
        let mut ai = 0;
        for a in &sig.inputs {
            match a {
                FnArg::Receiver(_) => {
                    scope.push(("self".to_string(), recv.clone().expect("receiver")))
                }
                FnArg::Typed(t) => {
                    let Pat::Ident(pi) = &*t.pat else {
                        self.fail("pattern parameter")
                    };
                    let mut v = vs[ai].clone();
                    if let Val::Q(e, None) = v {
                        v = Val::Q(e, Some(tyname(&t.ty)));
                    }
                    scope.push((pi.ident.to_string(), v));
                    ai += 1;
                }
            }
        }
        p.locals = vec![scope];
        self.self_ty.push(self_ty.to_string());
        let ret_ty = match &sig.output {
            syn::ReturnType::Type(_, t) => Some(tyname(t)),
            _ => None,
        };
        let ret_rty = match &sig.output {
            syn::ReturnType::Type(_, t) => Some(
                rty(t)
                    .split_inclusive(['<', '>'])
                    .map(|s| match s.strip_prefix("Self") {
                        Some(rest) if rest.is_empty() || rest.starts_with('>') => {
                            format!("{self_ty}{rest}")
                        }
                        _ => s.to_string(),
                    })
                    .collect::<String>(),
            ),
            _ => None,
        };
        self.ret_ty.push(ret_rty.clone());
        let r = self.ev_block(p, block);
        self.self_ty.pop();
        let many = r.len() > 1;
        let muts: Vec<(usize, String)> = mut_params(sig)
            .into_iter()
            .map(|i| {
                match sig
                    .inputs
                    .iter()
                    .filter(|a| matches!(a, FnArg::Typed(_)))
                    .nth(i)
                {
                    Some(FnArg::Typed(t)) => match &*t.pat {
                        Pat::Ident(pi) => (i, pi.ident.to_string()),
                        _ => self.fail("pattern parameter"),
                    },
                    _ => unreachable!(),
                }
            })
            .collect();
        let out: Res = r
            .into_iter()
            .map(|(mut p, o)| {
                let finals: Vec<(usize, Val)> = muts
                    .iter()
                    .map(|(i, n)| (*i, p.lookup(n).expect("parameter")))
                    .collect();
                p.locals = saved.clone();
                for (i, v) in finals {
                    p.bind(&format!("__qmut{i}"), v);
                }
                let mut v = match o {
                    Out::V(v) | Out::Ret(v) => v,
                    _ => self.fail("break outside of loop"),
                };
                if many {
                    v = self.typed_std(v, ret_rty.as_deref());
                }
                if let (Val::Q(e, None), Some(t)) = (&v, &ret_ty) {
                    v = Val::Q(e.clone(), Some(t.clone()));
                }
                (p, Out::V(v))
            })
            .collect();
        self.ret_ty.pop();
        self.merge(out)
    }

    fn ev_method(&mut self, p: Path, mc: &syn::ExprMethodCall) -> Res {
        let m = mc.method.to_string();
        let mut out = vec![];
        // A field receiver stays a place, so that a method such as `take` can write it.
        let (recv_expr, member) = match &*mc.receiver {
            Expr::Field(f) => (&*f.base, Some(&f.member)),
            e => (e, None),
        };
        for (p, o) in self.ev(p, recv_expr) {
            let recv = match (o, member) {
                (Out::V(v), Some(mem)) => {
                    let v = match v {
                        Val::Var(vp) if vp.idx.is_empty() && self.m.is_record(&vp.ty) => {
                            Val::Var(vp)
                        }
                        v => self.rv(&p, v),
                    };
                    self.field(v, mem)
                }
                (Out::V(v), None) => v,
                (o, _) => {
                    out.push((p, o));
                    continue;
                }
            };
            out.extend(self.method_on(p, recv, &m, mc));
        }
        out
    }

    fn method_on(&mut self, p: Path, recv: Val, m: &str, mc: &syn::ExprMethodCall) -> Res {
        let args: Vec<&Expr> = mc.args.iter().collect();
        if let Val::Var(vp) = &recv {
            if matches!(m, "read" | "write" | "lock") && args.is_empty() && self.plain(&vp.ty) {
                return vec![(p, Out::V(recv.clone()))];
            }
            if is_set_ty(&vp.ty) && matches!(m, "insert" | "remove" | "clear") {
                let vp = vp.clone();
                let m = m.to_string();
                return self.with_vals(p, &args, move |s, mut p, vs| {
                    let cur = s.read_var(&p, &vp);
                    let cur = s.hoist(cur);
                    let r = if m == "clear" {
                        s.write_var(&mut p, &vp, "Set()".into());
                        Val::Unit
                    } else {
                        let x = s
                            .q_text(&vs[0], None)
                            .unwrap_or_else(|| s.fail(format!("set {m} of an opaque value")));
                        let new = if m == "insert" {
                            format!("{cur}.union(Set({x}))")
                        } else {
                            format!("{cur}.exclude(Set({x}))")
                        };
                        s.write_var(&mut p, &vp, new);
                        // insert returns true for a new element, remove for an old element.
                        let had = format!("{cur}.contains({x})");
                        q(if m == "insert" { not(&had) } else { had })
                    };
                    vec![(p, Out::V(r))]
                });
            }
            if list_elem(&vp.ty).is_some() && matches!(m, "push" | "clear") {
                let vp = vp.clone();
                let m = m.to_string();
                return self.with_vals(p, &args, move |s, mut p, vs| {
                    let new = if m == "clear" {
                        "List()".to_string()
                    } else {
                        let cur = s.read_var(&p, &vp);
                        let x = s
                            .q_text_typed(&vs[0], &list_elem(&vp.ty).unwrap())
                            .unwrap_or_else(|| s.fail("push of an opaque value"));
                        format!("{cur}.append({x})")
                    };
                    s.write_var(&mut p, &vp, new);
                    vec![(p, Out::V(Val::Unit))]
                });
            }
            let opt = vp.ty == "Option" || vp.ty.starts_with("Option<");
            // An Option place stays a place, so that `x.as_mut().expect(..).f = v` writes it.
            if opt && matches!(m, "as_ref" | "as_mut") {
                return vec![(p, Out::V(recv.clone()))];
            }
            if matches!(m, "expect" | "unwrap") && vp.ty.starts_with("Option<") && vp.idx.is_empty()
            {
                let mut vp = vp.clone();
                let cur = self.read_var(&p, &vp);
                self.assert(&p, format!("({cur}.tag == \"Some\")"));
                vp.ty = inner_ty(&vp.ty).unwrap();
                vp.path.push("v".into());
                return vec![(p, Out::V(Val::Var(vp)))];
            }
            if m == "take" && args.is_empty() && vp.idx.is_empty() && opt {
                let vp = vp.clone();
                let ty = if vp.ty == "Option" {
                    self.option_var_ty(&vp)
                } else {
                    vp.ty.clone()
                };
                let mut p = p;
                let cur = self.read_var(&p, &vp);
                let cur = self.hoist(cur);
                self.write_var(&mut p, &vp, format!("{{ tag: \"None\", v: {cur}.v }}"));
                return vec![(p, Out::V(Val::Q(cur, Some(ty))))];
            }
        }
        let recv = match recv {
            Val::Var(vp) if self.plain(&vp.ty) => self.rv(&p, Val::Var(vp)),
            v => v,
        };
        match &recv {
            Val::Opaque => vec![(p, Out::V(Val::Opaque))],
            Val::Obj(ty) => {
                if matches!(
                    m,
                    "read" | "write" | "lock" | "as_ref" | "as_mut" | "clone" | "unwrap" | "expect"
                ) {
                    return vec![(p, Out::V(recv.clone()))];
                }
                let ty = ty.clone();
                self.call_fn(p, &ty, m, Some(recv.clone()), &args)
            }
            Val::Var(vp) if self.m.newtype_inner(&vp.ty).is_some() => {
                let ty = vp.ty.clone();
                self.call_fn(p, &ty, m, Some(recv.clone()), &args)
            }
            Val::Var(vp) => {
                let vp = vp.clone();
                let m = m.to_string();
                self.with_vals(p, &args, move |s, mut p, vs| {
                    let cur = s.read_var(&p, &vp);
                    let base_ty = vp.ty.trim_start_matches("Atomic").to_lowercase();
                    let r = match m.as_str() {
                        "load" => Val::Q(s.hoist(cur), Some(base_ty)),
                        "store" => {
                            let v = s.q_text(&vs[0], None).unwrap_or_else(|| s.fail("store of opaque value"));
                            s.write_var(&mut p, &vp, v);
                            Val::Unit
                        }
                        "fetch_add" => {
                            let cur = s.hoist(cur);
                            let v = s.q_text(&vs[0], None).unwrap();
                            s.write_var(&mut p, &vp, format!("{cur} + {v}"));
                            q(cur)
                        }
                        "fetch_sub" => {
                            let cur = s.hoist(cur);
                            let v = s.q_text(&vs[0], None).unwrap();
                            s.write_var(&mut p, &vp, format!("{cur} - {v}"));
                            Val::Q(cur, Some(base_ty))
                        }
                        "fetch_and" => {
                            let cur = s.hoist(cur);
                            let mask = int_lit(&vs[0]).unwrap_or_else(|| s.fail("fetch_and with a non-constant mask"));
                            let old = Val::Q(cur.clone(), Some(base_ty.clone()));
                            let new = s.bit_and(&old, mask);
                            let new = s.q_text(&new, None).unwrap();
                            s.write_var(&mut p, &vp, new);
                            old
                        }
                        "compare_exchange" => {
                            let cur = s.hoist(cur);
                            let a = s.q_text(&vs[0], None).unwrap();
                            let b = s.q_text(&vs[1], None).unwrap();
                            // An action is one atomic step, so a CAS against the value that
                            // this action loaded always succeeds.
                            if a == cur {
                                s.write_var(&mut p, &vp, b);
                                return vec![(p, Out::V(Val::Variant("Ok".into(), Some(Box::new(Val::Q(cur, Some(base_ty)))))))];
                            }
                            let ok = s.hoist(format!("{cur} == {a}"));
                            s.write_var(&mut p, &vp, format!("if ({ok}) {b} else {cur}"));
                            Val::Q(
                                s.hoist(format!("if ({ok}) {{ tag: \"Ok\", v: {cur} }} else {{ tag: \"Err\", v: {cur} }}")),
                                Some("Result".into()),
                            )
                        }
                        _ => s.fail(format!("atomic method {m}")),
                    };
                    vec![(p, Out::V(r))]
                })
            }
            Val::Range(a, b, incl) => {
                if m != "contains" {
                    self.fail(format!("Range::{m}"));
                }
                let (a, b, incl) = ((**a).clone(), (**b).clone(), *incl);
                self.with_vals(p, &args, move |s, p, vs| {
                    let x = s.q_text(&vs[0], None).unwrap();
                    let a = s.q_text(&a, None).unwrap();
                    let b = s.q_text(&b, None).unwrap();
                    let op = if incl { "<=" } else { "<" };
                    vec![(p, Out::V(q(format!("({a} <= {x} and {x} {op} {b})"))))]
                })
            }
            _ => {
                let m = m.to_string();
                let recv2 = recv.clone();
                self.with_vals(p, &args, move |s, p, vs| {
                    s.value_method(p, recv2.clone(), &m, vs)
                })
            }
        }
    }

    fn value_method(&mut self, p: Path, recv: Val, m: &str, vs: Vec<Val>) -> Res {
        if matches!(m, "clone" | "into" | "as_ref" | "as_mut") {
            return vec![(p, Out::V(recv))];
        }
        let tyn = match &recv {
            Val::Q(_, Some(t)) | Val::Rec(t, _) => Some(t.clone()),
            Val::Variant(c, _) => self
                .m
                .enums
                .keys()
                .find(|e| c.starts_with(&format!("{e}_")))
                .cloned(),
            _ => None,
        };
        if let Some(t) = tyn {
            let m2 = self.m;
            if let Some(f) = m2.find_fn(&t, m) {
                let Some(qa) = &f.qa else {
                    self.fail(format!("call of {t}::{m}, which has no #[quint] attribute"))
                };
                if qa.has("opaque") {
                    return vec![(p, Out::V(Val::Opaque))];
                }
                return self.inline(p, &f.self_ty, &f.sig, &f.block, Some(recv.clone()), vs);
            }
        }
        let v = |x: Val| vec![(p.clone(), Out::V(x))];
        if let Val::Q(e, Some(t)) = &recv {
            if let Some(el) = list_elem(t) {
                let r = match m {
                    "iter" => recv.clone(),
                    "len" => Val::Q(format!("{e}.length()"), Some("u64".into())),
                    "is_empty" => q(format!("({e}.length() == 0)")),
                    "last" | "first" => {
                        let at = if m == "last" {
                            format!("{e}[{e}.length() - 1]")
                        } else {
                            format!("{e}[0]")
                        };
                        let d = self.default_by_name(&el);
                        Val::Q(
                            format!("(if ({e}.length() > 0) {{ tag: \"Some\", v: {at} }} else {{ tag: \"None\", v: {d} }})"),
                            Some(format!("Option<{el}>")),
                        )
                    }
                    _ => self.fail(format!("list method {m}")),
                };
                return v(r);
            }
            if is_set_ty(t) {
                let a = vs.first().and_then(|x| self.q_text(x, None));
                let r = match m {
                    "contains" => q(format!("{e}.contains({})", a.unwrap())),
                    "len" => Val::Q(format!("{e}.size()"), Some("u64".into())),
                    "is_empty" => q(format!("({e}.size() == 0)")),
                    _ => self.fail(format!("set method {m}")),
                };
                return v(r);
            }
        }
        if let Val::Q(e, ty) = &recv {
            let ty = ty.clone();
            let a = vs.first().and_then(|x| self.q_text(x, None));
            // The model cannot hold an opaque value in a state variable. For an unsigned
            // `min` with an opaque bound, the model takes the two extreme bounds: a bound
            // that is not smaller than the receiver, and the bound 0. Bounds between them
            // are not in the model.
            if m == "min" && matches!(vs.first(), Some(Val::Opaque)) {
                let nd = self.nondet();
                return v(Val::Q(format!("(if ({nd}) {e} else 0)"), ty));
            }
            let r = match m {
                "min" => Val::Q(format!("min({e}, {})", a.unwrap()), ty),
                "max" => Val::Q(format!("max({e}, {})", a.unwrap()), ty),
                "saturating_sub" => Val::Q(format!("satsub({e}, {})", a.unwrap()), ty),
                "wrapping_add" => Val::Q(format!("({e} + {})", a.unwrap()), ty),
                "eq" => q(format!("({e} == {})", a.unwrap())),
                "is_some" | "is_ok" => q(format!(
                    "({e}.tag == \"{}\")",
                    if m == "is_ok" { "Ok" } else { "Some" }
                )),
                "is_none" => q(format!("({e}.tag == \"None\")")),
                "is_err" => q(format!("({e}.tag != \"Ok\")")),
                "unwrap_or" => q(format!(
                    "(if ({e}.tag == \"Some\" or {e}.tag == \"Ok\") {e}.v else {})",
                    a.unwrap()
                )),
                "unwrap" | "expect" => {
                    self.assert(&p, format!("({e}.tag == \"Some\" or {e}.tag == \"Ok\")"));
                    Val::Q(format!("{e}.v"), ty.as_deref().and_then(inner_ty))
                }
                // `take` on a value: the model drops the write back to the value, which is a
                // local copy.
                "take" => recv.clone(),
                "expect_err" => {
                    self.assert(&p, format!("({e}.tag != \"Ok\")"));
                    q(format!("{e}.tag"))
                }
                _ => self.fail(format!("method {m} on {e}")),
            };
            return v(r);
        }
        if let Val::Variant(c, pl) = &recv {
            let is_some = c == "Some" || c == "Ok";
            let r = match m {
                "is_some" => q((c == "Some").to_string()),
                "is_none" => q((c == "None").to_string()),
                "is_ok" => q((c == "Ok").to_string()),
                "is_err" => q((c == "Err").to_string()),
                "unwrap_or" => {
                    if is_some {
                        *pl.clone().unwrap()
                    } else {
                        vs[0].clone()
                    }
                }
                "unwrap" | "expect" => {
                    if !is_some {
                        self.assert(&p, "false".into());
                        Val::Opaque
                    } else {
                        *pl.clone().unwrap()
                    }
                }
                "expect_err" => {
                    if c != "Err" {
                        self.assert(&p, "false".into());
                        Val::Opaque
                    } else {
                        *pl.clone().unwrap()
                    }
                }
                "map" => {
                    if !is_some {
                        recv.clone()
                    } else {
                        let Val::Closure(cl) = &vs[0] else {
                            self.fail("map without closure")
                        };
                        let Pat::Ident(pi) = &cl.inputs[0] else {
                            self.fail("closure pattern")
                        };
                        let mut np = p.clone();
                        np.locals
                            .push(vec![(pi.ident.to_string(), *pl.clone().unwrap())]);
                        let body = (*cl.body).clone();
                        let r = self.ev1(&mut np, &body);
                        Val::Variant(c.clone(), Some(Box::new(r)))
                    }
                }
                _ => self.fail(format!("method {m} on variant {c}")),
            };
            return v(r);
        }
        self.fail(format!("method {m} on {recv:?}"))
    }

    /// Test whether `v` is built by constructor `ctor`. Returns (path, payload, matched) triples.
    /// Rust type `Option<T>` of an `Option` var, read from the declaration of its field.
    fn option_var_ty(&self, vp: &VarPlace) -> String {
        let (sty, fname) = vp.name.split_once('_').unwrap();
        let fd = self.m.structs[sty]
            .fields
            .iter()
            .find(|f| f.name == fname)
            .unwrap_or_else(|| self.fail(format!("no field for var {}", vp.name)));
        format!(
            "Option<{}>",
            tyname(generic_arg(unwrap_ty(&fd.ty)).unwrap())
        )
    }

    /// Run the `#[quint(drop)]` fn of the value's type when the value is dropped. An
    /// `Option<T>` value runs it only when it is `Some`.
    fn drop_val(&mut self, p: Path, v: &Val) -> Res {
        let Val::Q(e, Some(t)) = v else {
            return vec![(p, Out::V(Val::Unit))];
        };
        let Some(inner) = t.strip_prefix("Option<").and_then(|t| t.strip_suffix('>')) else {
            return vec![(p, Out::V(Val::Unit))];
        };
        let has_drop = self
            .m
            .find_fn(inner, "drop")
            .is_some_and(|f| f.qa.as_ref().is_some_and(|a| a.has("drop")));
        if !has_drop {
            return vec![(p, Out::V(Val::Unit))];
        }
        let inner = inner.to_string();
        let (t, f) = self.fork(p, &format!("({e}.tag == \"Some\")"));
        let mut out = vec![];
        if let Some(t) = t {
            let recv = Val::Q(format!("{e}.v"), Some(inner.clone()));
            for (p, o) in self.call_fn(t, &inner, "drop", Some(recv), &[]) {
                let o = match o {
                    Out::V(_) | Out::Ret(_) => Out::V(Val::Unit),
                    o => o,
                };
                out.push((p, o));
            }
        }
        if let Some(f) = f {
            out.push((f, Out::V(Val::Unit)));
        }
        out
    }

    fn ctor_test(&mut self, p: Path, v: &Val, ctor: &str) -> Vec<(Path, Val, bool)> {
        match v {
            Val::Variant(c, pl) => {
                let pl = pl.as_deref().cloned().unwrap_or(Val::Unit);
                vec![(p, pl, c == ctor)]
            }
            Val::Q(e, qt) => {
                let (cond, pl) = match ctor {
                    "Some" | "Ok" | "None" => (
                        format!("({e}.tag == \"{ctor}\")"),
                        Val::Q(format!("{e}.v"), qt.as_deref().and_then(inner_ty)),
                    ),
                    "Err" => (format!("({e}.tag != \"Ok\")"), q(format!("{e}.tag"))),
                    _ => {
                        let (en, vn) = self
                            .m
                            .enums
                            .iter()
                            .find_map(|(en, vs)| {
                                vs.iter()
                                    .find(|(vn, _)| format!("{en}_{vn}") == ctor)
                                    .map(|(vn, pt)| (en.clone(), (vn.clone(), pt.clone())))
                            })
                            .unwrap_or_else(|| self.fail(format!("unknown constructor {ctor}")));
                        let pl = match &vn.1 {
                            Some(t) => Val::Q(format!("{en}_{}_0({e})", vn.0), Some(rty(t))),
                            None => Val::Unit,
                        };
                        (format!("{en}_is_{}({e})", vn.0), pl)
                    }
                };
                let (t, f) = self.fork(p, &cond);
                let mut out = vec![];
                if let Some(t) = t {
                    out.push((t, pl, true));
                }
                if let Some(f) = f {
                    out.push((f, Val::Opaque, false));
                }
                out
            }
            Val::Opaque => {
                let c = self.nondet();
                let (t, f) = self.fork(p, &c);
                vec![
                    (t.unwrap(), Val::Opaque, true),
                    (f.unwrap(), Val::Opaque, false),
                ]
            }
            // An Option field with `dyn_impl` always holds the object in the model.
            Val::Obj(_) if ctor == "Some" => vec![(p, v.clone(), true)],
            Val::Obj(_) if ctor == "None" => vec![(p, Val::Opaque, false)],
            _ => self.fail(format!("constructor test {ctor} on {v:?}")),
        }
    }

    fn eq_test(&mut self, p: Path, v: &Val, k: &Val) -> Vec<(Path, Binds)> {
        if let (Val::Str(a), Val::Str(b)) = (v, k) {
            return vec![(p, if a == b { Some(vec![]) } else { None })];
        }
        let c = self.binop(&BinOp::Eq(Default::default()), v.clone(), k.clone());
        let c = self.cond_of(&c);
        let (t, f) = self.fork(p, &c);
        let mut out = vec![];
        if let Some(t) = t {
            out.push((t, Some(vec![])));
        }
        if let Some(f) = f {
            out.push((f, None));
        }
        out
    }

    fn pat_ctor(&self, path: &syn::Path) -> String {
        let segs = self.path_segs(path);
        if segs.len() == 1 {
            return segs[0].clone();
        }
        let ty = &segs[segs.len() - 2];
        format!("{ty}_{}", segs[segs.len() - 1])
    }

    /// Match `v` against `pat`. Returns each resulting path with its bindings, or None if the
    /// pattern does not match on that path.
    fn pmatch(&mut self, p: Path, pat: &Pat, v: &Val) -> Vec<(Path, Binds)> {
        match pat {
            Pat::Wild(_) => vec![(p, Some(vec![]))],
            Pat::Paren(x) => self.pmatch(p, &x.pat, v),
            Pat::Reference(x) => self.pmatch(p, &x.pat, v),
            Pat::Type(x) => self.pmatch(p, &x.pat, v),
            Pat::Ident(pi) => {
                let n = pi.ident.to_string();
                if n == "None" {
                    return self.pmatch_ctor(p, v, "None", None);
                }
                if p.lookup(&n).is_none() {
                    if let Some(k) = self.const_val(&n) {
                        return self.eq_test(p, v, &k);
                    }
                }
                vec![(p, Some(vec![(n, v.clone())]))]
            }
            Pat::Lit(l) => {
                let k = self.lit(&l.lit);
                self.eq_test(p, v, &k)
            }
            Pat::Or(o) => {
                let mut out = vec![];
                let mut pending = vec![p];
                for case in &o.cases {
                    let mut next = vec![];
                    for p in pending {
                        for (p, m) in self.pmatch(p, case, v) {
                            match m {
                                Some(bs) => out.push((p, Some(bs))),
                                None => next.push(p),
                            }
                        }
                    }
                    pending = next;
                }
                out.extend(pending.into_iter().map(|p| (p, None)));
                out
            }
            Pat::Path(pp) => {
                let ctor = self.pat_ctor(&pp.path);
                let segs = self.path_segs(&pp.path);
                let is_enum = segs.len() == 2 && self.m.enums.contains_key(&segs[0]);
                if is_enum || ctor == "None" {
                    return self.pmatch_ctor(p, v, &ctor, None);
                }
                let k = self.path_val(&p, &pp.path);
                self.eq_test(p, v, &k)
            }
            Pat::Struct(ps) => {
                let ctor = self.pat_ctor(&ps.path);
                let pf = self.m.variant_payload.get(&ctor).cloned();
                let is_pf = |m: &Member| matches!(m, Member::Named(i) if Some(i.to_string()) == pf);
                let sub = ps
                    .fields
                    .iter()
                    .find(|fp| is_pf(&fp.member))
                    .map(|fp| (*fp.pat).clone());
                let mut binds = vec![];
                for fp in &ps.fields {
                    if is_pf(&fp.member) {
                        continue;
                    }
                    if let (Member::Named(fname), Pat::Ident(pi)) = (&fp.member, &*fp.pat) {
                        let fv = match self.m.variant_dyn.get(&format!("{ctor}.{fname}")) {
                            Some(imp) => Val::Obj(imp.clone()),
                            None => Val::Opaque,
                        };
                        binds.push((pi.ident.to_string(), fv));
                    } else if !matches!(&*fp.pat, Pat::Wild(_) | Pat::Rest(_)) {
                        // The model does not hold this field, and fixes an Option field to
                        // None: a refutable pattern such as `Some(x)` never matches.
                        return vec![(p, None)];
                    }
                }
                self.pmatch_ctor(p, v, &ctor, sub.as_ref())
                    .into_iter()
                    .map(|(p, m)| (p, m.map(|bs| [bs, binds.clone()].concat())))
                    .collect()
            }
            Pat::TupleStruct(ts) => {
                let ctor = self.pat_ctor(&ts.path);
                let sub = ts.elems.first().cloned();
                self.pmatch_ctor(p, v, &ctor, sub.as_ref())
            }
            Pat::Tuple(t) => {
                // Each element of an opaque tuple is opaque.
                let opaque_elems;
                let v = if matches!(v, Val::Opaque) {
                    opaque_elems = Val::Tuple(vec![Val::Opaque; t.elems.len()]);
                    &opaque_elems
                } else {
                    v
                };
                let Val::Tuple(vs) = v else {
                    if t.elems.is_empty() {
                        return vec![(p, Some(vec![]))];
                    }
                    self.fail(format!("tuple pattern on {v:?}"))
                };
                let mut states = vec![(p, Some(vec![]))];
                for (sp, sv) in t.elems.iter().zip(vs) {
                    let mut next = vec![];
                    for (p, acc) in states {
                        let Some(acc) = acc else {
                            next.push((p, None));
                            continue;
                        };
                        for (p, m) in self.pmatch(p, sp, sv) {
                            next.push((p, m.map(|bs| [acc.clone(), bs].concat())));
                        }
                    }
                    states = next;
                }
                states
            }
            _ => self.fail(format!("unsupported pattern {}", quote::quote!(#pat))),
        }
    }

    fn pmatch_ctor(
        &mut self,
        p: Path,
        v: &Val,
        ctor: &str,
        sub: Option<&Pat>,
    ) -> Vec<(Path, Binds)> {
        let mut out = vec![];
        for (p, pl, matched) in self.ctor_test(p, v, ctor) {
            if !matched {
                out.push((p, None));
                continue;
            }
            match sub {
                None => out.push((p, Some(vec![]))),
                Some(sp) => out.extend(self.pmatch(p, sp, &pl)),
            }
        }
        out
    }

    fn loop_items(&mut self, p: &mut Path, e: &Expr) -> Vec<Val> {
        match e {
            Expr::Reference(r) => self.loop_items(p, &r.expr),
            Expr::Paren(r) => self.loop_items(p, &r.expr),
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                let items = self.loop_items(p, &mc.receiver);
                match m.as_str() {
                    "iter" => items,
                    "enumerate" => items
                        .into_iter()
                        .enumerate()
                        .map(|(i, v)| Val::Tuple(vec![q(i.to_string()), v]))
                        .collect(),
                    "skip" => {
                        let k = self.ev1(p, &mc.args[0]);
                        let k = int_lit(&k).unwrap_or_else(|| self.fail("skip by non-constant"))
                            as usize;
                        items.into_iter().skip(k).collect()
                    }
                    _ => self.fail(format!("loop over .{m}()")),
                }
            }
            Expr::Index(ix) => {
                let base = self.ev1(p, &ix.expr);
                let Expr::Range(r) = &*ix.index else {
                    self.fail("loop over indexed element")
                };
                let start = match &r.start {
                    Some(s) => {
                        let s = self.ev1(p, s);
                        int_lit(&s).unwrap() as usize
                    }
                    None => 0,
                };
                self.array_items(base).into_iter().skip(start).collect()
            }
            Expr::Range(r) => {
                let a = self.ev1(p, r.start.as_ref().unwrap());
                let b = self.ev1(p, r.end.as_ref().unwrap());
                let (a, b) = (int_lit(&a).unwrap(), int_lit(&b).unwrap());
                let b = if matches!(r.limits, RangeLimits::Closed(_)) {
                    b + 1
                } else {
                    b
                };
                (a..b).map(|i| q(i.to_string())).collect()
            }
            _ => {
                let v = self.ev1(p, e);
                self.array_items(v)
            }
        }
    }

    fn array_items(&mut self, v: Val) -> Vec<Val> {
        let Val::Var(vp) = v else {
            self.fail(format!("loop over {v:?}"))
        };
        let len =
            array_len(&self.vars[&vp.name].rust_ty).unwrap_or_else(|| self.fail("array length"));
        let ety = vp
            .ty
            .trim_start_matches('[')
            .trim_end_matches(']')
            .to_string();
        (0..len)
            .map(|i| {
                let mut e = vp.clone();
                e.idx.push(i.to_string());
                e.ty = ety.clone();
                Val::Var(e)
            })
            .collect()
    }

    fn ev_for(&mut self, p: Path, f: &syn::ExprForLoop) -> Res {
        let mut p = p;
        if let Some((set, el)) = self.set_items(&mut p, &f.expr) {
            return self.ev_for_set(p, f, set, el);
        }
        let items = self.loop_items(&mut p, &f.expr);
        let mut active = vec![p];
        let mut done: Res = vec![];
        for it in items {
            let mut next: Res = vec![];
            for p in active {
                for (p, m) in self.pmatch(p, &f.pat, &it) {
                    let Some(bs) = m else {
                        self.fail("refutable loop pattern")
                    };
                    let mut p = p;
                    p.locals.push(bs);
                    for (mut p, o) in self.ev_block(p, &f.body) {
                        p.locals.pop();
                        match o {
                            Out::V(_) | Out::Cont => next.push((p, Out::V(Val::Unit))),
                            Out::Brk => done.push((p, Out::V(Val::Unit))),
                            o => done.push((p, o)),
                        }
                    }
                }
            }
            let merged = self.merge(next);
            active = merged.into_iter().map(|(p, _)| p).collect();
        }
        done.extend(active.into_iter().map(|p| (p, Out::V(Val::Unit))));
        self.merge(done)
    }

    /// Unrolls a `while` loop until no path stays in the loop. A path stays only while the
    /// condition can hold, so a CAS retry loop whose CAS cannot fail in one atomic step ends
    /// after one iteration.
    /// The Quint set or list that a loop runs over, when the loop runs over a set or list
    /// place. The second value is the element type of a list.
    fn set_items(&mut self, p: &mut Path, e: &Expr) -> Option<(String, Option<String>)> {
        let mut e = e;
        loop {
            match e {
                Expr::Reference(r) => e = &r.expr,
                Expr::Paren(r) => e = &r.expr,
                Expr::MethodCall(mc) if mc.method == "iter" && mc.args.is_empty() => {
                    e = &mc.receiver
                }
                _ => break,
            }
        }
        let place = match e {
            Expr::Field(_) | Expr::Path(_) => true,
            Expr::MethodCall(mc) => {
                matches!(mc.method.to_string().as_str(), "read" | "write" | "lock")
            }
            _ => false,
        };
        if !place {
            return None;
        }
        let (s, t) = match self.ev1(p, e) {
            Val::Var(vp) => (self.read_var(p, &vp), vp.ty),
            Val::Q(s, Some(t)) => (s, t),
            _ => return None,
        };
        if is_set_ty(&t) {
            Some((s, None))
        } else {
            list_elem(&t).map(|el| (s, Some(el)))
        }
    }

    /// A loop over a set is a Quint `fold`, and a loop over a list (element type `el`) is a
    /// `foldl`. The accumulator holds the state variables that the body writes. A Quint set
    /// has no order, so the body of a set loop must give the same result in any order. The
    /// body must not return, break, assign a local of the caller, or add a nondeterministic
    /// choice, an assertion or a guard.
    fn ev_for_set(
        &mut self,
        p: Path,
        f: &syn::ExprForLoop,
        set: String,
        el: Option<String>,
    ) -> Res {
        let xty = el.clone().unwrap_or_else(|| "u64".into());
        let fold_fn = if el.is_some() { "foldl" } else { "fold" };
        let n = self.tmp;
        self.tmp += 1;
        let (acc, x) = (format!("__acc{n}"), format!("__x{n}"));
        let names: Vec<String> = self.vars.keys().cloned().collect();
        let counts = (self.nondets.len(), self.asserts.len(), self.guards.len());
        let run = |s: &mut Self, written: &[String]| -> Path {
            let mut q = p.clone();
            for w in written {
                q.st.insert(w.clone(), format!("{acc}.{w}"));
            }
            let mut binds = vec![];
            for (_, bs) in s.pmatch(q.clone(), &f.pat, &Val::Q(x.clone(), Some(xty.clone()))) {
                let Some(b) = bs else {
                    s.fail("refutable set loop pattern")
                };
                binds = b;
            }
            q.locals.push(binds);
            s.in_fold += 1;
            let res = s.ev_block(q, &f.body);
            let res = s.merge(res);
            s.in_fold -= 1;
            if res.len() != 1 || !matches!(res[0].1, Out::V(_) | Out::Cont) {
                s.fail("set loop body with more than one exit")
            }
            let mut q = res.into_iter().next().unwrap().0;
            q.locals.pop();
            if q.conds != p.conds || format!("{:?}", q.locals) != format!("{:?}", p.locals) {
                s.fail("set loop body that forks or assigns a local of the caller")
            }
            if (s.nondets.len(), s.asserts.len(), s.guards.len()) != counts {
                s.fail("set loop body with a choice, an assertion or a guard")
            }
            q
        };
        // The first run finds the variables that the body writes when it reads them from
        // the accumulator; the second run reads only those from the accumulator.
        let q1 = run(self, &names);
        let written: Vec<String> = names
            .iter()
            .filter(|w| q1.st.get(*w) != Some(&format!("{acc}.{w}")))
            .cloned()
            .collect();
        let q2 = run(self, &written);
        let mut p = p;
        if written.is_empty() {
            return vec![(p, Out::V(Val::Unit))];
        }
        let field = |q: &Path, w: &String| q.st.get(w).cloned().unwrap_or_else(|| self.base(w));
        let init: Vec<String> = written
            .iter()
            .map(|w| format!("{w}: {}", field(&p, w)))
            .collect();
        let next: Vec<String> = written
            .iter()
            .map(|w| format!("{w}: {}", field(&q2, w)))
            .collect();
        let fold = self.hoist(format!(
            "{set}.{fold_fn}({{ {} }}, ({acc}, {x}) => {{ {} }})",
            init.join(", "),
            next.join(", ")
        ));
        for w in &written {
            p.st.insert(w.clone(), format!("{fold}.{w}"));
        }
        vec![(p, Out::V(Val::Unit))]
    }

    fn ev_while(&mut self, p: Path, w: &syn::ExprWhile) -> Res {
        let mut active = vec![p];
        let mut done: Res = vec![];
        for _ in 0..MAX_WHILE_ITERS {
            if active.is_empty() {
                break;
            }
            let mut next: Res = vec![];
            for p in active {
                for (p, o) in self.ev(p, &w.cond) {
                    let v = match o {
                        Out::V(v) => self.rv(&p, v),
                        o => {
                            done.push((p, o));
                            continue;
                        }
                    };
                    let c = self.cond_of(&v);
                    let (t, f) = self.fork(p, &c);
                    if let Some(f) = f {
                        done.push((f, Out::V(Val::Unit)));
                    }
                    let Some(t) = t else { continue };
                    for (p, o) in self.ev_block(t, &w.body) {
                        match o {
                            Out::V(_) | Out::Cont => next.push((p, Out::V(Val::Unit))),
                            Out::Brk => done.push((p, Out::V(Val::Unit))),
                            o => done.push((p, o)),
                        }
                    }
                }
            }
            active = self.merge(next).into_iter().map(|(p, _)| p).collect();
        }
        if !active.is_empty() {
            self.fail(format!(
                "while loop runs more than {MAX_WHILE_ITERS} iterations"
            ));
        }
        self.merge(done)
    }
}

struct Action {
    text: String,
}

/// Iterations of a `while` loop that the extractor unrolls before it stops with an error.
const MAX_WHILE_ITERS: usize = 16;

/// Hash of a function body. It is FNV-1a over the body tokens, so a change of formatting
/// does not change it.
fn body_hash(b: &Block) -> String {
    let s = quote::ToTokens::to_token_stream(b).to_string();
    let mut h: u64 = 0xcbf29ce484222325;
    for x in s.bytes() {
        h ^= x as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{h:016x}")
}

/// Quint name and parameters of an `abstract` fn. The parameters are the Rust parameters that
/// the spec names, with their Quint type, or `int` (an opaque token) when they have none. When
/// the spec names `s`, the first parameter is `s: Fs`, the file system that the fn writes to.
fn abstract_sig(m: &Model, f: &FnDef) -> (String, Vec<(String, String)>) {
    let spec = &f.qa.as_ref().unwrap().kv["spec"];
    let words: BTreeSet<&str> = spec
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .collect();
    let name = f.sig.ident.to_string();
    let qname = if f.self_ty.is_empty() {
        name
    } else {
        format!("{}_{name}", f.self_ty)
    };
    let mut ps = vec![];
    if words.contains("s") {
        ps.push(("s".to_string(), "Fs".to_string()));
    }
    for a in &f.sig.inputs {
        let FnArg::Typed(t) = a else { continue };
        let Pat::Ident(pi) = &*t.pat else { continue };
        let pn = pi.ident.to_string();
        if words.contains(pn.as_str()) {
            ps.push((pn, m.qty(&t.ty).unwrap_or_else(|| "int".into())));
        }
    }
    (qname, ps)
}

fn quint_param_ty(m: &Model, t: &Type) -> Option<String> {
    m.qty(t)
}

/// Apply the `guard` of an action: a bool expression, or `let PAT = EXPR` that binds the
/// parameters of the fn. Paths that fail the guard are blocked. A bound value that is opaque
/// keeps the value of the parameter.
fn guard(ex: &mut Ex, p: Path, g: &str, aname: &str) -> Path {
    let ge: syn::ExprIf =
        syn::parse_str(&format!("if {g} {{}}")).unwrap_or_else(|e| panic!("{aname}: guard: {e}"));
    let mut kept = vec![];
    let (e, pat) = match &*ge.cond {
        Expr::Let(l) => (&*l.expr, Some(&*l.pat)),
        c => (c, None),
    };
    for (pp, o) in ex.ev(p, e) {
        let Out::V(v) = o else {
            panic!("{aname}: guard leaves early")
        };
        let v = ex.rv(&pp, v);
        match pat {
            Some(pat) => {
                for (pp, m) in ex.pmatch(pp, pat, &v) {
                    match m {
                        Some(bs) => kept.push((pp, bs)),
                        None => {
                            ex.block(&pp);
                        }
                    }
                }
            }
            None => {
                let c = ex.cond_of(&v);
                let (t, f) = ex.fork(pp, &c);
                if let Some(f) = f {
                    ex.block(&f);
                }
                if let Some(t) = t {
                    kept.push((t, vec![]));
                }
            }
        }
    }
    assert_eq!(kept.len(), 1, "{aname}: guard must keep one path");
    let (mut p, bs) = kept.pop().unwrap();
    for (k, v) in bs {
        if matches!(v, Val::Opaque) {
            continue;
        }
        let scope = &mut p.locals[0];
        match scope.iter_mut().find(|(n, _)| *n == k) {
            Some(slot) => slot.1 = v,
            None => scope.push((k, v)),
        }
    }
    p
}

fn gen_action(
    m: &Model,
    vars: &BTreeMap<String, VarInfo>,
    ret_vars: &mut Vec<(String, String, String, bool)>,
    f: &FnDef,
    name: &str,
) -> Action {
    let qa = f.qa.clone().unwrap();
    let ty = f.self_ty.clone();
    let per_conn = m.structs.get(&ty).is_some_and(|s| s.qa.has("per_conn"));
    let aname = format!("{ty}_{name}");
    let mut ex = Ex {
        m,
        vars,
        binds: vec![],
        nondets: vec![],
        asserts: vec![],
        guards: vec![],
        tmp: 0,
        self_ty: vec![ty.clone()],
        ret_ty: vec![],
        ctx: aname.clone(),
        hoisted: HashMap::new(),
        bits: HashMap::new(),
        in_fold: 0,
    };
    let mut params = vec![];
    if per_conn {
        params.push("c: str".to_string());
    }
    let mut p = Path {
        conds: vec![],
        st: BTreeMap::new(),
        locals: vec![vec![]],
    };
    // `self` is bound first, so that an `args` expression can read it.
    p.locals = vec![vec![("self".to_string(), Val::Obj(ty.clone()))]];
    let mut scope = vec![];
    for a in &f.sig.inputs {
        match a {
            FnArg::Receiver(_) => scope.push(("self".to_string(), Val::Obj(ty.clone()))),
            FnArg::Typed(t) => {
                let Pat::Ident(pi) = &*t.pat else {
                    panic!("pattern parameter")
                };
                let pn = pi.ident.to_string();
                let v = if let Some(rx) = qa.args.get(&pn) {
                    let e: Expr = syn::parse_str(rx).expect("args expression");
                    ex.ev1(&mut p, &e)
                } else if let Some(set) = qa.nondet.get(&pn) {
                    let n = format!("nd_{pn}");
                    ex.nondets.push(format!("nondet {n} = oneOf({set})"));
                    Val::Q(n, Some(tyname(&t.ty)))
                } else if let Some(qt) = quint_param_ty(m, &t.ty) {
                    params.push(format!("p_{pn}: {qt}"));
                    Val::Q(format!("p_{pn}"), Some(tyname(&t.ty)))
                } else {
                    Val::Opaque
                };
                scope.push((pn, v));
            }
        }
    }
    p.locals = vec![scope];
    // `io_ready`: the step runs after the pending I/O of the connection completed without an
    // error. `io_err`: the step handles the error of the pending I/O. Both consume it.
    if qa.has("io_ready") || qa.has("io_err") {
        assert!(per_conn, "{aname}: io_ready or io_err on a shared struct");
        ex.guards.push(if qa.has("io_ready") {
            "io_ready(io.get(c))".into()
        } else {
            "io.get(c).st == \"err\"".into()
        });
        p.st.insert("io".into(), "IO_NONE".into());
    }
    if let Some(g) = qa.kv.get("guard") {
        p = guard(&mut ex, p, g, &aname);
    }
    let res = ex.ev_block(p, &f.block);
    let ret_rty = match &f.sig.output {
        syn::ReturnType::Type(_, t) => Some(rty(t)),
        _ => None,
    };
    let res: Res = res
        .into_iter()
        .map(|(p, o)| match o {
            Out::V(v) | Out::Ret(v) => {
                // A None in the return value needs the default value of its payload type,
                // for example the default record of Option<CheckpointResult>.
                let v = match (&v, &ret_rty) {
                    (Val::Variant(..), Some(t)) if qa.has("ret") => match ex.q_text_typed(&v, t) {
                        Some(e) => Val::Q(e, Some(t.clone())),
                        None => v,
                    },
                    _ => v,
                };
                (p, Out::V(v))
            }
            _ => panic!("{aname}: break outside of loop"),
        })
        .collect();
    if std::env::var("QX_DEBUG").is_ok_and(|d| d == aname) {
        for (p, o) in &res {
            eprintln!("path conds={:?} st={:?} out={:?}", p.conds, p.st, o);
        }
        eprintln!("binds={:#?}", ex.binds);
    }
    let mut res = ex.merge(res);
    if res.len() != 1 {
        panic!("{aname}: {} paths could not be merged", res.len());
    }
    let (mut fp, fo) = res.pop().unwrap();
    // An error result of an `io_ready` step is the error of the operation: the caller handles
    // it in the same way as an I/O error.
    if qa.has("io_ready") {
        if let (Out::V(rv), Some(t)) = (&fo, &ret_rty) {
            if t.starts_with("Result") || t.starts_with("IOResultOr") {
                let rq = ex
                    .q_text_typed(rv, t)
                    .unwrap_or_else(|| panic!("{aname}: return value {rv:?}"));
                let cur = fp.st["io"].clone();
                fp.st.insert(
                    "io".into(),
                    format!("if ({rq}.tag == \"Ok\") {cur} else IO_ERR"),
                );
            }
        }
    }
    let mut assigns = vec![];
    let mut ok = String::from("WalGen_ok");
    for a in &ex.asserts {
        ok = format!("{ok} and {a}");
    }
    assigns.push(format!("WalGen_ok' = ({ok})"));
    for (vn, vi) in vars {
        let v = match fp.st.get(vn) {
            Some(e) if vi.per_conn => format!("{vn}.set(c, {e})"),
            Some(e) => e.clone(),
            None => vn.clone(),
        };
        assigns.push(format!("{vn}' = {v}"));
    }
    if qa.has("ret") {
        let syn::ReturnType::Type(_, rt) = &f.sig.output else {
            panic!("{aname}: ret without type")
        };
        let qt = m.qty(rt).unwrap_or_else(|| panic!("{aname}: return type"));
        let Out::V(rv) = fo else { unreachable!() };
        let rq = ex
            .q_text(&rv, None)
            .unwrap_or_else(|| panic!("{aname}: return value {rv:?}"));
        ret_vars.push((format!("{aname}_ret"), qt, m.default_q(rt), per_conn));
        let rn = format!("{aname}_ret");
        assigns.push(if per_conn {
            format!("{rn}' = {rn}.set(c, {rq})")
        } else {
            format!("{rn}' = {rq}")
        });
    }
    let mut text = String::new();
    let _ = writeln!(text, "  // from {}:{} ({}::{})", f.file, f.line, ty, name);
    let _ = writeln!(text, "  action {aname}({}): bool = {{", params.join(", "));
    for n in &ex.nondets {
        let _ = writeln!(text, "    {n}");
    }
    for b in &ex.binds {
        let _ = writeln!(text, "    {b}");
    }
    let _ = writeln!(text, "    all {{");
    for g in &ex.guards {
        let _ = writeln!(text, "      {g},");
    }
    for a in &assigns {
        let _ = writeln!(text, "      {a},");
    }
    let _ = writeln!(text, "      {aname}_UNCHANGED_RET,");
    let _ = writeln!(text, "    }}");
    let _ = writeln!(text, "  }}");
    Action { text }
}

fn main() {
    let mut files = vec![];
    let mut conns = 2usize;
    let mut it = std::env::args().skip(1);
    while let Some(a) = it.next() {
        if a == "--conns" {
            conns = it.next().expect("--conns N").parse().expect("number");
        } else {
            files.push(a);
        }
    }
    let mut m = Model::default();
    for f in &files {
        m.load(f);
    }
    // State variables.
    let mut vars = BTreeMap::new();
    for sn in &m.struct_order {
        let sd = &m.structs[sn];
        if !sd.qa.has("state") {
            continue;
        }
        for f in &sd.fields {
            if !f.qa.has("var") {
                continue;
            }
            let qty = m
                .qty(&f.ty)
                .unwrap_or_else(|| panic!("{sn}.{}: no Quint type", f.name));
            vars.insert(
                format!("{sn}_{}", f.name),
                VarInfo {
                    qty,
                    rust_ty: f.ty.clone(),
                    per_conn: sd.qa.has("per_conn"),
                    init: f.qa.kv.get("init").cloned(),
                    qinit: None,
                },
            );
        }
    }
    // The pending I/O of each connection (fs.qnt), when a fn submits I/O.
    if m.fns
        .values()
        .any(|f| f.qa.as_ref().is_some_and(|q| q.kv.contains_key("io")))
    {
        vars.insert(
            "io".into(),
            VarInfo {
                qty: "Io".into(),
                rust_ty: syn::parse_quote!(()),
                per_conn: true,
                init: None,
                qinit: Some("IO_NONE".into()),
            },
        );
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// GENERATED by tools/quint-extract from {}. Do not edit.",
        files.join(", ")
    );
    let _ = writeln!(
        out,
        "// Regenerate: cargo run -p quint-extract -- {} > model/wal_gen.qnt",
        files.join(" ")
    );
    let _ = writeln!(out, "module wal_gen {{");
    let _ = writeln!(out, "  import fs.* from \"./fs\"\n");
    let elems: BTreeSet<String> = vars
        .values()
        .filter_map(|vi| match &vi.rust_ty {
            Type::Array(a) => Some(m.qty(&a.elem).unwrap()),
            _ => None,
        })
        .collect();
    assert!(
        elems.len() <= 1,
        "array state variables with different element types: {elems:?}"
    );
    if let Some(vi) = vars
        .values()
        .find(|vi| matches!(vi.rust_ty, Type::Array(_)))
    {
        let Type::Array(a) = &vi.rust_ty else {
            unreachable!()
        };
        let (t, d) = (m.qty(&a.elem).unwrap(), m.default_q(&a.elem));
        let _ = writeln!(out, "  pure def mget(m: int -> {t}, k: int): {t} = if (m.keys().contains(k)) m.get(k) else {d}");
    }
    let _ = writeln!(
        out,
        "  pure def satsub(a: int, b: int): int = if (a > b) a - b else 0"
    );
    let _ = writeln!(
        out,
        "  pure def min(a: int, b: int): int = if (a < b) a else b"
    );
    let _ = writeln!(
        out,
        "  pure def max(a: int, b: int): int = if (a > b) a else b\n"
    );
    let cs: Vec<String> = (0..conns).map(|i| format!("\"c{i}\"")).collect();
    let _ = writeln!(out, "  pure val CONNS = Set({})\n", cs.join(", "));
    for en in &m.enum_order {
        let vs = &m.enums[en];
        let alts: Vec<String> = vs
            .iter()
            .map(|(v, p)| match p {
                Some(t) => format!(
                    "{en}_{v}({})",
                    m.qty(t).unwrap_or_else(|| panic!("{en}::{v} payload"))
                ),
                None => format!("{en}_{v}"),
            })
            .collect();
        let _ = writeln!(out, "  type {en} = {}", alts.join(" | "));
        for (v, p) in vs {
            let pat = if p.is_some() {
                format!("{en}_{v}(_)")
            } else {
                format!("{en}_{v}")
            };
            let _ = writeln!(out, "  pure def {en}_is_{v}(e: {en}): bool = match e {{ | {pat} => true | _ => false }}");
            if let Some(t) = p {
                let d = m.default_q(t);
                let _ = writeln!(out, "  pure def {en}_{v}_0(e: {en}): {} = match e {{ | {en}_{v}(x) => x | _ => {d} }}", m.qty(t).unwrap());
            }
        }
    }
    for sn in &m.struct_order {
        let sd = &m.structs[sn];
        if !sd.qa.has("record") {
            continue;
        }
        let fs: Vec<String> = sd
            .fields
            .iter()
            .filter(|f| !f.qa.has("skip"))
            .map(|f| {
                format!(
                    "{}: {}",
                    f.name,
                    m.qty(&f.ty)
                        .unwrap_or_else(|| panic!("{sn}.{} type", f.name))
                )
            })
            .collect();
        let _ = writeln!(out, "  // from {}:{}", sd.file, sd.line);
        let _ = writeln!(out, "  type {sn} = {{ {} }}", fs.join(", "));
    }
    let _ = writeln!(out);
    // Actions.
    let mut names: Vec<(String, String)> = m
        .fns
        .iter()
        .filter(|(_, f)| f.qa.as_ref().is_some_and(|q| q.has("action")))
        .map(|(k, _)| k.clone())
        .collect();
    names.sort_by_key(|k| m.fns[k].line);
    let mut ret_vars = vec![];
    let mut actions = vec![];
    for k in &names {
        actions.push((
            format!("{}_{}", k.0, k.1),
            gen_action(&m, &vars, &mut ret_vars, &m.fns[k], &k.1),
        ));
    }
    let _ = writeln!(out, "  var WalGen_ok: bool");
    for (vn, vi) in &vars {
        let t = if vi.per_conn {
            format!("str -> {}", vi.qty)
        } else {
            vi.qty.clone()
        };
        let _ = writeln!(out, "  var {vn}: {t}");
    }
    for (rn, qt, _, pc) in &ret_vars {
        let t = if *pc {
            format!("str -> {qt}")
        } else {
            qt.clone()
        };
        let _ = writeln!(out, "  var {rn}: {t}");
    }
    let _ = writeln!(out);
    let mut ex = Ex {
        m: &m,
        vars: &vars,
        binds: vec![],
        nondets: vec![],
        asserts: vec![],
        guards: vec![],
        tmp: 0,
        self_ty: vec![],
        ret_ty: vec![],
        ctx: "init".into(),
        hoisted: HashMap::new(),
        bits: HashMap::new(),
        in_fold: 0,
    };
    let mut inits = vec![];
    for (vn, vi) in &vars {
        let v = match (&vi.init, vi.qty.as_str()) {
            (Some(init), qt) if qt.starts_with("int -> ") => {
                let e: Expr = syn::parse_str(init).expect("init");
                let Expr::Array(a) = e else {
                    panic!("{vn}: init of an array must be an array of values")
                };
                let mut p = Path {
                    conds: vec![],
                    st: BTreeMap::new(),
                    locals: vec![vec![]],
                };
                let items: Vec<String> = a
                    .elems
                    .iter()
                    .enumerate()
                    .map(|(i, x)| {
                        let v = ex.ev1(&mut p, x);
                        format!("{i} -> {}", ex.q_text(&v, None).unwrap())
                    })
                    .collect();
                format!("Map({})", items.join(", "))
            }
            (Some(init), _) => {
                let e: Expr = syn::parse_str(init).expect("init");
                let mut p = Path {
                    conds: vec![],
                    st: BTreeMap::new(),
                    locals: vec![vec![]],
                };
                let v = ex.ev1(&mut p, &e);
                ex.q_text(&v, None).unwrap()
            }
            (None, _) => match &vi.qinit {
                Some(qi) => qi.clone(),
                None => m.default_q(&vi.rust_ty),
            },
        };
        let v = if vi.init.is_some() {
            let _ = writeln!(out, "  pure val {vn}_INIT = {v}");
            format!("{vn}_INIT")
        } else {
            v
        };
        let v = if vi.per_conn {
            format!("CONNS.mapBy(_ => {v})")
        } else {
            v
        };
        inits.push(format!("    {vn}' = {v},"));
    }
    let _ = writeln!(out, "\n  action WalGen_init: bool = all {{");
    let _ = writeln!(out, "    WalGen_ok' = true,");
    for l in &inits {
        let _ = writeln!(out, "{l}");
    }
    for (rn, _, d, pc) in &ret_vars {
        let v = if *pc {
            format!("CONNS.mapBy(_ => {d})")
        } else {
            d.clone()
        };
        let _ = writeln!(out, "    {rn}' = {v},");
    }
    let _ = writeln!(out, "  }}\n");
    // A crash restarts the process: every variable gets its initial value, except the
    // shared variables, which recovery rebuilds from the files. The environment gives their
    // recovered values. The assertion flag keeps its value.
    let shared: Vec<(&String, &VarInfo)> = vars
        .iter()
        .filter(|(vn, vi)| !vi.per_conn && vn.as_str() != "io")
        .collect();
    let params: Vec<String> = shared
        .iter()
        .map(|(vn, vi)| format!("x_{vn}: {}", vi.qty))
        .collect();
    let _ = writeln!(
        out,
        "  action WalGen_crash_reset({}): bool = all {{",
        params.join(", ")
    );
    let _ = writeln!(out, "    WalGen_ok' = WalGen_ok,");
    for l in &inits {
        let vn = l.trim_start().split('\'').next().unwrap_or_default();
        if shared.iter().any(|(sn, _)| sn.as_str() == vn) {
            let _ = writeln!(out, "    {vn}' = x_{vn},");
        } else {
            let _ = writeln!(out, "{l}");
        }
    }
    for (rn, ..) in &ret_vars {
        let _ = writeln!(out, "    {rn}' = {rn},");
    }
    let _ = writeln!(out, "  }}\n");
    let _ = writeln!(out, "  action WalGen_unchanged: bool = all {{");
    let _ = writeln!(out, "    WalGen_ok' = WalGen_ok,");
    for vn in vars.keys() {
        let _ = writeln!(out, "    {vn}' = {vn},");
    }
    for (rn, ..) in &ret_vars {
        let _ = writeln!(out, "    {rn}' = {rn},");
    }
    let _ = writeln!(out, "  }}\n");
    // One setter per per-connection variable, for the environment actions that model code
    // which is not extracted. Each setter keeps all other variables unchanged.
    for (vn, vi) in &vars {
        if !vi.per_conn {
            continue;
        }
        let _ = writeln!(
            out,
            "  action WalGen_set_{}(c: str, x: {}): bool = all {{",
            vn.split_once('_').map_or(vn.as_str(), |(_, f)| f),
            vi.qty
        );
        let _ = writeln!(out, "    WalGen_ok' = WalGen_ok,");
        for wn in vars.keys() {
            if wn == vn {
                let _ = writeln!(out, "    {wn}' = {wn}.set(c, x),");
            } else {
                let _ = writeln!(out, "    {wn}' = {wn},");
            }
        }
        for (rn, ..) in &ret_vars {
            let _ = writeln!(out, "    {rn}' = {rn},");
        }
        let _ = writeln!(out, "  }}\n");
    }
    // One setter per shared variable. The environment changes shared state only when an I/O
    // completes (a completion callback), so the setter also sets the I/O of the connection.
    if vars.contains_key("io") {
        for (vn, vi) in &vars {
            if vi.per_conn {
                continue;
            }
            let _ = writeln!(
                out,
                "  action WalGen_set_io_{}(c: str, io_x: Io, x: {}): bool = all {{",
                vn.split_once('_').map_or(vn.as_str(), |(_, f)| f),
                vi.qty
            );
            let _ = writeln!(out, "    WalGen_ok' = WalGen_ok,");
            for wn in vars.keys() {
                if wn == vn {
                    let _ = writeln!(out, "    {wn}' = x,");
                } else if wn == "io" {
                    let _ = writeln!(out, "    io' = io.set(c, io_x),");
                } else {
                    let _ = writeln!(out, "    {wn}' = {wn},");
                }
            }
            for (rn, ..) in &ret_vars {
                let _ = writeln!(out, "    {rn}' = {rn},");
            }
            let _ = writeln!(out, "  }}\n");
        }
    }
    for (an, a) in actions {
        let mut keep = vec![];
        for (rn, ..) in &ret_vars {
            if *rn != format!("{an}_ret") {
                keep.push(format!("{rn}' = {rn}"));
            }
        }
        let keep = if keep.is_empty() {
            "true".to_string()
        } else {
            keep.join(",\n      ")
        };
        let _ = writeln!(
            out,
            "{}",
            a.text.replace(&format!("{an}_UNCHANGED_RET"), &keep)
        );
    }
    // Specs of `abstract` fns, copied from the attribute. A changed body fails the run, so a
    // person checks the spec again.
    let mut abs: Vec<&FnDef> = m
        .fns
        .values()
        .filter(|f| f.qa.as_ref().is_some_and(|q| q.has("abstract")))
        .collect();
    abs.sort_by_key(|f| (f.file.clone(), f.line));
    let mut stale = false;
    for f in &abs {
        let qa = f.qa.as_ref().unwrap();
        let h = body_hash(&f.block);
        if qa.kv.get("body_hash") != Some(&h) {
            eprintln!(
                "{}:{}: the body of {} changed: check the spec, then set body_hash = \"{h}\"",
                f.file, f.line, f.sig.ident
            );
            stale = true;
        }
        let (qname, ps) = abstract_sig(&m, f);
        // Quint needs a return type when the parameters have types, and the spec gives none,
        // so the parameter types are left to type inference.
        let ps: Vec<String> = ps.into_iter().map(|(n, _)| n).collect();
        let _ = writeln!(out, "  // ABSTRACT {}:{} hash={h}", f.file, f.line);
        let _ = writeln!(
            out,
            "  pure def {qname}({}) = {}\n",
            ps.join(", "),
            qa.kv["spec"]
        );
    }
    if stale {
        std::process::exit(1);
    }
    eprintln!("{} ABSTRACT sites", abs.len());
    let _ = writeln!(out, "}}");
    print!("{out}");
}
