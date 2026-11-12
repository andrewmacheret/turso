//! PostgreSQL's input rules for jsonb. A jsonb value is the jsonb of core,
//! which takes any JSON. A cast of text to jsonb checks the text by
//! PostgreSQL's rules first.

use crate::functions::{invalid_json, unsupported_unicode_escape};
use turso_core::{Result, Value};

/// The operand of a cast to jsonb: text has to be JSON, as for PostgreSQL's
/// jsonb_in(). The text itself is the value. A value that is not text is
/// left for the cast.
// FIXME(pg-catalog): PostgreSQL reads the text with the input function of
// jsonb (pg_type.typinput). The translator calls this function in front of
// a cast to jsonb, and a column of jsonb does not call it. A jsonb type of
// the frontend, as pg_type/uuid.rs is for uuid, would replace it.
pub(crate) fn jsonb_in(value: &Value) -> Result<Value> {
    if let Value::Text(text) = value {
        let json = text.as_str();
        serde_json::from_str::<serde::de::IgnoredAny>(json).map_err(|_| invalid_json())?;
        // Ignoring the value does not decode the escapes, so an escape that
        // PostgreSQL refuses gets through.
        match first_refused_escape(json) {
            Some(RefusedEscape::LoneSurrogate) => return Err(invalid_json()),
            Some(RefusedEscape::Nul) => return Err(unsupported_unicode_escape()),
            None => {}
        }
    }
    Ok(value.clone())
}

/// A `\u` escape that PostgreSQL's jsonb input refuses.
enum RefusedEscape {
    /// The escape of a UTF-16 surrogate that is not one of a pair: a high
    /// surrogate without a low one right after it, or a low one alone.
    LoneSurrogate,
    /// The escape of the NUL character, which jsonb cannot store.
    Nul,
}

/// The first escape that PostgreSQL's jsonb input refuses in JSON text
/// `json`, which is valid JSON apart from its `\u` escapes. PostgreSQL
/// reports the first one in the text, so the order of the text decides
/// between the two errors.
fn first_refused_escape(json: &str) -> Option<RefusedEscape> {
    let mut bytes = json.bytes();
    let unicode_escape = |bytes: &mut std::str::Bytes<'_>| -> Option<u32> {
        let hex: Vec<u8> = bytes.by_ref().take(4).collect();
        u32::from_str_radix(std::str::from_utf8(&hex).ok()?, 16).ok()
    };
    let mut expecting_low_surrogate = false;
    while let Some(byte) = bytes.next() {
        let code = match byte {
            b'\\' => match bytes.next() {
                Some(b'u') => unicode_escape(&mut bytes),
                _ => None,
            },
            _ => None,
        };
        let is_high = code.is_some_and(|code| (0xD800..=0xDBFF).contains(&code));
        let is_low = code.is_some_and(|code| (0xDC00..=0xDFFF).contains(&code));
        if is_low != expecting_low_surrogate {
            return Some(RefusedEscape::LoneSurrogate);
        }
        if code == Some(0) {
            return Some(RefusedEscape::Nul);
        }
        expecting_low_surrogate = is_high;
    }
    expecting_low_surrogate.then_some(RefusedEscape::LoneSurrogate)
}
