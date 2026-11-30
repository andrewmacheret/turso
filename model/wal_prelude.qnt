// Hand-written. Quint form of TursoRwLock (core/storage/wal.rs:290-470) and helpers that
// the generated module wal_gen.qnt calls. One AtomicU64 becomes a record: bit 0 is `writer`,
// bits 1..31 are `readers`, bits 32..63 are `value`. Each CAS is one atomic step.
module wal_prelude {
  type TursoRwLock = { readers: int, writer: bool, value: int }

  pure val LOCK_FREE: TursoRwLock = { readers: 0, writer: false, value: 0 }

  // read(): fails when a writer is present (wal.rs:336). The model ignores the
  // 1_000_000-retry contention bound: a CAS in one atomic step never fails spuriously.
  pure def Lock_read_ok(l: TursoRwLock): bool = not(l.writer)
  pure def Lock_read(l: TursoRwLock): TursoRwLock =
    if (Lock_read_ok(l)) l.with("readers", l.readers + 1) else l

  // write(): needs no readers and no writer (wal.rs:363).
  pure def Lock_write_ok(l: TursoRwLock): bool = not(l.writer) and l.readers == 0
  pure def Lock_write(l: TursoRwLock): TursoRwLock =
    if (Lock_write_ok(l)) l.with("writer", true) else l

  // upgrade(): exactly one reader and no writer (wal.rs:384).
  pure def Lock_upgrade_ok(l: TursoRwLock): bool = not(l.writer) and l.readers == 1
  pure def Lock_upgrade(l: TursoRwLock): TursoRwLock =
    if (Lock_upgrade_ok(l)) { readers: 0, writer: true, value: l.value } else l

  // downgrade(): writer becomes one reader, value kept (wal.rs:401).
  pure def Lock_downgrade(l: TursoRwLock): TursoRwLock = { readers: 1, writer: false, value: l.value }

  // unlock(): clears the writer bit, else drops one reader; it asserts that a lock is held
  // (wal.rs:428-433). The generated code stores Lock_unlock_ok as an assertion.
  pure def Lock_unlock_ok(l: TursoRwLock): bool = l.writer or l.readers > 0
  pure def Lock_unlock(l: TursoRwLock): TursoRwLock =
    if (l.writer) l.with("writer", false)
    else if (l.readers > 0) l.with("readers", l.readers - 1)
    else l

  // Index read that is safe for an index that is not in the map. Quint evaluates `val`
  // eagerly, so a branch that Rust never takes can still compute the index.
  pure def mget(m: int -> TursoRwLock, k: int): TursoRwLock =
    if (m.keys().contains(k)) m.get(k) else LOCK_FREE

  // u64::saturating_sub.
  pure def satsub(a: int, b: int): int = if (a > b) a - b else 0
}
