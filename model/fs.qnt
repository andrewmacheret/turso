// Generic file system: a page cache over durable storage. Keys are (file, slot), values are
// opaque ints. pwrite and truncate change only the cache and mark the key dirty. fsync copies
// the dirty keys of one file to durable storage. A failed fsync writes back any subset of the
// dirty keys and marks the rest clean (fsyncgate): the cache keeps the new values, but they
// never reach durable storage unless a new write dirties them again. A crash keeps any subset
// of the dirty keys. Nothing in this module knows about the WAL.
module fs {
  type Key = (str, int)
  type Fs = { cache: Key -> int, durable: Key -> int, dirty: Set[Key] }

  var fs: Fs

  pure val FS_EMPTY: Fs = { cache: Map(), durable: Map(), dirty: Set() }

  // Value of a slot in the cache or durable map, or `absent`.
  pure def fs_get(m: Key -> int, f: str, slot: int, absent: int): int =
    if (m.keys().contains((f, slot))) m.get((f, slot)) else absent
  pure def fs_dirty_of(s: Fs, f: str): Set[Key] = s.dirty.filter(k => k._1 == f)
  // Keys of file f whose cache value is clean but differs from durable storage (fsyncgate).
  pure def fs_lost(s: Fs, f: str): Set[Key] =
    s.cache.keys().union(s.durable.keys()).filter(k => k._1 == f and not(s.dirty.contains(k))
      and fs_get(s.cache, f, k._2, -1) != fs_get(s.durable, f, k._2, -1))

  pure def fs_pwrite(s: Fs, f: str, slot: int, v: int): Fs =
    s.with("cache", s.cache.put((f, slot), v)).with("dirty", s.dirty.union(Set((f, slot))))

  // Removes every slot >= n of file f.
  pure def fs_truncate(s: Fs, f: str, n: int): Fs = {
    val cut = s.cache.keys().filter(k => k._1 == f and k._2 >= n)
    s.with("cache", s.cache.keys().exclude(cut).mapBy(k => s.cache.get(k)))
     .with("dirty", s.dirty.union(cut))
  }

  // Durable storage after the keys in ks reach the disk.
  pure def fs_write_back(s: Fs, ks: Set[Key]): Key -> int = {
    val written = ks.filter(k => s.cache.keys().contains(k))
    s.durable.keys().exclude(ks).union(written)
      .mapBy(k => if (written.contains(k)) s.cache.get(k) else s.durable.get(k))
  }

  pure def fs_fsync_ok(s: Fs, f: str): Fs =
    s.with("durable", fs_write_back(s, fs_dirty_of(s, f))).with("dirty", s.dirty.exclude(fs_dirty_of(s, f)))

  pure def fs_fsync_err(s: Fs, f: str, written: Set[Key]): Fs =
    s.with("durable", fs_write_back(s, written.intersect(fs_dirty_of(s, f))))
     .with("dirty", s.dirty.exclude(fs_dirty_of(s, f)))

  // The pending I/O of one connection. The generated code submits an operation (st
  // "pending"). Env_io_ok and Env_io_err complete it (st "ok" or "err"), and the next step of
  // the connection consumes the result (st "none").
  // `pages` is the set of page ids that the operation writes, such as the pages of one WAL
  // append.
  type Io = { op: str, file: str, arg: int, pages: Set[int], st: str }
  pure val IO_NONE: Io = { op: "", file: "", arg: 0, pages: Set(), st: "none" }
  pure val IO_ERR: Io = { op: "", file: "", arg: 0, pages: Set(), st: "err" }
  pure def io_ready(x: Io): bool = x.st == "none" or x.st == "ok"

  // The file system after the pending operation x completed without an error.
  pure def fs_io_ok(s: Fs, x: Io): Fs =
    if (x.op == "sync") fs_fsync_ok(s, x.file)
    else if (x.op == "truncate") fs_truncate(s, x.file, x.arg)
    else s
  // The file system after the pending operation x failed. A failed fsync writes back the
  // keys in `written`.
  pure def fs_io_err(s: Fs, x: Io, written: Set[Key]): Fs =
    if (x.op == "sync") fs_fsync_err(s, x.file, written) else s

  pure def fs_crash(s: Fs, keep: Set[Key]): Fs = {
    val d = fs_write_back(s, keep.intersect(s.dirty))
    { cache: d, durable: d, dirty: Set() }
  }
}
