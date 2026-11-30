//! A test IO that simulates unreliable storage: the bytes actually on disk
//! can lag behind what the process has written.
//!
//! Real storage only guarantees a write after an fsync of its file; until
//! then the write sits in the OS page cache and may or may not reach the
//! platter. This module tracks that gap for every file: reads and the live
//! database always see all writes (the page-cache view), but each write
//! stays volatile until the next fsync of its file promotes it to durable.
//!
//! A test can then materialize the disk image each kind of failure leaves
//! behind:
//!
//! - Process crash: the OS and its page cache survive, so no write is lost.
//!   Just reopen the database on the same [`UnreliableIo`].
//! - Power loss or kernel crash, strictest outcome: only fsync-acknowledged
//!   bytes survive; every unsynced write is lost.
//!   [`UnreliableIo::durable_files`] returns that image for every file.
//! - Power loss during a specific file's fsync, with torn writeback: arm it
//!   with [`UnreliableIo::arm_crash_on_sync`] and collect
//!   [`UnreliableIo::take_crash_snapshot`]. An arbitrary (alternating)
//!   subset of the target file's unsynced writes survives and all other
//!   files keep only their durable bytes — also a legal outcome, because
//!   the kernel may write back some dirty pages while others never reach
//!   the platter.
//!
//! To reopen a database on a materialized post-crash image, write each
//! file's bytes to disk and open with the regular platform IO.
//! [`UnreliableIo::crash_now_and_recover`] does this for the strictest outcome.
//!
//! - Power loss at an arbitrary point: [`UnreliableIo::crash_image`] keeps
//!   the durable bytes plus each unsynced write that the caller selects.
//!
//! [`UnreliableIo::fail_next_sync`] injects an fsync error with the Linux
//! "fsyncgate" behavior: the failed fsync marks the dirty pages clean, so the
//! page-cache view keeps the writes but they never reach stable storage, and a
//! later fsync does not save them.
//!
//! Other kinds of storage misbehavior tests need — injected write errors,
//! reordered writeback — belong in this module too.

use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex};

use turso_core::{
    io::FileSyncType, Buffer, Clock, Completion, CompletionError, ConnectOpts, Connection,
    Database, File, MonotonicInstant, OpenFlags, PlatformIO, SessionRole, WallClockInstant, IO,
};
use turso_sqlite::SqliteDialect;

/// A single not-yet-durable file mutation.
enum UnsyncedOp {
    Write { pos: usize, data: Vec<u8> },
    Truncate { len: usize },
}

impl UnsyncedOp {
    fn apply(&self, image: &mut Vec<u8>) {
        match self {
            UnsyncedOp::Write { pos, data } => {
                let end = pos + data.len();
                if image.len() < end {
                    image.resize(end, 0);
                }
                image[*pos..end].copy_from_slice(data);
            }
            UnsyncedOp::Truncate { len } => {
                image.resize(*len, 0);
            }
        }
    }
}

#[derive(Default)]
struct FileShadow {
    /// Bytes guaranteed to be on stable storage (covered by an fsync).
    durable: Vec<u8>,
    /// Writes/truncates issued since the last fsync, in submission order.
    unsynced: Vec<UnsyncedOp>,
}

impl FileShadow {
    fn promote_all(&mut self) {
        for op in self.unsynced.drain(..) {
            op.apply(&mut self.durable);
        }
    }
}

/// The captured post-crash disk state.
pub struct CrashSnapshot {
    /// Per-file disk image at the crash point.
    pub files: HashMap<String, Vec<u8>>,
    /// Unsynced writes to the crash-target file that made it to disk.
    pub writes_persisted: usize,
    /// Unsynced writes to the crash-target file that were lost.
    pub writes_dropped: usize,
}

struct UnreliableIoState {
    files: Mutex<HashMap<String, Arc<Mutex<FileShadow>>>>,
    /// When set, the next fsync of this file (with pending writes) is the
    /// simulated power-loss point.
    armed_path: Mutex<Option<String>>,
    snapshot: Mutex<Option<CrashSnapshot>>,
    /// Files whose next fsync fails.
    failing_sync: Mutex<HashSet<String>>,
}

impl UnreliableIoState {
    /// Builds the post-crash disk image: durable bytes everywhere, plus an
    /// alternating subset of the unsynced writes to the crash-target file
    /// (torn writeback), and none of the unsynced writes to any other file.
    fn build_crash_snapshot(&self, crash_path: &str) -> CrashSnapshot {
        let files = self.files.lock().unwrap();
        let mut images = HashMap::new();
        let mut persisted = 0usize;
        let mut dropped = 0usize;
        for (path, shadow) in files.iter() {
            let shadow = shadow.lock().unwrap();
            let mut image = shadow.durable.clone();
            if path == crash_path {
                let mut write_idx = 0usize;
                for op in &shadow.unsynced {
                    if matches!(op, UnsyncedOp::Write { .. }) {
                        if write_idx % 2 == 0 {
                            op.apply(&mut image);
                            persisted += 1;
                        } else {
                            dropped += 1;
                        }
                        write_idx += 1;
                    }
                }
            }
            images.insert(path.clone(), image);
        }
        CrashSnapshot {
            files: images,
            writes_persisted: persisted,
            writes_dropped: dropped,
        }
    }
}

pub struct UnreliableIo {
    inner: Arc<dyn IO>,
    state: Arc<UnreliableIoState>,
}

impl Default for UnreliableIo {
    fn default() -> Self {
        Self::new()
    }
}

impl UnreliableIo {
    pub fn new() -> Self {
        Self {
            inner: Arc::new(turso_core::MemoryIO::new()),
            state: Arc::new(UnreliableIoState {
                files: Mutex::new(HashMap::new()),
                armed_path: Mutex::new(None),
                snapshot: Mutex::new(None),
                failing_sync: Mutex::new(HashSet::new()),
            }),
        }
    }

    /// Settle: pretend everything written so far reached stable storage
    /// (baseline state before the scenario under test).
    pub fn mark_all_durable(&self) {
        for shadow in self.state.files.lock().unwrap().values() {
            shadow.lock().unwrap().promote_all();
        }
    }

    /// Arm the power-loss trigger: the next fsync of `path` that has
    /// pending (unsynced) writes captures the crash snapshot.
    pub fn arm_crash_on_sync(&self, path: &str) {
        *self.state.armed_path.lock().unwrap() = Some(path.to_string());
    }

    pub fn take_crash_snapshot(&self) -> Option<CrashSnapshot> {
        self.state.snapshot.lock().unwrap().take()
    }

    /// Simulates a power loss at this exact moment (every unsynced write in every
    /// file is lost) and recovers the surviving image with a fresh database.
    /// The image has the database file, its WAL and its MVCC logical log.
    /// Returns the tempdir alongside the connection to keep the files alive.
    pub fn crash_now_and_recover(
        &self,
        db_path_sim: &str,
    ) -> anyhow::Result<(tempfile::TempDir, Arc<Connection>)> {
        let files = self.durable_files();
        let dir = tempfile::TempDir::new()?;
        let db_path = dir.path().join("recovered.db");
        std::fs::write(
            &db_path,
            files
                .get(db_path_sim)
                .map(Vec::as_slice)
                .unwrap_or_default(),
        )?;
        for suffix in ["-wal", "-log"] {
            if let Some(bytes) = files.get(&format!("{db_path_sim}{suffix}")) {
                std::fs::write(dir.path().join(format!("recovered.db{suffix}")), bytes)?;
            }
        }
        let recovered_db = Database::open_file(
            Arc::new(PlatformIO::new()?),
            db_path.to_str().unwrap(),
            Arc::new(SqliteDialect),
        )?;
        let recovered = recovered_db.connect(ConnectOpts::new(SessionRole::Superuser))?;
        Ok((dir, recovered))
    }

    /// Simulate power loss right now: return, for each file, only the bytes
    /// that were fsync-acknowledged. Every unsynced write is lost.
    pub fn durable_files(&self) -> HashMap<String, Vec<u8>> {
        self.crash_image(|_, _| false)
    }

    /// Simulate power loss right now: return, for each file, the durable
    /// bytes plus the unsynced operations for which `keep(path, index)` is
    /// true. `index` counts the unsynced operations of that file in
    /// submission order.
    pub fn crash_image(&self, keep: impl Fn(&str, usize) -> bool) -> HashMap<String, Vec<u8>> {
        self.state
            .files
            .lock()
            .unwrap()
            .iter()
            .map(|(path, shadow)| {
                let shadow = shadow.lock().unwrap();
                let mut image = shadow.durable.clone();
                for (i, op) in shadow.unsynced.iter().enumerate() {
                    if keep(path, i) {
                        op.apply(&mut image);
                    }
                }
                (path.clone(), image)
            })
            .collect()
    }

    /// Make the next fsync of `path` fail. The failed fsync drops the
    /// unsynced writes of `path` from the durable path (fsyncgate), but reads
    /// still see them.
    pub fn fail_next_sync(&self, path: &str) {
        self.state
            .failing_sync
            .lock()
            .unwrap()
            .insert(path.to_string());
    }

    /// True when `path` has writes not yet covered by a successful fsync.
    pub fn has_unsynced_writes(&self, path: &str) -> bool {
        self.state
            .files
            .lock()
            .unwrap()
            .get(path)
            .is_some_and(|shadow| !shadow.lock().unwrap().unsynced.is_empty())
    }
}

impl Clock for UnreliableIo {
    fn current_time_monotonic(&self) -> MonotonicInstant {
        self.inner.current_time_monotonic()
    }
    fn current_time_wall_clock(&self) -> WallClockInstant {
        self.inner.current_time_wall_clock()
    }
}

impl IO for UnreliableIo {
    fn open_file(
        &self,
        path: &str,
        flags: OpenFlags,
        direct: bool,
    ) -> turso_core::Result<Arc<dyn File>> {
        let inner = self.inner.open_file(path, flags, direct)?;
        let shadow = self
            .state
            .files
            .lock()
            .unwrap()
            .entry(path.to_string())
            .or_default()
            .clone();
        Ok(Arc::new(UnreliableFile {
            path: path.to_string(),
            inner,
            shadow,
            state: self.state.clone(),
        }))
    }

    fn remove_file(&self, path: &str) -> turso_core::Result<()> {
        self.state.files.lock().unwrap().remove(path);
        self.inner.remove_file(path)
    }

    fn step(&self) -> turso_core::Result<()> {
        self.inner.step()
    }

    fn cancel(&self, completions: &[Completion]) -> turso_core::Result<()> {
        self.inner.cancel(completions)
    }

    fn drain_completions(&self, completions: &[Completion]) -> turso_core::Result<()> {
        self.inner.drain_completions(completions)
    }

    fn file_id(&self, path: &str) -> turso_core::Result<turso_core::io::FileId> {
        self.inner.file_id(path)
    }

    fn fill_bytes(&self, dest: &mut [u8]) {
        self.inner.fill_bytes(dest);
    }

    fn generate_random_number(&self) -> i64 {
        self.inner.generate_random_number()
    }
}

struct UnreliableFile {
    path: String,
    inner: Arc<dyn File>,
    shadow: Arc<Mutex<FileShadow>>,
    state: Arc<UnreliableIoState>,
}

impl File for UnreliableFile {
    fn lock_file(&self, exclusive: bool) -> turso_core::Result<()> {
        self.inner.lock_file(exclusive)
    }

    fn unlock_file(&self) -> turso_core::Result<()> {
        self.inner.unlock_file()
    }

    fn pread(&self, pos: u64, c: Completion) -> turso_core::Result<Completion> {
        self.inner.pread(pos, c)
    }

    fn pwrite(
        &self,
        pos: u64,
        buffer: Arc<Buffer>,
        c: Completion,
    ) -> turso_core::Result<Completion> {
        self.shadow
            .lock()
            .unwrap()
            .unsynced
            .push(UnsyncedOp::Write {
                pos: pos as usize,
                data: buffer.as_slice().to_vec(),
            });
        self.inner.pwrite(pos, buffer, c)
    }

    fn pwritev(
        &self,
        pos: u64,
        buffers: Vec<Arc<Buffer>>,
        c: Completion,
    ) -> turso_core::Result<Completion> {
        {
            let mut shadow = self.shadow.lock().unwrap();
            let mut off = pos as usize;
            for buffer in &buffers {
                shadow.unsynced.push(UnsyncedOp::Write {
                    pos: off,
                    data: buffer.as_slice().to_vec(),
                });
                off += buffer.len();
            }
        }
        self.inner.pwritev(pos, buffers, c)
    }

    fn sync(&self, c: Completion, sync_type: FileSyncType) -> turso_core::Result<Completion> {
        if self.state.failing_sync.lock().unwrap().remove(&self.path) {
            self.shadow.lock().unwrap().unsynced.clear();
            c.error(CompletionError::IOError(std::io::ErrorKind::Other, "sync"));
            return Ok(c);
        }
        // Simulated power loss: crash while the armed file's fsync is in
        // flight, i.e. after its writes were submitted but before any of them
        // were made durable.
        let crash_here = {
            let armed = self.state.armed_path.lock().unwrap();
            armed.as_deref() == Some(self.path.as_str())
                && !self.shadow.lock().unwrap().unsynced.is_empty()
        };
        if crash_here {
            let mut snapshot = self.state.snapshot.lock().unwrap();
            if snapshot.is_none() {
                *snapshot = Some(self.state.build_crash_snapshot(&self.path));
            }
        }
        self.shadow.lock().unwrap().promote_all();
        self.inner.sync(c, sync_type)
    }

    fn truncate(&self, len: u64, c: Completion) -> turso_core::Result<Completion> {
        self.shadow
            .lock()
            .unwrap()
            .unsynced
            .push(UnsyncedOp::Truncate { len: len as usize });
        self.inner.truncate(len, c)
    }

    fn size(&self) -> turso_core::Result<u64> {
        self.inner.size()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write(file: &Arc<dyn File>, io: &UnreliableIo, pos: u64, data: &[u8]) {
        let c = file
            .pwrite(
                pos,
                Arc::new(Buffer::new(data.to_vec())),
                Completion::new_write(|_| {}),
            )
            .unwrap();
        io.wait_for_completion(c).unwrap();
    }

    fn sync(file: &Arc<dyn File>, io: &UnreliableIo) -> turso_core::Result<()> {
        let c = file
            .sync(Completion::new_sync(|_| {}), FileSyncType::Fsync)
            .unwrap();
        io.wait_for_completion(c)
    }

    fn read(file: &Arc<dyn File>, io: &UnreliableIo, len: usize) -> Vec<u8> {
        let out = Arc::new(Mutex::new(Vec::new()));
        let out2 = out.clone();
        let c = file
            .pread(
                0,
                Completion::new_read(Arc::new(Buffer::new_temporary(len)), move |res| {
                    if let Ok((buf, n)) = res {
                        *out2.lock().unwrap() = buf.as_slice()[..n as usize].to_vec();
                    }
                    None
                }),
            )
            .unwrap();
        io.wait_for_completion(c).unwrap();
        let bytes = out.lock().unwrap().clone();
        bytes
    }

    fn open(io: &UnreliableIo, path: &str) -> Arc<dyn File> {
        io.open_file(path, OpenFlags::Create, false).unwrap()
    }

    #[test]
    fn sync_makes_writes_durable() {
        let io = UnreliableIo::new();
        let f = open(&io, "a");
        write(&f, &io, 0, b"ab");
        assert_eq!(io.durable_files()["a"], b"");
        sync(&f, &io).unwrap();
        assert_eq!(io.durable_files()["a"], b"ab");
    }

    #[test]
    fn failed_sync_drops_dirty_writes_but_reads_see_them() {
        let io = UnreliableIo::new();
        let f = open(&io, "a");
        write(&f, &io, 0, b"ab");
        sync(&f, &io).unwrap();
        write(&f, &io, 0, b"xy");
        io.fail_next_sync("a");
        assert!(sync(&f, &io).is_err());
        assert_eq!(read(&f, &io, 2), b"xy");
        assert!(!io.has_unsynced_writes("a"));
        // A later successful fsync does not make the dropped write durable.
        sync(&f, &io).unwrap();
        assert_eq!(io.durable_files()["a"], b"ab");
    }

    #[test]
    fn failed_sync_affects_only_the_target_file() {
        let io = UnreliableIo::new();
        let a = open(&io, "a");
        let b = open(&io, "b");
        write(&a, &io, 0, b"a");
        write(&b, &io, 0, b"b");
        io.fail_next_sync("a");
        assert!(sync(&b, &io).is_ok());
        assert!(sync(&a, &io).is_err());
        assert_eq!(io.durable_files()["a"], b"");
        assert_eq!(io.durable_files()["b"], b"b");
    }

    #[test]
    fn crash_image_keeps_selected_unsynced_writes() {
        let io = UnreliableIo::new();
        let f = open(&io, "a");
        write(&f, &io, 0, b"aa");
        sync(&f, &io).unwrap();
        write(&f, &io, 0, b"x");
        write(&f, &io, 1, b"y");
        assert_eq!(io.crash_image(|_, i| i == 1)["a"], b"ay");
        assert_eq!(io.crash_image(|_, i| i == 0)["a"], b"xa");
        assert_eq!(io.crash_image(|_, _| true)["a"], b"xy");
        assert_eq!(io.durable_files()["a"], b"aa");
    }
}
