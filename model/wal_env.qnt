// Hand-written environment for wal_gen.qnt: a file system model, the pager drivers that call
// the generated actions in code order, and crash plus recovery. Each driver step cites the
// Rust code that it follows. The generated actions hold all WalFile/shared-WAL logic.
module wal_env {
  import wal_gen.* from "./wal_gen"
  import fs.* from "./fs"

  pure val PAGES = Set(1, 2)
  pure val MAXF = 4

  // File layout on the generic fs. "wal" slot 0 is the WAL header (its salt, the checkpoint
  // seq). WAL frame f is two slots: 2f is the frame header and 2f+1 is the page data. Both
  // hold the write id (wid) of the pwrite, so a crash that keeps only one of them makes a
  // torn frame. "db" slot p holds the txn that last wrote page p.
  pure def wal_wid(m: Key -> int, f: int): int = fs_get(m, "wal", 2 * f, 0)
  pure def wal_whole(m: Key -> int, f: int): bool =
    wal_wid(m, f) != 0 and wal_wid(m, f) == fs_get(m, "wal", 2 * f + 1, 0)
  pure def wal_slots(f: int): Set[Key] = Set(("wal", 2 * f), ("wal", 2 * f + 1))

  // What a wid stands for. `prev` is the wid of frame f-1 when this frame was written:
  // together with `gen` (the salt) they stand for the checksum chain.
  type Frame = { page: int, txn: int, commit: bool, gen: int, prev: int }

  // Ghost state for the properties. `frames` decodes the wids that the fs holds.
  type Ghost = { frames: int -> Frame, ntxn: int, committed: Set[int], acked: Set[int], rolled: Set[int],
                 errored: Set[int], tpages: int -> Set[int], bf_upto: int, bf_seq: int,
                 lost_acked: bool, rolled_recovered: bool, torn_accepted: bool,
                 ack_with_lost: bool, ck_owner: str, ck_kind: CoordinationCheckpointGuardKind,
                 crashed: bool, errored_partial: bool }

  pure val CheckpointResult_NONE: CheckpointResult = { wal_max_frame: 0, wal_total_backfilled: 0,
    wal_checkpoint_backfilled: 0, maybe_guard: { tag: "None", v: CheckpointLocks_Writer },
    db_truncate_sent: false, db_sync_sent: false, wal_truncate_sent: false, wal_sync_sent: false }

  // Pager-level state of one connection.
  type Drv = { ph: str, txn: int, snap: Set[int] }

  var gh: Ghost
  var drv: str -> Drv

  pure val IDLE: Drv = { ph: "idle", txn: 0, snap: Set() }

  // Frame f as the cache holds it.
  def frame(f: int): Frame = gh.frames.get(wal_wid(fs.cache, f))
  def has_frame(f: int): bool = wal_wid(fs.cache, f) != 0
  def db_page(p: int): int = fs_get(fs.cache, "db", p, 0)

  // Recovery: the longest prefix of valid frames (not torn, header salt, unbroken chain),
  // cut at its last commit frame. Returns that commit frame index.
  pure def recover(m: Key -> int, frames: int -> Frame): int =
    range(1, MAXF + 1).foldl({ ok: true, prev: 0, lc: 0 }, (s, f) => {
      val w = wal_wid(m, f)
      if (s.ok and wal_whole(m, f) and frames.get(w).gen == fs_get(m, "wal", 0, 0)
          and frames.get(w).prev == s.prev)
        { ok: true, prev: w, lc: if (frames.get(w).commit) f else s.lc }
      else s.with("ok", false)
    }).lc

  // Value of page p after recovery: newest valid WAL frame, else the DB file.
  pure def page_after(m: Key -> int, frames: int -> Frame, lc: int, p: int): int =
    range(1, lc + 1).foldl(fs_get(m, "db", p, 0), (v, f) =>
      if (frames.get(wal_wid(m, f)).page == p) frames.get(wal_wid(m, f)).txn else v)

  action init = all {
    WalGen_init,
    fs' = FS_EMPTY,
    gh' = { frames: Map(), ntxn: 0, committed: Set(0), acked: Set(), rolled: Set(), errored: Set(),
            tpages: Map(), bf_upto: 0, bf_seq: 0, lost_acked: false, rolled_recovered: false,
            torn_accepted: false, ack_with_lost: false, ck_owner: "",
            ck_kind: CoordinationCheckpointGuardKind_Read0, crashed: false, errored_partial: false },
    drv' = CONNS.mapBy(_ => IDLE),
  }

  // The pager of c runs a checkpoint (pager.rs checkpoint_inner).
  def ckpt(c: str): bool = not(CheckpointPhase_is_NotCheckpointing(Pager_checkpoint_state.get(c).phase))
  def ckpt_mode(c: str): CheckpointMode = Pager_checkpoint_state.get(c).mode.v

  action goto(c: str, ph: str): bool = all { fs' = fs, gh' = gh, drv' = drv.set(c, drv.get(c).with("ph", ph)) }

  // ---- read and write transactions (pager begin_read_tx / begin_write_tx) ----
  action Drv_begin_read(c: str): bool = all {
    drv.get(c).ph == "idle", not(ckpt(c)),
    WalFile_try_begin_read_tx(c), goto(c, "rbegin"),
  }
  action Drv_read_result(c: str): bool = all {
    drv.get(c).ph == "rbegin", WalGen_unchanged, fs' = fs, gh' = gh,
    drv' = drv.set(c, if (TryBeginReadResult_is_Ok(WalFile_try_begin_read_tx_ret.get(c)))
                        { ph: "read", txn: 0, snap: gh.committed } else IDLE),
  }
  action Drv_end_read(c: str): bool = all {
    drv.get(c).ph == "read", WalFile_end_read_tx(c), fs' = fs, gh' = gh, drv' = drv.set(c, IDLE),
  }
  action Drv_begin_write(c: str): bool = all {
    drv.get(c).ph == "read", WalFile_begin_write_tx(c), goto(c, "wbegin"),
  }
  // A write txn starts with no dirty pages.
  action Drv_write_result(c: str): bool = all {
    drv.get(c).ph == "wbegin", WalGen_set_dirty_pages(c, Set()), fs' = fs,
    if (WalFile_begin_write_tx_ret.get(c).tag == "Ok") all {
      gh' = gh.with("ntxn", gh.ntxn + 1),
      drv' = drv.set(c, drv.get(c).with("ph", "write").with("txn", gh.ntxn + 1)),
    } else all { gh' = gh, drv' = drv.set(c, drv.get(c).with("ph", "read")) },
  }

  // The pager marks page p dirty (Pager::add_dirty).
  action Drv_write_page(c: str, p: int): bool = {
    val d = drv.get(c)
    all {
      d.ph == "write",
      WalGen_set_dirty_pages(c, Pager_dirty_pages.get(c).union(Set(p))),
      fs' = fs, drv' = drv,
      gh' = gh.with("tpages", gh.tpages.put(d.txn,
              (if (gh.tpages.keys().contains(d.txn)) gh.tpages.get(d.txn) else Set()).union(Set(p)))),
    }
  }

  // ---- commit (pager.rs commit_wal_inner) ----
  // One generated commit phase. The first phase starts the commit. The model has MAXF frames,
  // so a commit starts only when its frames fit.
  def commit_fits(c: str): bool = {
    val m = if (WalSharedMetadata_max_frame > WalFile_max_frame.get(c)) WalSharedMetadata_max_frame
            else WalFile_max_frame.get(c)
    Pager_dirty_pages.get(c).size() > 0 and m + Pager_dirty_pages.get(c).size() <= MAXF
  }
  action Drv_commit_step(c: str): bool = {
    val d = drv.get(c)
    all {
      d.ph == "committing" or (d.ph == "write" and commit_fits(c)),
      any {
        Pager_commit_phase_prepare_wal(c), Pager_commit_phase_prepare_wal_sync(c),
        Pager_commit_phase_get_db_size(c), Pager_commit_phase_scan_and_issue_reads(c),
        Pager_commit_phase_wait_batched_reads(c), Pager_commit_phase_prepare_frames(c),
        Pager_commit_phase_wait_writes(c), Pager_commit_phase_wait_sync(c),
      },
      fs' = fs, gh' = gh, drv' = drv.set(c, d.with("ph", "committing")),
    }
  }
  // CommitState::WalCommitDone publishes the frames, and commit_wal returns: the commit is
  // reported durable.
  action Drv_commit_done(c: str): bool = {
    val d = drv.get(c)
    val last = Pager_commit_info.get(c).prepared_frames.foldl(WalFile_max_frame.get(c), (_a, x) => x.final_max_frame)
    all {
      d.ph == "committing",
      Pager_commit_phase_wal_commit_done(c),
      fs' = fs,
      gh' = gh.with("acked", gh.acked.union(Set(d.txn)))
              .with("committed", gh.committed.union(Set(d.txn)))
              .with("ack_with_lost", gh.ack_with_lost or
                    1.to(last).exists(f => wal_slots(f).exists(k => fs_lost(fs, "wal").contains(k)))),
      drv' = drv.set(c, d.with("ph", "commit_done").with("snap", d.snap.union(Set(d.txn)))),
    }
  }
  action Drv_commit_end(c: str): bool = all {
    drv.get(c).ph == "commit_done", Pager_commit_wal_end(c), goto(c, "committed"),
  }
  // A commit phase returned an error (pager.rs commit_wal calls commit_wal_failed).
  action Drv_commit_failed(c: str): bool = all {
    drv.get(c).ph == "committing", Pager_commit_wal_failed(c), goto(c, "failed"),
  }
  // Voluntary rollback, or rollback after a commit error (pager.rs:3718, wal.rs:4382).
  action Drv_rollback(c: str): bool = {
    val d = drv.get(c)
    all {
      d.ph == "write" or d.ph == "failed",
      WalFile_rollback(c),
      fs' = fs,
      gh' = if (d.ph == "write") gh.with("rolled", gh.rolled.union(Set(d.txn)))
            else gh.with("errored", gh.errored.union(Set(d.txn))),
      drv' = drv.set(c, d.with("ph", "rolled")),
    }
  }
  action Drv_end_write(c: str): bool = all {
    drv.get(c).ph == "committed" or drv.get(c).ph == "rolled",
    WalFile_end_write_tx(c), goto(c, "read"),
  }

  // ---- checkpoint (pager.rs checkpoint_inner, wal.rs checkpoint_dispatch) ----
  // The generated Pager_checkpoint_phase_* actions run the pager phases. In
  // CheckpointPhase::Checkpoint, each one runs one WAL step (wal.rs checkpoint_dispatch). The
  // WAL step Processing submits one "backfill" I/O on "db" (wal.rs checkpoint_backfill_batch).
  action Ckpt_start(c: str, m: CheckpointMode): bool = all {
    drv.get(c).ph == "idle", Pager_checkpoint_phase_start(c, m), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_step(c: str): bool = all {
    Pager_checkpoint_phase_checkpoint(c), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_sync_db(c: str): bool = all {
    Pager_checkpoint_phase_sync_db_file(c), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_read_db_identity(c: str): bool = all {
    Pager_checkpoint_phase_read_db_identity(c), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_sync_backfill_proof(c: str): bool = all {
    Pager_checkpoint_phase_sync_backfill_proof(c), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_truncate_db(c: str): bool = all {
    Pager_checkpoint_phase_truncate_db_file(c), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_truncate_wal(c: str): bool = all {
    Pager_checkpoint_phase_truncate_wal_file(c), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_publish(c: str): bool = all {
    Pager_checkpoint_phase_publish_backfill(c), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_finalize(c: str): bool = all {
    Pager_checkpoint_phase_finalize(c), fs' = fs, gh' = gh, drv' = drv,
  }
  action Ckpt_cleanup(c: str): bool = all {
    Pager_cleanup_after_checkpoint_failure(c), fs' = fs, gh' = gh, drv' = drv,
  }

  // ---- completion of the pending I/O (fs.qnt) ----
  action Env_io_ok(c: str): bool = {
    val x = io.get(c)
    val ok = x.with("st", "ok")
    val ap = append_frames(c)
    all {
      x.st == "pending",
      // The completion callback of prepare_wal_finish sets the initialized flag.
      if (x.op == "header_sync") WalGen_set_io_initialized(c, ok, true) else WalGen_set_io(c, ok),
      fs' = if (x.op == "backfill") backfill(c)
            else if (x.op == "append") ap.fs
            // write_wal_header writes the header and truncates the orphaned frames.
            else if (x.op == "wal_header") fs_truncate(fs_pwrite(fs, "wal", 0, WalHeader_checkpoint_seq), "wal", 1)
            else if (x.op == "header_sync") fs_fsync_ok(fs, "wal")
            else fs_io_ok(fs, x),
      gh' = if (x.op == "backfill")
              gh.with("bf_upto", WalFile_ongoing_checkpoint.get(c).max_frame)
                .with("bf_seq", WalHeader_checkpoint_seq)
            else if (x.op == "append") gh.with("frames", ap.frames)
            else gh,
      drv' = drv,
    }
  }
  // Page k (from 0) of ps in ascending order.
  pure def nth_page(ps: Set[int], k: int): int = ps.fold(0, (a, p) => if (ps.filter(q => q < p).size() == k) p else a)
  // The "append" I/O (pager.rs submit_commit_frames) writes one frame for each dirty page.
  // `arg` is the last frame. Each frame is one writev of the frame header and the page data.
  // The model gives the frames to the pages in ascending page order.
  def append_frames(c: str): { fs: Fs, frames: int -> Frame } = {
    val x = io.get(c)
    val n = x.pages.size()
    val first = x.arg - n + 1
    range(0, n).foldl({ fs: fs, frames: gh.frames }, (s, i) => {
      val f = first + i
      val wid = s.frames.keys().size() + 1
      val off = WalFile_frame_offset(f)
      { fs: fs_pwrite(fs_pwrite(s.fs, "wal", off, wid), "wal", off + 1, wid),
        frames: s.frames.put(wid, prepare_wal_frame(WalHeader_checkpoint_seq,
                  if (f > 1) wal_wid(s.fs.cache, f - 1) else 0, nth_page(x.pages, i),
                  if (i == n - 1) 1 else 0, drv.get(c).txn)) }
    })
  }
  // The "backfill" I/O (wal.rs checkpoint_backfill_batch) copies the frames
  // min_frame..=max_frame of the checkpoint to the DB cache in frame order.
  def backfill(c: str): Fs = {
    val oc = WalFile_ongoing_checkpoint.get(c)
    range(oc.min_frame, oc.max_frame + 1).select(f => has_frame(f))
      .foldl(fs, (s, f) => fs_pwrite(s, "db", frame(f).page, frame(f).txn))
  }
  action Env_io_err(c: str): bool = {
    nondet part = fs_dirty_of(fs, io.get(c).file).powerset().oneOf()
    all {
      io.get(c).st == "pending", WalGen_set_io(c, IO_ERR),
      fs' = fs_io_err(fs, io.get(c), part), gh' = gh, drv' = drv,
    }
  }

  // ---- crash and recovery ----
  // The fs keeps any subset of the dirty slots (fs_crash). Recovery rebuilds the shared WAL
  // state from the valid prefix (build_shared_wal; the reset values below are not checked
  // line by line).
  action Env_crash: bool = {
    nondet keep = fs.dirty.powerset().oneOf()
    val s = fs_crash(fs, keep)
    val hd2 = fs_get(s.durable, "wal", 0, 0)
    val lc = recover(s.durable, gh.frames)
    val pv = PAGES.mapBy(p => page_after(s.durable, gh.frames, lc, p))
    val ctx = 1.to(lc).map(f => gh.frames.get(wal_wid(s.durable, f)).txn)
    all {
      WalGen_ok' = WalGen_ok,
      Pager_checkpoint_state' = CONNS.mapBy(_ => { phase: CheckpointPhase_NotCheckpointing,
        result: { tag: "None", v: CheckpointResult_NONE }, mode: { tag: "None", v: CheckpointMode_Passive },
        lock_source: CheckpointLockSource_Acquire }),
      io' = CONNS.mapBy(_ => IO_NONE),
      Pager_commit_info' = CONNS.mapBy(_ => { state: CommitState_PrepareWal, prepared_frames: List() }),
      Pager_dirty_pages' = CONNS.mapBy(_ => Set()),
      WalSharedMetadata_initialized' = lc > 0,
      WalFile_checkpoint_guard' = CONNS.mapBy(_ => { tag: "None", v: CheckpointLocks_Writer }),
      WalFile_checkpoint_seq' = CONNS.mapBy(_ => 0),
      WalFile_dirty' = CONNS.mapBy(_ => false),
      WalFile_max_frame' = CONNS.mapBy(_ => 0),
      WalFile_max_frame_read_lock_index' = CONNS.mapBy(_ => 18446744073709551615),
      WalFile_min_frame' = CONNS.mapBy(_ => 0),
      WalFile_ongoing_checkpoint' = CONNS.mapBy(_ => { min_frame: 0, max_frame: 0, state: CheckpointState_Start }),
      WalFile_transaction_count' = CONNS.mapBy(_ => 0),
      WalFile_write_lock_held' = CONNS.mapBy(_ => false),
      WalHeader_checkpoint_seq' = hd2,
      WalSharedMetadata_max_frame' = lc,
      WalSharedMetadata_nbackfills' = 0,
      WalSharedMetadata_transaction_count' = 0,
      WalSharedRuntime_checkpoint_lock' = 0,
      WalSharedRuntime_read_locks' = WalSharedRuntime_read_locks_INIT,
      WalSharedRuntime_write_lock' = 0,
      InProcessWalCoordination_acquire_checkpoint_guard_ret' = InProcessWalCoordination_acquire_checkpoint_guard_ret,
      WalFile_try_begin_read_tx_ret' = WalFile_try_begin_read_tx_ret,
      WalFile_begin_write_tx_ret' = WalFile_begin_write_tx_ret,
      WalFile_finish_append_frames_commit_ret' = WalFile_finish_append_frames_commit_ret,
      WalFile_determine_max_safe_checkpoint_frame_ret' = WalFile_determine_max_safe_checkpoint_frame_ret,
      WalFile_restart_log_ret' = WalFile_restart_log_ret,
      fs' = s,
      gh' = gh.with("lost_acked", gh.lost_acked or
                      gh.acked.exists(t => gh.tpages.get(t).exists(p => pv.get(p) < t)))
              .with("rolled_recovered", gh.rolled_recovered or PAGES.exists(p => gh.rolled.contains(pv.get(p))))
              .with("torn_accepted", gh.torn_accepted or 1.to(lc).exists(f => not(wal_whole(s.durable, f))))
              .with("errored_partial", gh.errored_partial or gh.errored.exists(t => ctx.contains(t) and
                      not(1.to(lc).exists(f => gh.frames.get(wal_wid(s.durable, f)).txn == t
                                               and gh.frames.get(wal_wid(s.durable, f)).commit))))
              .with("crashed", true)
              .with("committed", gh.acked.union(ctx).union(Set(0)))
              .with("bf_upto", 0).with("ck_owner", ""),
      drv' = CONNS.mapBy(_ => IDLE),
    }
  }

  action step = {
    nondet c = CONNS.oneOf()
    nondet p = PAGES.oneOf()
    nondet m = Set(CheckpointMode_Passive, CheckpointMode_Restart, CheckpointMode_Truncate).oneOf()
    any {
      Drv_begin_read(c), Drv_read_result(c), Drv_end_read(c), Drv_begin_write(c),
      Drv_write_result(c), Drv_write_page(c, p), Drv_commit_step(c), Drv_commit_done(c),
      Drv_commit_end(c), Drv_commit_failed(c), Drv_rollback(c), Drv_end_write(c),
      Ckpt_start(c, m),
      Ckpt_step(c), Ckpt_sync_db(c), Ckpt_read_db_identity(c), Ckpt_sync_backfill_proof(c),
      Ckpt_truncate_db(c), Ckpt_truncate_wal(c), Ckpt_publish(c), Ckpt_finalize(c), Ckpt_cleanup(c),
      Env_io_ok(c), Env_io_err(c), Env_crash,
    }
  }
}
