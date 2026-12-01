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
                 errored: Set[int], tpages: int -> Set[int], bf_upto: int,
                 lost_acked: bool, rolled_recovered: bool, torn_accepted: bool,
                 ack_with_lost: bool, ck_owner: str, ck_kind: CoordinationCheckpointGuardKind,
                 ck_mode: CheckpointMode, ck_safe: int }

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
            tpages: Map(), bf_upto: 0, lost_acked: false, rolled_recovered: false,
            torn_accepted: false, ack_with_lost: false, ck_owner: "",
            ck_kind: CoordinationCheckpointGuardKind_Read0, ck_mode: CheckpointMode_Passive,
            ck_safe: 0 },
    drv' = CONNS.mapBy(_ => IDLE),
  }

  action Gen_set_dirty(c: str, d: bool): bool = all {
    WalGen_ok' = WalGen_ok,
    WalFile_checkpoint_guard' = WalFile_checkpoint_guard,
    WalFile_checkpoint_seq' = WalFile_checkpoint_seq,
    WalFile_dirty' = WalFile_dirty.set(c, d),
    WalFile_max_frame' = WalFile_max_frame,
    WalFile_max_frame_read_lock_index' = WalFile_max_frame_read_lock_index,
    WalFile_min_frame' = WalFile_min_frame,
    WalFile_transaction_count' = WalFile_transaction_count,
    WalFile_write_lock_held' = WalFile_write_lock_held,
    WalHeader_checkpoint_seq' = WalHeader_checkpoint_seq,
    WalSharedMetadata_max_frame' = WalSharedMetadata_max_frame,
    WalSharedMetadata_nbackfills' = WalSharedMetadata_nbackfills,
    WalSharedMetadata_transaction_count' = WalSharedMetadata_transaction_count,
    WalSharedRuntime_checkpoint_lock' = WalSharedRuntime_checkpoint_lock,
    WalSharedRuntime_read_locks' = WalSharedRuntime_read_locks,
    WalSharedRuntime_write_lock' = WalSharedRuntime_write_lock,
    InProcessWalCoordination_acquire_checkpoint_guard_ret' = InProcessWalCoordination_acquire_checkpoint_guard_ret,
    WalFile_try_begin_read_tx_ret' = WalFile_try_begin_read_tx_ret,
    WalFile_begin_write_tx_ret' = WalFile_begin_write_tx_ret,
    WalFile_finish_append_frames_commit_ret' = WalFile_finish_append_frames_commit_ret,
    WalFile_determine_max_safe_checkpoint_frame_ret' = WalFile_determine_max_safe_checkpoint_frame_ret,
    WalFile_restart_log_ret' = WalFile_restart_log_ret,
  }

  action Gen_set_checkpoint_guard(c: str, g: { tag: str, v: CheckpointLocks }): bool = all {
    WalGen_ok' = WalGen_ok,
    WalFile_checkpoint_guard' = WalFile_checkpoint_guard.set(c, g),
    WalFile_checkpoint_seq' = WalFile_checkpoint_seq,
    WalFile_dirty' = WalFile_dirty,
    WalFile_max_frame' = WalFile_max_frame,
    WalFile_max_frame_read_lock_index' = WalFile_max_frame_read_lock_index,
    WalFile_min_frame' = WalFile_min_frame,
    WalFile_transaction_count' = WalFile_transaction_count,
    WalFile_write_lock_held' = WalFile_write_lock_held,
    WalHeader_checkpoint_seq' = WalHeader_checkpoint_seq,
    WalSharedMetadata_max_frame' = WalSharedMetadata_max_frame,
    WalSharedMetadata_nbackfills' = WalSharedMetadata_nbackfills,
    WalSharedMetadata_transaction_count' = WalSharedMetadata_transaction_count,
    WalSharedRuntime_checkpoint_lock' = WalSharedRuntime_checkpoint_lock,
    WalSharedRuntime_read_locks' = WalSharedRuntime_read_locks,
    WalSharedRuntime_write_lock' = WalSharedRuntime_write_lock,
    InProcessWalCoordination_acquire_checkpoint_guard_ret' = InProcessWalCoordination_acquire_checkpoint_guard_ret,
    WalFile_try_begin_read_tx_ret' = WalFile_try_begin_read_tx_ret,
    WalFile_begin_write_tx_ret' = WalFile_begin_write_tx_ret,
    WalFile_finish_append_frames_commit_ret' = WalFile_finish_append_frames_commit_ret,
    WalFile_determine_max_safe_checkpoint_frame_ret' = WalFile_determine_max_safe_checkpoint_frame_ret,
    WalFile_restart_log_ret' = WalFile_restart_log_ret,
  }

  action goto(c: str, ph: str): bool = all { fs' = fs, gh' = gh, drv' = drv.set(c, drv.get(c).with("ph", ph)) }

  // ---- read and write transactions (pager begin_read_tx / begin_write_tx) ----
  action Drv_begin_read(c: str): bool = all {
    drv.get(c).ph == "idle", gh.ck_owner != c,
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
  action Drv_write_result(c: str): bool = all {
    drv.get(c).ph == "wbegin", WalGen_unchanged, fs' = fs,
    if (WalFile_begin_write_tx_ret.get(c).tag == "Ok") all {
      gh' = gh.with("ntxn", gh.ntxn + 1),
      drv' = drv.set(c, drv.get(c).with("ph", "write").with("txn", gh.ntxn + 1)),
    } else all { gh' = gh, drv' = drv.set(c, drv.get(c).with("ph", "read")) },
  }

  // pwrite of one frame (pager CommitState::AppendFrames, pager.rs ~4740-4883). The model
  // runs complete_append_frame (wal.rs:5056) in the same step as the pwrite completion; the
  // order of completions does not matter because WaitSync waits for all of them.
  action Drv_append(c: str, p: int, commit: bool): bool = {
    val d = drv.get(c)
    val f = WalFile_max_frame.get(c) + 1
    val wid = gh.frames.keys().size() + 1
    val fs1 = if (f == 1) begin_write_wal_header(fs, WalHeader_checkpoint_seq) else fs
    val off = WalFile_frame_offset(f)
    all {
      d.ph == "write", f <= MAXF,
      WalFile_complete_append_frame(c, p, f),
      // One writev of the frame header and body (pager.rs CommitState::PrepareFrames).
      fs' = fs_pwrite(fs_pwrite(fs1, "wal", off, wid), "wal", off + 1, wid),
      gh' = gh.with("frames", gh.frames.put(wid, prepare_wal_frame(WalHeader_checkpoint_seq,
                      if (f > 1) wal_wid(fs.cache, f - 1) else 0, p, if (commit) 1 else 0, d.txn)))
              .with("tpages", gh.tpages.put(d.txn,
              (if (gh.tpages.keys().contains(d.txn)) gh.tpages.get(d.txn) else Set()).union(Set(p)))),
      drv' = drv.set(c, d.with("ph", if (commit) "syncing" else "write")),
    }
  }
  // A pwrite completes with an error: the commit returns the error and the pager rolls back.
  action Env_pwrite_err(c: str): bool = all {
    drv.get(c).ph == "write", WalGen_unchanged, goto(c, "failed"),
  }

  // WAL fsync completes (WalFile::sync callback, wal.rs:4317-4325).
  action Env_complete_sync_ok(c: str): bool = all {
    drv.get(c).ph == "syncing",
    Gen_set_dirty(c, false),
    fs' = fs_fsync_ok(fs, "wal"),
    gh' = gh, drv' = drv.set(c, drv.get(c).with("ph", "synced")),
  }
  // fsync error: `dirty` stays true (wal.rs:4320). WaitSync returns the error
  // (pager.rs:4915-4929).
  action Env_complete_sync_err(c: str): bool = {
    nondet part = fs_dirty_of(fs, "wal").powerset().oneOf()
    all {
      drv.get(c).ph == "syncing",
      WalGen_unchanged,
      fs' = fs_fsync_err(fs, "wal", part),
      gh' = gh, drv' = drv.set(c, drv.get(c).with("ph", "failed")),
    }
  }

  // CommitState::WalCommitDone (pager.rs:4942-4947) reports the commit as durable.
  action Drv_commit(c: str): bool = {
    val d = drv.get(c)
    all {
      d.ph == "synced",
      WalFile_finish_append_frames_commit(c),
      fs' = fs,
      gh' = gh.with("acked", gh.acked.union(Set(d.txn)))
              .with("committed", gh.committed.union(Set(d.txn)))
              .with("ack_with_lost", gh.ack_with_lost or
                    1.to(WalFile_max_frame.get(c)).exists(f => wal_slots(f).exists(k => fs_lost(fs, "wal").contains(k)))),
      drv' = drv.set(c, d.with("ph", "committed").with("snap", d.snap.union(Set(d.txn)))),
    }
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

  // ---- checkpoint (wal.rs:5083-5403 checkpoint_inner, pager.rs:5296-5560) ----
  // Only one connection runs the checkpoint driver at a time, because the generated
  // acquire_checkpoint_guard result variable is shared.
  action Ckpt_acquire(c: str, m: CheckpointMode): bool = all {
    drv.get(c).ph == "idle", gh.ck_owner == "",
    InProcessWalCoordination_acquire_checkpoint_guard(m),
    fs' = fs, gh' = gh.with("ck_owner", c).with("ck_mode", m),
    drv' = drv.set(c, drv.get(c).with("ph", "ck_acq")),
  }
  action Ckpt_acquired(c: str): bool = {
    val r = InProcessWalCoordination_acquire_checkpoint_guard_ret
    all {
      drv.get(c).ph == "ck_acq", fs' = fs,
      // CheckpointLocks::new (wal.rs) stores the guard in WalFile.checkpoint_guard.
      if (r.tag == "Ok") all {
        Gen_set_checkpoint_guard(c, { tag: "Some", v:
          if (r.v == CoordinationCheckpointGuardKind_Writer) CheckpointLocks_Writer else CheckpointLocks_Read0 }),
        gh' = gh.with("ck_kind", r.v), drv' = drv.set(c, drv.get(c).with("ph", "ck_det")),
      } else all { WalGen_unchanged, gh' = gh.with("ck_owner", ""), drv' = drv.set(c, IDLE) },
    }
  }
  action Ckpt_determine(c: str): bool = all {
    drv.get(c).ph == "ck_det", WalFile_determine_max_safe_checkpoint_frame(c), goto(c, "ck_bf"),
  }
  // Processing: copy frames nbackfills+1..safe to the DB cache in frame order.
  action Ckpt_backfill(c: str): bool = {
    val safe = WalFile_determine_max_safe_checkpoint_frame_ret.get(c)
    val nb = WalSharedMetadata_nbackfills
    val fr = range(nb + 1, safe + 1).select(f => has_frame(f))
    val restart = CheckpointMode_is_Restart(gh.ck_mode)
    all {
      drv.get(c).ph == "ck_bf", WalGen_unchanged,
      fs' = fr.foldl(fs, (s, f) => fs_pwrite(s, "db", frame(f).page, frame(f).txn)),
      gh' = gh.with("bf_upto", safe).with("ck_safe", safe),
      // DetermineResult: RESTART needs everything backfilled, else Busy (wal.rs:5329).
      drv' = drv.set(c, drv.get(c).with("ph",
               if (not(restart)) "ck_sync"
               else if (safe < WalSharedMetadata_max_frame) "ck_rel" else "ck_rs")),
    }
  }
  // RESTART runs restart_log in DetermineResult (wal.rs:5341), before the DB fsync.
  action Ckpt_restart(c: str): bool = all {
    drv.get(c).ph == "ck_rs", WalFile_restart_log(c), goto(c, "ck_rs2"),
  }
  // Finalize: unlock_after_restart (wal.rs:5355) releases read marks 1..4.
  action Ckpt_restart_done(c: str): bool = all {
    drv.get(c).ph == "ck_rs2", fs' = fs,
    if (WalFile_restart_log_ret.get(c).tag == "Ok") all {
      InProcessWalCoordination_end_restart,
      gh' = gh.with("bf_upto", 0), drv' = drv.set(c, drv.get(c).with("ph", "ck_sync")),
    } else all { WalGen_unchanged, gh' = gh, drv' = drv.set(c, drv.get(c).with("ph", "ck_rel")) },
  }
  // SyncDbFile (pager.rs:5399). The checkpoint guard is still held (wal.rs:5384).
  action Env_db_sync_ok(c: str): bool = all {
    drv.get(c).ph == "ck_sync", WalGen_unchanged,
    fs' = fs_fsync_ok(fs, "db"),
    gh' = gh,
    drv' = drv.set(c, drv.get(c).with("ph",
             if (CheckpointMode_is_Restart(gh.ck_mode)) "ck_rel" else "ck_pub")),
  }
  // DB fsync error: assumed to end the checkpoint with an error that releases the guard
  // (not checked against the pager error path).
  action Env_db_sync_err(c: str): bool = {
    nondet part = fs_dirty_of(fs, "db").powerset().oneOf()
    all {
      drv.get(c).ph == "ck_sync", WalGen_unchanged,
      fs' = fs_fsync_err(fs, "db", part),
      gh' = gh, drv' = drv.set(c, drv.get(c).with("ph", "ck_rel")),
    }
  }
  // PublishBackfill (pager.rs:5559).
  action Ckpt_publish(c: str): bool = all {
    drv.get(c).ph == "ck_pub", WalFile_publish_backfill(c, gh.ck_safe), goto(c, "ck_rel"),
  }
  action Ckpt_release(c: str): bool = all {
    drv.get(c).ph == "ck_rel",
    // Every exit takes the guard out of WalFile.checkpoint_guard and drops it, and the
    // Drop of CheckpointLocks releases the locks. abort_checkpoint is that take and drop.
    WalFile_abort_checkpoint(c),
    fs' = fs, gh' = gh.with("ck_owner", ""), drv' = drv.set(c, IDLE),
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
      WalFile_checkpoint_guard' = CONNS.mapBy(_ => { tag: "None", v: CheckpointLocks_Writer }),
      WalFile_checkpoint_seq' = CONNS.mapBy(_ => 0),
      WalFile_dirty' = CONNS.mapBy(_ => false),
      WalFile_max_frame' = CONNS.mapBy(_ => 0),
      WalFile_max_frame_read_lock_index' = CONNS.mapBy(_ => 18446744073709551615),
      WalFile_min_frame' = CONNS.mapBy(_ => 0),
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
              .with("committed", gh.acked.union(ctx).union(Set(0)))
              .with("bf_upto", 0).with("ck_owner", ""),
      drv' = CONNS.mapBy(_ => IDLE),
    }
  }

  action step = {
    nondet c = CONNS.oneOf()
    nondet p = PAGES.oneOf()
    nondet b = Set(true, false).oneOf()
    nondet m = Set(CheckpointMode_Passive, CheckpointMode_Restart).oneOf()
    any {
      Drv_begin_read(c), Drv_read_result(c), Drv_end_read(c), Drv_begin_write(c),
      Drv_write_result(c), Drv_append(c, p, b), Env_pwrite_err(c), Env_complete_sync_ok(c),
      Env_complete_sync_err(c), Drv_commit(c), Drv_rollback(c), Drv_end_write(c),
      Ckpt_acquire(c, m), Ckpt_acquired(c), Ckpt_determine(c), Ckpt_backfill(c),
      Ckpt_restart(c), Ckpt_restart_done(c), Env_db_sync_ok(c), Env_db_sync_err(c),
      Ckpt_publish(c), Ckpt_release(c), Env_crash,
    }
  }
}
