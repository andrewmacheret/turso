// Directed steps for wal_props. Each step allows a subset of the actions in wal_env.step,
// so that random simulation reaches deep scenarios. They add no behavior.
module wal_scenarios {
  import wal_gen.* from "./wal_gen"
  import wal_env.* from "./wal_env"
  import wal_props.* from "./wal_props"
  import fs.* from "./fs"

  // c0 commits, c1 runs RESTART checkpoints whose DB fsync fails, c0 commits again into the
  // new WAL generation, then the process crashes.
  action step_restart_db_sync_err = {
    nondet p = PAGES.oneOf()
    any {
      Drv_begin_read("c0"), Drv_read_result("c0"), Drv_end_read("c0"), Drv_begin_write("c0"),
      Drv_write_result("c0"), Drv_write_page("c0", p), Drv_commit_step("c0"),
      Env_io_ok("c0"), Drv_commit_done("c0"), Drv_commit_end("c0"), Drv_commit_failed("c0"),
      Drv_rollback("c0"), Drv_end_write("c0"),
      Ckpt_start("c1", CheckpointMode_Restart), Env_io_ok("c1"), Ckpt_step("c1"), Ckpt_sync_db("c1"),
      Ckpt_read_db_identity("c1"), Ckpt_sync_backfill_proof("c1"),
      Ckpt_finalize("c1"), Ckpt_cleanup("c1"), Env_io_err("c1"),
      all { WalHeader_checkpoint_seq > 0, gh.acked.size() > 0, Env_crash },
    }
  }
  // c0 commits and c1 runs PASSIVE checkpoints.
  action step_passive = {
    nondet p = PAGES.oneOf()
    any {
      Drv_begin_read("c0"), Drv_read_result("c0"), Drv_end_read("c0"), Drv_begin_write("c0"),
      Drv_write_result("c0"), Drv_write_page("c0", p), Drv_commit_step("c0"),
      Env_io_ok("c0"), Drv_commit_done("c0"), Drv_commit_end("c0"), Drv_commit_failed("c0"),
      Drv_rollback("c0"), Drv_end_write("c0"),
      all { WalSharedMetadata_max_frame > 0, Ckpt_start("c1", CheckpointMode_Passive) },
      Env_io_ok("c1"), Ckpt_step("c1"),
      Ckpt_sync_db("c1"), Ckpt_read_db_identity("c1"), Ckpt_sync_backfill_proof("c1"),
      Ckpt_publish("c1"), Ckpt_finalize("c1"), Ckpt_cleanup("c1"),
    }
  }
  // c0 commits and c1 runs TRUNCATE checkpoints.
  action step_truncate = {
    nondet p = PAGES.oneOf()
    any {
      Drv_begin_read("c0"), Drv_read_result("c0"), Drv_end_read("c0"), Drv_begin_write("c0"),
      Drv_write_result("c0"), Drv_write_page("c0", p), Drv_commit_step("c0"),
      Env_io_ok("c0"), Drv_commit_done("c0"), Drv_commit_end("c0"), Drv_commit_failed("c0"),
      Drv_rollback("c0"), Drv_end_write("c0"),
      all { WalSharedMetadata_max_frame > 0, Ckpt_start("c1", CheckpointMode_Truncate) },
      Env_io_ok("c1"), Ckpt_step("c1"), Ckpt_truncate_db("c1"), Ckpt_sync_db("c1"),
      Ckpt_truncate_wal("c1"), Ckpt_finalize("c1"), Ckpt_cleanup("c1"),
    }
  }
  // c0 commits, and an I/O of the commit fails. c1 reads at the same time.
  action step_errored_reader = {
    nondet p = PAGES.oneOf()
    any {
      Drv_begin_read("c0"), Drv_read_result("c0"), Drv_end_read("c0"), Drv_begin_write("c0"),
      Drv_write_result("c0"), Drv_write_page("c0", p), Drv_commit_step("c0"),
      Env_io_ok("c0"), Env_io_err("c0"), Drv_commit_failed("c0"), Drv_rollback("c0"),
      Drv_end_write("c0"),
      Drv_begin_read("c1"), Drv_read_result("c1"), Drv_end_read("c1"),
    }
  }
  // c1 reads while the WAL holds a frame of a failed commit, before any crash. A violation
  // is the witness that ErroredInvisibleBeforeCrash does not hold vacuously.
  val WitErroredOverlap = not(gh.crashed) and drv.get("c1").ph == "read"
    and gh.errored.exists(t => 1.to(MAXF).exists(f => has_frame(f) and frame(f).txn == t))
  val NotErroredOverlap = not(WitErroredOverlap)
  // A TRUNCATE checkpoint ended after it truncated and synced the WAL file. A violation is
  // the witness.
  val NotTruncateDone = not(WalHeader_checkpoint_seq > 0 and gh.acked.size() > 0
    and fs.durable.keys().forall(k => k._1 != "wal")
    and CheckpointPhase_is_NotCheckpointing(Pager_checkpoint_state.get("c1").phase))
  // A PASSIVE checkpoint backfilled frames and ended. A violation is the witness.
  val NotPassiveDone = not(WalSharedMetadata_nbackfills > 0
    and CheckpointPhase_is_NotCheckpointing(Pager_checkpoint_state.get("c1").phase))
  val NotSyncWal = not(CheckpointState_is_SyncWal(WalFile_ongoing_checkpoint.get("c1").state))
  val NotProcessing = not(CheckpointState_is_Processing(WalFile_ongoing_checkpoint.get("c1").state))
  val WitRestartAck = WalHeader_checkpoint_seq > 0 and gh.acked.size() > 0
  // A DB fsync error left pages only in the cache, and the new WAL generation is durable.
  val WitDbLost = fs_lost(fs, "db").size() > 0
  val WitDbLostNewGen = WitDbLost and fs_get(fs.durable, "wal", 0, 0) > 0
    and fs_get(fs.durable, "wal", 0, 0) == WalHeader_checkpoint_seq
  val NotDbLostNewGen = not(WitDbLostNewGen)
  // This step finds an AckedSurvivesCrash violation: RESTART calls restart_log before the DB
  // fsync, the DB fsync fails, cleanup_after_checkpoint_failure releases the guard, the next
  // writer writes the new WAL header, and a crash keeps that header. The old frames are then
  // invalid and the DB never got the backfilled pages.
  action step_restart_db_sync_err_crash =
    if (WitDbLostNewGen and not(gh.lost_acked)) Env_crash else step_restart_db_sync_err
}
