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
    nondet b = Set(true, false).oneOf()
    any {
      Drv_begin_read("c0"), Drv_read_result("c0"), Drv_end_read("c0"), Drv_begin_write("c0"),
      Drv_write_result("c0"), Drv_append("c0", p, b), Env_complete_sync_ok("c0"),
      Drv_commit("c0"), Drv_end_write("c0"),
      Ckpt_start("c1", CheckpointMode_Restart), Ckpt_acquire("c1"), Ckpt_acquired("c1"),
      Ckpt_determine("c1"), Ckpt_backfill("c1"), Ckpt_step("c1"), Ckpt_sync_db("c1"),
      Ckpt_finalize("c1"), Ckpt_cleanup("c1"), Env_io_err("c1"),
      all { WalHeader_checkpoint_seq > 0, gh.acked.size() > 0, Env_crash },
    }
  }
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
