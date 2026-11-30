// Directed steps for wal_props. Each step allows a subset of the actions in wal_env.step,
// so that random simulation reaches deep scenarios. They add no behavior.
module wal_scenarios {
  import wal_prelude.* from "./wal_prelude"
  import wal_gen.* from "./wal_gen"
  import wal_env.* from "./wal_env"
  import wal_props.* from "./wal_props"

  // c0 commits, c1 runs RESTART checkpoints whose DB fsync fails, c0 commits again into the
  // new WAL generation, then the process crashes.
  action step_restart_db_sync_err = {
    nondet p = PAGES.oneOf()
    nondet b = Set(true, false).oneOf()
    any {
      Drv_begin_read("c0"), Drv_read_result("c0"), Drv_end_read("c0"), Drv_begin_write("c0"),
      Drv_write_result("c0"), Drv_append("c0", p, b), Env_complete_sync_ok("c0"),
      Drv_commit("c0"), Drv_end_write("c0"),
      Ckpt_acquire("c1", CheckpointMode_Restart), Ckpt_acquired("c1"), Ckpt_determine("c1"),
      Ckpt_backfill("c1"), Ckpt_restart("c1"), Ckpt_restart_done("c1"),
      Env_db_sync_err("c1"), Ckpt_release("c1"),
      all { WalHeader_checkpoint_seq > 0, gh.acked.size() > 0, Env_crash },
    }
  }
  val WitRestartAck = WalHeader_checkpoint_seq > 0 and gh.acked.size() > 0
}
