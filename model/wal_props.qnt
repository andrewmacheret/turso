// Hand-written properties of the WAL model (wal_gen.qnt + wal_env.qnt).
// Run: quint run model/wal_props.qnt --main=wal_props --init=init --step=step --invariant=All --max-steps=30
module wal_props {
  import wal_gen.* from "./wal_gen"
  import wal_env.* from "./wal_env"
  import fs.* from "./fs"

  pure val READ_PHASES = Set("read", "wbegin", "write", "committing", "commit_done", "committed",
                             "failed", "rolled")
  def readers = CONNS.filter(c => READ_PHASES.contains(drv.get(c).ph))
  def window(c: str): Set[int] =
    if (WalFile_max_frame.get(c) < WalFile_min_frame.get(c)) Set()
    else WalFile_min_frame.get(c).to(WalFile_max_frame.get(c)).filter(f => has_frame(f))
  def own(c: str): Set[int] = if (drv.get(c).ph == "read") Set() else Set(drv.get(c).txn)

  // No assertion of the Rust code (turso_assert, unlock of a free lock, ...) failed.
  val CodeAssertsHold = WalGen_ok

  // A reader never sees a frame of a transaction that committed after its snapshot.
  val ReaderSeesSnapshot = readers.forall(c =>
    window(c).forall(f => drv.get(c).snap.union(own(c)).contains(frame(f).txn)))

  // The last backfilled frame of the current WAL generation. A RESTART checkpoint starts a
  // new generation (restart_log increments checkpoint_seq), which holds no backfilled frames.
  val bf_upto_now = if (gh.bf_seq == WalHeader_checkpoint_seq) gh.bf_upto else 0

  // A checkpoint never backfills past the smallest active read mark: the DB file that a
  // reader also reads holds only transactions of its snapshot.
  val CkptBelowReadMarks = readers.forall(c =>
    bf_upto_now <= WalFile_max_frame.get(c) and
    PAGES.forall(p => drv.get(c).snap.contains(db_page(p))))

  // A commit that was reported durable survives every crash. In this model sync mode is
  // FULL, so "committed and fsynced" and "reported durable" are the same set.
  val AckedSurvivesCrash = not(gh.lost_acked)

  // Rollback discards uncommitted frames: no reader sees them and no recovery brings them back.
  val RollbackDiscards = not(gh.rolled_recovered) and readers.forall(c =>
    window(c).forall(f => not(gh.rolled.contains(frame(f).txn))))

  // Before any crash, no reader sees a frame of a transaction whose commit failed.
  val ErroredInvisibleBeforeCrash = gh.crashed or readers.forall(c =>
    window(c).forall(f => not(gh.errored.contains(frame(f).txn))))

  // A failed commit can be durable, so recovery can bring it back. It brings it back as a
  // whole: with its commit frame, and readers see it only as a committed transaction.
  val ErroredWholeAfterCrash = not(gh.errored_partial) and readers.forall(c =>
    window(c).forall(f => not(gh.errored.contains(frame(f).txn))
                          or gh.committed.contains(frame(f).txn)))

  // After an fsync error, no commit reports success while a frame of its WAL range is
  // only in the cache and marked clean.
  val NoAckAfterSyncErr = not(gh.ack_with_lost)

  // Recovery never accepts a torn frame.
  val RecoveryRejectsTorn = not(gh.torn_accepted)

  // Witnesses: a run reaches these states (use --witnesses to count the traces).
  val WitRead = CONNS.exists(c => drv.get(c).ph == "read")
  val WitWbegin = CONNS.exists(c => drv.get(c).ph == "wbegin")
  val WitWrite = CONNS.exists(c => drv.get(c).ph == "write")
  val WitAck = gh.acked.size() > 0
  val WitSyncErr = gh.errored.size() > 0
  val WitPassiveBackfill = WalSharedMetadata_nbackfills > 0
  val WitRestart = WalHeader_checkpoint_seq > 0
  val WitCrashAfterAck = gh.acked.size() > 0 and fs.cache == fs.durable and bf_upto_now == 0

  val All = and { CodeAssertsHold, ReaderSeesSnapshot, CkptBelowReadMarks, AckedSurvivesCrash,
                  RollbackDiscards, ErroredInvisibleBeforeCrash, ErroredWholeAfterCrash,
                  NoAckAfterSyncErr, RecoveryRejectsTorn }
}
