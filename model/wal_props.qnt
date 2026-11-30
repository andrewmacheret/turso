// Hand-written properties of the WAL model (wal_gen.qnt + wal_env.qnt).
// Run: quint run model/wal_props.qnt --main=wal_props --init=init --step=step --invariant=All --max-steps=30
module wal_props {
  import wal_prelude.* from "./wal_prelude"
  import wal_gen.* from "./wal_gen"
  import wal_env.* from "./wal_env"

  pure val READ_PHASES = Set("read", "wbegin", "write", "syncing", "synced", "failed",
                             "committed", "rolled")
  def readers = CONNS.filter(c => READ_PHASES.contains(drv.get(c).ph))
  def window(c: str): Set[int] =
    if (WalFile_max_frame.get(c) < WalFile_min_frame.get(c)) Set()
    else WalFile_min_frame.get(c).to(WalFile_max_frame.get(c)).filter(f => fs.wc.keys().contains(f))
  def own(c: str): Set[int] = if (drv.get(c).ph == "read") Set() else Set(drv.get(c).txn)

  // No assertion of the Rust code (turso_assert, unlock of a free lock, ...) failed.
  val CodeAssertsHold = WalGen_ok

  // A reader never sees a frame of a transaction that committed after its snapshot.
  val ReaderSeesSnapshot = readers.forall(c =>
    window(c).forall(f => drv.get(c).snap.union(own(c)).contains(fs.wc.get(f).txn)))

  // A checkpoint never backfills past the smallest active read mark: the DB file that a
  // reader also reads holds only transactions of its snapshot.
  val CkptBelowReadMarks = readers.forall(c =>
    gh.bf_upto <= WalFile_max_frame.get(c) and
    PAGES.forall(p => drv.get(c).snap.contains(fs.dc.get(p))))

  // A commit that was reported durable survives every crash. In this model sync mode is
  // FULL, so "committed and fsynced" and "reported durable" are the same set.
  val AckedSurvivesCrash = not(gh.lost_acked)

  // Rollback discards uncommitted frames: no reader sees them and no recovery brings them back.
  val RollbackDiscards = not(gh.rolled_recovered) and readers.forall(c =>
    window(c).forall(f => not(gh.rolled.union(gh.errored).contains(fs.wc.get(f).txn))))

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
  val WitCrashAfterAck = gh.acked.size() > 0 and fs.wc == fs.wd and fs.hc == fs.hd and fs.dc == fs.dd and gh.bf_upto == 0

  val All = and { CodeAssertsHold, ReaderSeesSnapshot, CkptBelowReadMarks, AckedSurvivesCrash,
                  RollbackDiscards, NoAckAfterSyncErr, RecoveryRejectsTorn }
}
