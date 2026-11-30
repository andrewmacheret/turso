//! A RESTART checkpoint resets the WAL (`restart_log`, inside `wal.checkpoint()`)
//! before it fsyncs the database file (`CheckpointPhase::SyncDbFile` in the pager).
//! When that fsync fails, the backfilled pages never reach stable storage
//! (fsyncgate), but the WAL is already reset and the checkpoint guard is
//! released. The next writer then writes a new WAL header, which makes the old
//! frames invalid. After a power loss, the committed rows are in neither file.
//!
//! The Quint model in `model/wal_scenarios.qnt` (`step_restart_db_sync_err_crash`)
//! found this scenario.

use std::sync::Arc;

use turso_core::{ConnectOpts, Database, DatabaseOpts, OpenFlags, SessionRole};
use turso_sqlite::SqliteDialect;

use crate::unreliable_io::UnreliableIo;

fn query_rows(conn: &Arc<turso_core::Connection>, sql: &str) -> anyhow::Result<Vec<String>> {
    let mut stmt = conn.prepare(sql)?;
    let mut rows = Vec::new();
    stmt.run_with_row_callback(|row| {
        let values: Vec<String> = row.get_values().map(|value| format!("{value}")).collect();
        rows.push(values.join("|"));
        Ok(())
    })?;
    Ok(rows)
}

/// Commits two rows, runs a RESTART checkpoint, commits a third row, loses
/// power, and returns the rows that recovery sees.
fn run_restart_scenario(db_path: &str, fail_db_sync: bool) -> anyhow::Result<Vec<String>> {
    let io = Arc::new(UnreliableIo::new());
    let db = Database::open_file_with_flags(
        io.clone(),
        db_path,
        OpenFlags::default(),
        DatabaseOpts::new(),
        None,
        Arc::new(SqliteDialect),
    )?;
    let conn = db.connect(ConnectOpts::new(SessionRole::Superuser))?;
    conn.execute("PRAGMA synchronous=FULL")?;
    conn.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT)")?;
    conn.execute("INSERT INTO t VALUES(1, 'a')")?;
    conn.execute("INSERT INTO t VALUES(2, 'b')")?;
    let wal_path = format!("{db_path}-wal");
    assert!(
        !io.has_unsynced_writes(&wal_path),
        "synchronous=FULL commits must be durable when COMMIT returns"
    );

    if fail_db_sync {
        io.fail_next_sync(db_path);
    }
    let checkpoint = conn.execute("PRAGMA wal_checkpoint(RESTART)");
    assert_eq!(
        checkpoint.is_err(),
        fail_db_sync,
        "only the injected DB fsync error fails the checkpoint: {checkpoint:?}"
    );

    conn.execute("INSERT INTO t VALUES(3, 'c')")?;

    let (_dir, recovered) = io.crash_now_and_recover(db_path)?;
    Ok(query_rows(&recovered, "SELECT id FROM t ORDER BY id")
        .unwrap_or_else(|err| vec![format!("error: {err}")]))
}

#[test]
fn restart_checkpoint_then_crash_keeps_acked_rows() -> anyhow::Result<()> {
    let rows = run_restart_scenario("checkpoint-restart-control.db", false)?;
    assert_eq!(rows, vec!["1", "2", "3"]);
    Ok(())
}

#[test]
#[ignore = "known bug: a RESTART checkpoint resets the WAL before the DB fsync; see the module doc"]
fn restart_checkpoint_db_fsync_error_keeps_acked_rows() -> anyhow::Result<()> {
    let rows = run_restart_scenario("checkpoint-restart-db-fsync-error.db", true)?;
    assert_eq!(rows, vec!["1", "2", "3"]);
    Ok(())
}
