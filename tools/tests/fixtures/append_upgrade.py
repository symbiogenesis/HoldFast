# SPDX-License-Identifier: Apache-2.0
"""Single-slot SQLite trial of [consuming migration](../../../docs/extensions/quotients-relational-sessions.md#consuming-state-migration)."""

import sqlite3
from contextlib import closing
from pathlib import Path


class RefusalError(Exception):
    """A rejected change rolls back the entire transaction."""


def provision(path: Path) -> None:
    with closing(sqlite3.connect(path)) as db:
        db.executescript("""
            CREATE TABLE owner(generation INTEGER PRIMARY KEY, migration TEXT, confirmed INTEGER NOT NULL);
            INSERT INTO owner VALUES (1, NULL, 0);
            CREATE TABLE queue(slot INTEGER PRIMARY KEY CHECK (slot=1), request TEXT UNIQUE, payload BLOB);
            INSERT INTO queue VALUES (1, 'first', x'4100');
            CREATE TABLE effects(event INTEGER PRIMARY KEY, request TEXT NOT NULL, payload BLOB NOT NULL);
            CREATE TABLE reconciled(event INTEGER PRIMARY KEY REFERENCES effects(event));
            CREATE TABLE retries(request TEXT PRIMARY KEY);
            CREATE TABLE receipts(request TEXT PRIMARY KEY, event INTEGER UNIQUE REFERENCES effects(event),
                                  retries INTEGER NOT NULL, delivered INTEGER NOT NULL);
        """)


def _migrate(db: sqlite3.Connection, name: str, refuse: bool) -> str:
    generation, previous = db.execute("SELECT generation, migration FROM owner").fetchone()
    if previous is not None:
        if previous != name:
            raise RefusalError("conflicting migration")
        db.execute("UPDATE owner SET confirmed=1")
        return "recovered"
    if generation != 1:
        raise RefusalError("wrong schema")
    db.execute("ALTER TABLE queue ADD COLUMN priority INTEGER NOT NULL DEFAULT 0")
    db.execute("UPDATE owner SET generation=2, migration=?", (name,))
    if refuse:
        raise RefusalError("migration rolled back")
    return "indeterminate"


def _execute(db: sqlite3.Connection, generation: int, contents: bytes) -> str:
    if db.execute("SELECT generation FROM owner").fetchone() != (generation,):
        raise RefusalError("stale worker")
    prior = db.execute("SELECT event, payload FROM effects WHERE request='first'").fetchone()
    if prior is not None:
        if prior[1] != contents:
            raise RefusalError("conflicting content")
        # Count a retry only while the replay receipt is live.
        changed = db.execute("UPDATE receipts SET retries=1 WHERE request='first' AND retries=0 AND delivered=0")
        if not changed.rowcount:
            raise RefusalError("retry unavailable")
        db.execute("INSERT INTO retries VALUES ('first')")
        return "indeterminate"
    query = ("SELECT request, payload FROM queue ORDER BY slot" if generation == 1 else
             "SELECT request, payload FROM queue ORDER BY priority, slot")
    pending = db.execute(query).fetchone()
    if pending != ("first", contents):
        raise RefusalError("no matching work")
    event = db.execute("INSERT INTO effects(request, payload) VALUES (?,?)", pending).lastrowid
    db.execute("INSERT INTO receipts VALUES ('first',?,0,0)", (event,))
    db.execute("DELETE FROM queue WHERE slot=1")
    return "indeterminate"


def dispatch(path: Path, action: str, generation: int, *, migration: str = "rollout",
             evidence: tuple[int, bytes] | None = None) -> str:
    """Open a fresh connection for every delivery, including after a lost acknowledgement."""
    try:
        with closing(sqlite3.connect(path)) as db, db:
            db.execute("PRAGMA foreign_keys=ON")
            db.execute("BEGIN IMMEDIATE")
            match action:
                case "Migrate" | "RefuseMigration" | "RecoverMigration" | "ReplayMigration":
                    return _migrate(db, migration, action == "RefuseMigration")
                case "Execute" | "Duplicate" | "StaleWorker" | "WrongContent" | "RetryExpired":
                    return _execute(db, generation, b"other" if action == "WrongContent" else b"A\0")
                case "Full":
                    try:
                        db.execute("INSERT INTO queue(slot,request,payload) VALUES (1,'second',x'42')")
                    except sqlite3.IntegrityError as exc:
                        raise RefusalError("full") from exc
                    return "accepted"
                case "Incompatible" | "OldPeer":
                    peer = 1 if action == "OldPeer" else 3
                    if not 1 <= peer <= db.execute("SELECT generation FROM owner").fetchone()[0]:
                        return "unsupported peer"
                    return "compatible"
                case "Expire":
                    if not db.execute("DELETE FROM receipts WHERE request='first' AND delivered=0").rowcount:
                        return "no pending receipt"
                    return "expired"
                case "Resolve":
                    receipt = db.execute("SELECT event FROM receipts WHERE request='first'").fetchone()
                    if receipt:
                        db.execute("UPDATE receipts SET delivered=1 WHERE request='first'")
                        return f"delivered {receipt[0]}"
                    effect = db.execute("SELECT event,payload FROM effects WHERE request='first'").fetchone()
                    if evidence is None or evidence != effect:
                        return "reconciliation required"
                    db.execute("INSERT OR IGNORE INTO reconciled VALUES (?)", (evidence[0],))
                    return f"reconciled {evidence[0]}"
                case _:
                    raise ValueError(f"unexpected operation {action}")
    except RefusalError as exc:
        return str(exc)
