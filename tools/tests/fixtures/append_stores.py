# SPDX-License-Identifier: Apache-2.0
"""Separate coordinator and worker stores for the [append trial](../../../docs/language/application-profile.md#testing-recovery-across-providers)."""

import sqlite3
from contextlib import closing, contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from collections.abc import Generator

CAPACITY = 2
WINDOW = 2


@dataclass(frozen=True)
class Request:
    key: str
    content: str
    version: int = 1
    operation: str = "append"
    evidence: int = 0

    def __post_init__(self) -> None:
        if (not isinstance(self.key, str) or not 1 <= len(self.key) <= 32
                or not isinstance(self.content, str) or len(self.content.encode()) > 128
                or type(self.version) is not int or self.operation not in ("append", "query", "reconcile")
                or type(self.evidence) is not int or not 0 <= self.evidence <= 2**63 - 1
                or (self.operation == "reconcile") != (self.evidence > 0)):
            raise ValueError("invalid append request")


@dataclass(frozen=True)
class Response:
    status: str
    event: int = 0

    def __post_init__(self) -> None:
        if (not isinstance(self.status, str) or type(self.event) is not int or not 0 <= self.event <= 2**63 - 1
                or (self.event > 0) != (self.status in ("committed", "replayed", "found", "reconciled"))):
            raise ValueError("inconsistent outcome")


@contextmanager
def _transaction(path: Path) -> Generator[sqlite3.Connection]:
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        yield db


def provision(root: Path) -> None:
    with closing(sqlite3.connect(root / "Coordinator.db")) as db:
        db.executescript("""
            CREATE TABLE pending(key TEXT PRIMARY KEY, body TEXT NOT NULL);
            CREATE TABLE replies(key TEXT PRIMARY KEY, body TEXT NOT NULL, event INTEGER UNIQUE);
            CREATE TABLE watermark(attempt INTEGER NOT NULL);
            INSERT INTO watermark VALUES(0);
        """)
    with closing(sqlite3.connect(root / "Worker.db")) as db:
        db.executescript("""
            CREATE TABLE service(generation INTEGER PRIMARY KEY, migration TEXT, tick INTEGER NOT NULL);
            INSERT INTO service VALUES(1, NULL, 0);
            CREATE TABLE watermark(attempt INTEGER NOT NULL);
            INSERT INTO watermark VALUES(0);
            CREATE TABLE effects(event INTEGER PRIMARY KEY, key TEXT UNIQUE, body TEXT NOT NULL,
                                 created INTEGER NOT NULL, retries INTEGER NOT NULL);
        """)


def _admit(db: sqlite3.Connection, attempt: int) -> None:
    changed = db.execute("UPDATE watermark SET attempt=? WHERE attempt<?", (attempt, attempt))
    if changed.rowcount != 1:
        raise ValueError("stale transport attempt")


def enqueue(path: Path, request: Request, attempt: int) -> Response | None:
    if request.version not in (1, 2):
        return Response("incompatible")
    with _transaction(path) as db:
        _admit(db, attempt)
        known = db.execute("SELECT body FROM pending WHERE key=? UNION ALL SELECT body FROM replies WHERE key=?",
                           (request.key, request.key)).fetchall()
        if known:
            return None if known == [(request.content,)] else Response("conflict")
        if request.operation != "append":
            return Response("unknown")
        if db.execute("SELECT count(*) FROM pending").fetchone()[0] >= CAPACITY:
            return Response("full")
        db.execute("INSERT INTO pending VALUES(?,?)", (request.key, request.content))
        return None


def acknowledge(path: Path, request: Request, result: Response) -> None:
    if not result.event:
        return
    with _transaction(path) as db:
        prior = db.execute("SELECT body,event FROM replies WHERE key=?", (request.key,)).fetchone()
        if prior:
            if prior != (request.content, result.event):
                raise ValueError("changed durable result")
            return
        removed = db.execute("DELETE FROM pending WHERE key=? AND body=?", (request.key, request.content))
        if removed.rowcount != 1:
            raise ValueError("receipt has no matching admission")
        db.execute("INSERT INTO replies VALUES(?,?,?)", (request.key, request.content, result.event))


def execute(path: Path, generation: int, request: Request, attempt: int) -> Response:
    with _transaction(path) as db:
        current, tick = db.execute("SELECT generation,tick FROM service").fetchone()
        if generation != current:
            return Response("stale")
        _admit(db, attempt)
        prior = db.execute("SELECT event,body,created,retries FROM effects WHERE key=?", (request.key,)).fetchone()
        if not prior:
            if request.operation != "append":
                return Response("unknown")
            insert = ("INSERT INTO effects(key,body,created,retries) VALUES(?,?,?,0)" if generation == 1
                      else "INSERT INTO effects(key,body,created,retries,origin) VALUES(?,?,?,0,2)")
            cursor = db.execute(insert, (request.key, request.content, tick))
            if cursor.lastrowid is None:
                raise RuntimeError("missing append identity")
            return Response("committed", cursor.lastrowid)
        event, body, created, retries = prior
        if body != request.content:
            return Response("conflict")
        if request.operation == "reconcile":
            if request.evidence != event:
                return Response("wrong evidence")
            return Response("reconciled", event)
        if tick - created >= WINDOW:
            return Response("expired")
        if request.operation == "query":
            return Response("found", event)
        if retries:
            return Response("exhausted")
        db.execute("UPDATE effects SET retries=1 WHERE event=?", (event,))
        return Response("replayed", event)


def advance(path: Path, tick: int) -> Response:
    """Absolute service time is durable and may be redelivered after restart."""
    with _transaction(path) as db:
        if type(tick) is not int or not 0 <= tick <= 2**63 - 1:
            raise ValueError("clock out of range")
        changed = db.execute("UPDATE service SET tick=? WHERE tick<=?", (tick, tick))
        return Response("advanced" if changed.rowcount else "rollback")


def migrate(path: Path, identity: str, *, refuse: bool = False) -> Response:
    with _transaction(path) as db:
        previous = db.execute("SELECT migration FROM service").fetchone()[0]
        if previous is not None:
            return Response("recovered" if identity == previous else "different migration")
        db.execute("ALTER TABLE effects ADD COLUMN origin INTEGER NOT NULL DEFAULT 1")
        db.execute("UPDATE service SET generation=2,migration=?", (identity,))
        if refuse:
            db.rollback()
            return Response("refused")
        return Response("migrated")
