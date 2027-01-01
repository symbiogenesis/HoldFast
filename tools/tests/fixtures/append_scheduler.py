# SPDX-License-Identifier: Apache-2.0
"""Recover unfinished [append requests](append_stores.py) without spending the worker retry."""

import sqlite3
from contextlib import closing
from dataclasses import asdict, dataclass
from typing import TYPE_CHECKING

from tests.fixtures.append_network import CRASH
from tests.fixtures.append_nodes import Frame, fields, outcome
from tests.fixtures.append_stores import CAPACITY, Request, Response
from toolchain.session_relay import Hop

if TYPE_CHECKING:
    from pathlib import Path

    from tests.fixtures.append_network import Address


def provision_scheduler(path: Path) -> None:
    with closing(sqlite3.connect(path)) as db:
        db.executescript("""
            CREATE TABLE sequence(number INTEGER NOT NULL);
            INSERT INTO sequence VALUES(0);
            CREATE TABLE jobs(
                key TEXT PRIMARY KEY, body TEXT NOT NULL, version INTEGER NOT NULL,
                position INTEGER UNIQUE NOT NULL, phase TEXT NOT NULL,
                evidence INTEGER NOT NULL DEFAULT 0, event INTEGER UNIQUE
            );
        """)


class SequenceExhaustedError(Exception):
    """The scheduler must stop issuing attempts without losing any prior results."""


def _next(db: sqlite3.Connection) -> int:
    updated = db.execute("""
        UPDATE sequence SET number=number+1 WHERE number<9223372036854775807 RETURNING number
    """).fetchone()
    if not updated or type(updated[0]) is not int:
        raise SequenceExhaustedError
    return updated[0]


def _offer(db: sqlite3.Connection, request: Request) -> Response:
    if request.version not in (1, 2):
        return Response("incompatible")
    entry = db.execute("SELECT body,version,phase,event FROM jobs WHERE key=?", (request.key,)).fetchone()
    if entry:
        body, version, phase, event = entry
        if (request.content, request.version) != (body, version):
            return Response("conflict")
        if event:
            return Response("found", event)
        if request.operation == "reconcile":
            if phase != "expired":
                return Response("premature")
            db.execute("UPDATE jobs SET phase='reconcile',evidence=? WHERE key=?", (request.evidence, request.key))
            return Response("submitted")
        return Response("pending")
    if request.operation != "append":
        return Response("unknown")
    if db.execute("SELECT count(*) FROM jobs WHERE event IS NULL").fetchone()[0] >= CAPACITY:
        return Response("full")
    db.execute("INSERT INTO jobs(key,body,version,position,phase) VALUES(?,?,?,?,'append')",
               (request.key, request.content, request.version, _next(db)))
    return Response("submitted")


def _claim(db: sqlite3.Connection) -> tuple[int, Request] | None:
    job = db.execute("""
        SELECT key,body,version,phase,evidence FROM jobs
        WHERE event IS NULL AND phase!='expired' ORDER BY position LIMIT 1
    """).fetchone()
    if not job:
        return None
    request = Request(*job)
    attempt = _next(db)
    # Rotate before sending. After an interrupted append, only a negative query permits another append.
    phase = "query" if request.operation == "append" else request.operation
    db.execute("UPDATE jobs SET position=?,phase=? WHERE key=?", (attempt, phase, request.key))
    return attempt, request


def _record(db: sqlite3.Connection, request: Request, reply: Response) -> None:
    if reply.event:
        db.execute("UPDATE jobs SET phase='done',event=? WHERE key=?", (reply.event, request.key))
    elif reply.status in ("expired", "wrong evidence"):
        db.execute("UPDATE jobs SET phase='expired',evidence=0 WHERE key=?", (request.key,))
    elif reply.status == "unknown" and request.operation == "query":
        db.execute("UPDATE jobs SET phase='append' WHERE key=?", (request.key,))


def _cut(selected: str, boundary: str) -> None:
    if selected == boundary:
        raise SystemExit(CRASH)


@dataclass
class Scheduler:
    """One writer to a durable queue. Each activation visits at most two slots."""

    path: Path
    peers: dict[str, Address]

    def _call(self, request: Request, attempt: int, generation: int, crash: str) -> Response:
        frame: Frame = {"attempt": attempt, "request": asdict(request)}
        peer = "Client"
        for _ in range(5):
            frame = self.peers[peer].send(frame)
            if "done" in frame:
                _cut(crash, "Done")
                return outcome(frame)
            hop = Hop(**fields(frame["hop"]))
            _cut(crash, hop.payload)
            peer = f"Worker{generation}" if hop.receiver == "Worker" else hop.receiver
        raise RuntimeError("unexpected relay length")

    def _visit(self, generation: int, crash: str) -> Frame | None:
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("BEGIN IMMEDIATE")
            claim = _claim(db)
        if not claim:
            return None
        attempt, request = claim
        _cut(crash, "Reserved")
        try:
            reply = self._call(request, attempt, generation, crash)
        except (ConnectionError, TimeoutError):
            reply = Response("indeterminate")
        with closing(sqlite3.connect(self.path)) as db, db:
            _record(db, request, reply)
        _cut(crash, "Saved")
        return {"key": request.key, "attempt": attempt, "operation": request.operation, "done": asdict(reply)}

    def dispatch(self, data: Frame) -> Frame:
        match data:
            case {"offer": raw}:
                try:
                    with closing(sqlite3.connect(self.path)) as db, db:
                        db.execute("BEGIN IMMEDIATE")
                        return {"done": asdict(_offer(db, Request(**fields(raw))))}
                except SequenceExhaustedError:
                    return {"done": asdict(Response("exhausted"))}
            case {"turns": turns, "generation": generation, "crash": str(crash)} if (
                type(turns) is int and 1 <= turns <= CAPACITY
                and type(generation) is int and generation in (1, 2)
            ):
                visits: list[Frame] = []
                for _ in range(turns):
                    try:
                        visit = self._visit(generation, crash)
                    except SequenceExhaustedError:
                        return {"visits": visits, "done": asdict(Response("exhausted"))}
                    if visit is None:
                        break
                    visits.append(visit)
                return {"visits": visits}
            case _:
                raise ValueError("invalid scheduler command")
