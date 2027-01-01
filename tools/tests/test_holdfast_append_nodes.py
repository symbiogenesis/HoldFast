# SPDX-License-Identifier: Apache-2.0
"""Compare projected roles with independent [failure and recovery rules](fixtures/append_nodes.hf)."""

import sqlite3
import time
from contextlib import closing
from dataclasses import asdict, replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.fixtures.append_nodes import Service, outcome
from tests.fixtures.append_stores import Request, Response, provision
from tests.harness import TOOLS, Case, ensure
from toolchain import model_check, parser
from toolchain.jsonutil import canonical_bytes
from toolchain.parser import Json

_FIRST = Request("A", "one\0")
_SECOND = Request("B", "two", 2)
_QUERY = replace(_FIRST, operation="query")
_EVIDENCE = replace(_FIRST, operation="reconcile", evidence=1)
_UNKNOWN = Response("indeterminate")


def _check(actual: Response, status: str, event: int = 0) -> None:
    ensure(actual == Response(status, event), f"{actual} instead of {status} {event}")


def _rows(root: Path, role: str, statement: str) -> list[tuple[object, ...]]:
    with closing(sqlite3.connect(root / f"{role}.db")) as db:
        return cast("list[tuple[object, ...]]", db.execute(statement).fetchall())


def _effects(root: Path) -> list[tuple[object, ...]]:
    return _rows(root, "Worker", "SELECT key,body,event FROM effects ORDER BY event")


def _queue(root: Path) -> list[tuple[object, ...]]:
    return _rows(root, "Coordinator", "SELECT key,body FROM pending ORDER BY key")


def _rolling() -> str:
    with TemporaryDirectory() as folder, closing(Service(Path(folder))) as service:
        root = service.root
        provision(root)
        # A partition between coordinator and worker retains two different keys.
        for request in (_FIRST, _SECOND):
            ensure(service.call(request, drop="Dispatch") == _UNKNOWN, "lost admission")
        oldest = service.frames[-1]
        full = [("A", "one\0"), ("B", "two")]
        _check(service.call(Request("C", "three")), "full")
        _check(service.call(replace(_FIRST, content="different")), "conflict")
        _check(service.call(replace(_SECOND, version=3)), "incompatible")
        ensure(_queue(root) == full and not _effects(root), "refusal changed admission")
        service.restart("Coordinator")
        # Deliver B before A. The worker exits after writing B, before its receipt arrives.
        ensure(service.call(_SECOND, drop="Receipt") == _UNKNOWN, "expected a lost receipt")
        service.restart("Worker1")
        ensure(_effects(root) == [("B", "two", 1)] and _queue(root) == full, "bad durable cut")
        started = time.perf_counter_ns()
        _check(service.tick(1), "advanced")
        _check(service.upgrade(refuse=True), "refused")
        columns = "SELECT name FROM pragma_table_info('effects') WHERE name='origin'"
        ensure(not _rows(root, "Worker", columns), "refusal published the new layout")
        _check(service.upgrade(), "migrated")
        service.restart("Worker1")
        _check(service.upgrade(), "recovered")
        _check(service.upgrade("conflict"), "different migration")
        _check(service.call(_FIRST), "stale")
        _check(service.call(_SECOND, 2), "replayed", 1)
        # The delayed earlier attempt cannot consume a fresh endpoint.
        _check(outcome(service.node("Worker", 2).send(oldest)), "rejected")
        _check(service.call(_FIRST, 2), "committed", 2)
        elapsed = time.perf_counter_ns() - started
        ensure(not _queue(root), "pending work survived both receipts")
        _check(service.tick(2), "advanced")
        _check(service.tick(0), "rollback")
        _check(service.call(_QUERY, 2), "found", 2)
        _check(service.call(replace(_SECOND, operation="query"), 2), "expired")
        _check(service.call(_EVIDENCE, 2), "wrong evidence")
        _check(service.call(replace(_SECOND, operation="reconcile", evidence=1), 2), "reconciled", 1)
        _check(service.call(Request("C", "three"), 2), "committed", 3)
        effects = [("B", "two", 1), ("A", "one\0", 2), ("C", "three", 3)]
        origins = _rows(root, "Worker", "SELECT origin,created,retries FROM effects ORDER BY event")
        ensure(origins == [(1, 0, 1), (2, 1, 0), (2, 2, 0)], str(origins))
        ensure(_effects(root) == effects
               and _rows(root, "Coordinator", "SELECT key,body,event FROM replies ORDER BY event") == effects,
               "reply mapping differs from the durable order")
        pids = {node.process.pid for node in service.nodes.values()}
        ensure(len(pids) == 4, "expected four separate live processes")
        return f"peak backlog 2, recovery through upgrade and drain {elapsed} ns"


def _cuts() -> None:
    with TemporaryDirectory() as folder, closing(Service(Path(folder))) as service:
        for i, hop in enumerate(("Submit", "Dispatch", "Receipt", "Reply")):
            root = service.root
            provision(root)
            ensure(service.call(_FIRST, drop=hop) == _UNKNOWN, "drop missed")
            ensure(len(service.frames) == i + 1, "wrong interruption boundary")
            ensure(len(_queue(root)) == int(i in (1, 2)) and len(_effects(root)) == int(i >= 2), hop)
            ensure(service.frames[-1]["request"] == asdict(_FIRST), "changed request")
            service.restart(("Client", "Coordinator", "Worker1", "Coordinator")[i])
            if i > 0:
                sender = ("Client", "Coordinator", "Worker", "Coordinator")[i]
                duplicate = service.frames[i - 1]
                _check(outcome(service.node(sender).send(duplicate)), "rejected")
            _check(service.call(_FIRST), "committed" if i < 2 else "replayed", 1)
            for receiver, frame in zip(("Coordinator", "Worker", "Coordinator", "Client"),
                                       service.frames, strict=True):
                _check(outcome(service.node(receiver).send(frame)), "rejected")
            ensure(not _queue(root) and _effects(root) == [("A", "one\0", 1)], "lost or duplicated append")
            _clear(root)


def _clear(root: Path) -> None:
    for role in ("Coordinator", "Worker"):
        (root / f"{role}.db").unlink()


def _snapshot(root: Path, answered: bool) -> dict[str, int | bool]:
    pending = _queue(root)
    replies = _rows(root, "Coordinator", "SELECT key,body,event FROM replies")
    effects = _effects(root)
    ensure((pending, replies) in (([("A", "one\0")], []), ([], [("A", "one\0", 1)])),
           "coordinator lost or changed the admission")
    ensure(not replies or replies == effects, "coordinator fabricated a receipt")
    ensure(not effects or effects == [("A", "one\0", 1)], "changed durable operation")
    records = _rows(root, "Worker", "SELECT retries,created FROM effects")
    ensure(not records or records in ([(0, 0)], [(1, 0)]), "replay budget changed")
    (version, name, clock), = _rows(root, "Worker", "SELECT * FROM service")
    ensure((version, name) in ((1, None), (2, "rollout")), "wrong migration")
    return {"writes": len(effects), "upgraded": version == 2, "age": cast("int", clock),
            "answered": answered, "ack": bool(replies), "retried": records == [(1, 0)]}


def _observe(service: Service, actions: tuple[str, ...], limit: int, *, reset_clock: bool = False) -> bytes:
    root = service.root
    provision(root)
    ensure(service.call(_FIRST, drop="Dispatch") == _UNKNOWN, "missing initial queue")
    state = _snapshot(root, False)
    log = [canonical_bytes({"action": None, "state": state})]
    for action in actions:
        answered = False
        generation = 2 if state["upgraded"] else 1
        age = state["age"]
        match action:
            case "Commit" | "Retry":
                ensure(service.call(_FIRST, generation, drop="Receipt") == _UNKNOWN, "expected lost receipt")
                expected = "committed" if action == "Commit" else "replayed"
                ensure(service.frames[-1]["result"] == {"status": expected, "event": 1}, action)
            case "Collect":
                ensure(service.call(_QUERY, generation, drop="Reply") == _UNKNOWN, "expected lost reply")
            case "Resolve":
                if age == 2:
                    reply = service.call(_EVIDENCE, generation)
                    _check(reply, "reconciled", 1)
                else:
                    reply = service.call(_QUERY, generation)
                    _check(reply, "found", 1)
                answered = reply.event == 1
            case "Tick":
                _check(service.tick(age + 1), "advanced")
            case "Migrate":
                _check(service.upgrade(), "migrated")
                if reset_clock:
                    with closing(sqlite3.connect(root / "Worker.db")) as db, db:
                        db.execute("UPDATE service SET tick=0")
            case "Wait":
                ensure(service.call(_QUERY, generation, drop="Dispatch") == _UNKNOWN, "unexpected delivery")
            case "Stale":
                _check(service.call(_FIRST), "stale")
            case "Expired" | "Exhausted":
                _check(service.call(_FIRST, generation), action.lower())
            case _:
                raise ValueError(action)
        state = _snapshot(root, answered)
        log.append(canonical_bytes({"action": action, "state": state}))
    _clear(root)
    raw = b"\n".join(log) + b"\n"
    ensure(len(raw) <= limit, "observation exceeded limit")
    return raw


def _edges() -> str:
    raw = (TOOLS / "tests/fixtures/append_nodes.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as build:
        tree = parser.parse_source(build, raw, surface=True)
    model = raw, tree, "AppendNodes"
    for fair in (("Commit",), ("Resolve",), ("Commit", "Resolve")):
        query = model_check.Progress("answered=false", "answered=true", fair)
        proof = model_check.check(*model, progress=query, replay_rocq=len(fair) == 2)
        if len(fair) == 2:
            ensure(proof["status"] == "progress-checked"
                   and cast("dict[str, Json]", proof["rocq"])["assumptions"] == [], str(proof))
        else:
            ensure(proof["status"] == "counterexample" and model_check.trace_bytes(*model, proof) is not None,
                   "expected starvation without both fairness assumptions")
    with TemporaryDirectory() as folder, closing(Service(Path(folder))) as service:
        verdict = model_check.check(*model, observer=lambda ops, limit: _observe(service, ops, limit),
                                    replay_rocq=True)
        ensure(verdict["status"] == "edges-checked" and verdict["states"] == 38
               and verdict["checked_edges"] == verdict["runs"] == 126, str(verdict))
        replay = cast("dict[str, Json]", verdict["rocq"])
        ensure(replay["assumptions"] == [] and replay["statements"] == ["Decision.observations"], str(replay))
        fault = model_check.check(*model, observer=lambda ops, limit: _observe(service, ops, limit, reset_clock=True))
        ensure(fault["status"] == "mismatch" and fault["actions"] == ["Commit", "Tick", "Migrate"]
               and fault["index"] == 3, str(fault))
        return f"{verdict['checked_edges']} edges, {verdict['events']} observed operations"


def cases() -> list[Case]:
    return [
        Case("recover after the sender exits at each message boundary", _cuts),
        Case("drain two keys across a rolling migration and receipt expiry", _rolling),
        Case("compare every role recovery edge with durable state and prove fair progress", _edges, lane="toolchain"),
    ]
