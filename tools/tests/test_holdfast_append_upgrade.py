# SPDX-License-Identifier: Apache-2.0
"""Compare every reachable [upgrade cut](fixtures/append_upgrade.hf) to independently read SQLite state."""

import sqlite3
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
from typing import cast

from tests.fixtures import append_upgrade
from tests.harness import TOOLS, Case, ensure
from toolchain import model_check, model_refinement, parser
from toolchain.jsonutil import canonical_bytes
from toolchain.parser import Json

_MODEL = TOOLS / "tests/fixtures/append_upgrade.hf"
_REQUEST = TOOLS.parent / "examples/retry_refinement.hf"
_POLL = ("RefuseMigration", "ReplayMigration", "StaleWorker", "OldPeer", "Incompatible", "Full",
         "RetryExpired", "WrongContent")
_MAPPING = model_refinement.Projection(
    ("committed=stored", "answered=received"),
    ("Execute=Apply", "Resolve=Reply", *(f"{name}=Poll" for name in _POLL)),
    ("Duplicate", "Expire", "Migrate", "RecoverMigration"), True, ("Resolve",), ("Execute",),
    ("committed=true", "answered=true"),
)
_RESULTS = {
    "Execute": "indeterminate", "Duplicate": "indeterminate", "Expire": "expired",
    "Migrate": "indeterminate", "RecoverMigration": "recovered", "ReplayMigration": "recovered",
    "RefuseMigration": "migration rolled back", "StaleWorker": "stale worker",
    "OldPeer": "compatible", "Incompatible": "unsupported peer", "Full": "full",
    "RetryExpired": "retry unavailable", "WrongContent": "conflicting content",
}


def _snapshot(path: Path) -> dict[str, int | bool]:
    with closing(sqlite3.connect(path)) as db:
        owner = db.execute("SELECT * FROM owner").fetchall()
        ensure(len(owner) == 1, "a migration lost or duplicated authority")
        version, identity, confirmed = owner[0]
        ensure(identity == (None if version == 1 else "rollout"), "migration identity changed")
        columns = [row[1] for row in db.execute("PRAGMA table_info(queue)")]
        names = ["slot", "request", "payload"]
        ensure(columns == (names if version == 1 else [*names, "priority"]), "mixed queue schema")
        queued = db.execute("SELECT * FROM queue").fetchall()
        item = (1, "first", b"A\0")
        ensure(not queued or queued == [item if version == 1 else (*item, 0)], "migration damaged queued work")
        effects = db.execute("SELECT event,request,payload FROM effects ORDER BY event").fetchall()
        ensure(all(row[1:] == item[1:] for row in effects), "different durable operation")
        retry = db.execute("SELECT request FROM retries").fetchall()
        ensure(retry in ([], [("first",)]), "unexpected retry key")
        receipts = db.execute("SELECT request,event,retries,delivered FROM receipts").fetchall()
        reconciled = db.execute("SELECT event FROM reconciled").fetchall()
        ensure(not receipts or (bool(effects) and receipts[0][:3] == ("first", 1, len(retry)) and len(receipts) == 1),
               "the original result or attempt allowance changed")
        ensure(not reconciled or (bool(effects) and not receipts and reconciled == [(1,)]), "bad reconciliation")
        return {"version": version, "confirmed": bool(confirmed), "queued": bool(queued),
                "stored": bool(effects), "writes": len(effects), "retried": bool(retry),
                "received": bool(reconciled or (receipts and receipts[0][3])),
                "expired": bool(effects and not receipts)}


def _observe(actions: tuple[str, ...], limit: int, *, duplicate: bool = False) -> bytes:
    with TemporaryDirectory() as folder:
        path = Path(folder) / "service.db"
        append_upgrade.provision(path)
        state = _snapshot(path)
        lines = [canonical_bytes({"action": None, "state": state})]
        for action in actions:
            worker = 1 if action == "StaleWorker" else state["version"]
            reply = append_upgrade.dispatch(path, action, worker)
            if action == "Resolve" and state["expired"]:
                ensure(reply == "reconciliation required" and _snapshot(path) == state,
                       "expired request automatically recovered")
                reply = append_upgrade.dispatch(path, action, worker, evidence=(1, b"A\0"))
                ensure(reply == "reconciled 1", reply)
            else:
                ensure(reply == _RESULTS.get(action, "delivered 1"), f"wrong {action} response: {reply}")
            if duplicate and action == "Duplicate":
                with closing(sqlite3.connect(path)) as db, db:
                    db.execute("INSERT INTO effects(request,payload) SELECT request,payload FROM effects")
            state = _snapshot(path)
            lines.append(canonical_bytes({"action": action, "state": state}))
        raw = b"\n".join(lines) + b"\n"
        ensure(len(raw) <= limit, "observer exceeded its byte budget")
        return raw


def _edges() -> str:
    concrete, abstract = _MODEL.read_bytes(), _REQUEST.read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, concrete, surface=True)
        request = parser.parse_source(compiled, abstract, surface=True)
    left = concrete, parsed, "AppendUpgrade"
    comparison = model_refinement.check(left, (abstract, request, "Request"), _MAPPING, replay_rocq=True)
    proof = cast("dict[str, Json]", comparison["rocq"])
    ensure(comparison["status"] == "refinement-checked" and comparison["max_consecutive_stutters"] == 4
           and comparison["concrete_trigger_states"] == 24 and proof["assumptions"] == []
           and "Comparison.transferred" in cast("list[Json]", proof["audited"]), str(comparison))
    verdict = model_check.check(*left, observer=_observe)
    ensure(verdict["status"] == "edges-checked" and verdict["states"] == 27
           and verdict["checked_edges"] == verdict["runs"] == 102, str(verdict))
    fault = model_check.check(*left, observer=lambda ops, limit: _observe(ops, limit, duplicate=True))
    ensure(fault["status"] == "mismatch" and fault["actions"] == ["Execute", "Duplicate"]
           and fault["index"] == 2, str(fault))
    return f"{verdict['checked_edges']} edges and {verdict['events']} observed SQLite operations"


def _races() -> None:
    with TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=2) as pool:
        for i in range(8):
            path = Path(folder) / f"race{i}.db"
            append_upgrade.provision(path)
            gate = Barrier(2, timeout=10)

            def run(action: str, db: Path = path, barrier: Barrier = gate) -> str:
                barrier.wait()
                return append_upgrade.dispatch(db, action, 1)

            old, upgrade = pool.submit(run, "Execute"), pool.submit(run, "Migrate")
            ensure(upgrade.result(timeout=10) == "indeterminate", "upgrade did not commit")
            outcome = old.result(timeout=10)
            ensure(outcome in {"indeterminate", "stale worker"}, "execution did not serialize")
            current = _snapshot(path)
            ensure(current["version"] == 2 and current["queued"] == (outcome == "stale worker")
                   and current["writes"] == int(outcome == "indeterminate"), str(current))
            if current["queued"]:
                ensure(append_upgrade.dispatch(path, "Execute", 2) == "indeterminate", "lost queue")
            ensure(append_upgrade.dispatch(path, "ReplayMigration", 2, migration="another") == "conflicting migration",
                   "published two migration identities")
            ensure(append_upgrade.dispatch(path, "Execute", 1) == "stale worker", "old handle retained authority")
            ensure(append_upgrade.dispatch(path, "Duplicate", 2) == "indeterminate", "lost replay identity")
            ensure(append_upgrade.dispatch(path, "Duplicate", 2) == "retry unavailable", "retry budget renewed")
            ensure(append_upgrade.dispatch(path, "Expire", 2) == "expired", "receipt did not expire")
            ensure(append_upgrade.dispatch(path, "Resolve", 2, evidence=(2, b"A\0")) == "reconciliation required",
                   "accepted another event")
            ensure(append_upgrade.dispatch(path, "Resolve", 2, evidence=(1, b"A\0")) == "reconciled 1",
                   "lost outcome at expiry")
            final = _snapshot(path)
            ensure(final["writes"] == 1 and final["received"] is True and not final["confirmed"], str(final))


def cases() -> list[Case]:
    return [
        Case("serialize ownership migration and a concurrent old worker", _races),
        Case("refine and replay SQLite migration from every reachable cut", _edges, lane="toolchain"),
    ]
