# SPDX-License-Identifier: Apache-2.0
"""Compare every reachable [upgrade cut](fixtures/append_upgrade.hf) to independently read SQLite state."""

import sqlite3
import subprocess
import sys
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
_TRANSPORT = TOOLS / "tests/fixtures/append_transport.hf"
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


def _deliver(actions: tuple[str, ...], limit: int) -> bytes:
    """Two envelope IDs share a single durable key. Each handler gets a fresh connection."""
    with TemporaryDirectory() as folder:
        path = Path(folder) / "remote.db"
        append_upgrade.provision(path)
        inbox = ["original"]
        sent, connection = 1, "open"

        def snapshot(label: str | None) -> bytes:
            saved = _snapshot(path)
            state = {"original": "original" in inbox, "copied": sent == 2, "duplicate": "copy" in inbox,
                     "stored": saved["stored"], "writes": saved["writes"], "received": saved["received"],
                     "partitioned": connection == "closed", "healed": connection == "restored"}
            return canonical_bytes({"action": label, "state": state})

        lines = [snapshot(None)]
        for action in actions:
            match action:
                case "SendAgain" | "Full":
                    if len(inbox) < 2:
                        inbox.append("copy")
                        sent += 1
                    else:
                        ensure(action == "Full", "accepted a third envelope")
                case "Disconnect":
                    connection = "closed"
                case "Heal":
                    connection = "restored"
                case "Timeout":
                    ensure(connection == "closed", "unexpected partition timeout")
                case "Recover":
                    ensure(connection != "closed", "read through a partition")
                    ensure(append_upgrade.dispatch(path, "Resolve", 1) == "delivered 1", "lost acknowledgement")
                case "First" | "LateFirst" | "Second" | "LateSecond":
                    ensure(connection != "closed", "wrote through a partition")
                    inbox.remove("original" if action.endswith("First") else "copy")
                    # The receiver does not know which envelope arrived first.
                    observed = append_upgrade.dispatch(path, "Execute", 1)
                    expected = "retry unavailable" if _snapshot(path)["received"] else "indeterminate"
                    ensure(observed == expected, "unexpected commit response")
                case _:
                    raise ValueError(f"unknown envelope operation {action}")
            lines.append(snapshot(action))
        data = b"\n".join(lines) + b"\n"
        ensure(len(data) <= limit, "transport recording exceeded the observer limit")
        return data


def _transport() -> str:
    raw = _TRANSPORT.read_bytes()
    contract = _REQUEST.read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        tree = parser.parse_source(compiled, raw, surface=True)
        specification = parser.parse_source(compiled, contract, surface=True)
    subject = raw, tree, "AppendTransport"
    mapping = model_refinement.Projection(
        ("committed=stored", "answered=received"),
        ("First=Apply", "Second=Apply", "Recover=Reply", "Full=Poll", "Timeout=Poll"),
        ("SendAgain", "Disconnect", "Heal", "LateFirst", "LateSecond"), True,
    )
    comparison = model_refinement.check(subject, (contract, specification, "Request"), mapping)
    ensure(comparison["status"] == "refinement-checked", str(comparison))
    result = model_check.check(*subject, observer=_deliver)
    ensure(result["status"] == "edges-checked", str(result))
    for fair in (("First",), ("Heal",), ("First", "Heal")):
        query = model_check.Progress("received=false", "received=true", fair)
        proof = model_check.check(*subject, progress=query, replay_rocq=len(fair) == 2)
        if len(fair) == 2:
            ensure(proof["status"] == "progress-checked"
                   and cast("dict[str, Json]", proof["rocq"])["assumptions"] == [], str(proof))
        else:
            ensure(proof["status"] == "counterexample" and model_check.trace_bytes(*subject, proof) is not None,
                   "missing a reachable counterexample to unconditional recovery")
    return f"{result['states']} delivery states, {result['checked_edges']} edges, {result['events']} events"


def _restart() -> None:
    # The committing process exits without relaying either acknowledgement.
    with TemporaryDirectory() as folder:
        path = Path(folder) / "events.db"
        append_upgrade.provision(path)
        worker = """
import sys
from pathlib import Path
from tests.fixtures.append_upgrade import dispatch
from tests.harness import ensure
db = Path(sys.argv[1])
ensure(dispatch(db, "Execute", 1) == "indeterminate", "commit failed")
ensure(dispatch(db, "Migrate", 1) == "indeterminate", "migration failed")
"""
        subprocess.run([sys.executable, "-c", worker, str(path)], cwd=TOOLS, timeout=15, check=True)
        before = _snapshot(path)
        ensure(before["version"] == 2 and before["writes"] == 1 and not before["confirmed"]
               and not before["received"], str(before))
        for action, expected in (("RecoverMigration", "recovered"), ("StaleWorker", "stale worker"),
                                 ("Duplicate", "indeterminate"), ("Resolve", "delivered 1")):
            generation = 1 if action == "StaleWorker" else 2
            ensure(append_upgrade.dispatch(path, action, generation) == expected, action)
        after = _snapshot(path)
        ensure(after["writes"] == 1 and after["received"] is True and after["confirmed"] is True, str(after))


def cases() -> list[Case]:
    return [
        Case("serialize ownership migration and a concurrent old worker", _races),
        Case("recover both durable identities after the committing process exits", _restart),
        Case("refine and replay SQLite migration from every reachable cut", _edges, lane="toolchain"),
        Case("replay both arrival orders and prove progress after a temporary partition", _transport, lane="toolchain"),
    ]
