# SPDX-License-Identifier: Apache-2.0
"""Check [independent scheduling](fixtures/append_scheduler.py) against all three durable stores."""

import sqlite3
import time
from contextlib import ExitStack, closing
from dataclasses import asdict, replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.fixtures.append_network import CRASH, Peer
from tests.fixtures.append_nodes import Frame, Role, outcome
from tests.fixtures.append_relay import APPEND
from tests.fixtures.append_scheduler import Scheduler, provision_scheduler
from tests.fixtures.append_stores import Request, Response, provision
from tests.harness import TOOLS, Case, ensure, raises
from toolchain import model_check, parser
from toolchain.jsonutil import canonical_bytes
from toolchain.parser import Json
from toolchain.session_relay import compile_relay

_FIRST = Request("A", "one\0")
_SECOND = Request("B", "two", version=2)
_THIRD = Request("C", "three")


class Cluster:
    def __init__(self, root: Path, stack: ExitStack) -> None:
        self.root = root
        self.path = root / "Scheduler.db"
        provision(root)
        provision_scheduler(self.path)
        programs = compile_relay(APPEND)
        self.peers: dict[str, Peer] = {}
        for name, generation in (("Client", 1), ("Coordinator", 1), ("Worker", 1), ("Worker", 2)):
            label = f"Worker{generation}" if name == "Worker" else name
            role = Role(name, generation, root / f"{name}.db", programs[name])
            self.peers[label] = stack.enter_context(closing(Peer(role)))
        self.scheduler = self.start()
        stack.callback(self.close)

    def start(self) -> Peer:
        return Peer(Scheduler(self.path, {name: peer.address for name, peer in self.peers.items()}))

    def close(self) -> None:
        self.scheduler.close()

    def reset(self) -> None:
        # Keep transport identity increasing so no old endpoint can accept a delayed attempt.
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("DELETE FROM jobs")
        for name in ("Coordinator", "Worker"):
            (self.root / f"{name}.db").unlink()
        provision(self.root)

    def offer(self, request: Request) -> Response:
        return outcome(self.scheduler.address.send({"offer": asdict(request)}))

    def activate(self, turns: int = 1, generation: int = 1, crash: str = "") -> list[Frame]:
        result = self.scheduler.address.send({"turns": turns, "generation": generation, "crash": crash})
        return cast("list[Frame]", result["visits"])

    def restart(self, crash: str = "") -> None:
        if crash:
            with raises(ConnectionError):
                self.activate(crash=crash)
        self.scheduler.close(CRASH if crash else 0)
        self.scheduler = self.start()

    def visit(self, key: str, operation: str, response: Response, generation: int = 1) -> None:
        visit, = self.activate(generation=generation)
        ensure((visit["key"], visit["operation"], outcome(visit)) == (key, operation, response), str(visit))

    def isolate(self, block: bool) -> None:
        for label in ("Worker1", "Worker2"):
            result = self.peers[label].address.send({"isolate": block})
            ensure(result == {"isolated": block}, str(result))

    def drop(self, role: str, hop: str) -> None:
        ensure(self.peers[role].address.send({"lose": hop}) == {"armed": hop}, hop)

    def control(self, command: Frame, status: str) -> None:
        reply = self.peers["Worker1"].address.send(command)
        ensure(outcome(reply) == Response(status), str(reply))

    def rows(self, role: str, sql: str) -> list[tuple[object, ...]]:
        with closing(sqlite3.connect(self.root / f"{role}.db")) as db:
            return cast("list[tuple[object, ...]]", db.execute(sql).fetchall())


def _cuts() -> None:
    with TemporaryDirectory() as folder, ExitStack() as stack:
        service = Cluster(Path(folder), stack)
        for number, boundary in enumerate(("Reserved", "Submit", "Dispatch", "Receipt", "Reply", "Done", "Saved"), 1):
            request = replace(_FIRST, key=boundary)
            ensure(service.offer(request) == Response("submitted"), boundary)
            service.restart(boundary)
            ensure(service.rows("Worker", "SELECT count(*) FROM effects") == [(number - int(number < 4),)], boundary)
            ensure(service.rows("Coordinator", "SELECT key FROM pending") ==
                   ([(boundary,)] if boundary in ("Dispatch", "Receipt") else []), boundary)
            if number < 4:
                service.visit(boundary, "query", Response("unknown"))
                service.visit(boundary, "append", Response("committed", number))
            elif boundary != "Saved":
                service.visit(boundary, "query", Response("found", number))
            ensure(service.offer(request) == Response("found", number) and not service.activate(), boundary)
        ensure(service.rows("Worker", "SELECT count(*),sum(retries) FROM effects") == [(7, 0)], "used a retry")
        ensure(service.rows("Coordinator", "SELECT count(*) FROM replies") == [(7,)], "missing acknowledgement")


def _rolling() -> str:
    with TemporaryDirectory() as folder, ExitStack() as stack:
        service = Cluster(Path(folder), stack)
        service.isolate(True)
        for request in (_FIRST, _SECOND):
            ensure(service.offer(request) == Response("submitted"), "admission failed")
        ensure(service.offer(_FIRST) == Response("pending"), "duplicate enqueued")
        ensure(service.offer(replace(_FIRST, content="wrong")) == Response("conflict"), "key rebound")
        ensure(service.offer(replace(_THIRD, version=3)) == Response("incompatible"), "unknown version")
        ensure(service.offer(_THIRD) == Response("full"), "queue overflow")
        disconnected = service.activate(turns=2)
        ensure([(visit["key"], outcome(visit)) for visit in disconnected] ==
               [(key, Response("indeterminate")) for key in ("A", "B")], str(disconnected))
        ensure(service.rows("Coordinator", "SELECT key FROM pending ORDER BY key") == [("A",), ("B",)]
               and not service.rows("Worker", "SELECT * FROM effects"), "partition lost work")
        # A's interrupted rotation leaves B at the front of the recovered queue.
        service.restart("Dispatch")
        service.isolate(False)
        started = time.perf_counter_ns()
        service.visit("B", "query", Response("unknown"))
        service.visit("A", "query", Response("unknown"))
        service.drop("Worker1", "Dispatch")
        service.visit("B", "append", Response("indeterminate"))
        service.restart()
        service.control({"upgrade": "rollout", "refuse": False}, "migrated")
        service.visit("A", "append", Response("stale"))
        service.control({"clock": 2}, "advanced")
        service.visit("B", "query", Response("expired"), 2)
        service.visit("A", "query", Response("unknown"), 2)
        service.visit("A", "append", Response("committed", 2), 2)
        ensure(not service.activate(generation=2), "expired job was automatically retried")
        ensure(service.offer(_THIRD) == Response("submitted"), "completed slot stayed occupied")
        service.visit("C", "append", Response("committed", 3), 2)
        for event, reply in ((2, Response("wrong evidence")), (1, Response("reconciled", 1))):
            evidence = replace(_SECOND, operation="reconcile", evidence=event)
            ensure(service.offer(evidence) == Response("submitted"), "reconciliation missing")
            service.restart()
            service.visit("B", "reconcile", reply, 2)
        elapsed = time.perf_counter_ns() - started
        records = [("B", "two", 1), ("A", "one\0", 2), ("C", "three", 3)]
        ensure(service.rows("Worker", "SELECT key,body,event FROM effects ORDER BY event") == records, "effects")
        ensure(service.rows("Coordinator", "SELECT key,body,event FROM replies ORDER BY event") == records, "replies")
        ensure(service.rows("Scheduler", "SELECT key,body,event FROM jobs ORDER BY event") == records, "results")
        ensure(service.rows("Worker", "SELECT origin,created,retries FROM effects ORDER BY event") ==
               [(1, 0, 0), (2, 2, 0), (2, 2, 0)], "corrupt event history")
        ensure(not service.activate(generation=2), "pending after recovery")
        return f"backlog 2, recovery including upgrade, three restarts and two evidence inputs {elapsed} ns"


def _limits() -> None:
    with TemporaryDirectory() as folder, ExitStack() as stack:
        service = Cluster(Path(folder), stack)
        channel = service.scheduler.address
        with raises(ValueError):
            channel.send({"offer": "x" * 4096})
        for turns in (0, True, 3):
            ensure(outcome(channel.send({"turns": turns, "generation": 1, "crash": ""})) ==
                   Response("rejected"), "accepted invalid rotation budget")
        for request in (_FIRST, _SECOND):
            ensure(service.offer(request) == Response("submitted"), "missing admission")
        last = 2**63 - 1
        with closing(sqlite3.connect(service.path)) as db, db:
            db.execute("UPDATE sequence SET number=?", (last - 1,))
        command: Frame = {"turns": 2, "generation": 1, "crash": ""}
        result = channel.send(command)
        ensure(outcome(result) == Response("exhausted") and result["visits"] == [
            {"key": "A", "attempt": last, "operation": "append", "done": asdict(Response("committed", 1))}
        ], "exhaustion lost a completed prefix")
        service.restart()
        ensure(service.offer(_THIRD) == Response("exhausted"), "issued an identity after restart")
        ensure(service.scheduler.address.send(command) == {"visits": [], "done": asdict(Response("exhausted"))},
               "terminal counter wrapped")
        ensure(service.rows("Scheduler", "SELECT key,position,phase,event FROM jobs ORDER BY key") ==
               [("A", last, "done", 1), ("B", 2, "append", None)], "changed an unserved slot")
        for role in ("Worker", "Coordinator"):
            ensure(service.rows(role, "SELECT attempt FROM watermark") == [(last,)], "wrong attempt watermark")


def _snapshot(service: Cluster, online: bool) -> dict[str, int | bool]:
    jobs = service.rows("Scheduler", "SELECT key,body,phase,event FROM jobs")
    pending = service.rows("Coordinator", "SELECT key,body FROM pending")
    receipts = service.rows("Coordinator", "SELECT key,body,event FROM replies")
    effects = service.rows("Worker", "SELECT key,body,event,retries FROM effects")
    identity = (_FIRST.key, _FIRST.content)
    ensure(pending in ([], [identity]), "unexpected admission")
    ensure(receipts in ([], [(*identity, 1)]), "wrong receipt")
    ensure(effects in ([], [(*identity, 1, 0)]), "wrong effect or unnecessary retry")
    ensure(jobs in ([(*identity, "append", None)], [(*identity, "query", None)], [(*identity, "done", 1)]),
           "lost queue or substituted result")
    (version, name, tick), = service.rows("Worker", "SELECT * FROM service")
    ensure((version, name, tick) in ((1, None, 0), (2, "rollout", 0)), "migration changed the clock")
    return {"online": online, "upgraded": version == 2, "pending": bool(pending), "writes": len(effects),
            "ack": bool(receipts), "lookup": jobs[0][2] == "query", "answered": jobs[0][3] == 1}


def _observe(service: Cluster, actions: tuple[str, ...], limit: int, *, forget: bool = False) -> bytes:
    service.reset()
    service.isolate(True)
    online = False
    ensure(service.offer(_FIRST) == Response("submitted"), "lost initial job")
    state = _snapshot(service, online)
    lines = [canonical_bytes({"action": None, "state": state})]
    for action in actions:
        generation = 2 if state["upgraded"] else 1
        match action:
            case "Heal":
                service.isolate(False)
                online = True
            case "Upgrade":
                service.control({"upgrade": "rollout", "refuse": False}, "migrated")
            case "Visit" | "LoseReceipt" | "LoseReply":
                if action == "LoseReceipt":
                    service.drop(f"Worker{generation}", "Dispatch")
                if action == "LoseReply":
                    service.drop("Coordinator", "Receipt")
                op = "query" if state["lookup"] else "append"
                if not online or action != "Visit":
                    expected = Response("indeterminate")
                elif op == "query":
                    expected = Response("found", 1) if state["writes"] else Response("unknown")
                else:
                    expected = Response("committed", 1)
                service.visit("A", op, expected, generation)
                if action == "LoseReply":
                    service.restart()
                if forget and action == "LoseReceipt":
                    with closing(sqlite3.connect(service.path)) as db, db:
                        db.execute("UPDATE jobs SET phase='append'")
            case "Wait":
                pass
            case _:
                raise ValueError(action)
        state = _snapshot(service, online)
        lines.append(canonical_bytes({"action": action, "state": state}))
    raw = b"\n".join(lines) + b"\n"
    ensure(len(raw) <= limit, "observer output exceeded bound")
    return raw


def _edges() -> str:
    raw = (TOOLS / "tests/fixtures/append_scheduler.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as build:
        tree = parser.parse_source(build, raw, surface=True)
    model = raw, tree, "AppendScheduler"
    for fair in (("Heal",), ("Visit",), ("Heal", "Visit")):
        claim = model_check.Progress("answered=false", "answered=true", fair)
        proof = model_check.check(*model, progress=claim, replay_rocq=len(fair) == 2)
        if len(fair) == 2:
            ensure(proof["status"] == "progress-checked"
                   and cast("dict[str, Json]", proof["rocq"])["assumptions"] == [], str(proof))
        else:
            ensure(proof["status"] == "counterexample" and model_check.trace_bytes(*model, proof) is not None,
                   "unfair network unexpectedly made progress")
    with TemporaryDirectory() as folder, ExitStack() as stack:
        service = Cluster(Path(folder), stack)
        result = model_check.check(*model, observer=lambda ops, limit: _observe(service, ops, limit),
                                   replay_rocq=True)
        ensure(result["status"] == "edges-checked" and result["states"] == 16
               and result["checked_edges"] == result["runs"] == 55 and result["events"] == 168, str(result))
        replay = cast("dict[str, Json]", result["rocq"])
        ensure(replay["assumptions"] == [] and replay["statements"] == ["Decision.observations"], str(replay))
        fault = model_check.check(*model, observer=lambda ops, limit: _observe(service, ops, limit, forget=True))
        ensure(fault["status"] == "mismatch" and fault["actions"] == ["Heal", "LoseReceipt"]
               and fault["index"] == 2, str(fault))
        return f"{result['states']} states, {result['checked_edges']} edges, {result['events']} operations"


def _rotation_state(service: Cluster) -> dict[str, int | bool]:
    jobs = service.rows("Scheduler", "SELECT key,body,phase,evidence,event,position FROM jobs ORDER BY key")
    ensure([row[:2] for row in jobs] == [("A", "one\0"), ("B", "two")], "lost or changed a queued request")
    first, second = jobs
    phases: dict[tuple[object, ...], int] = {
        ("query", 0, None): 0, ("expired", 0, None): 1, ("reconcile", 2, None): 2,
        ("reconcile", 1, None): 3, ("done", 1, 1): 4,
    }
    phase = phases[first[2:5]]
    ensure(second[2:5] in (("query", 0, None), ("done", 0, 2)), "wrong outcome for the younger request")
    expected = [(r[0], r[1], r[4]) for r in jobs if r[4] is not None]
    ensure(service.rows("Coordinator", "SELECT key,body,event FROM replies ORDER BY key") == expected,
           "coordinator and scheduler disagree about acknowledgements")
    ensure(service.rows("Worker", "SELECT key,body,event,created,retries FROM effects ORDER BY event") ==
           [("A", "one\0", 1, 0, 0), ("B", "two", 2, 1, 0)], "changed effect or replay allowance")
    left, right = first[-1], second[-1]
    if type(left) is not int or type(right) is not int or left == right:
        raise ValueError("ambiguous queue order")
    return {"phase": phase, "secondDone": second[4] == 2, "firstOlder": left < right, "drained": len(expected) == 2}


def _rotations(service: Cluster, actions: tuple[str, ...], limit: int, *, rewind: bool = False) -> bytes:
    service.reset()
    for request in (_FIRST, _SECOND):
        ensure(service.offer(request) == Response("submitted"), "missing request")
    # Start both requests together, then advance the clock between their commits.
    for tick, request in enumerate((_FIRST, _SECOND)):
        service.control({"clock": tick}, "advanced")
        service.drop("Worker1", "Dispatch")
        service.visit(request.key, "append", Response("indeterminate"))
    service.control({"clock": 2}, "advanced")
    state = _rotation_state(service)
    lines = [canonical_bytes({"action": None, "state": state})]
    for action in actions:
        match action:
            case "Supply" | "Wrong":
                event = 1 if action == "Supply" else 2
                evidence = replace(_FIRST, operation="reconcile", evidence=event)
                ensure(service.offer(evidence) == Response("submitted"), "evidence not admitted")
            case "Serve" | "Drop":
                if action == "Drop":
                    service.drop("Worker1", "Dispatch")
                visit, = service.activate()
                if action == "Drop":
                    expected = Response("indeterminate")
                elif visit["key"] == "B":
                    expected = Response("found", 2)
                else:
                    expected = {0: Response("expired"), 2: Response("wrong evidence"),
                                3: Response("reconciled", 1)}[state["phase"]]
                ensure(outcome(visit) == expected, str(visit))
                if rewind and action == "Drop":
                    with closing(sqlite3.connect(service.path)) as db, db:
                        db.execute("UPDATE jobs SET position=0 WHERE key=?", (visit["key"],))
            case "Wait":
                pass
            case _:
                raise ValueError(action)
        state = _rotation_state(service)
        lines.append(canonical_bytes({"action": action, "state": state}))
    raw = b"\n".join(lines) + b"\n"
    ensure(len(raw) <= limit, "rotation observations exceeded bound")
    return raw


def _rotation() -> str:
    raw = (TOOLS / "tests/fixtures/append_scheduler.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as build:
        tree = parser.parse_source(build, raw, surface=True)
    model = raw, tree, "AppendRotation"
    claim = model_check.Progress("drained=false", "drained=true", ("Serve",), ("Supply",))
    for weaker in (replace(claim, weak_fair=()), replace(claim, weak_fair=("Serve", "Supply"), strong_fair=())):
        fault = model_check.check(*model, progress=weaker)
        ensure(fault["status"] == "counterexample" and model_check.trace_bytes(*model, fault) is not None,
               "expected starvation under weaker fairness")
    proof = model_check.check(*model, progress=claim, replay_rocq=True)
    ensure(proof["status"] == "progress-checked" and cast("dict[str, Json]", proof["rocq"])["assumptions"] == [],
           str(proof))
    with TemporaryDirectory() as folder, ExitStack() as stack:
        service = Cluster(Path(folder), stack)
        result = model_check.check(*model, observer=lambda ops, limit: _rotations(service, ops, limit),
                                   replay_rocq=True)
        ensure(result["status"] == "edges-checked" and result["checked_edges"] == result["runs"], str(result))
        replay = cast("dict[str, Json]", result["rocq"])
        ensure(replay["assumptions"] == [] and replay["statements"] == ["Decision.observations"], str(replay))
        fault = model_check.check(*model, observer=lambda ops, limit: _rotations(service, ops, limit, rewind=True))
        ensure(fault["status"] == "mismatch" and fault["actions"] == ["Drop"] and fault["index"] == 1, str(fault))
        return f"{result['states']} states, {result['checked_edges']} rotation edges, {result['events']} operations"


def cases() -> list[Case]:
    return [
        Case("recover the independent scheduler at every durable and message cut", _cuts),
        Case("rotate pending jobs across partition, migration, expiry and reconciliation", _rolling),
        Case("preserve a completed prefix at transport identity exhaustion", _limits),
        Case("replay scheduler recovery edges and fair progress in the kernel", _edges, lane="toolchain"),
        Case("check paired rotation, refusal and evidence fairness after expiry", _rotation, lane="toolchain"),
    ]
