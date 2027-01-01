# SPDX-License-Identifier: Apache-2.0
"""Audit [scheduler recovery](../rocq/append_scheduler.v) over the worker's actual transaction model."""

from contextlib import ExitStack
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.fixtures.append_stores import Request, Response
from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_append_scheduler import Cluster
from toolchain import rocq_cache, solver_ledger


def _snapshot(service: Cluster, requests: tuple[Request, Request]) -> str:
    pending = service.rows("Scheduler", "SELECT key,body,version,phase,evidence,event FROM jobs ORDER BY key")
    phases = []
    for request, (key, body, version, phase, evidence, event) in zip(requests, pending, strict=True):
        ensure((key, body, version) == (request.key, request.content, request.version), "rebound request")
        if phase == "done":
            ensure(type(event) is int and event in (1, 2), "unexpected response")
            phases.append(f"Done {event}")
        elif phase == "reconcile":
            ensure(event is None and type(evidence) is int and evidence in (1, 2), "bad evidence")
            phases.append(f"Evidence {evidence}")
        else:
            ensure(event is None and evidence == 0, "unexpected event")
            phases.append({"append": "Ready", "query": "Probe", "expired": "Blocked"}[str(phase)])
    (generation, name, clock), = service.rows("Worker", "SELECT * FROM service")
    ensure((generation, name) in ((1, None), (2, "upgrade")) and clock in (0, 2), "unexpected service state")
    migration = "None" if name is None else "Some 0"
    query = ("SELECT key,body,event,created,1,retries FROM effects ORDER BY event DESC" if generation == 1 else
             "SELECT key,body,event,created,origin,retries FROM effects ORDER BY event DESC")
    rows = []
    for key, body, event, created, origin, retries in service.rows("Worker", query):
        index = next(i for i, request in enumerate(requests) if (key, body) == (request.key, request.content))
        ensure(event in (1, 2) and created in (0, 2) and origin in (1, 2) and retries in (0, 1), "invalid event")
        rows.append(f"(row {index} {index} {event} {created} {origin}, {'true' if retries else 'false'})")
    return f"({phases[0]}, {phases[1]}, ({clock}, {migration}, [{'; '.join(rows)}]))"


def _record() -> str:
    requests = Request("A", "alpha\0"), Request("B", "beta", version=2)
    actions: list[str] = []
    snapshots: list[str] = []
    with TemporaryDirectory() as folder, ExitStack() as stack:
        service = Cluster(Path(folder), stack)
        for request in requests:
            ensure(service.offer(request) == Response("submitted"), "admission failed")

        def save(action: str) -> None:
            actions.append(action)
            snapshots.append(_snapshot(service, requests))

        service.restart("Dispatch")
        save("Visit 0 1 Before")
        service.restart("Receipt")
        save("Visit 1 1 Lost")
        service.visit("A", "query", Response("unknown"))
        save("Visit 0 1 Saved")
        service.control({"upgrade": "upgrade", "refuse": True}, "refused")
        save("Replace 0 true")
        service.control({"upgrade": "upgrade", "refuse": False}, "migrated")
        save("Replace 0 false")
        service.visit("B", "query", Response("stale"))
        save("Visit 1 1 Saved")
        service.control({"clock": 2}, "advanced")
        save("Advance 2")
        service.drop("Coordinator", "Receipt")
        service.visit("A", "append", Response("indeterminate"), 2)
        save("Visit 0 2 Lost")
        service.visit("B", "query", Response("expired"), 2)
        save("Visit 1 2 Saved")
        service.visit("A", "query", Response("found", 2), 2)
        save("Visit 0 2 Saved")
        for event, result in ((2, Response("wrong evidence")), (1, Response("reconciled", 1))):
            request = replace(requests[1], operation="reconcile", evidence=event)
            ensure(service.offer(request) == Response("submitted"), "missing evidence")
            save(f"Supply 1 {event}")
            service.visit("B", "reconcile", result, 2)
            save("Visit 1 2 Saved")
    return f"""From Stdlib Require Import Lists.List.
Require Import append_ledger append_scheduler.
Import ListNotations Ledger Queue.
Module Replay.
Definition body_id (n : nat) := n.
Definition view q := (jobs q 0, jobs q 1, snapshot (worker q)).
Fixpoint observe q actions :=
  match actions with
  | [] => []
  | a :: rest => let t := Queue.step body_id q a in view t :: observe t rest
  end.
Definition schedule := [{'; '.join(actions)}].
Theorem exact : observe start schedule = [{'; '.join(snapshots)}].
Proof. reflexivity. Qed.
End Replay.
"""


def _audit() -> None:
    units = [(name, (TOOLS / "rocq" / name).read_bytes()) for name in ("append_ledger.v", "append_scheduler.v")]
    for _, source in units:
        ensure(not solver_ledger.ledger(source.decode()), "unexpected assumption")

    def check(text: str) -> None:
        solver_ledger.check_kernel_profile(text)
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [*units, ("observed.v", text.encode())],
            audit_imports=("append_ledger", "append_scheduler", "observed"),
            theorem_refs=("Queue.visit_valid", "Queue.step_valid", "Queue.histories",
                          "Queue.no_retry", "Queue.result", "Queue.durable", "Queue.committed",
                          "Queue.missing", "Replay.exact"),
            module_name="Queue", prefix="holdfast-append-scheduler-",
        )
        ensure(not axioms, str(axioms))

    recording = _record()
    check(recording)
    for changed in (recording.replace("Visit 1 1 Lost", "Visit 1 1 Before", 1),
                    recording.replace("Done 2", "Done 1", 1)):
        with raises(RuntimeError) as rejected:
            check(changed)
        ensure("unify" in str(rejected.exception), str(rejected.exception))


def cases() -> list[Case]:
    return [Case("prove exact recovered events without consuming retries", _audit, lane="toolchain")]
