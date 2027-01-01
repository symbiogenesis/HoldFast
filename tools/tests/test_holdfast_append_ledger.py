# SPDX-License-Identifier: Apache-2.0
"""Bind every worker outcome in a three-key run to the [transaction laws](../rocq/append_ledger.v)."""

import sqlite3
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.fixtures.append_nodes import Service, outcome
from tests.fixtures.append_stores import Request, Response, provision
from tests.harness import TOOLS, Case, ensure, raises
from toolchain import rocq_cache, solver_ledger


def _audit() -> str:
    path = TOOLS / "rocq/append_ledger.v"
    law = path.read_bytes()
    ensure(not solver_ledger.ledger(law.decode()), "unexpected assumption in ledger")
    instance = _record()
    solver_ledger.check_kernel_profile(instance)

    def check(text: str) -> None:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [(path.name, law), ("observed.v", text.encode())],
            audit_imports=("append_ledger", "observed"),
            theorem_refs=("Ledger.step", "Ledger.histories", "Ledger.once", "Ledger.expired",
                          "Ledger.retired", "Ledger.receipt", "Ledger.recovery", "Observed.exact"),
            module_name="Ledger", prefix="holdfast-append-",
        )
        ensure(not axioms, str(axioms))

    check(instance)
    with raises(RuntimeError) as bad:
        check(instance.replace("Replayed 1", "Replayed 2", 1))
    ensure("unify" in str(bad.exception), str(bad.exception))
    return "checked replay and rejected a retry that returned the adjacent event"


def _record() -> str:
    names: dict[str, int] = {}
    calls: list[str] = []
    observations: list[str] = []

    def index(value: str) -> int:
        return names.setdefault(value, len(names))

    with TemporaryDirectory() as folder, closing(Service(Path(folder))) as service:
        root = service.root
        provision(root)

        def save(term: str, result: Response) -> None:
            calls.append(term)
            with closing(sqlite3.connect(root / "Worker.db")) as db:
                (generation, migration, tick), = db.execute("SELECT * FROM service")
                query = ("SELECT key,body,event,created,1,retries FROM effects ORDER BY event DESC"
                         if generation == 1 else
                         "SELECT key,body,event,created,origin,retries FROM effects ORDER BY event DESC")
                rows: list[str] = []
                for key, body, event, created, version, retries in db.execute(query):
                    ensure(retries in (0, 1), "invalid retry count")
                    rows.append(f"(row {index(key)} {index(body)} {event} {created} {version}, "
                                f"{'true' if retries else 'false'})")
            owner = "None" if migration is None else f"Some {index(migration)}"
            ensure(generation == (1 if migration is None else 2), "stale worker generation")
            status = "".join(word.title() for word in result.status.split())
            answer = f"{status} {result.event}" if result.event else status
            observations.append(f"({answer}, ({tick}, {owner}, [{'; '.join(rows)}]))")

        def delivery(req: Request, worker: int, *, lose: bool = False) -> None:
            result = service.call(req, worker, drop="Receipt" if lose else "")
            ensure(len(service.frames) == (3 if lose else 4), "request did not reach the worker")
            receipt = outcome({"done": service.frames[2]["result"]})
            ensure((result.status == "indeterminate" if lose else result == receipt), "changed reply")
            op = req.operation.title() if not req.evidence else f"(Reconcile {req.evidence})"
            save(f"Deliver {worker} {index(req.key)} {index(req.content)} {op}", receipt)

        def upgrade(name: str, *, refuse: bool = False) -> None:
            save(f"Upgrade {index(name)} {'true' if refuse else 'false'}", service.upgrade(name, refuse=refuse))

        first = Request("k1", "a\0")
        second = Request("k2", "a\0", version=2)
        delivery(first, 1, lose=True)
        service.restart("Worker1")
        upgrade("release", refuse=True)
        delivery(second, 1)
        save("Tick 1", service.tick(1))
        upgrade("release")
        service.restart("Worker1")
        upgrade("release")
        upgrade("other")
        delivery(first, 1)
        delivery(first, 2)
        delivery(first, 2)
        delivery(Request("k3", "b"), 2)
        save("Tick 2", service.tick(2))
        save("Tick 1", service.tick(1))
        delivery(second, 2)
        delivery(Request("k3", "b", operation="query"), 2)
        for event in (1, 2):
            delivery(Request("k2", "a\0", operation="reconcile", evidence=event), 2)
    return f"""From Stdlib Require Import Lists.List.
Require Import append_ledger.
Import ListNotations Ledger.
Module Observed.
Definition calls := [{'; '.join(calls)}].
Theorem exact : observe initial calls = [{'; '.join(observations)}].
Proof. reflexivity. Qed.
End Observed.
"""


def cases() -> list[Case]:
    return [Case("audit multi-key service histories and each observed prefix", _audit, lane="toolchain")]
