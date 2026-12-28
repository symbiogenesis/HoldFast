# SPDX-License-Identifier: Apache-2.0
"""Check [graded snapshot callbacks](../../docs/extensions/graded-foundation.md#graded-callback-and-shared-service-join)."""

from collections.abc import Sequence
from pathlib import Path
from typing import cast

from toolchain import handler_certificate as cert

_KEYS = {"program", "snapshot", "outside", "capture", "scope", "domain",
         "allowance", "work", "capacity", "first", "last"}
UNITS = ("handler_async_laws", "graded_pure", "graded_domains", "handler_choice", "handler_machine")
_KINDS = {"packet": "RKOwnedPacket", "loan": "RKPinnedLoan", "token": "RKUniqueToken",
          "verdict": "RKMandatoryVerdict", "shared": "RKSharedCap"}


def _list(items: Sequence[object]) -> str:
    return "[" + "; ".join(map(str, items)) + "]"


def _environment(spec: dict[str, object], first: int) -> tuple[str, str, str]:
    scope = [cert.natural(cap, "capability") for cap in cert.sequence(spec["scope"], "scope")]
    exclusive: set[int] = set()

    def resources(raw: object, *, captured: bool) -> str:
        terms = []
        for resource in cert.sequence(raw, "resources", 16):
            if not isinstance(resource, list) or len(resource) != 2:
                raise ValueError("expected resource kind and identity")
            kind, number = resource
            if not isinstance(kind, str) or kind not in _KINDS:
                raise ValueError(f"unknown resource kind {kind!r}")
            identity = cert.natural(number, "resource id")
            if kind == "shared":
                if identity not in scope:
                    raise ValueError(f"capability {identity} outside lexical scope")
            elif captured:
                raise ValueError(f"Dup refuses transitive {kind} capture {identity}")
            elif identity >= first or identity in exclusive:
                raise ValueError(f"exclusive identity {identity} overlaps another owner or invocation namespace")
            else:
                exclusive.add(identity)
            flag = " true" if kind == "packet" else ""
            terms.append(f"{_KINDS[kind]} {identity}{flag}")
        return _list(terms)

    outside = resources(spec["outside"], captured=False)
    graph = "CGLeaf []"
    for item in reversed(cert.sequence(spec["capture"], "capture", 16)):
        row = cert.fields(item, {"kind", "resources"}, "capture layer")
        kind = row["kind"]
        if kind not in ("closure", "handler", "cell"):
            raise ValueError(f"unknown capture layer {kind!r}")
        # A cell layer describes the contents copied into the snapshot.
        node = "CGHandler" if kind == "handler" else "CGClosure"
        graph = f"{node} {resources(row['resources'], captured=True)} ({graph})"
    return outside, graph, _list(scope)


def derive(raw: object) -> tuple[dict[str, object], str]:
    spec = cert.fields(raw, _KEYS, "choice specification")
    snapshot = [cert.natural(n, "snapshot byte", 255) for n in cert.sequence(spec["snapshot"], "snapshot", 16)]
    first = cert.natural(spec["first"], "first")
    last = cert.natural(spec["last"], "last")
    outside, graph, scope = _environment(spec, first)
    domain = spec["domain"]
    if domain not in ("NatExact", "NatBound"):
        raise ValueError("choice requires NatExact or NatBound")
    allowance = cert.natural(spec["allowance"], "allowance")
    work = cert.natural(spec["work"], "work")
    capacity = cert.natural(spec["capacity"], "capacity")
    events: list[str] = []
    code: list[int] = []
    answers: list[tuple[list[bool], int]] = []
    handles: list[tuple[int, int]] = []

    def visit(node: object, path: list[bool]) -> str:
        slot = len(path)
        serial = first + len(handles)
        if len(handles) >= 31:
            raise ValueError("choice exceeds the 31-invocation analysis limit")
        if slot >= capacity:
            raise ValueError(f"frame capacity exhausted at depth {slot}")
        if serial > last:
            raise ValueError(f"incarnation exhausted before invocation {serial}")
        handles.append((slot, serial))
        handle = f"(mkHandle {slot} {serial})"
        code.append(1 + int(path[-1]) if path else 0)
        events.append(f"Enter {handle}")
        if node == "call":
            code.append(4)
            answer = sum(snapshot)
            answers.append((path, answer))
            events.append(f"Evaluate {_list([str(bit).lower() for bit in path])} {answer}")
            term = "Call"
        elif node == "dispose":
            code.append(5)
            events.append("Drop")
            term = "Dispose"
        elif isinstance(node, list) and len(node) == 2:
            code.append(3)
            events.append("Branch")
            on_false = visit(node[0], [*path, False])
            on_true = visit(node[1], [*path, True])
            term = f"(Choose {on_false} {on_true})"
        else:
            raise ValueError("expected call, dispose or a pair of choice arms")
        events.append(f"Leave {handle}")
        code.append(6)
        return term

    program = visit(spec["program"], [])
    calls = len(answers)
    if calls > allowance or (domain == "NatExact" and calls != allowance):
        raise ValueError(f"{domain} refuses {calls} calls with allowance {allowance}")
    used = len(events) + len(snapshot) * calls
    if used > work:
        raise ValueError(f"handler work {used} exceeds declared {work}")
    peak = 1 + max(slot for slot, _ in handles)
    exact = str(domain == "NatExact").lower()
    source = f"""(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
Require Import handler_async_laws handler_choice handler_machine.
Import ListNotations HandlerAsyncLaws HandlerChoice.
Definition tree := {program}.
Definition snapshot : list nat := {_list(snapshot)}.
Definition outer : list ResItem := {outside}.
Definition env := {graph}.
Definition observed := {_list(events)}.
Definition code := {_list(code)}.
Theorem compiled : HandlerMachine.compile tree None = code.
Proof. reflexivity. Qed.
Definition all_cuts := fun cut => HandlerMachine.every_cut tree {capacity} {last} snapshot {first} cut
  (proj1 (Nat.leb_le (height tree) {capacity}) eq_refl)
  (proj1 (Nat.leb_le ({first} + frames tree) (S {last})) eq_refl).
Definition lowered := HandlerMachine.lowered tree {capacity} {last} snapshot {first}
  (proj1 (Nat.leb_le (height tree) {capacity}) eq_refl)
  (proj1 (Nat.leb_le ({first} + frames tree) (S {last})) eq_refl).
Theorem matches : run tree snapshot 0 {first} [] = observed.
Proof. reflexivity. Qed.
Theorem height_and_work : peak observed = {peak} /\\ total (charge (length snapshot)) observed = {used}
  /\\ total calls observed = {calls}.
Proof. repeat split; reflexivity. Qed.
Theorem dup : dup_admissible env = true.
Proof. reflexivity. Qed.
Theorem scoped : scoped_capture {scope} env = true.
Proof. reflexivity. Qed.
Theorem owners : wf_delta outer.
Proof. unfold wf_delta, outer. cbn. repeat constructor; cbn; intuition discriminate. Qed.
Definition separated := fresh_deltas env outer tree snapshot 0 {first} [] dup owners eq_refl.
Definition bounds := summary_sound tree snapshot {first} {exact} {allowance} {work} {capacity} {last}
  eq_refl
  (proj1 (Nat.leb_le (3 * frames tree + demand tree * length snapshot) {work}) eq_refl)
  (proj1 (Nat.leb_le (height tree) {capacity}) eq_refl)
  (proj1 (Nat.leb_le ({first} + frames tree) (S {last})) eq_refl).
"""
    return {
        "calls": calls, "responses": answers, "handles": handles, "peak": peak, "work": used,
        "code": code,
    }, source


def check(root: Path, raw: object, digest: str, *, arity: int | None = None) -> dict[str, object]:
    report, source = derive(raw)
    extra: tuple[str, ...] = ()
    if arity is not None:
        result = sum(row[1] for row in cast("list[tuple[list[bool], int]]", report["responses"]))
        source += f"""
Theorem expansion : HandlerMachine.expand {arity} = tree.
Proof. reflexivity. Qed.
Theorem answer : HandlerMachine.source_result {arity} snapshot = {result}.
Proof. reflexivity. Qed.
Theorem actual_answer : total HandlerMachine.contribution observed = {result}.
Proof. rewrite <- matches, <- expansion. rewrite (proj1 (HandlerMachine.combining_replies _ _ _ _ _)). exact answer. Qed.
"""
        extra = ("HandlerMachine.source_execution", "HandlerWitness.expansion",
                 "HandlerWitness.answer", "HandlerWitness.actual_answer")
        report["result"] = result
    proof = cert.audit(
        root, UNITS,
        ("HandlerChoice.no_exclusive_capture", "HandlerChoice.execution_cost",
         "HandlerChoice.peak_is_height", "HandlerChoice.stable_slots", "HandlerChoice.ordered_invocations",
         "HandlerWitness.matches", "HandlerWitness.height_and_work", "HandlerWitness.scoped",
         "HandlerMachine.instruction_count", "HandlerMachine.simulate", "HandlerMachine.resume",
         "HandlerWitness.compiled", "HandlerWitness.all_cuts",
         "HandlerWitness.separated", "HandlerWitness.bounds", "HandlerWitness.lowered", *extra),
        source, digest,
    )
    return report | proof


def qualify(root: Path, path: Path) -> dict[str, object]:
    raw, digest = cert.read(path)
    return check(root, raw, digest)
