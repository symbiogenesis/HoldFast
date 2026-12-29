# SPDX-License-Identifier: Apache-2.0
"""Guardedness checker, step-indexed ITree simulator, and minimal-CIC emitter (Q25et)."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from typing import Literal


@dataclass(frozen=True)
class CopatternNode:
    """Finite AST node describing a guarded recursive service body."""

    kind: Literal["ret", "tau", "vis", "reccall", "seq", "branch"]
    value: str = ""
    event: str = ""
    children: tuple[CopatternNode, ...] = ()


@dataclass(frozen=True)
class ITreeVerdict:
    accepted: bool
    productive: bool
    observed_events: tuple[str, ...]
    emitted_gallina: str
    errors: tuple[str, ...]


class GuardednessChecker:
    """Checks syntactic productivity: every recursive call lies strictly under `Tau` or `Vis`."""

    def check_productive(self, body: CopatternNode, *, guarded: bool = False) -> tuple[bool, tuple[str, ...]]:
        if body.kind == "ret":
            return (True, ())
        if body.kind in ("tau", "vis"):
            errors: list[str] = []
            for child in body.children:
                ok, errs = self.check_productive(child, guarded=True)
                if not ok:
                    errors.extend(errs)
            return (not errors, tuple(errors))
        if body.kind == "reccall":
            if not guarded:
                return (
                    False,
                    ("unguarded recursive service call: recursion must pass through Tau or Vis",),
                )
            return (True, ())
        if body.kind == "seq":
            # Guardedness carries through sequential prefix ONLY if preceding step consumes Tau/Vis
            cur_guarded = guarded
            errors = []
            for child in body.children:
                ok, errs = self.check_productive(child, guarded=cur_guarded)
                if not ok:
                    errors.extend(errs)
                if child.kind in ("tau", "vis"):
                    cur_guarded = True
            return (not errors, tuple(errors))
        # body.kind == "branch"
        errors = []
        for child in body.children:
            ok, errs = self.check_productive(child, guarded=guarded)
            if not ok:
                errors.extend(errs)
        return (not errors, tuple(errors))


def _observable_steps(node: CopatternNode) -> Iterator[CopatternNode]:
    if node.kind == "ret":
        return
    if node.kind not in ("seq", "branch"):
        yield node
    for child in node.children:
        yield from _observable_steps(child)


def _service_steps(body: CopatternNode) -> tuple[list[CopatternNode], bool]:
    steps: list[CopatternNode] = []
    for step in _observable_steps(body):
        if step.kind == "reccall":
            return steps, True
        steps.append(step)
    steps.append(CopatternNode("ret"))
    return steps, False


def simulate_finite_horizon(
    body: CopatternNode,
    *,
    fuel: int,
    handled_events: frozenset[str],
) -> ITreeVerdict:
    checker = GuardednessChecker()
    productive, errs = checker.check_productive(body, guarded=False)
    if not productive:
        return ITreeVerdict(False, False, (), "", errs)
    if fuel <= 0:
        return ITreeVerdict(False, True, (), "", ("simulation fuel must be positive",))

    steps, repeats = _service_steps(body)
    unhandled = next((step for step in steps if step.kind == "vis" and step.event not in handled_events), None)
    observed: list[str] = []
    for index in range(fuel):
        step = steps[index % len(steps)]
        if step.kind == "ret" or step is unhandled:
            break
        if step.kind == "vis":
            observed.append(step.event)
    if unhandled is not None:
        error = f"unhandled visible event {unhandled.event!r}"
        return ITreeVerdict(False, True, tuple(observed), "", (error,))

    return ITreeVerdict(
        accepted=True,
        productive=True,
        observed_events=tuple(observed),
        emitted_gallina=_emit_itree_gallina(steps, repeats, sorted(handled_events)),
        errors=(),
    )


def _sanitize_gallina_identifier(raw: str) -> str:
    return "".join(ch if ch.isascii() and (ch.isalnum() or ch == "_") else "_" for ch in raw)


def _emit_itree_gallina(steps: list[CopatternNode], repeats: bool, events: list[str]) -> str:
    ev_ctors = {ev: f"SEv_{i}_{_sanitize_gallina_identifier(ev)}" for i, ev in enumerate(events)}
    ctor_defs = "\n".join(f"| {ctor} : ServiceEvent unit" for ctor in ev_ctors.values())
    if not ctor_defs:
        ctor_defs = "| SEv_Idle : ServiceEvent unit"

    n_states = len(steps)
    state_defs = "\n".join(f"| SState_{i} : ServiceState" for i in range(n_states))
    match_arms: list[str] = []
    for i, step in enumerate(steps):
        nxt = "SState_0" if repeats and i == n_states - 1 else f"SState_{i + 1}"
        if step.kind == "ret":
            match_arms.append(f"  | SState_{i} => GuardedITrees.SRet tt")
        elif step.kind == "vis":
            match_arms.append(f"  | SState_{i} => GuardedITrees.SVis {ev_ctors[step.event]} (fun _ => {nxt})")
        else:
            match_arms.append(f"  | SState_{i} => GuardedITrees.STau {nxt}")
    arms_text = "\n".join(match_arms)

    return (
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)\n"
        # REUSE-IgnoreEnd
        "From Stdlib Require Import Lists.List Arith.PeanoNat.\n"
        "Require Import guarded_itrees.\n"
        "Module EmittedReactiveService.\n"
        "Inductive ServiceEvent : Type -> Type :=\n"
        f"{ctor_defs}.\n"
        "Inductive ServiceState : Type :=\n"
        f"{state_defs}.\n"
        "Definition service_step (st : ServiceState) : GuardedITrees.StepF ServiceEvent ServiceState unit :=\n"
        "  match st with\n"
        f"{arms_text}\n"
        "  end.\n"
        "Definition service_tree (fuel : nat) : GuardedITrees.ITree ServiceEvent unit :=\n"
        "  GuardedITrees.guarded_iter fuel service_step SState_0.\n"
        "Theorem service_productive : forall fuel st,\n"
        "  match service_step st with\n"
        "  | GuardedITrees.SRet r =>\n"
        "      GuardedITrees.guarded_iter (S fuel) service_step st = GuardedITrees.ITRet r\n"
        "  | GuardedITrees.STau next =>\n"
        "      GuardedITrees.guarded_iter (S fuel) service_step st =\n"
        "      GuardedITrees.ITTau (GuardedITrees.guarded_iter fuel service_step next)\n"
        "  | @GuardedITrees.SVis _ _ _ A e k =>\n"
        "      GuardedITrees.guarded_iter (S fuel) service_step st =\n"
        "      GuardedITrees.ITVis e (fun ans : A => GuardedITrees.guarded_iter fuel service_step (k ans))\n"
        "  end.\n"
        "Proof.\n"
        "  intros fuel st. apply GuardedITrees.guarded_iter_productive.\n"
        "Qed.\n"
        "End EmittedReactiveService.\n"
    )
