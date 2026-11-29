# SPDX-License-Identifier: Apache-2.0
"""Guardedness checker, step-indexed ITree simulator, and minimal-CIC emitter (Q25et)."""

from __future__ import annotations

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

    observed: list[str] = []
    errors: list[str] = []
    remaining = fuel

    def _run(node: CopatternNode) -> None:
        nonlocal remaining
        if remaining <= 0 or errors:
            return
        if node.kind == "ret":
            return
        if node.kind == "tau":
            remaining -= 1
            for child in node.children:
                _run(child)
            return
        if node.kind == "vis":
            if node.event not in handled_events:
                errors.append(f"unhandled visible event {node.event!r}")
                return
            observed.append(node.event)
            remaining -= 1
            for child in node.children:
                _run(child)
            return
        if node.kind == "reccall":
            _run(body)
            return
        for child in node.children:
            _run(child)

    _run(body)
    if errors:
        return ITreeVerdict(False, True, tuple(observed), "", tuple(errors))

    events_sorted = sorted(handled_events)
    gallina = _emit_itree_gallina(body, events_sorted)
    return ITreeVerdict(
        accepted=True,
        productive=True,
        observed_events=tuple(observed),
        emitted_gallina=gallina,
        errors=(),
    )


def _sanitize_gallina_identifier(raw: str) -> str:
    cleaned = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in raw)
    return cleaned or "ev"


def _render_copattern_step(
    node: CopatternNode,
    event_ctor: dict[str, str],
) -> tuple[str, int]:
    """Compile a CopatternNode into a `GuardedITrees.StepF` body (plus emitted step count)."""
    if node.kind == "ret":
        return "GuardedITrees.SRet tt", 0
    if node.kind == "tau":
        if node.children and node.children[0].kind == "reccall":
            return "GuardedITrees.STau tt", 1
        return "GuardedITrees.STau tt", 1
    if node.kind == "vis":
        ctor = event_ctor[node.event]
        return f"GuardedITrees.SVis {ctor} (fun _ => tt)", 1
    if node.kind == "seq":
        for ch in node.children:
            if ch.kind in ("vis", "tau"):
                return _render_copattern_step(ch, event_ctor)
        return "GuardedITrees.STau tt", 1
    if node.kind == "branch":
        for ch in node.children:
            if ch.kind in ("vis", "tau"):
                return _render_copattern_step(ch, event_ctor)
        return "GuardedITrees.SRet tt", 0
    return "GuardedITrees.SRet tt", 0


def _emit_itree_gallina(body: CopatternNode, events: list[str]) -> str:
    ev_ctors = {ev: f"SEv_{_sanitize_gallina_identifier(ev)}" for ev in events}
    ctor_defs = "\n".join(f"| {ctor} : ServiceEvent unit" for ctor in ev_ctors.values())
    if not ctor_defs:
        ctor_defs = "| SEv_Idle : ServiceEvent unit"

    # Build a state machine over the sequential/vis chain of `body`
    steps: list[tuple[str, str]] = []

    def _collect_steps(n: CopatternNode) -> None:
        if n.kind == "vis":
            steps.append(("vis", ev_ctors[n.event]))
            for c in n.children:
                _collect_steps(c)
        elif n.kind == "tau":
            steps.append(("tau", ""))
            for c in n.children:
                _collect_steps(c)
        elif n.kind in ("seq", "branch"):
            for c in n.children:
                _collect_steps(c)
                if steps:
                    break

    _collect_steps(body)
    if not steps:
        steps.append(("tau", ""))

    n_states = len(steps)
    state_defs = "\n".join(f"| SState_{i} : ServiceState" for i in range(n_states))
    match_arms: list[str] = []
    for i, (skind, sarg) in enumerate(steps):
        nxt = f"SState_{(i + 1) % n_states}"
        if skind == "vis":
            match_arms.append(f"  | SState_{i} => GuardedITrees.SVis {sarg} (fun _ => {nxt})")
        else:
            match_arms.append(f"  | SState_{i} => GuardedITrees.STau {nxt}")
    arms_text = "\n".join(match_arms)
    first_kind, first_arg = steps[0]
    first_target = f"SState_{1 % n_states}"
    if first_kind == "vis":
        prod_stmt = (
            "exists k_obs, service_tree (S fuel) =\n"
            f"    GuardedITrees.ITVis {first_arg} k_obs /\\\n"
            f"    k_obs tt = GuardedITrees.guarded_iter fuel service_step {first_target}."
        )
        prod_proof = "intros fuel. unfold service_tree; cbn. eexists _. split; reflexivity."
    else:
        prod_stmt = (
            "service_tree (S fuel) =\n"
            f"    GuardedITrees.ITTau (GuardedITrees.guarded_iter fuel service_step {first_target})."
        )
        prod_proof = "intros fuel. unfold service_tree; cbn. reflexivity."

    return (
        "(* SPDX-License-Identifier: Apache-2.0 *)\n"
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
        "Theorem service_productive : forall fuel,\n"
        f"  {prod_stmt}\n"
        "Proof.\n"
        f"  {prod_proof}\n"
        "Qed.\n"
        "End EmittedReactiveService.\n"
    )
