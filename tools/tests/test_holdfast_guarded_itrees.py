# SPDX-License-Identifier: Apache-2.0
"""Tests for cofixpoint-free Rocq GuardedITrees and copattern guardedness checker."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, solver_ledger
from toolchain.guarded_itrees import CopatternNode, GuardednessChecker, simulate_finite_horizon

INDEPENDENT_CASES = True

_ITREE_PROOFS = (
    "eutt_n_refl",
    "eutt_n_tau_l",
    "eutt_n_tau_r",
    "bind_ret_l",
    "bind_ret_r",
    "bind_assoc",
    "guarded_iter_productive",
    "guarded_iter_coherent",
    "interp_ret",
    "interp_bind",
    "echo_server_responds",
)


def _rocq_guarded_itree_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "guarded_itrees.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "guarded_itrees.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("guarded_itrees.v", rocq_source.encode("utf-8"))],
        audit_imports=("guarded_itrees",),
        theorem_refs=[f"GuardedITrees.{name}" for name in _ITREE_PROOFS],
        module_name="GuardedITrees",
        audit_filename="AuditITree.v",
        prefix="holdfast-itree-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _emitted_service_rocq_replay() -> None:
    echo_loop = CopatternNode(
        kind="vis",
        event="recv_packet",
        children=(
            CopatternNode(
                kind="vis",
                event="send_packet",
                children=(CopatternNode(kind="reccall"),),
            ),
        ),
    )
    verdict1 = simulate_finite_horizon(
        echo_loop,
        fuel=5,
        handled_events=frozenset({"recv_packet", "send_packet"}),
    )
    ensure(verdict1.accepted and verdict1.productive, "echo loop should be productive")
    ensure(
        verdict1.observed_events == ("recv_packet", "send_packet", "recv_packet", "send_packet", "recv_packet"),
        f"unexpected observed trace: {verdict1.observed_events}",
    )

    tau_heartbeat = CopatternNode(
        kind="tau",
        children=(
            CopatternNode(
                kind="vis",
                event="heartbeat",
                children=(CopatternNode(kind="reccall"),),
            ),
        ),
    )
    verdict2 = simulate_finite_horizon(
        tau_heartbeat,
        fuel=4,
        handled_events=frozenset({"heartbeat"}),
    )
    ensure(verdict2.accepted and verdict2.productive, "heartbeat loop should be productive")
    ensure(verdict1.emitted_gallina != verdict2.emitted_gallina, "distinct services must emit distinct Gallina")
    solver_ledger.check_kernel_profile(verdict1.emitted_gallina)
    solver_ledger.check_kernel_profile(verdict2.emitted_gallina)

    base_rocq = (TOOLS / "rocq" / "guarded_itrees.v").read_bytes()
    for unit_stem, emitted, audit_name in (
        ("emitted_echo", verdict1.emitted_gallina, "AuditEmittedITree.v"),
        ("emitted_heartbeat", verdict2.emitted_gallina, "AuditEmittedITree2.v"),
    ):
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            [
                ("guarded_itrees.v", base_rocq),
                (f"{unit_stem}.v", emitted.encode("utf-8")),
            ],
            audit_imports=(unit_stem,),
            theorem_refs=("EmittedReactiveService.service_productive",),
            module_name="EmittedReactiveService",
            audit_filename=audit_name,
            prefix="holdfast-itree-emit-",
        )
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _guardedness_refusals() -> None:
    checker = GuardednessChecker()
    unguarded = CopatternNode(
        kind="branch",
        children=(CopatternNode("ret"), CopatternNode("reccall")),
    )
    ok, errs = checker.check_productive(unguarded)
    ensure(not ok and any("unguarded recursive" in e for e in errs), "unguarded recursion allowed")

    unknown_ev = CopatternNode(
        kind="vis",
        event="ambient_clock",
        children=(CopatternNode("reccall"),),
    )
    bad_handler = simulate_finite_horizon(
        unknown_ev,
        fuel=3,
        handled_events=frozenset({"recv_packet"}),
    )
    ensure(not bad_handler.accepted and "unhandled visible event" in bad_handler.errors[0], "unhandled event")


def cases() -> list[Case]:
    return [
        Case("Rocq GuardedITrees proofs without CoFixpoint/CoInductive", _rocq_guarded_itree_proofs, lane="toolchain"),
        Case("emitted minimal-CIC reactive service replay in Rocq", _emitted_service_rocq_replay, lane="toolchain"),
        Case("copattern guardedness and unhandled-event refusals", _guardedness_refusals),
    ]
