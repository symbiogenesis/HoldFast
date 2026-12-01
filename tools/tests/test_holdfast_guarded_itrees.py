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

    finite = CopatternNode("seq", children=(
        CopatternNode("vis", event="packet-send"),
        CopatternNode("branch", children=(CopatternNode("tau"), CopatternNode("vis", event="packet_send"))),
        CopatternNode("ret"),
    ))
    verdict3 = simulate_finite_horizon(finite, fuel=8, handled_events=frozenset({"packet-send", "packet_send"}))
    ensure(verdict3.accepted and verdict3.observed_events == ("packet-send", "packet_send"),
           "the sequence must finish after both visible events")

    base_rocq = (TOOLS / "rocq" / "guarded_itrees.v").read_bytes()
    for unit_stem, verdict, expected, horizon in (
        ("emitted_echo", verdict1, """
  ITVis SEv_0_recv_packet (fun _ =>
    ITVis SEv_1_send_packet (fun _ => ITVis SEv_0_recv_packet (fun _ => ITFuelOut)))
""", "3"),
        ("emitted_heartbeat", verdict2, """
  ITTau (ITVis SEv_0_heartbeat (fun _ => ITTau ITFuelOut))
""", "3"),
        ("emitted_finite", verdict3, """
  ITVis SEv_0_packet_send (fun _ => ITTau (ITVis SEv_1_packet_send (fun _ => ITRet tt)))
""", "4"),
    ):
        solver_ledger.check_kernel_profile(verdict.emitted_gallina)
        control = (
            f"Require Import guarded_itrees {unit_stem}.\n"
            "Import GuardedITrees EmittedReactiveService.\n"
            f"Theorem expected_trace : service_tree {horizon} = {expected}.\n"
            "Proof. reflexivity. Qed.\n"
        )
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            [
                ("guarded_itrees.v", base_rocq),
                (f"{unit_stem}.v", verdict.emitted_gallina.encode("utf-8")),
                ("TraceControl.v", control.encode("utf-8")),
            ],
            audit_imports=(unit_stem, "TraceControl"),
            theorem_refs=("EmittedReactiveService.service_productive", "TraceControl.expected_trace"),
            module_name="TraceControl",
            audit_filename="AuditEmittedITree.v",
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
    delayed_unknown = CopatternNode("tau", children=(unknown_ev,))
    short_horizon = simulate_finite_horizon(delayed_unknown, fuel=1, handled_events=frozenset())
    ensure(not short_horizon.accepted and "ambient_clock" in short_horizon.errors[0],
           "the handler must cover all reachable events even past the simulation horizon")
    ensure(not short_horizon.observed_events and not short_horizon.emitted_gallina,
           "an unhandled event beyond the horizon must refuse without emitting a model")


def cases() -> list[Case]:
    return [
        Case("Rocq GuardedITrees proofs without CoFixpoint/CoInductive", _rocq_guarded_itree_proofs, lane="toolchain"),
        Case("emitted minimal-CIC reactive service replay in Rocq", _emitted_service_rocq_replay, lane="toolchain"),
        Case("copattern guardedness and unhandled-event refusals", _guardedness_refusals),
    ]
