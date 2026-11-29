# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq SessionChoreography proofs and linear priority session verifier."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.session_types import (
    GlobalComm,
    GlobalEnd,
    SessionEnd,
    SessionSend,
    build_copy_ring_choreography,
    check_multichannel_deadlock_free,
    dual,
    emit_session_gallina,
    project_endpoint,
    verify_session_pair,
)

INDEPENDENT_CASES = True

_SESSION_PROOFS = (
    "dual_involutive",
    "prio_ordered_dual",
    "project_binary_dual",
    "dual_pair_progress",
    "step_preserves_duality",
    "prio_ordered_no_deadlock",
    "copy_ring_projection_dual",
    "copy_ring_priority_ordered",
    "copy_ring_deadlock_free",
    "priority_cycle_deadlocks",
    "multichannel_min_prio_progress",
)


def _rocq_session_choreography_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "session_choreography.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "session_choreography.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-session-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("session_choreography.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditSession.v"
        audit_lines = ["Require Import session_choreography."]
        audit_lines.extend(
            f"Print Assumptions SessionChoreography.{name}." for name in _SESSION_PROOFS
        )
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, len(_SESSION_PROOFS), "SessionChoreography", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["session_choreography"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _copy_ring_choreography_and_refusals() -> None:
    choreo = build_copy_ring_choreography()
    client = project_endpoint("Client", choreo)
    server = project_endpoint("CopyRingService", choreo)
    ensure(dual(client) == server, "projected endpoints must be exact syntactic duals")

    commit_verdict = verify_session_pair(
        client,
        server,
        (("send", "CapToken"), ("select", "commit"), ("recv", "Verdict")),
    )
    ensure(commit_verdict.accepted, "CopyRing commit trace should pass")

    cancel_verdict = verify_session_pair(
        client,
        server,
        (("send", "CapToken"), ("select", "cancel"), ("recv", "CancelAck")),
    )
    ensure(cancel_verdict.accepted, "CopyRing cancel trace should pass")

    # Deadlock priority inversion refusal (priority decreases 5 -> 2)
    inverted = SessionSend("A", 5, SessionSend("B", 2, SessionEnd()))
    bad_prio = verify_session_pair(inverted, dual(inverted), (("send", "A"), ("send", "B")))
    ensure(
        not bad_prio.accepted and not bad_prio.deadlock_free
        and any(d.code == "session-priority-inversion" for d in bad_prio.diagnostics),
        "priority inversion must be refused",
    )

    # Unconsumed endpoint refusal on cancel/error early exit
    unclosed = verify_session_pair(client, server, (("send", "CapToken"), ("select", "cancel")))
    ensure(
        not unclosed.accepted
        and any(d.code == "session-unconsumed-endpoint" for d in unclosed.diagnostics),
        "unconsumed endpoint must be refused",
    )

    # Use-after-close / double send refusal
    double_send = verify_session_pair(
        client,
        server,
        (("send", "CapToken"), ("select", "commit"), ("recv", "Verdict"), ("send", "Extra")),
    )
    ensure(
        not double_send.accepted
        and any(d.code == "session-use-after-close" for d in double_send.diagnostics),
        "use-after-close must be refused",
    )

    # Non-dual mismatch refusal
    non_dual = verify_session_pair(client, client, (("send", "CapToken"), ("select", "commit"), ("recv", "Verdict")))
    ensure(
        not non_dual.accepted and not non_dual.dual_ok
        and any(d.code == "session-non-dual" for d in non_dual.diagnostics),
        "non-dual endpoints must be refused",
    )

    # Multi-channel priority cycle refusal vs ordered multi-channel pass
    ok_mc, _ = check_multichannel_deadlock_free({
        "P1": (("ch0", 1), ("ch1", 2)),
        "P2": (("ch0", 1), ("ch1", 2)),
    })
    ensure(ok_mc, "consistent multi-channel priority order must pass")
    bad_mc, mc_diags = check_multichannel_deadlock_free({
        "P1": (("ch0", 2), ("ch1", 1)),
        "P2": (("ch1", 1), ("ch0", 2)),
    })
    ensure(not bad_mc and len(mc_diags) >= 2, "2-channel priority cycle must be refused")


def _compiled_choreography_rocq_replay() -> None:
    copy_ring = build_copy_ring_choreography()
    ping_pong = GlobalComm(
        sender="Alice",
        receiver="Bob",
        payload="PNat",
        prio=1,
        cont=GlobalComm("Bob", "Alice", "PBool", 2, GlobalEnd()),
    )
    g1 = emit_session_gallina("CopyRing", copy_ring)
    g2 = emit_session_gallina("PingPong", ping_pong)
    ensure(g1 != g2, "distinct choreographies must compile to distinct Gallina")
    solver_ledger.check_kernel_profile(g1)
    solver_ledger.check_kernel_profile(g2)

    base_rocq = (TOOLS / "rocq" / "session_choreography.v").read_bytes()
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-session-emit-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [
                ("session_choreography.v", base_rocq),
                ("emit_copy_ring.v", g1.encode("utf-8")),
                ("emit_ping_pong.v", g2.encode("utf-8")),
            ],
            compiler=compiler,
        )
        audit_file = directory / "AuditEmittedSessions.v"
        audit_file.write_text(
            "Require Import emit_copy_ring emit_ping_pong.\n"
            "Print Assumptions Session_CopyRing.proto_binary_dual.\n"
            "Print Assumptions Session_CopyRing.proto_priority_ordered.\n"
            "Print Assumptions Session_PingPong.proto_binary_dual.\n"
            "Print Assumptions Session_PingPong.proto_priority_ordered.\n",
            encoding="utf-8",
        )
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, 4, "Session_Emitted", ())
        reported = rocq_cache.check_kernel(
            directory, ["session_choreography", "emit_copy_ring", "emit_ping_pong"]
        )
        ensure(not reported, f"rocqchk reported axioms on emitted choreographies: {reported}")


def cases() -> list[Case]:
    return [
        Case(
            "Rocq SessionChoreography proofs under minimal CIC and rocqchk",
            _rocq_session_choreography_proofs,
            lane="toolchain",
        ),
        Case(
            "CopyRingService EPP duality, linear exit, and priority-inversion refusals",
            _copy_ring_choreography_and_refusals,
        ),
        Case(
            "compiled choreography Gallina replay in Rocq and rocqchk",
            _compiled_choreography_rocq_replay,
            lane="toolchain",
        ),
    ]
