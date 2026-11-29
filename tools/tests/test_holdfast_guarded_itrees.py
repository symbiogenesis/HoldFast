# SPDX-License-Identifier: Apache-2.0
"""Tests for cofixpoint-free Rocq GuardedITrees and copattern guardedness checker."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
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

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-itree-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("guarded_itrees.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditITree.v"
        audit_lines = ["Require Import guarded_itrees."]
        audit_lines.extend(f"Print Assumptions GuardedITrees.{name}." for name in _ITREE_PROOFS)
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
        solver_ledger.audit(report.stdout, len(_ITREE_PROOFS), "GuardedITrees", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["guarded_itrees"])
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
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-itree-emit-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [
                ("guarded_itrees.v", base_rocq),
                ("emitted_echo.v", verdict1.emitted_gallina.encode("utf-8")),
                ("emitted_heartbeat.v", verdict2.emitted_gallina.encode("utf-8")),
            ],
            compiler=compiler,
        )
        audit_file = directory / "AuditEmittedITree.v"
        audit_file.write_text(
            "Require Import emitted_echo.\n"
            "Print Assumptions EmittedReactiveService.service_productive.\n",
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
        solver_ledger.audit(report.stdout, 1, "EmittedReactiveService", ())
        audit2 = directory / "AuditEmittedITree2.v"
        audit2.write_text(
            "Require Import emitted_heartbeat.\n"
            "Print Assumptions EmittedReactiveService.service_productive.\n",
            encoding="utf-8",
        )
        report2 = subprocess.run(
            [*compiler, audit2.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report2.stdout, 1, "EmittedReactiveService", ())
        reported_axioms = rocq_cache.check_kernel(
            directory, ["guarded_itrees", "emitted_echo", "emitted_heartbeat"]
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
