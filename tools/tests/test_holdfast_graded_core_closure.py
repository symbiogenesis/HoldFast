# SPDX-License-Identifier: Apache-2.0
"""Qualify Q25fd mechanized graded core closure, clean-tree Rocq audit, and prior-work positioning."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import graded_core_closure as gcc

INDEPENDENT_CASES = True

_EXPECTED_CARRIER_IMPORTERS = [
    "tools/rocq/graded_cbv_erasure.v",
    "tools/rocq/graded_cbv_span.v",
    "tools/rocq/graded_core_cbv_span.v",
    "tools/rocq/graded_lowering_erasure.v",
    "tools/rocq/graded_modal_cbv.v",
]


def _static_audit_and_carrier_digest() -> None:
    root = TOOLS.parent
    report = gcc.qualify_graded_core_closure(root, replay_rocq=False)

    ensure(report["unit"] == "graded_core_closure", f"unexpected unit: {report!r}")
    ensure(report["module"] == "GradedCoreClosure", f"unexpected module: {report!r}")

    tree_audit = cast("dict[str, object]", report["rocq_tree_audit"])
    ensure(tree_audit["kernel_profile"] == "minimal-cic-clean", f"bad profile: {tree_audit!r}")
    ensure(tree_audit["solver_trust_axioms"] == 0, f"unexpected axioms: {tree_audit!r}")
    tracked = cast("list[str]", tree_audit["tracked_files"])
    ensure("tools/rocq/graded_core_closure.v" in tracked, "graded_core_closure.v missing from tracked files")
    ensure(
        tree_audit["carrier_importers"] == _EXPECTED_CARRIER_IMPORTERS,
        f"unexpected carrier importers: {tree_audit['carrier_importers']!r}",
    )

    # Deterministic carrier SHA-256 and refusal checks.
    digest_1 = gcc.carrier_sha256()
    digest_2 = gcc.carrier_sha256()
    ensure(digest_1 == digest_2 and len(digest_1) == 64, "carrier SHA-256 must be deterministic 64-hex")
    ensure(report["carrier_sha256"] == digest_1, "report carrier_sha256 mismatch")

    controls = cast("dict[str, object]", report["negative_controls"])
    ensure(controls["missing_carrier_refused"] is True, f"missing carrier not refused: {controls!r}")
    ensure(controls["altered_carrier_refused"] is True, f"altered carrier not refused: {controls!r}")

    with tempfile.TemporaryDirectory(prefix="holdfast-q25fd-carrier-test-") as tmp:
        carrier_file = Path(tmp) / "graded_cbv_span_carrier.v"
        with raises(FileNotFoundError):
            gcc.verify_carrier_digest(carrier_file)
        carrier_file.write_bytes(gcc.carrier_bytes())
        ensure(gcc.verify_carrier_digest(carrier_file) == digest_1, "carrier digest verification failed")
        carrier_file.write_bytes(b"(* tampered *)")
        with raises(ValueError):
            gcc.verify_carrier_digest(carrier_file)


def _prior_work_and_cli() -> None:
    root = TOOLS.parent
    comparison = gcc.prior_work_comparison()
    ensure(len(comparison) >= 6, f"expected >= 6 theorem comparison rows, got {len(comparison)}")
    statuses = {row["status"] for row in comparison}
    ensure(statuses == {"holdfast-specific", "re-mechanized"}, f"unexpected comparison statuses: {statuses!r}")
    for row in comparison:
        for key in ("theorem", "status", "fragment", "hypotheses", "grtt_gerty", "grad", "abel_danielsson_eriksson"):
            ensure(bool(row.get(key)), f"missing comparison field {key!r} in {row!r}")

    stdout = io.StringIO()
    with contextlib.redirect_stdout(stdout):
        code = gcc.main(["--root", str(root), "--no-replay-rocq", "--json"])
    ensure(code == 0, f"expected CLI exit 0, got {code}")
    payload = cast("dict[str, object]", json.loads(stdout.getvalue()))
    ensure(payload["carrier_sha256"] == gcc.carrier_sha256(), "CLI JSON carrier digest mismatch")
    ensure(len(cast("list[object]", payload["prior_work_comparison"])) == len(comparison), "CLI JSON comparison mismatch")


def _native_rocq_closure_replay() -> None:
    root = TOOLS.parent
    report = gcc.qualify_graded_core_closure(root, replay_rocq=True)

    replay = cast("dict[str, object]", report["rocq_replay"])
    ensure(replay["replayed"] is True, f"expected replayed=True: {replay!r}")
    ensure(replay["print_assumptions_axioms"] == [], f"expected empty assumptions: {replay!r}")
    ensure(replay["rocqchk_axioms"] == [], f"expected empty rocqchk axioms: {replay!r}")
    ensure(
        replay["audited_theorem_count"] == len(gcc.AUDITED_THEOREMS),
        f"unexpected audited theorem count: {replay!r}",
    )

    controls = cast("dict[str, object]", report["negative_controls"])
    ensure(controls["missing_carrier_refused"] is True, f"missing carrier not refused: {controls!r}")
    ensure(controls["altered_carrier_refused"] is True, f"altered carrier not refused: {controls!r}")
    ensure(controls["rocq_missing_carrier_refused"] is True, f"rocq missing carrier not refused: {controls!r}")
    ensure(controls["seeded_controls_verified"] is True, f"seeded controls not verified: {controls!r}")


def cases() -> list[Case]:
    return [
        Case("graded core closure static tree audit and carrier digest checks",
             _static_audit_and_carrier_digest, lane="any"),
        Case("graded core closure prior-work positioning and CLI JSON output",
             _prior_work_and_cli, lane="any"),
        Case("graded core closure Rocq replay, rocqchk, and seeded negative controls",
             _native_rocq_closure_replay, lane="toolchain"),
    ]
