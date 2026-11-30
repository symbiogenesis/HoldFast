# SPDX-License-Identifier: Apache-2.0
"""Replay the opt-in movable owning-handle trial against the loan kernel."""

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, solver_ledger


def _replay_movable_handle() -> None:
    unit = "borrowability_trial.v"
    directory = TOOLS / "rocq"
    source = (directory / unit).read_bytes()
    text = source.decode("utf-8")
    solver_ledger.check_kernel_profile(text)
    ensure(not solver_ledger.ledger(text), "the movable handle trial must declare zero axioms")
    proofs = (
        "capture_preserves_backing_and_loans",
        "outstanding_child_blocks_cleanup",
        "cleanup_consumes_authority",
        "normal_exit_restores_written_value",
        "early_exit_restores_unmodified_value",
        "relocation_after_child_ends",
        "early_cleanup_refused",
        "early_relocation_refused",
        "wrong_backing_refused",
        "duplicate_capture_refused",
        "duplicate_cleanup_refused",
        "cleanup_without_restoration_refused",
        "child_use_after_restoration_refused",
        "conflicting_child_refused",
    )
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("loan_semantics.v", (directory / "loan_semantics.v").read_bytes()), (unit, source)],
        audit_imports=("borrowability_trial",),
        theorem_refs=tuple(f"BorrowabilityTrial.{proof}" for proof in proofs),
        module_name="BorrowabilityTrial",
        prefix="holdfast-borrowability-",
    )
    ensure(not axioms, f"movable handle trial reported unexpected axioms: {axioms}")


def cases() -> list[Case]:
    return [Case("movable owning handle restoration and cleanup", _replay_movable_handle, lane="toolchain")]
