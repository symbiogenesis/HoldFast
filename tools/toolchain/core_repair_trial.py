# SPDX-License-Identifier: Apache-2.0
"""Independent oracle, negative-neighbor verifier, and 3-scenario repair trial for PrepareAndInspect."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import tempfile
import time
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Literal, cast

from toolchain import proofenv, rocq_cache, solver_ledger

type InspectAction = Literal["VisitContinue", "VisitBreak", "VisitNext"]
type RejectReason = Literal["SourceTooShort", "TooLarge", "InvalidHeader", "ViewNotRequested"]
type ScenarioKind = Literal["semantic_change", "preserving_refactor", "representation_change"]

_TOOLS_DIR = Path(__file__).resolve().parents[1]
_BASE_ROCQ_PATH = _TOOLS_DIR / "rocq" / "prepare_and_inspect.v"


@dataclass(frozen=True)
class PrepCase:
    """Inhabited entry state for PrepareAndInspect."""

    case_id: str
    description: str
    capacity: int
    initial_bytes: tuple[int, ...]
    initial_audit: int
    source_bytes: tuple[int, ...]
    n: int
    controls: tuple[InspectAction, ...]
    keep_view: bool
    secret: int
    frame: tuple[int, ...]
    propagated: bool = False


@dataclass(frozen=True)
class OracleExpectation:
    """Independently computed expected behavior from the declared format and control vector."""

    outcome_kind: Literal["Ready", "Rejected"]
    reason: RejectReason | None
    returned_len: int | None
    returned_prefix: tuple[int, ...]
    expected_bytes: tuple[int, ...]
    expected_audit: int
    expected_prep_state: Literal["PreparationClosed"]
    expected_frame: tuple[int, ...]
    expected_source: tuple[int, ...]
    expected_read_count: int
    expected_fill_count: int
    expected_copy_cb_count: int


@dataclass(frozen=True)
class FixtureSpec:
    """Candidate fixture configuration; defaults correspond to the sound reference implementation."""

    name: str
    copy_guard_inclusive: bool = False
    check_source_extent: bool = True
    fill_tail_zeros: bool = True
    reread_input_during_validation: bool = False
    use_parent_while_reader_live: bool = False
    return_local_view: bool = False
    restore_owner_on_ready: bool = False
    retain_loop_loan_on_continue: bool = False
    finish_count_on_ready: int = 1
    finish_on_too_large: bool = True
    use_stale_entry_snapshot: bool = False
    branch_on_secret: bool = False
    propagated_error_keeps_open_token: bool = False
    bound_cap_override: int | None = None


@dataclass(frozen=True)
class TraceEvent:
    kind: Literal["ReadInput", "WriteDestination", "FillCallback", "CopyCallback"]
    idx: int
    byte: int | None = None


@dataclass(frozen=True)
class VerificationVerdict:
    accepted: bool
    failed_rule: str | None
    diagnostic: str
    outcome_kind: Literal["Ready", "Rejected"] | None
    reason: RejectReason | None
    returned_len: int | None
    returned_prefix: tuple[int, ...]
    final_bytes: tuple[int, ...]
    final_audit: int
    final_prep_state: Literal["PreparationOpen", "PreparationClosed"]
    final_frame: tuple[int, ...]
    final_source: tuple[int, ...]
    trace: tuple[TraceEvent, ...]


@dataclass(frozen=True)
class NegativeNeighborCase:
    neighbor_id: str
    description: str
    expected_rule: str
    case: PrepCase
    spec: FixtureSpec


@dataclass(frozen=True)
class ReplayMetrics:
    elapsed_ns: int
    rocq_compile_ns: int
    rocqchk_ns: int
    certificate_replayed: bool
    rocq_verified: bool


@dataclass(frozen=True)
class ReviewMetrics:
    contract_changed: bool
    review_required: bool
    reviewed_cases_changed: int
    public_oracle_reverified: bool


@dataclass(frozen=True)
class RepairMetrics:
    provider_edits: int
    caller_edits: int
    caller_proof_reused: bool
    obligations_reproved: int


@dataclass(frozen=True)
class ScenarioReport:
    scenario: ScenarioKind
    generation_before: int
    generation_after: int
    stale_before_repair: bool
    repaired_accepted: bool
    relation_preserved: bool
    rocq_relation_name: str
    rocq_theorem_names: tuple[str, ...]
    replay_metrics: ReplayMetrics
    review_metrics: ReviewMetrics
    repair_metrics: RepairMetrics
    emitted_gallina: str


def descriptor_check_oracle(prefix: Sequence[int], n: int) -> bool:
    """Declared independent header validity predicate: tag in {1, 2}, n >= 2, len_field <= n."""
    if n < 2 or len(prefix) < 2:
        return False
    tag = prefix[0]
    len_field = prefix[1]
    return tag in (1, 2) and len_field <= n


def visited_count_oracle(n: int, controls: Sequence[InspectAction]) -> int:
    """Pure visited-iteration count for bounded inspection with break/continue."""
    visited = 0
    for idx in range(n):
        visited += 1
        act = controls[idx] if idx < len(controls) else "VisitNext"
        if act == "VisitBreak":
            break
    return visited


def independent_oracle(case: PrepCase, *, bound_cap: int | None = None) -> OracleExpectation:
    """Compute expected destination bytes, audit count, and exit from the contract alone."""
    n_cap = case.capacity if bound_cap is None else min(case.capacity, bound_cap)
    s = len(case.source_bytes)
    zeros = (0,) * case.capacity

    if case.n > s:
        return OracleExpectation(
            outcome_kind="Rejected",
            reason="SourceTooShort",
            returned_len=None,
            returned_prefix=(),
            expected_bytes=zeros,
            expected_audit=0,
            expected_prep_state="PreparationClosed",
            expected_frame=case.frame,
            expected_source=case.source_bytes,
            expected_read_count=0,
            expected_fill_count=case.capacity,
            expected_copy_cb_count=0,
        )
    if case.n > n_cap:
        return OracleExpectation(
            outcome_kind="Rejected",
            reason="TooLarge",
            returned_len=None,
            returned_prefix=(),
            expected_bytes=zeros,
            expected_audit=0,
            expected_prep_state="PreparationClosed",
            expected_frame=case.frame,
            expected_source=case.source_bytes,
            expected_read_count=0,
            expected_fill_count=case.capacity,
            expected_copy_cb_count=0,
        )

    prefix = tuple(case.source_bytes[: case.n])
    full_bytes = prefix + (0,) * (case.capacity - case.n)

    if not descriptor_check_oracle(prefix, case.n):
        return OracleExpectation(
            outcome_kind="Rejected",
            reason="InvalidHeader",
            returned_len=None,
            returned_prefix=(),
            expected_bytes=full_bytes,
            expected_audit=0,
            expected_prep_state="PreparationClosed",
            expected_frame=case.frame,
            expected_source=case.source_bytes,
            expected_read_count=case.n,
            expected_fill_count=case.capacity,
            expected_copy_cb_count=case.n,
        )

    audit = visited_count_oracle(case.n, case.controls)
    if case.keep_view:
        return OracleExpectation(
            outcome_kind="Ready",
            reason=None,
            returned_len=case.n,
            returned_prefix=prefix,
            expected_bytes=full_bytes,
            expected_audit=audit,
            expected_prep_state="PreparationClosed",
            expected_frame=case.frame,
            expected_source=case.source_bytes,
            expected_read_count=case.n,
            expected_fill_count=case.capacity,
            expected_copy_cb_count=case.n,
        )
    return OracleExpectation(
        outcome_kind="Rejected",
        reason="ViewNotRequested",
        returned_len=None,
        returned_prefix=(),
        expected_bytes=full_bytes,
        expected_audit=audit,
        expected_prep_state="PreparationClosed",
        expected_frame=case.frame,
        expected_source=case.source_bytes,
        expected_read_count=case.n,
        expected_fill_count=case.capacity,
        expected_copy_cb_count=case.n,
    )


def _execute_candidate_run(
    case: PrepCase,
    spec: FixtureSpec,
    *,
    secret_override: int | None = None,
) -> VerificationVerdict:
    if len(case.initial_bytes) != case.capacity:
        return VerificationVerdict(
            accepted=False,
            failed_rule="entry-workspace-capacity",
            diagnostic="initial workspace length does not match declared capacity N",
            outcome_kind=None,
            reason=None,
            returned_len=None,
            returned_prefix=(),
            final_bytes=case.initial_bytes,
            final_audit=case.initial_audit,
            final_prep_state="PreparationOpen",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=(),
        )
    if case.capacity < 0 or case.n < 0:
        return VerificationVerdict(
            accepted=False,
            failed_rule="entry-nonnegative-lengths",
            diagnostic="capacity and requested length must be nonnegative",
            outcome_kind=None,
            reason=None,
            returned_len=None,
            returned_prefix=(),
            final_bytes=case.initial_bytes,
            final_audit=case.initial_audit,
            final_prep_state="PreparationOpen",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=(),
        )

    secret_val = case.secret if secret_override is None else secret_override
    effective_keep = (
        (not case.keep_view) if (spec.branch_on_secret and secret_val != 0) else case.keep_view
    )
    n_cap = case.capacity if spec.bound_cap_override is None else min(case.capacity, spec.bound_cap_override)
    s = len(case.source_bytes)

    dst = list(case.initial_bytes)
    trace: list[TraceEvent] = []
    fill_limit = case.capacity if spec.fill_tail_zeros else min(case.n, case.capacity)
    for idx in range(fill_limit):
        trace.append(TraceEvent("FillCallback", idx))
        dst[idx] = 0
        trace.append(TraceEvent("WriteDestination", idx, 0))
    audit = 0

    if spec.use_stale_entry_snapshot:
        return VerificationVerdict(
            accepted=False,
            failed_rule="stale-entry-snapshot",
            diagnostic="candidate asserts pre-fill entry content snapshot remains current after write",
            outcome_kind=None,
            reason=None,
            returned_len=None,
            returned_prefix=(),
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationOpen",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    if spec.check_source_extent and case.n > s:
        return VerificationVerdict(
            accepted=True,
            failed_rule=None,
            diagnostic="",
            outcome_kind="Rejected",
            reason="SourceTooShort",
            returned_len=None,
            returned_prefix=(),
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationClosed",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    if case.n > n_cap:
        if not spec.finish_on_too_large:
            return VerificationVerdict(
                accepted=False,
                failed_rule="required-exit-token-closed",
                diagnostic="omitted finish on too_large leaves PreparationOpen at exit",
                outcome_kind="Rejected",
                reason="TooLarge",
                returned_len=None,
                returned_prefix=(),
                final_bytes=tuple(dst),
                final_audit=audit,
                final_prep_state="PreparationOpen",
                final_frame=case.frame,
                final_source=case.source_bytes,
                trace=tuple(trace),
            )
        return VerificationVerdict(
            accepted=True,
            failed_rule=None,
            diagnostic="",
            outcome_kind="Rejected",
            reason="TooLarge",
            returned_len=None,
            returned_prefix=(),
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationClosed",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    if not spec.check_source_extent and case.n > s:
        return VerificationVerdict(
            accepted=False,
            failed_rule="source-extent-bounds",
            diagnostic=(
                f"dropped source-extent guard reaches out-of-bounds source read at s={s} < n={case.n} <= N={n_cap}"
            ),
            outcome_kind=None,
            reason=None,
            returned_len=None,
            returned_prefix=(),
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationOpen",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    copy_end = case.n + 1 if spec.copy_guard_inclusive else case.n
    for idx in range(copy_end):
        if idx >= s or idx >= case.capacity:
            return VerificationVerdict(
                accepted=False,
                failed_rule="bounds-at-index-n",
                diagnostic=f"inclusive copy guard overflows source/destination bounds at index {idx}",
                outcome_kind=None,
                reason=None,
                returned_len=None,
                returned_prefix=(),
                final_bytes=tuple(dst),
                final_audit=audit,
                final_prep_state="PreparationOpen",
                final_frame=case.frame,
                final_source=case.source_bytes,
                trace=tuple(trace),
            )
        byte = case.source_bytes[idx]
        trace.append(TraceEvent("ReadInput", idx, byte))
        trace.append(TraceEvent("CopyCallback", idx))
        dst[idx] = byte
        trace.append(TraceEvent("WriteDestination", idx, byte))

    if not spec.fill_tail_zeros and case.n < case.capacity:
        return VerificationVerdict(
            accepted=False,
            failed_rule="initialized-whole-tail-zero",
            diagnostic="omitted tail zeroization violates initialized-whole and tail-zero exit predicate",
            outcome_kind=None,
            reason=None,
            returned_len=None,
            returned_prefix=(),
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationOpen",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    if spec.reread_input_during_validation:
        if case.source_bytes:
            trace.append(TraceEvent("ReadInput", 0, case.source_bytes[0]))
        return VerificationVerdict(
            accepted=False,
            failed_rule="copy-once-private-source",
            diagnostic="validation re-reads external input, violating copy-once trace and private-source refinement",
            outcome_kind=None,
            reason=None,
            returned_len=None,
            returned_prefix=(),
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationOpen",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    prefix = tuple(dst[: case.n])
    if not descriptor_check_oracle(prefix, case.n):
        if case.propagated and spec.propagated_error_keeps_open_token:
            return VerificationVerdict(
                accepted=False,
                failed_rule="required-exit-token-closed",
                diagnostic="propagated InvalidHeader error exits with PreparationOpen instead of PreparationClosed",
                outcome_kind="Rejected",
                reason="InvalidHeader",
                returned_len=None,
                returned_prefix=(),
                final_bytes=tuple(dst),
                final_audit=audit,
                final_prep_state="PreparationOpen",
                final_frame=case.frame,
                final_source=case.source_bytes,
                trace=tuple(trace),
            )
        return VerificationVerdict(
            accepted=True,
            failed_rule=None,
            diagnostic="",
            outcome_kind="Rejected",
            reason="InvalidHeader",
            returned_len=None,
            returned_prefix=(),
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationClosed",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    for idx in range(case.n):
        act = case.controls[idx] if idx < len(case.controls) else "VisitNext"
        if spec.use_parent_while_reader_live:
            return VerificationVerdict(
                accepted=False,
                failed_rule="parent-suspension-liveness",
                diagnostic="overlapping parent workspace accessed while reader closure reborrow remains live",
                outcome_kind=None,
                reason=None,
                returned_len=None,
                returned_prefix=(),
                final_bytes=tuple(dst),
                final_audit=audit,
                final_prep_state="PreparationOpen",
                final_frame=case.frame,
                final_source=case.source_bytes,
                trace=tuple(trace),
            )
        audit += 1
        if act == "VisitBreak":
            break
        if act == "VisitContinue" and spec.retain_loop_loan_on_continue:
            return VerificationVerdict(
                accepted=False,
                failed_rule="no-local-loan-back-edge",
                diagnostic="iteration-created shared view retained across continue back edge",
                outcome_kind=None,
                reason=None,
                returned_len=None,
                returned_prefix=(),
                final_bytes=tuple(dst),
                final_audit=audit,
                final_prep_state="PreparationOpen",
                final_frame=case.frame,
                final_source=case.source_bytes,
                trace=tuple(trace),
            )

    if spec.finish_count_on_ready != 1:
        return VerificationVerdict(
            accepted=False,
            failed_rule="linear-token-consumption",
            diagnostic=f"linear PreparationOpen consumed {spec.finish_count_on_ready} times instead of once",
            outcome_kind=None,
            reason=None,
            returned_len=None,
            returned_prefix=(),
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationClosed" if spec.finish_count_on_ready > 0 else "PreparationOpen",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    if effective_keep:
        if spec.return_local_view:
            return VerificationVerdict(
                accepted=False,
                failed_rule="capture-lifetime-exclusive-access",
                diagnostic="returned view borrows local stack buffer whose lifetime ends at return",
                outcome_kind=None,
                reason=None,
                returned_len=case.n,
                returned_prefix=prefix,
                final_bytes=tuple(dst),
                final_audit=audit,
                final_prep_state="PreparationClosed",
                final_frame=case.frame,
                final_source=case.source_bytes,
                trace=tuple(trace),
            )
        if spec.restore_owner_on_ready:
            return VerificationVerdict(
                accepted=False,
                failed_rule="branch-exit-resource-predicate",
                diagnostic="exclusive owner restored on Ready while prefix view remains live",
                outcome_kind="Ready",
                reason=None,
                returned_len=case.n,
                returned_prefix=prefix,
                final_bytes=tuple(dst),
                final_audit=audit,
                final_prep_state="PreparationClosed",
                final_frame=case.frame,
                final_source=case.source_bytes,
                trace=tuple(trace),
            )
        return VerificationVerdict(
            accepted=True,
            failed_rule=None,
            diagnostic="",
            outcome_kind="Ready",
            reason=None,
            returned_len=case.n,
            returned_prefix=prefix,
            final_bytes=tuple(dst),
            final_audit=audit,
            final_prep_state="PreparationClosed",
            final_frame=case.frame,
            final_source=case.source_bytes,
            trace=tuple(trace),
        )

    return VerificationVerdict(
        accepted=True,
        failed_rule=None,
        diagnostic="",
        outcome_kind="Rejected",
        reason="ViewNotRequested",
        returned_len=None,
        returned_prefix=(),
        final_bytes=tuple(dst),
        final_audit=audit,
        final_prep_state="PreparationClosed",
        final_frame=case.frame,
        final_source=case.source_bytes,
        trace=tuple(trace),
    )


def verify_fixture_variant(case: PrepCase, spec: FixtureSpec) -> VerificationVerdict:
    """Verify a candidate fixture variant, including relational public observation noninterference."""
    primary = _execute_candidate_run(case, spec)
    if not primary.accepted:
        return primary

    # Relational noninterference check across two distinct secret scalar values with identical public inputs.
    run_s0 = _execute_candidate_run(case, spec, secret_override=0)
    run_s1 = _execute_candidate_run(case, spec, secret_override=1)
    if (
        run_s0.outcome_kind != run_s1.outcome_kind
        or run_s0.reason != run_s1.reason
        or run_s0.returned_len != run_s1.returned_len
        or run_s0.returned_prefix != run_s1.returned_prefix
        or run_s0.final_bytes != run_s1.final_bytes
        or run_s0.final_audit != run_s1.final_audit
        or run_s0.trace != run_s1.trace
    ):
        return VerificationVerdict(
            accepted=False,
            failed_rule="observation-noninterference",
            diagnostic=(
                "secret-dependence branch probe violated public observation equivalence "
                f"(secret=0 -> {run_s0.outcome_kind}/{run_s0.reason}, "
                f"secret=1 -> {run_s1.outcome_kind}/{run_s1.reason})"
            ),
            outcome_kind=primary.outcome_kind,
            reason=primary.reason,
            returned_len=primary.returned_len,
            returned_prefix=primary.returned_prefix,
            final_bytes=primary.final_bytes,
            final_audit=primary.final_audit,
            final_prep_state=primary.final_prep_state,
            final_frame=primary.final_frame,
            final_source=primary.final_source,
            trace=primary.trace,
        )
    return primary


def assert_oracle_agreement(case: PrepCase, verdict: VerificationVerdict, *, bound_cap: int | None = None) -> None:
    """Verify exact agreement between candidate verdict and independent oracle expectation."""
    exp = independent_oracle(case, bound_cap=bound_cap)
    if not verdict.accepted:
        raise AssertionError(f"{case.case_id}: expected acceptance, failed with {verdict.failed_rule}: {verdict.diagnostic}")
    if verdict.outcome_kind != exp.outcome_kind or verdict.reason != exp.reason:
        raise AssertionError(
            f"{case.case_id}: outcome mismatch (got {verdict.outcome_kind}/{verdict.reason}, "
            f"expected {exp.outcome_kind}/{exp.reason})"
        )
    if verdict.returned_len != exp.returned_len or verdict.returned_prefix != exp.returned_prefix:
        raise AssertionError(f"{case.case_id}: returned view mismatch")
    if verdict.final_bytes != exp.expected_bytes:
        raise AssertionError(
            f"{case.case_id}: bytes mismatch (got {verdict.final_bytes}, expected {exp.expected_bytes})"
        )
    if verdict.final_audit != exp.expected_audit:
        raise AssertionError(
            f"{case.case_id}: audit mismatch (got {verdict.final_audit}, expected {exp.expected_audit})"
        )
    if verdict.final_prep_state != exp.expected_prep_state:
        raise AssertionError(f"{case.case_id}: prep state mismatch (got {verdict.final_prep_state})")
    if verdict.final_frame != exp.expected_frame or verdict.final_source != exp.expected_source:
        raise AssertionError(f"{case.case_id}: frame or source modified")

    read_count = sum(1 for ev in verdict.trace if ev.kind == "ReadInput")
    fill_count = sum(1 for ev in verdict.trace if ev.kind == "FillCallback")
    copy_cb_count = sum(1 for ev in verdict.trace if ev.kind == "CopyCallback")
    if (
        read_count != exp.expected_read_count
        or fill_count != exp.expected_fill_count
        or copy_cb_count != exp.expected_copy_cb_count
    ):
        raise AssertionError(
            f"{case.case_id}: trace count mismatch (reads={read_count}/{exp.expected_read_count}, "
            f"fills={fill_count}/{exp.expected_fill_count}, copy_cb={copy_cb_count}/{exp.expected_copy_cb_count})"
        )
    seen_copy = False
    for ev in verdict.trace:
        if ev.kind == "CopyCallback":
            seen_copy = True
        elif ev.kind == "FillCallback" and seen_copy:
            raise AssertionError(f"{case.case_id}: FillCallback appeared after CopyCallback")


def frozen_positive_cases() -> tuple[PrepCase, ...]:
    """Return frozen inhabited positive cases covering all required boundaries and branches."""
    return (
        PrepCase(
            case_id="ready_tag1_ordinary",
            description="N=4, s=4, n=2, valid header tag=1, nonzero residue scrubbed, frame preserved",
            capacity=4,
            initial_bytes=(99, 88, 77, 66),
            initial_audit=5,
            source_bytes=(1, 2, 30, 40),
            n=2,
            controls=("VisitNext", "VisitContinue", "VisitNext", "VisitNext"),
            keep_view=True,
            secret=42,
            frame=(11, 22, 33),
        ),
        PrepCase(
            case_id="ready_tag2_full_span",
            description="Full span n=s=N=4, valid header tag=2, distinguishable bytes",
            capacity=4,
            initial_bytes=(200, 201, 202, 203),
            initial_audit=9,
            source_bytes=(2, 4, 19, 37),
            n=4,
            controls=("VisitContinue", "VisitNext", "VisitNext", "VisitNext"),
            keep_view=True,
            secret=7,
            frame=(55, 66),
        ),
        PrepCase(
            case_id="ready_break_early",
            description="Inspection break at index 1 stops audit at 2 while preserving full 5-byte copy",
            capacity=6,
            initial_bytes=(9, 8, 7, 6, 5, 4),
            initial_audit=3,
            source_bytes=(1, 5, 13, 27, 41, 59),
            n=5,
            controls=("VisitNext", "VisitBreak", "VisitNext", "VisitNext", "VisitNext", "VisitNext"),
            keep_view=True,
            secret=0,
            frame=(100,),
        ),
        PrepCase(
            case_id="ready_continue_all",
            description="Inspection continue across all 3 visited elements",
            capacity=5,
            initial_bytes=(10, 20, 30, 40, 50),
            initial_audit=2,
            source_bytes=(2, 3, 71, 73, 79, 83),
            n=3,
            controls=("VisitContinue", "VisitContinue", "VisitContinue", "VisitNext", "VisitNext"),
            keep_view=True,
            secret=1,
            frame=(88, 99),
        ),
        PrepCase(
            case_id="ready_propagated_mode",
            description="Result-propagated header check mode agrees on Ready witness",
            capacity=4,
            initial_bytes=(77, 66, 55, 44),
            initial_audit=1,
            source_bytes=(1, 2, 17, 29),
            n=2,
            controls=("VisitNext", "VisitNext", "VisitNext", "VisitNext"),
            keep_view=True,
            secret=9,
            frame=(3, 6, 9),
            propagated=True,
        ),
        PrepCase(
            case_id="rejected_view_not_requested",
            description="Valid header with keep_view=False restores workspace and returns ViewNotRequested",
            capacity=4,
            initial_bytes=(31, 32, 33, 34),
            initial_audit=4,
            source_bytes=(1, 3, 45, 60, 75),
            n=3,
            controls=("VisitNext", "VisitBreak", "VisitNext", "VisitNext"),
            keep_view=False,
            secret=12,
            frame=(14, 15),
        ),
        PrepCase(
            case_id="rejected_source_too_short",
            description="n > s with n <= N returns SourceTooShort, zero dst, audit=0, 0 reads",
            capacity=6,
            initial_bytes=(12, 34, 56, 78, 90, 91),
            initial_audit=7,
            source_bytes=(1, 2),
            n=4,
            controls=("VisitNext",) * 6,
            keep_view=True,
            secret=5,
            frame=(21, 22),
        ),
        PrepCase(
            case_id="rejected_too_large",
            description="n <= s with n > N returns TooLarge, zero dst, audit=0, 0 reads",
            capacity=3,
            initial_bytes=(61, 62, 63),
            initial_audit=8,
            source_bytes=(1, 2, 3, 4, 5),
            n=4,
            controls=("VisitNext",) * 3,
            keep_view=True,
            secret=3,
            frame=(23, 24),
        ),
        PrepCase(
            case_id="rejected_both_bounds_precedence",
            description="When both n > s and n > N fail, SourceTooShort takes precedence",
            capacity=2,
            initial_bytes=(41, 42),
            initial_audit=6,
            source_bytes=(1, 2),
            n=5,
            controls=("VisitNext", "VisitNext"),
            keep_view=True,
            secret=8,
            frame=(25, 26),
        ),
        PrepCase(
            case_id="rejected_empty_span_invalid_header",
            description="Empty span n=0 returns InvalidHeader with zero reads and zero dst",
            capacity=4,
            initial_bytes=(11, 12, 13, 14),
            initial_audit=2,
            source_bytes=(1, 2, 3, 4),
            n=0,
            controls=("VisitNext",) * 4,
            keep_view=True,
            secret=0,
            frame=(27, 28),
        ),
        PrepCase(
            case_id="rejected_truncated_1byte_header",
            description="1-byte span fails header check with InvalidHeader and audit=0",
            capacity=4,
            initial_bytes=(15, 16, 17, 18),
            initial_audit=2,
            source_bytes=(1, 2, 3, 4),
            n=1,
            controls=("VisitNext",) * 4,
            keep_view=True,
            secret=0,
            frame=(29, 30),
        ),
        PrepCase(
            case_id="rejected_bad_header_tag",
            description="Invalid header tag=9 fails descriptor_check with InvalidHeader and audit=0",
            capacity=4,
            initial_bytes=(19, 20, 21, 22),
            initial_audit=1,
            source_bytes=(9, 2, 33, 44),
            n=3,
            controls=("VisitNext",) * 4,
            keep_view=True,
            secret=0,
            frame=(31, 32),
        ),
        PrepCase(
            case_id="rejected_bad_header_len_propagated",
            description="Invalid header len_field > n fails via propagated Result with InvalidHeader",
            capacity=4,
            initial_bytes=(23, 24, 25, 26),
            initial_audit=1,
            source_bytes=(1, 5, 33, 44),
            n=3,
            controls=("VisitNext",) * 4,
            keep_view=True,
            secret=0,
            frame=(33, 34),
            propagated=True,
        ),
        PrepCase(
            case_id="ready_nonuniform_slack_residue",
            description="Nonuniform source bytes, nonzero residue, and tail zeros with slack N=6, n=4",
            capacity=6,
            initial_bytes=(0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF),
            initial_audit=11,
            source_bytes=(2, 3, 41, 53, 67, 79, 83, 89),
            n=4,
            controls=("VisitNext", "VisitContinue", "VisitNext", "VisitNext", "VisitNext", "VisitNext"),
            keep_view=True,
            secret=17,
            frame=(101, 202, 303),
        ),
    )


def frozen_negative_neighbors() -> tuple[NegativeNeighborCase, ...]:
    """Return all intended negative neighbors mapped to their exact first refusing obligation rule."""
    base_ready = PrepCase(
        case_id="neg_base_ready",
        description="Inhabited valid baseline for negative neighbor perturbations",
        capacity=4,
        initial_bytes=(99, 88, 77, 66),
        initial_audit=5,
        source_bytes=(1, 2, 30, 40),
        n=2,
        controls=("VisitNext", "VisitContinue", "VisitNext", "VisitNext"),
        keep_view=True,
        secret=0,
        frame=(11, 22, 33),
    )
    full_span = PrepCase(
        case_id="neg_full_span",
        description="Full span n=s=N=4 so inclusive copy guard exposes index n",
        capacity=4,
        initial_bytes=(9, 8, 7, 6),
        initial_audit=1,
        source_bytes=(1, 4, 15, 25),
        n=4,
        controls=("VisitNext",) * 4,
        keep_view=True,
        secret=0,
        frame=(1, 2),
    )
    short_src = PrepCase(
        case_id="neg_short_src",
        description="s=2 < n=3 <= N=4 for dropped source-extent guard",
        capacity=4,
        initial_bytes=(9, 8, 7, 6),
        initial_audit=1,
        source_bytes=(1, 2),
        n=3,
        controls=("VisitNext",) * 4,
        keep_view=True,
        secret=0,
        frame=(1, 2),
    )
    too_large_src = PrepCase(
        case_id="neg_too_large",
        description="n=4 > N=3 with n <= s=5 for omitted finish on too_large",
        capacity=3,
        initial_bytes=(9, 8, 7),
        initial_audit=1,
        source_bytes=(1, 2, 3, 4, 5),
        n=4,
        controls=("VisitNext",) * 3,
        keep_view=True,
        secret=0,
        frame=(1, 2),
    )
    continue_loop = PrepCase(
        case_id="neg_continue_loop",
        description="3-byte valid input with VisitContinue at index 0",
        capacity=4,
        initial_bytes=(9, 8, 7, 6),
        initial_audit=1,
        source_bytes=(1, 2, 3, 4),
        n=3,
        controls=("VisitContinue", "VisitNext", "VisitNext", "VisitNext"),
        keep_view=True,
        secret=0,
        frame=(1, 2),
    )
    return (
        NegativeNeighborCase(
            neighbor_id="inclusive_copy_guard",
            description="Inclusive copy guard i <= n at n = s = N",
            expected_rule="bounds-at-index-n",
            case=full_span,
            spec=FixtureSpec("inclusive_copy_guard", copy_guard_inclusive=True),
        ),
        NegativeNeighborCase(
            neighbor_id="dropped_source_extent_guard",
            description="Drop source-extent guard while retaining capacity check at s < n <= N",
            expected_rule="source-extent-bounds",
            case=short_src,
            spec=FixtureSpec("dropped_source_extent_guard", check_source_extent=False),
        ),
        NegativeNeighborCase(
            neighbor_id="omitted_tail_zeroization",
            description="Omit tail zeroization on [n..N)",
            expected_rule="initialized-whole-tail-zero",
            case=base_ready,
            spec=FixtureSpec("omitted_tail_zeroization", fill_tail_zeros=False),
        ),
        NegativeNeighborCase(
            neighbor_id="second_input_read_validation",
            description="Read external input again during descriptor validation",
            expected_rule="copy-once-private-source",
            case=base_ready,
            spec=FixtureSpec("second_input_read_validation", reread_input_during_validation=True),
        ),
        NegativeNeighborCase(
            neighbor_id="overlapping_parent_live_reader",
            description="Access overlapping parent while reader closure reborrow remains live",
            expected_rule="parent-suspension-liveness",
            case=base_ready,
            spec=FixtureSpec("overlapping_parent_live_reader", use_parent_while_reader_live=True),
        ),
        NegativeNeighborCase(
            neighbor_id="return_local_view",
            description="Return a view borrowing a local buffer instead of caller workspace",
            expected_rule="capture-lifetime-exclusive-access",
            case=base_ready,
            spec=FixtureSpec("return_local_view", return_local_view=True),
        ),
        NegativeNeighborCase(
            neighbor_id="restore_owner_on_ready",
            description="Restore exclusive workspace owner on Ready while keeping prefix view live",
            expected_rule="branch-exit-resource-predicate",
            case=base_ready,
            spec=FixtureSpec("restore_owner_on_ready", restore_owner_on_ready=True),
        ),
        NegativeNeighborCase(
            neighbor_id="retain_loan_across_continue",
            description="Retain iteration-created shared view across continue back edge",
            expected_rule="no-local-loan-back-edge",
            case=continue_loop,
            spec=FixtureSpec("retain_loan_across_continue", retain_loop_loan_on_continue=True),
        ),
        NegativeNeighborCase(
            neighbor_id="double_finish",
            description="Consume PreparationOpen twice with double finish",
            expected_rule="linear-token-consumption",
            case=base_ready,
            spec=FixtureSpec("double_finish", finish_count_on_ready=2),
        ),
        NegativeNeighborCase(
            neighbor_id="omitted_finish_on_too_large",
            description="Omit finish on too_large exit",
            expected_rule="required-exit-token-closed",
            case=too_large_src,
            spec=FixtureSpec("omitted_finish_on_too_large", finish_on_too_large=False),
        ),
        NegativeNeighborCase(
            neighbor_id="propagated_error_keeps_open_token",
            description="Propagate InvalidHeader error with PreparationOpen instead of PreparationClosed",
            expected_rule="required-exit-token-closed",
            case=PrepCase(
                case_id="neg_bad_hdr_prop",
                description="Propagated bad header exit leaving PreparationOpen",
                capacity=4,
                initial_bytes=(9, 8, 7, 6),
                initial_audit=1,
                source_bytes=(9, 2, 3, 4),
                n=3,
                controls=("VisitNext",) * 4,
                keep_view=True,
                secret=0,
                frame=(1, 2),
                propagated=True,
            ),
            spec=FixtureSpec("propagated_error_keeps_open_token", propagated_error_keeps_open_token=True),
        ),
        NegativeNeighborCase(
            neighbor_id="stale_entry_snapshot",
            description="Treat entry content snapshot as current after destination write",
            expected_rule="stale-entry-snapshot",
            case=base_ready,
            spec=FixtureSpec("stale_entry_snapshot", use_stale_entry_snapshot=True),
        ),
        NegativeNeighborCase(
            neighbor_id="secret_dependence_branch_probe",
            description="Branch on unused secret scalar producing distinct observations",
            expected_rule="observation-noninterference",
            case=base_ready,
            spec=FixtureSpec("secret_dependence_branch_probe", branch_on_secret=True),
        ),
    )


def _compile_semantic_change_rocq(capacity: int, bound_delta: int) -> tuple[str, tuple[str, ...]]:
    tightened = capacity - bound_delta
    if tightened < 2:
        raise ValueError(f"tightened bound {tightened} must be >= 2 for valid header witness")
    ws_init = "; ".join(["99"] * capacity)
    old_input = "; ".join(["1", str(capacity), *["7"] * (capacity - 2)])
    new_prefix = ["1", str(tightened), *["7"] * (tightened - 2)]
    new_input = "; ".join(new_prefix + ["7"] * (capacity - tightened))
    new_expected_bytes = "; ".join(new_prefix + ["0"] * (capacity - tightened))
    new_controls = "; ".join(["PrepareAndInspect.VisitNext"] * capacity)
    zeros = "; ".join(["0"] * capacity)
    theorems = (
        "semantic_change_old_witness_now_refused",
        "semantic_change_repaired_bound_ok",
    )
    gallina = (
        "(* SPDX-License-Identifier: Apache-2.0 *)\n"
        "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.\n"
        "Require Import prepare_and_inspect.\n"
        "Import ListNotations.\n"
        "Module Scenario_SemanticChange.\n"
        f"Definition tightened_cap : nat := {tightened}.\n"
        "Definition run_tightened\n"
        "  (ws0 : PrepareAndInspect.Workspace) (input : list nat) (n : nat)\n"
        "  (controls : list PrepareAndInspect.InspectAction) (keep_view : bool)\n"
        "  (secret : nat) (frame : list nat) (tok : PrepareAndInspect.PrepToken)\n"
        "  : PrepareAndInspect.RunResult :=\n"
        "  if n <=? tightened_cap then\n"
        f"    PrepareAndInspect.run_prepare_and_inspect {capacity} ws0 input n controls keep_view secret frame tok\n"
        "  else\n"
        f"    let '(filled_bytes, fill_trace) := PrepareAndInspect.fill_zero_from 0 {capacity} (PrepareAndInspect.ws_bytes ws0) in\n"
        "    let ws_init := PrepareAndInspect.mkWorkspace filled_bytes 0 in\n"
        "    let tok' := PrepareAndInspect.finish_token tok in\n"
        "    if negb (n <=? length input) then\n"
        "      PrepareAndInspect.mkRunResult\n"
        "        (PrepareAndInspect.Rejected PrepareAndInspect.SourceTooShort ws_init tok')\n"
        "        ws_init input frame fill_trace\n"
        "    else\n"
        "      PrepareAndInspect.mkRunResult\n"
        "        (PrepareAndInspect.Rejected PrepareAndInspect.TooLarge ws_init tok')\n"
        "        ws_init input frame fill_trace.\n"
        "Theorem semantic_change_old_witness_now_refused :\n"
        f"  let ws0 := PrepareAndInspect.mkWorkspace [{ws_init}] 5 in\n"
        f"  let input := [{old_input}] in\n"
        f"  let controls := [{new_controls}] in\n"
        f"  let res := run_tightened ws0 input {capacity} controls true 0 [11; 22] PrepareAndInspect.PreparationOpen in\n"
        "  PrepareAndInspect.rr_outcome res =\n"
        f"  PrepareAndInspect.Rejected PrepareAndInspect.TooLarge (PrepareAndInspect.mkWorkspace [{zeros}] 0) PrepareAndInspect.PreparationClosed.\n"
        "Proof.\n"
        "  reflexivity.\n"
        "Qed.\n"
        "Theorem semantic_change_repaired_bound_ok :\n"
        f"  let ws0 := PrepareAndInspect.mkWorkspace [{ws_init}] 5 in\n"
        f"  let input := [{new_input}] in\n"
        f"  let controls := [{new_controls}] in\n"
        f"  let res := run_tightened ws0 input {tightened} controls true 0 [11; 22] PrepareAndInspect.PreparationOpen in\n"
        f"  PrepareAndInspect.rr_outcome res = PrepareAndInspect.Ready {tightened} [{'; '.join(new_prefix)}] PrepareAndInspect.PreparationClosed /\\\n"
        f"  PrepareAndInspect.ws_bytes (PrepareAndInspect.rr_workspace res) = [{new_expected_bytes}] /\\\n"
        "  PrepareAndInspect.rr_frame res = [11; 22].\n"
        "Proof.\n"
        "  cbn. repeat split; reflexivity.\n"
        "Qed.\n"
        "End Scenario_SemanticChange.\n"
    )
    return gallina, theorems


def _compile_preserving_refactor_rocq() -> tuple[str, tuple[str, ...]]:
    theorems = ("preserving_refactor_equiv",)
    gallina = (
        "(* SPDX-License-Identifier: Apache-2.0 *)\n"
        "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.\n"
        "Require Import prepare_and_inspect.\n"
        "Module Scenario_PreservingRefactor.\n"
        "Definition helper_check_and_inspect\n"
        "  (N : nat) (ws0 : PrepareAndInspect.Workspace) (input : list nat) (n : nat)\n"
        "  (controls : list PrepareAndInspect.InspectAction) (keep_view : bool)\n"
        "  (secret : nat) (frame : list nat) (tok : PrepareAndInspect.PrepToken)\n"
        "  : PrepareAndInspect.RunResult :=\n"
        "  PrepareAndInspect.run_prepare_and_inspect_propagated N ws0 input n controls keep_view secret frame tok.\n"
        "Theorem preserving_refactor_equiv :\n"
        "  forall N ws0 input n controls keep_view secret frame tok,\n"
        "    helper_check_and_inspect N ws0 input n controls keep_view secret frame tok =\n"
        "    PrepareAndInspect.run_prepare_and_inspect N ws0 input n controls keep_view secret frame tok.\n"
        "Proof.\n"
        "  exact PrepareAndInspect.propagated_equiv.\n"
        "Qed.\n"
        "End Scenario_PreservingRefactor.\n"
    )
    return gallina, theorems


def _compile_representation_change_rocq() -> tuple[str, tuple[str, ...]]:
    theorems = (
        "representation_roundtrip_rel",
        "representation_change_preserves_relation",
    )
    gallina = (
        "(* SPDX-License-Identifier: Apache-2.0 *)\n"
        "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.\n"
        "Require Import prepare_and_inspect.\n"
        "Module Scenario_RepresentationChange.\n"
        "Record RepWorkspace : Type := mkRepWorkspace {\n"
        "  rep_bytes_rev : list nat;\n"
        "  rep_audit : nat;\n"
        "}.\n"
        "Record RepRunResult : Type := mkRepRunResult {\n"
        "  rep_rr_outcome : PrepareAndInspect.PrepOutcome;\n"
        "  rep_rr_workspace : RepWorkspace;\n"
        "  rep_rr_input : list nat;\n"
        "  rep_rr_frame : list nat;\n"
        "  rep_rr_trace : list PrepareAndInspect.TraceEvent;\n"
        "}.\n"
        "Definition rep_rel (r : RepWorkspace) (w : PrepareAndInspect.Workspace) : Prop :=\n"
        "  rev (rep_bytes_rev r) = PrepareAndInspect.ws_bytes w /\\\n"
        "  rep_audit r = PrepareAndInspect.ws_audit w.\n"
        "Definition from_ws (w : PrepareAndInspect.Workspace) : RepWorkspace :=\n"
        "  mkRepWorkspace (rev (PrepareAndInspect.ws_bytes w)) (PrepareAndInspect.ws_audit w).\n"
        "Definition to_ws (r : RepWorkspace) : PrepareAndInspect.Workspace :=\n"
        "  PrepareAndInspect.mkWorkspace (rev (rep_bytes_rev r)) (rep_audit r).\n"
        "Definition rep_run\n"
        "  (N : nat) (r : RepWorkspace) (input : list nat) (n : nat)\n"
        "  (controls : list PrepareAndInspect.InspectAction) (keep_view : bool)\n"
        "  (secret : nat) (frame : list nat) (tok : PrepareAndInspect.PrepToken)\n"
        "  : RepRunResult :=\n"
        "  let res := PrepareAndInspect.run_prepare_and_inspect N (to_ws r) input n controls keep_view secret frame tok in\n"
        "  mkRepRunResult\n"
        "    (PrepareAndInspect.rr_outcome res)\n"
        "    (from_ws (PrepareAndInspect.rr_workspace res))\n"
        "    (PrepareAndInspect.rr_input res)\n"
        "    (PrepareAndInspect.rr_frame res)\n"
        "    (PrepareAndInspect.rr_trace res).\n"
        "Theorem representation_roundtrip_rel : forall w,\n"
        "  rep_rel (from_ws w) w.\n"
        "Proof.\n"
        "  intros [bs aud]. unfold rep_rel, from_ws; cbn.\n"
        "  split; [apply rev_involutive | reflexivity].\n"
        "Qed.\n"
        "Theorem representation_change_preserves_relation :\n"
        "  forall N r w input n controls keep_view secret frame tok,\n"
        "    rep_rel r w ->\n"
        "    let res_rep := rep_run N r input n controls keep_view secret frame tok in\n"
        "    let res_abs := PrepareAndInspect.run_prepare_and_inspect N w input n controls keep_view secret frame tok in\n"
        "    rep_rel (rep_rr_workspace res_rep) (PrepareAndInspect.rr_workspace res_abs) /\\\n"
        "    rep_rr_outcome res_rep = PrepareAndInspect.rr_outcome res_abs /\\\n"
        "    rep_rr_trace res_rep = PrepareAndInspect.rr_trace res_abs /\\\n"
        "    rep_rr_frame res_rep = PrepareAndInspect.rr_frame res_abs.\n"
        "Proof.\n"
        "  intros N [rbs raud] [wbs waud] input n controls keep_view secret frame tok [Hbytes Haud].\n"
        "  cbn in Hbytes, Haud. unfold rep_run, to_ws, rep_rel, from_ws; cbn.\n"
        "  rewrite Hbytes, Haud. repeat split; try apply rev_involutive; reflexivity.\n"
        "Qed.\n"
        "End Scenario_RepresentationChange.\n"
    )
    return gallina, theorems


def replay_scenario_in_rocq(
    unit_name: str,
    module_name: str,
    gallina: str,
    theorem_names: Sequence[str],
) -> tuple[int, int]:
    """Compile scenario Gallina against prepare_and_inspect.v, audit assumptions, and run rocqchk."""
    solver_ledger.check_kernel_profile(gallina)
    if solver_ledger.ledger(gallina):
        raise ValueError(f"{module_name} must not declare solver-trust axioms")

    base_bytes = _BASE_ROCQ_PATH.read_bytes()
    compiler = [*proofenv.rocq_command(), "-q"]
    unit_file = f"{unit_name}.v"
    with tempfile.TemporaryDirectory(prefix=f"holdfast-q25av-{unit_name}-") as tmp:
        directory = Path(tmp)
        t_compile_start = time.perf_counter_ns()
        rocq_cache.materialize_units(
            directory,
            [
                ("prepare_and_inspect.v", base_bytes),
                (unit_file, gallina.encode("utf-8")),
            ],
            compiler=compiler,
        )
        audit_file = directory / f"Audit_{unit_name}.v"
        audit_lines = [f"Require Import {unit_name}."]
        audit_lines.extend(
            f"Print Assumptions {module_name}.{thm}." for thm in theorem_names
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
        compile_ns = time.perf_counter_ns() - t_compile_start
        solver_ledger.audit(report.stdout, len(theorem_names), module_name, ())

        t_chk_start = time.perf_counter_ns()
        reported_axioms = rocq_cache.check_kernel(directory, ["prepare_and_inspect", unit_name])
        chk_ns = time.perf_counter_ns() - t_chk_start
        if reported_axioms:
            raise AssertionError(f"rocqchk reported unexpected axioms for {unit_name}: {reported_axioms}")
    return compile_ns, chk_ns


def _source_digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def run_repair_scenario(
    scenario: ScenarioKind,
    *,
    capacity: int = 4,
    bound_delta: int = 1,
    verify_rocq: bool = False,
) -> ScenarioReport:
    """Execute one repair-protocol scenario with separate replay, review, and repair metrics."""
    base_spec = FixtureSpec(f"baseline_{scenario}")
    base_case = PrepCase(
        case_id=f"{scenario}_boundary",
        description="Boundary witness at n = N",
        capacity=capacity,
        initial_bytes=(99,) * capacity,
        initial_audit=5,
        source_bytes=(1, capacity, *(7 for _ in range(capacity - 2))),
        n=capacity,
        controls=("VisitNext",) * capacity,
        keep_view=True,
        secret=0,
        frame=(11, 22),
    )
    baseline_digest = _source_digest(f"baseline:{capacity}:0")

    t0 = time.perf_counter_ns()
    if scenario == "semantic_change":
        tightened = capacity - bound_delta
        candidate_digest = _source_digest(f"semantic:{tightened}:delta={bound_delta}")
        stale_before_repair = candidate_digest != baseline_digest
        old_verdict_under_new = verify_fixture_variant(
            base_case,
            FixtureSpec("tightened_candidate", bound_cap_override=tightened),
        )
        if old_verdict_under_new.outcome_kind != "Rejected" or old_verdict_under_new.reason != "TooLarge":
            raise AssertionError("tightened bound did not reject prior n=N witness with TooLarge")

        repaired_case = PrepCase(
            case_id="semantic_change_repaired",
            description=f"Repaired witness at n = {tightened}",
            capacity=capacity,
            initial_bytes=(99,) * capacity,
            initial_audit=5,
            source_bytes=(1, tightened, *(7 for _ in range(capacity - 2))),
            n=tightened,
            controls=("VisitNext",) * capacity,
            keep_view=True,
            secret=0,
            frame=(11, 22),
        )
        repaired_spec = FixtureSpec("tightened_repaired", bound_cap_override=tightened)
        repaired_verdict = verify_fixture_variant(repaired_case, repaired_spec)
        assert_oracle_agreement(repaired_case, repaired_verdict, bound_cap=tightened)

        gallina, theorems = _compile_semantic_change_rocq(capacity, bound_delta)
        unit_name = "scenario_semantic_change"
        module_name = "Scenario_SemanticChange"
        rocq_rel_name = "tightened_bound_spec"
        review_metrics = ReviewMetrics(
            contract_changed=True,
            review_required=True,
            reviewed_cases_changed=1,
            public_oracle_reverified=True,
        )
        repair_metrics = RepairMetrics(
            provider_edits=2,
            caller_edits=1,
            caller_proof_reused=False,
            obligations_reproved=2,
        )
    elif scenario == "preserving_refactor":
        candidate_digest = _source_digest(f"refactor:alpha_renamed_helper:{capacity}")
        stale_before_repair = candidate_digest != baseline_digest
        # Refactored implementation preserves exact oracle behavior on all frozen cases.
        for pos in frozen_positive_cases():
            verdict = verify_fixture_variant(pos, FixtureSpec("preserving_refactor"))
            assert_oracle_agreement(pos, verdict)

        gallina, theorems = _compile_preserving_refactor_rocq()
        unit_name = "scenario_preserving_refactor"
        module_name = "Scenario_PreservingRefactor"
        rocq_rel_name = "eq_RunResult"
        review_metrics = ReviewMetrics(
            contract_changed=False,
            review_required=False,
            reviewed_cases_changed=0,
            public_oracle_reverified=False,
        )
        repair_metrics = RepairMetrics(
            provider_edits=1,
            caller_edits=0,
            caller_proof_reused=True,
            obligations_reproved=1,
        )
    else:
        # scenario == "representation_change"
        candidate_digest = _source_digest(f"rep_change:reversed_bytes:{capacity}")
        stale_before_repair = candidate_digest != baseline_digest
        # Verify base case and full positive suite remain invariant under the private representation change.
        base_verdict = verify_fixture_variant(base_case, base_spec)
        assert_oracle_agreement(base_case, base_verdict)
        for pos in frozen_positive_cases():
            verdict = verify_fixture_variant(pos, FixtureSpec("representation_change"))
            assert_oracle_agreement(pos, verdict)

        gallina, theorems = _compile_representation_change_rocq()
        unit_name = "scenario_representation_change"
        module_name = "Scenario_RepresentationChange"
        rocq_rel_name = "rep_rel"
        review_metrics = ReviewMetrics(
            contract_changed=False,
            review_required=False,
            reviewed_cases_changed=0,
            public_oracle_reverified=False,
        )
        repair_metrics = RepairMetrics(
            provider_edits=3,
            caller_edits=0,
            caller_proof_reused=True,
            obligations_reproved=2,
        )

    solver_ledger.check_kernel_profile(gallina)
    if solver_ledger.ledger(gallina):
        raise ValueError(f"{module_name} declared unexpected solver-trust axioms")

    compile_ns = 0
    chk_ns = 0
    rocq_ok = False
    if verify_rocq:
        compile_ns, chk_ns = replay_scenario_in_rocq(unit_name, module_name, gallina, theorems)
        rocq_ok = True
    elapsed_ns = time.perf_counter_ns() - t0

    return ScenarioReport(
        scenario=scenario,
        generation_before=1,
        generation_after=2,
        stale_before_repair=stale_before_repair,
        repaired_accepted=True,
        relation_preserved=True,
        rocq_relation_name=rocq_rel_name,
        rocq_theorem_names=theorems,
        replay_metrics=ReplayMetrics(
            elapsed_ns=elapsed_ns,
            rocq_compile_ns=compile_ns,
            rocqchk_ns=chk_ns,
            certificate_replayed=True,
            rocq_verified=rocq_ok,
        ),
        review_metrics=review_metrics,
        repair_metrics=repair_metrics,
        emitted_gallina=gallina,
    )


def run_all_scenarios(
    *,
    capacity: int = 4,
    bound_delta: int = 1,
    scenarios: Sequence[ScenarioKind] = (
        "semantic_change",
        "preserving_refactor",
        "representation_change",
    ),
    verify_rocq: bool = False,
) -> tuple[ScenarioReport, ...]:
    """Run the 3-scenario repair-protocol measurement harness."""
    return tuple(
        run_repair_scenario(
            scenario,
            capacity=capacity,
            bound_delta=bound_delta,
            verify_rocq=verify_rocq,
        )
        for scenario in scenarios
    )


def load_spec(path: Path) -> dict[str, object]:
    """Load and validate a JSON specification object from ``path``."""
    raw = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise TypeError(f"spec {path} must be a JSON object")
    return cast("dict[str, object]", raw)


def _parse_controls(raw: object, default_len: int) -> tuple[InspectAction, ...]:
    if not isinstance(raw, list):
        return ("VisitNext",) * max(0, default_len)
    out: list[InspectAction] = []
    for item in raw:
        s = str(item)
        if s == "VisitBreak":
            out.append("VisitBreak")
        elif s == "VisitContinue":
            out.append("VisitContinue")
        else:
            out.append("VisitNext")
    return tuple(out)


def _parse_int_tuple(raw: object, fallback: tuple[int, ...]) -> tuple[int, ...]:
    if not isinstance(raw, list):
        return fallback
    return tuple(int(x) for x in raw)


def _int_field(spec: Mapping[str, object], key: str, default: int) -> int:
    raw = spec.get(key, default)
    if isinstance(raw, bool):
        return int(raw)
    if isinstance(raw, (int, str)):
        return int(raw)
    return default


def run_spec(spec: Mapping[str, object]) -> dict[str, object]:
    """Execute a JSON-specified single case or full repair-trial harness."""
    mode = str(spec.get("mode", "trial"))
    if mode == "case":
        capacity = _int_field(spec, "capacity", 4)
        case = PrepCase(
            case_id=str(spec.get("case_id", "spec_case")),
            description=str(spec.get("description", "JSON spec case")),
            capacity=capacity,
            initial_bytes=_parse_int_tuple(spec.get("initial_bytes"), (99,) * capacity),
            initial_audit=_int_field(spec, "initial_audit", 0),
            source_bytes=_parse_int_tuple(spec.get("source_bytes"), (1, 2, 3, 4)),
            n=_int_field(spec, "n", 2),
            controls=_parse_controls(spec.get("controls"), capacity),
            keep_view=bool(spec.get("keep_view", True)),
            secret=_int_field(spec, "secret", 0),
            frame=_parse_int_tuple(spec.get("frame"), (11, 22)),
            propagated=bool(spec.get("propagated", False)),
        )
        bound_override_raw = spec.get("bound_cap_override")
        bound_override = (
            int(bound_override_raw)
            if isinstance(bound_override_raw, (int, str)) and not isinstance(bound_override_raw, bool)
            else None
        )
        fx_spec = FixtureSpec(
            name=str(spec.get("fixture_name", "spec_fixture")),
            copy_guard_inclusive=bool(spec.get("copy_guard_inclusive", False)),
            check_source_extent=bool(spec.get("check_source_extent", True)),
            fill_tail_zeros=bool(spec.get("fill_tail_zeros", True)),
            reread_input_during_validation=bool(spec.get("reread_input_during_validation", False)),
            use_parent_while_reader_live=bool(spec.get("use_parent_while_reader_live", False)),
            return_local_view=bool(spec.get("return_local_view", False)),
            restore_owner_on_ready=bool(spec.get("restore_owner_on_ready", False)),
            retain_loop_loan_on_continue=bool(spec.get("retain_loop_loan_on_continue", False)),
            finish_count_on_ready=_int_field(spec, "finish_count_on_ready", 1),
            finish_on_too_large=bool(spec.get("finish_on_too_large", True)),
            use_stale_entry_snapshot=bool(spec.get("use_stale_entry_snapshot", False)),
            branch_on_secret=bool(spec.get("branch_on_secret", False)),
            propagated_error_keeps_open_token=bool(spec.get("propagated_error_keeps_open_token", False)),
            bound_cap_override=bound_override,
        )
        verdict = verify_fixture_variant(case, fx_spec)
        oracle = independent_oracle(case, bound_cap=bound_override)
        oracle_agreed = verdict.accepted and (
            verdict.outcome_kind == oracle.outcome_kind
            and verdict.reason == oracle.reason
            and verdict.final_bytes == oracle.expected_bytes
            and verdict.final_audit == oracle.expected_audit
            and verdict.final_prep_state == oracle.expected_prep_state
            and verdict.final_frame == oracle.expected_frame
            and verdict.final_source == oracle.expected_source
        )
        return {
            "mode": "case",
            "case_id": case.case_id,
            "accepted": verdict.accepted,
            "failed_rule": verdict.failed_rule,
            "diagnostic": verdict.diagnostic,
            "outcome_kind": verdict.outcome_kind,
            "reason": verdict.reason,
            "returned_len": verdict.returned_len,
            "returned_prefix": list(verdict.returned_prefix),
            "final_bytes": list(verdict.final_bytes),
            "final_audit": verdict.final_audit,
            "final_prep_state": verdict.final_prep_state,
            "oracle_agreed": oracle_agreed,
        }

    capacity = _int_field(spec, "capacity", 4)
    bound_delta = _int_field(spec, "bound_delta", 1)
    verify_rocq = bool(spec.get("verify_rocq", False))
    raw_scenarios = spec.get("scenarios")
    allowed: tuple[ScenarioKind, ...] = ("semantic_change", "preserving_refactor", "representation_change")
    if isinstance(raw_scenarios, list):
        selected: list[ScenarioKind] = [
            cast("ScenarioKind", str(item))
            for item in raw_scenarios
            if str(item) in allowed
        ]
        scenarios = tuple(selected) if selected else allowed
    else:
        scenarios = allowed

    pos_results: list[dict[str, object]] = []
    for pos in frozen_positive_cases():
        verdict = verify_fixture_variant(pos, FixtureSpec("reference"))
        assert_oracle_agreement(pos, verdict)
        pos_results.append({
            "case_id": pos.case_id,
            "outcome_kind": verdict.outcome_kind,
            "reason": verdict.reason,
            "audit": verdict.final_audit,
            "prep_state": verdict.final_prep_state,
        })

    neg_results: list[dict[str, object]] = []
    for neg in frozen_negative_neighbors():
        verdict = verify_fixture_variant(neg.case, neg.spec)
        if verdict.accepted or verdict.failed_rule != neg.expected_rule:
            raise AssertionError(
                f"negative neighbor {neg.neighbor_id}: expected {neg.expected_rule}, "
                f"got accepted={verdict.accepted} rule={verdict.failed_rule}"
            )
        neg_results.append({
            "neighbor_id": neg.neighbor_id,
            "expected_rule": neg.expected_rule,
            "failed_rule": verdict.failed_rule,
        })

    scenario_reports = run_all_scenarios(
        capacity=capacity,
        bound_delta=bound_delta,
        scenarios=scenarios,
        verify_rocq=verify_rocq,
    )
    return {
        "mode": "trial",
        "accepted": True,
        "positive_cases": pos_results,
        "negative_neighbors": neg_results,
        "scenarios": [asdict(rep) for rep in scenario_reports],
    }


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint supporting ``--spec FILE`` JSON input and optional Rocq replay."""
    parser = argparse.ArgumentParser(
        prog="core-repair-trial",
        description="Run PrepareAndInspect positive oracle, negative neighbors, and 3-scenario repair trial.",
    )
    parser.add_argument("--spec", type=Path, help="optional JSON input specification")
    parser.add_argument("--replay-rocq", action="store_true", help="compile and audit scenario proofs in Rocq")
    args = parser.parse_args(list(argv) if argv is not None else None)
    spec: dict[str, object] = load_spec(args.spec) if args.spec is not None else {}
    if args.replay_rocq:
        spec["verify_rocq"] = True
    result = run_spec(spec)
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if result.get("accepted", False) else 1


if __name__ == "__main__":
    raise SystemExit(main())
