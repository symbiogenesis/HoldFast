# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq PrepareAndInspect proofs, negative neighbors, and 3-scenario repair trial (Q25av)."""

from __future__ import annotations

import json
import subprocess
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.core_repair_trial import (
    FixtureSpec,
    assert_oracle_agreement,
    frozen_negative_neighbors,
    frozen_positive_cases,
    load_spec,
    main,
    run_all_scenarios,
    run_spec,
    verify_fixture_variant,
)

INDEPENDENT_CASES = True

_PREPARE_AND_INSPECT_PROOFS = (
    "inhabited_ready_witness",
    "all_exits_close_preparation",
    "short_and_large_refusals_zero_dst_and_no_reads",
    "ready_preserves_copied_prefix_and_tail_zeros",
    "trace_fill_precedes_copy",
    "public_observation_noninterference",
    "secret_branch_probe_breaks_observation",
)


def _rocq_prepare_and_inspect_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "prepare_and_inspect.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "prepare_and_inspect.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-prepare-inspect-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("prepare_and_inspect.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditPrepareAndInspect.v"
        audit_lines = ["Require Import prepare_and_inspect."]
        audit_lines.extend(
            f"Print Assumptions PrepareAndInspect.{name}." for name in _PREPARE_AND_INSPECT_PROOFS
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
        solver_ledger.audit(
            report.stdout, len(_PREPARE_AND_INSPECT_PROOFS), "PrepareAndInspect", ()
        )
        reported_axioms = rocq_cache.check_kernel(directory, ["prepare_and_inspect"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _compiled_scenario_rocq_replay() -> None:
    reports = run_all_scenarios(capacity=4, bound_delta=1, verify_rocq=True)
    ensure(len(reports) == 3, "expected 3 compiled repair scenarios")
    seen_gallina: set[str] = set()
    for rep in reports:
        ensure(rep.replay_metrics.rocq_verified, f"{rep.scenario}: Rocq replay did not execute")
        ensure(rep.replay_metrics.rocq_compile_ns > 0, f"{rep.scenario}: missing Rocq compile timing")
        ensure(rep.replay_metrics.rocqchk_ns > 0, f"{rep.scenario}: missing rocqchk timing")
        ensure(rep.repaired_accepted and rep.relation_preserved, f"{rep.scenario}: repair failed")
        solver_ledger.check_kernel_profile(rep.emitted_gallina)
        ensure(not solver_ledger.ledger(rep.emitted_gallina), f"{rep.scenario}: emitted axioms")
        seen_gallina.add(rep.emitted_gallina)
    ensure(len(seen_gallina) == 3, "each scenario must compile distinct Gallina")


def _positive_oracle_agreement() -> None:
    cases_list = frozen_positive_cases()
    ensure(len(cases_list) >= 12, "expected comprehensive inhabited positive case coverage")
    ref = FixtureSpec("reference")
    by_id = {}
    for pos in cases_list:
        verdict = verify_fixture_variant(pos, ref)
        assert_oracle_agreement(pos, verdict)
        # Noninterference under unused secret variation
        alt = type(pos)(
            case_id=pos.case_id,
            description=pos.description,
            capacity=pos.capacity,
            initial_bytes=pos.initial_bytes,
            initial_audit=pos.initial_audit,
            source_bytes=pos.source_bytes,
            n=pos.n,
            controls=pos.controls,
            keep_view=pos.keep_view,
            secret=pos.secret + 137,
            frame=pos.frame,
            propagated=pos.propagated,
        )
        verdict_alt = verify_fixture_variant(alt, ref)
        ensure(
            verdict == verdict_alt,
            f"{pos.case_id}: varying unused secret changed verdict or trace",
        )
        by_id[pos.case_id] = verdict

    ensure(by_id["rejected_both_bounds_precedence"].reason == "SourceTooShort", "precedence wrong")
    ensure(by_id["rejected_too_large"].reason == "TooLarge", "TooLarge missing")
    ensure(by_id["ready_break_early"].final_audit == 2, "break audit count wrong")
    ensure(by_id["ready_continue_all"].final_audit == 3, "continue audit count wrong")
    ensure(by_id["rejected_view_not_requested"].reason == "ViewNotRequested", "ViewNotRequested missing")


def _negative_neighbors_and_secret_probe() -> None:
    neighbors = frozen_negative_neighbors()
    expected_ids = {
        "inclusive_copy_guard",
        "dropped_source_extent_guard",
        "omitted_tail_zeroization",
        "second_input_read_validation",
        "overlapping_parent_live_reader",
        "return_local_view",
        "restore_owner_on_ready",
        "retain_loan_across_continue",
        "double_finish",
        "omitted_finish_on_too_large",
        "propagated_error_keeps_open_token",
        "stale_entry_snapshot",
        "secret_dependence_branch_probe",
    }
    ensure({n.neighbor_id for n in neighbors} == expected_ids, "negative neighbor set mismatch")

    for neg in neighbors:
        verdict = verify_fixture_variant(neg.case, neg.spec)
        ensure(not verdict.accepted, f"{neg.neighbor_id} unexpectedly accepted")
        ensure(
            verdict.failed_rule == neg.expected_rule,
            f"{neg.neighbor_id}: expected {neg.expected_rule}, got {verdict.failed_rule}",
        )

    probe = next(n for n in neighbors if n.neighbor_id == "secret_dependence_branch_probe")
    v0 = verify_fixture_variant(
        type(probe.case)(
            case_id=probe.case.case_id,
            description=probe.case.description,
            capacity=probe.case.capacity,
            initial_bytes=probe.case.initial_bytes,
            initial_audit=probe.case.initial_audit,
            source_bytes=probe.case.source_bytes,
            n=probe.case.n,
            controls=probe.case.controls,
            keep_view=probe.case.keep_view,
            secret=0,
            frame=probe.case.frame,
        ),
        probe.spec,
    )
    ensure(not v0.accepted and v0.failed_rule == "observation-noninterference", "probe must fail IFC")


def _three_scenario_repair_trial_measurements() -> None:
    reports = run_all_scenarios(capacity=4, bound_delta=1, verify_rocq=False)
    ensure(
        tuple(r.scenario for r in reports)
        == ("semantic_change", "preserving_refactor", "representation_change"),
        "scenario order/names mismatch",
    )
    by_name = {r.scenario: r for r in reports}
    for rep in reports:
        ensure(rep.stale_before_repair, f"{rep.scenario}: expected stale detection pre-repair")
        ensure(rep.repaired_accepted and rep.relation_preserved, f"{rep.scenario}: repair not accepted")
        ensure(rep.generation_after > rep.generation_before, f"{rep.scenario}: generation unchanged")
        ensure(bool(rep.rocq_relation_name) and bool(rep.rocq_theorem_names), "missing Rocq relation metadata")
        ensure(rep.replay_metrics.elapsed_ns > 0, f"{rep.scenario}: replay elapsed_ns must be positive")
        solver_ledger.check_kernel_profile(rep.emitted_gallina)
        ensure(not solver_ledger.ledger(rep.emitted_gallina), f"{rep.scenario}: unexpected axioms")

    sem = by_name["semantic_change"]
    ensure(sem.review_metrics.contract_changed and sem.review_metrics.review_required, "semantic_change requires review")
    ensure(not sem.repair_metrics.caller_proof_reused and sem.repair_metrics.caller_edits > 0, "semantic_change edits caller")

    ref = by_name["preserving_refactor"]
    ensure(not ref.review_metrics.contract_changed and not ref.review_metrics.review_required, "refactor keeps contract")
    ensure(ref.repair_metrics.caller_proof_reused and ref.repair_metrics.caller_edits == 0, "refactor reuses caller proof")

    rep_ch = by_name["representation_change"]
    ensure(not rep_ch.review_metrics.contract_changed and not rep_ch.review_metrics.review_required, "rep_change keeps contract")
    ensure(rep_ch.repair_metrics.caller_proof_reused and rep_ch.repair_metrics.caller_edits == 0, "rep_change reuses caller proof")
    ensure(rep_ch.rocq_relation_name == "rep_rel", "representation_change must name rep_rel")


def _spec_json_roundtrip() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25av-spec-") as tmp:
        tmp_dir = Path(tmp)
        case_spec_path = tmp_dir / "case_spec.json"
        case_spec_path.write_text(
            json.dumps({
                "mode": "case",
                "case_id": "json_ready_case",
                "capacity": 4,
                "initial_bytes": [50, 60, 70, 80],
                "initial_audit": 3,
                "source_bytes": [2, 3, 19, 23],
                "n": 3,
                "controls": ["VisitNext", "VisitContinue", "VisitBreak", "VisitNext"],
                "keep_view": True,
                "secret": 99,
                "frame": [5, 6],
            }),
            encoding="utf-8",
        )
        loaded_case = load_spec(case_spec_path)
        case_out = run_spec(loaded_case)
        ensure(bool(case_out["accepted"]) and bool(case_out["oracle_agreed"]), "JSON case failed oracle agreement")
        ensure(case_out["outcome_kind"] == "Ready" and case_out["final_audit"] == 3, "unexpected JSON case outcome")
        ensure(case_out["final_bytes"] == [2, 3, 19, 0], "unexpected JSON case bytes")

        trial_spec_path = tmp_dir / "trial_spec.json"
        trial_spec_path.write_text(
            json.dumps({
                "mode": "trial",
                "capacity": 5,
                "bound_delta": 1,
                "scenarios": ["semantic_change", "preserving_refactor", "representation_change"],
                "verify_rocq": False,
            }),
            encoding="utf-8",
        )
        buf = StringIO()
        with redirect_stdout(buf):
            exit_code = main(["--spec", str(trial_spec_path)])
        ensure(exit_code == 0, f"CLI --spec failed with exit code {exit_code}")
        cli_out = cast("dict[str, object]", json.loads(buf.getvalue()))
        ensure(bool(cli_out["accepted"]), "CLI --spec trial output not accepted")
        scenarios = cast("list[dict[str, object]]", cli_out["scenarios"])
        ensure(len(scenarios) == 3, "CLI --spec must return 3 scenario reports")


def cases() -> list[Case]:
    return [
        Case("Rocq PrepareAndInspect proofs under minimal CIC and rocqchk", _rocq_prepare_and_inspect_proofs, lane="toolchain"),
        Case("compiled scenario proofs replay against prepare_and_inspect.v in Rocq and rocqchk", _compiled_scenario_rocq_replay, lane="toolchain"),
        Case("independent oracle agreement on all frozen inhabited positive cases", _positive_oracle_agreement),
        Case("exact-rule refusal on all intended negative neighbors and secret probe", _negative_neighbors_and_secret_probe),
        Case("3-scenario repair trial replay, review, and repair measurements", _three_scenario_repair_trial_measurements),
        Case("JSON --spec load_spec/run_spec and CLI roundtrip", _spec_json_roundtrip),
    ]
