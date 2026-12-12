# SPDX-License-Identifier: Apache-2.0
"""Behavioral and Rocq kernel tests for Q25fg opaque loan interface trial."""

from __future__ import annotations

import json
import tempfile
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import loan_disclosure, opaque_loan_trial, rocq_cache, solver_ledger

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _pure_comparisons_and_disclosure() -> None:
    v_src = (ROOT / opaque_loan_trial.OPAQUE_LOAN_TRIAL_V).read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(v_src)
    ensure(not solver_ledger.ledger(v_src), "opaque_loan_trial.v must declare zero solver axioms")
    ensure(
        len(opaque_loan_trial.OPAQUE_LOAN_THEOREMS) == 7,
        f"expected 7 Rocq theorems, got {opaque_loan_trial.OPAQUE_LOAN_THEOREMS}",
    )

    disclosure = opaque_loan_trial._evaluate_disclosure_and_abi()
    swapped = cast("dict[str, object]", disclosure["swapped_pair"])
    ensure(swapped["minimum_tags"] == 2, f"unexpected swapped minimum_tags: {swapped}")
    ensure(swapped["cleanup_tag_bits"] == 1, f"unexpected swapped cleanup_tag_bits: {swapped}")
    ensure(swapped["obstructions"] == [["r_01", "r_10"]], f"unexpected swapped obstructions: {swapped}")

    ring = cast("dict[str, object]", disclosure["three_handle_ring"])
    ensure(ring["minimum_tags"] == 2 and ring["cleanup_tag_bits"] == 1, f"unexpected ring disclosure: {ring}")

    b3 = cast("dict[str, object]", disclosure["forwarding_batch_3_rings"])
    ensure(b3["minimum_joint_tags"] == 4 and b3["joint_tag_bits"] == 2, f"unexpected 3-ring batch: {b3}")
    ensure(b3["bits_after_local_tagging"] == 3, f"unexpected 3-ring post-erasure bits: {b3}")

    b7 = cast("dict[str, object]", disclosure["forwarding_batch_7_rings"])
    ensure(b7["minimum_joint_tags"] == 8 and b7["joint_tag_bits"] == 3, f"unexpected 7-ring batch: {b7}")
    ensure(b7["bits_after_local_tagging"] == 7, f"unexpected 7-ring post-erasure bits: {b7}")

    phys = cast("dict[str, object]", disclosure["physical_descriptor"])
    ensure(phys["layout_source"] == "assumed-model" and phys["measured_in_trial"] is False, str(phys))
    ensure(phys["descriptor_bytes"] == 40 and phys["descriptor_bits"] == 320, f"unexpected descriptor size: {phys}")
    ensure(phys["q25fk_native_descriptor_bytes"] == 104 and phys["q25fk_native_tag_offset"] == 96, f"unexpected ABI: {phys}")

    scenarios = opaque_loan_trial._compare_six_scenarios()
    ensure(
        set(scenarios) == set(opaque_loan_trial.SCENARIO_NAMES),
        f"scenario mismatch: {sorted(scenarios)} vs {sorted(opaque_loan_trial.SCENARIO_NAMES)}",
    )

    ensure(scenarios["safe_close_order"]["both_accept"] is True, "safe_close_order must accept")
    ensure(scenarios["unsafe_close_order"]["both_refuse"] is True, "unsafe_close_order must refuse")

    swap_sc = scenarios["swapped_routes_hidden_vs_represented"]
    ensure(swap_sc["joint_recovers_when_represented"] is True, f"swapped recovery failed: {swap_sc}")
    for model in ("independent_origin", "joint_route"):
        recovery = cast("dict[str, object]", swap_sc[model])
        ensure(
            recovery["hidden_any_order_accepted"] is False and recovery["represented_recovers_order"] is True,
            f"{model} must recover the order exactly when the swap is public: {recovery}",
        )

    alias_sc = scenarios["coincident_aliased_actuals"]
    alias_orig = cast("dict[str, object]", alias_sc["independent_origin"])
    alias_joint = cast("dict[str, object]", alias_sc["joint_route"])
    ensure(alias_orig["distinguishes_swapped_from_grouped"] is False, f"origin unexpectedly distinguished: {alias_orig}")
    ensure(alias_orig["swapped_aliased_bound"] == alias_orig["grouped_aliased_bound"] == 2, str(alias_orig))
    weighted = opaque_loan_trial.derive_origin_summary(
        ("view",), ("a", "b"),
        (
            opaque_loan_trial.RouteSpec("left", 0, (), {"a": ("view",)}, {"view": 3}),
            opaque_loan_trial.RouteSpec("right", 0, (), {"b": ("view",)}, {"view": 3}),
        ),
    )
    ensure(opaque_loan_trial._origin_bound(weighted, ("a", "b")) == 3, "count each aliased handle's full demand once")
    ensure(
        alias_joint["distinguishes_swapped_from_grouped"] is True
        and alias_joint["swapped_aliased_bound"] == 1
        and alias_joint["grouped_aliased_bound"] == 2,
        f"joint aliased actuals mismatch: {alias_joint}",
    )

    fwd_sc = scenarios["forwarded_view_second_opaque_call"]
    fwd_orig = cast("dict[str, object]", fwd_sc["independent_origin"])
    ensure(
        fwd_orig["composed_outcome_count"] == 4
        and fwd_orig["max_backing_bound_o0"] == 1
        and fwd_orig["preserves_tag_correlated_close_orders"] is True,
        f"forwarded origin mismatch: {fwd_orig}",
    )
    fwd_joint = cast("dict[str, object]", fwd_sc["joint_route"])
    ensure(
        fwd_joint["composed_route_count"] == 4
        and fwd_joint["max_backing_bound_o0"] == 1
        and fwd_joint["all_composed_tags_close_safely"] is True,
        f"forwarded composition mismatch: {fwd_joint}",
    )

    pb_sc = scenarios["private_branch_joint_bound_violation"]
    ensure(pb_sc["origin_summary_unchanged"] is True, f"private branch altered origin summary: {pb_sc}")
    ensure(
        pb_sc["baseline_origin_sha256"] == pb_sc["branch_origin_sha256"],
        f"origin SHA mismatch: {pb_sc}",
    )
    pb_orig = cast("dict[str, object]", pb_sc["independent_origin"])
    pb_joint = cast("dict[str, object]", pb_sc["joint_route"])
    ensure(pb_orig["detected_regression"] is False, f"independent origin should miss joint breach: {pb_orig}")
    ensure(pb_orig["baseline_within_budget"] is False and pb_orig["branch_within_budget"] is False, str(pb_orig))
    ensure(
        pb_joint["baseline_within_budget"] is True
        and pb_joint["branch_within_budget"] is False
        and pb_joint["detected_regression"] is True,
        f"joint summary failed to detect private branch breach: {pb_joint}",
    )
    ensure(
        pb_sc["maximal_subsets_retained"] == [[True, False], [False, True]],
        f"unexpected maximal subsets: {pb_sc}",
    )

    # Negative controls: duplicate close and cyclic single route must refuse.
    safe_js = opaque_loan_trial.derive_joint_summary(
        ("v0", "v1"),
        (opaque_loan_trial.RouteSpec("r", 0, (("v0", "v1"),), {"o0": ("v0",)}, {"v0": 1}),),
    )
    ensure(opaque_loan_trial.check_close_joint(safe_js, 0, ("v0", "v0")) is False, "duplicate close must refuse")
    ensure(opaque_loan_trial.check_close_joint(safe_js, 99, ("v0", "v1")) is False, "unknown tag must refuse")
    with raises(ValueError):
        loan_disclosure.synthesize(("v0", "v1"), {"cyc": (("v0", "v1"), ("v1", "v0"))})


def _forwarding_uses_returned_handles() -> None:
    first = opaque_loan_trial.RouteSpec("first", 2, (), {"owner": ("mid",)}, {"mid": 5})
    second = opaque_loan_trial.RouteSpec(
        "second", 3, (("child", "parent"),), {"mid": ("child", "parent")}, {"child": 1, "parent": 2},
    )
    order = ("child", "parent")
    forwarded = opaque_loan_trial._compose_origins(
        opaque_loan_trial._origins_by_outcome(("mid",), ("owner",), (first,)),
        opaque_loan_trial._origins_by_outcome(order, ("mid",), (second,)),
    )
    ensure(set(forwarded) == {11}, f"incorrect public tag composition: {forwarded}")
    ensure(opaque_loan_trial.max_backing_events_origin(forwarded[11], "owner") == 3, "used intermediate demand")
    ensure(opaque_loan_trial.check_close_origin(forwarded[11], order), "lost returned handles")
    ensure(not opaque_loan_trial.check_close_origin(forwarded[11], order[::-1]), "lost final close prerequisites")


def _package_and_rocq_replay() -> None:
    v_bytes = (ROOT / opaque_loan_trial.OPAQUE_LOAN_TRIAL_V).read_bytes()
    axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
        [("opaque_loan_trial.v", v_bytes)],
        audit_imports=("opaque_loan_trial",),
        theorem_refs=[f"OpaqueLoanTrial.{name}" for name in opaque_loan_trial.OPAQUE_LOAN_THEOREMS],
        module_name="OpaqueLoanTrial",
        allowed_axioms=(),
        audit_filename="AuditOpaqueLoanTrial.v",
        prefix="holdfast-q25fg-audit-",
    )
    ensure(not axioms, f"opaque_loan_trial.v reported unexpected axioms: {axioms}")
    ensure(compile_ns > 0 and chk_ns > 0, "expected positive Rocq compile and rocqchk timings")

    report = opaque_loan_trial.qualify_opaque_loan_trial(ROOT, replay_rocq=True)
    ensure(report["schema"] == 1 and report["trial"] == "Q25fg", f"unexpected header: {report}")
    ensure(report["production_admission"] is False, "production_admission must remain False")
    scope = cast("dict[str, object]", report["evidence_scope"])
    ensure(scope["routes_derived_from_packages"] is False, "fixture routes claimed package derivation")
    ensure(scope["scenarios"] == "explicit-route-fixtures", str(scope))

    deps = cast("list[str]", report["open_dependencies"])
    ensure(any("Q25aq" in item for item in deps), f"expected Q25aq open dependency: {deps}")

    pkg = cast("dict[str, object]", report["package_trial"])
    ensure(
        pkg["packages"] == ["loan-client", "loan-forward", "loan-views"],
        f"unexpected packages: {pkg['packages']}",
    )
    ensure(pkg["private_refactor_distinct_instance"] is True, "expected distinct refactored instance")
    ensure(pkg["private_refactor_preserves_origins"] is True, "expected preserved origin paths on private refactor")
    ensure(pkg["stale_lock_refused"] is True, "expected stale lock refusal")

    pkg_rocq = cast("dict[str, object]", pkg["rocq_package_audit"])
    ensure(
        pkg_rocq["replayed"] is True and pkg_rocq["zero_axioms"] is True and pkg_rocq["reported_axioms"] == [],
        f"unexpected package Rocq audit: {pkg_rocq}",
    )
    ensure(int(cast("int", pkg_rocq["client_exports_audited"])) >= 2, f"expected audited client exports: {pkg_rocq}")

    views_info = cast("dict[str, object]", cast("dict[str, object]", pkg["modules"])["LoanTrial.Views"])
    views_origins = cast("list[dict[str, object]]", views_info["borrow_origins"])
    by_callable = {str(entry["callable"]): entry["paths"] for entry in views_origins}
    ensure("InspectOrReset" in by_callable and "SelectView" in by_callable, f"missing views origins: {by_callable}")

    rocq_rep = cast("dict[str, object]", report["rocq_replay"])
    ensure(
        rocq_rep["replayed"] is True
        and rocq_rep["zero_axioms"] is True
        and rocq_rep["reported_axioms"] == []
        and rocq_rep["theorem_count"] == 7,
        f"unexpected rocq_replay: {rocq_rep}",
    )

    bounds = cast("dict[str, list[str]]", report["sufficiency_boundaries"])
    ensure(
        bool(bounds["where_independent_origin_insufficient"]) and bool(bounds["where_fixed_abi_insufficient"]),
        f"expected non-empty sufficiency boundaries: {bounds}",
    )

    with tempfile.TemporaryDirectory(prefix="holdfast-q25fg-cli-") as tmp:
        out_path = Path(tmp) / "q25fg_report.json"
        rc = opaque_loan_trial.main(["--no-rocq", "--output", str(out_path)])
        ensure(rc == 0 and out_path.is_file(), f"CLI exited with {rc}")
        parsed = json.loads(out_path.read_text(encoding="utf-8"))
        ensure(parsed["trial"] == "Q25fg" and parsed["production_admission"] is False, f"bad CLI output: {parsed}")
        ensure(parsed["rocq_replay"]["kernel_profile_ok"] is True, "skipped mode lost the static profile check")
        for audit in (parsed["rocq_replay"], parsed["package_trial"]["rocq_package_audit"]):
            ensure(
                audit["replayed"] is False and audit["zero_axioms"] is None and audit["reported_axioms"] is None,
                f"skipped audit reported a kernel verdict: {audit}",
            )


def cases() -> list[Case]:
    return [
        Case("Q25fg forwarding composes origin facts with final handles and demands", _forwarding_uses_returned_handles),
        Case(
            "Q25fg opaque loan comparisons, disclosure tag bounds, and private-branch control",
            _pure_comparisons_and_disclosure,
        ),
        Case(
            "Q25fg separate locked-package opaque verification and Rocq 9.3.0 rocqchk audit",
            _package_and_rocq_replay,
            lane="toolchain",
        ),
    ]
