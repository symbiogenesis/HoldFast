# SPDX-License-Identifier: Apache-2.0
"""Behavioral and Rocq kernel tests for Q25fg opaque loan interface trial."""

from __future__ import annotations

import json
import tempfile
from dataclasses import replace
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import loan_disclosure, loan_pair_routes, opaque_loan_trial, parser
from toolchain.hashing import file_sha256

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _pure_comparisons_and_disclosure() -> None:
    trial, interface = opaque_loan_trial.OPAQUE_LOAN_TRIAL_V, opaque_loan_trial.LOAN_TRACE_INTERFACE_V
    audit = opaque_loan_trial._trial_proofs(ROOT, replay_rocq=False)
    ensure(audit["source_sha256"] == file_sha256(ROOT / trial), "trial digest omitted")
    ensure(audit["dependencies"] == {interface.as_posix(): file_sha256(ROOT / interface)}, "budget proof omitted")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / trial).parent.mkdir(parents=True)
        (root / trial).write_bytes((ROOT / trial).read_bytes())
        (root / interface).write_bytes(b"Axiom untrusted : False.\n")
        for replay in (False, True):
            with raises(ValueError, msg="trial trusted an axiom in the shared budget proof") as refusal:
                opaque_loan_trial._trial_proofs(root, replay_rocq=replay)
            ensure("untrusted" in str(refusal.exception), str(refusal.exception))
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


def _check_scenarios(scenarios: dict[str, dict[str, object]]) -> None:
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
        fwd_orig["composed_outcome_count"] == 2
        and fwd_orig["max_backing_bound_o0"] == 2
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


def _projection_refusals() -> None:
    with tempfile.TemporaryDirectory() as tmp, parser.cached_build(ROOT) as compiled:
        _, _, outputs = opaque_loan_trial._paired_packages(ROOT, compiled, Path(tmp), changed=False)
        base = loan_pair_routes.project(outputs)
        # Same union of origins and same tag, but a different field assignment.
        first, *rest = base["Choose"]
        stale = {**base, "Choose": (replace(first, roots=(1, 0)), *rest)}
        with raises(RuntimeError) as failure:
            loan_pair_routes.replay(outputs, stale, replay_rocq=True)
        ensure("Unable to unify" in str(failure.exception) and "_Choose" in str(failure.exception),
               f"unexpected proof refusal: {failure.exception}")
        nested, other = base["Nest"]
        with raises(ValueError):
            loan_pair_routes.cleanup({**base, "Nest": (replace(nested, tag=1), other)})
        with raises(ValueError):
            loan_pair_routes.cleanup({**base, "Nest": (replace(nested, child=None), other)})
        provider = outputs["LoanTrial.Pairs"]
        with raises(ValueError):
            loan_pair_routes.project({**outputs, "LoanTrial.Pairs": replace(provider, borrow_origins=())})
        observer = outputs["LoanTrial.Observer"]
        with raises(ValueError):
            loan_pair_routes.read_sites(replace(observer, syntax=observer.syntax.replace(b'"Second"', b'"First"')))


def _package_and_rocq_replay() -> None:
    report = opaque_loan_trial.qualify_opaque_loan_trial(ROOT, replay_rocq=True)
    ensure(report["schema"] == 2 and report["trial"] == "Q25fg", f"unexpected header: {report}")
    ensure(report["production_admission"] is False, "production_admission must remain False")
    scope = cast("dict[str, object]", report["evidence_scope"])
    ensure(scope["routes_derived_from_packages"] is True, "missing checked package routes")
    _check_scenarios(cast("dict[str, dict[str, object]]", report["scenarios"]))
    paired = cast("dict[str, object]", report["paired_packages"])
    ensure(paired["baseline_lock_sha256"] != paired["candidate_lock_sha256"], "unchanged package lock")
    ensure(paired["minimum_tags"] == 2, str(paired["cleanup"]))
    native = cast("dict[str, object]", paired["native"])
    ensure(native["descriptor_bytes"] == 40 and native["tag_offset"] == 32 and native["dispatch_bytes"] == 4
           and native["rows_per_lock"] == 18 and native["wrong_tag_refused"] is True, str(native))
    inputs = []
    for side in ("baseline", "candidate"):
        result = cast("dict[str, object]", paired[side])
        ensure(result["replayed"] is True and result["reported_axioms"] == [] and result["zero_axioms"] is True,
               f"missing kernel replay: {side}")
        ensure(len(cast("list[str]", result["equations"])) == 18, "missing producer or client equation")
        sources = cast("dict[str, str]", result["modules"])
        inputs.append((sources["LoanTrial.Observer"], sources["LoanTrial.Relay"]))
        routes = cast("dict[str, list[dict[str, object]]]", result["routes"])
        for route in routes["Choose"]:
            swap, extra = cast("tuple[bool, bool]", route["flags"])
            expected = (0, 0) if extra and side == "candidate" else ((1, 0) if swap else (0, 1))
            ensure(route["roots"] == expected, f"unexpected paired view: {route}")
    ensure(inputs[0] == inputs[1], "comparison changed observer or relay")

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
        for key in ("source_path", "source_sha256", "dependencies", "theorems"):
            ensure(parsed["rocq_replay"][key] == rocq_rep[key], f"trial inputs differ for {key}")
        for audit in (parsed["rocq_replay"], parsed["package_trial"]["rocq_package_audit"],
                      parsed["paired_packages"]["baseline"], parsed["paired_packages"]["candidate"]):
            ensure(
                audit["replayed"] is False and audit["zero_axioms"] is None and audit["reported_axioms"] is None,
                f"skipped audit reported a kernel verdict: {audit}",
            )


def cases() -> list[Case]:
    return [
        Case("Q25fg rejects missing backings, duplicated reads, stale routes and corrupt tags",
             _projection_refusals, lane="toolchain"),
        Case("Q25fg forwarding composes origin facts with final handles and demands", _forwarding_uses_returned_handles),
        Case(
            "Q25fg opaque loan comparisons, disclosure tag bounds, and private-branch control",
            _pure_comparisons_and_disclosure,
        ),
        Case(
            "Q25fg separate locked-package opaque verification and rocqchk audit",
            _package_and_rocq_replay,
            lane="toolchain",
        ),
    ]
