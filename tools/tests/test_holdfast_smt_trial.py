# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25fe clean-room reflective SMT checker and trial."""

from __future__ import annotations

import json
import tempfile
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import rocq_cache, smt_trial, solver_ledger

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _host_smt_trial_frozen_obligations_and_controls() -> None:
    reflect_src = (ROOT / smt_trial.SMT_REFLECT_V).read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(reflect_src)
    ensure(not solver_ledger.ledger(reflect_src), "smt_reflect.v must declare zero solver axioms")

    report = smt_trial.qualify_smt_trial(ROOT, replay_rocq=False)
    ensure(report["schema"] == 1, f"expected schema 1: {report['schema']!r}")
    ensure(report["trial"] == "Q25fe", f"unexpected trial id: {report['trial']!r}")
    ensure(report["production_admission"] is False, "production_admission must be False")

    solvers = cast("dict[str, dict[str, object]]", report["external_solvers"])
    for key in ("cvc5", "carcara", "ethos", "z3"):
        ensure(key in solvers, f"external_solvers must probe {key!r}: {solvers}")

    all_pins_matched = all(
        bool(solvers[k].get("available")) and bool(solvers[k].get("pin_matched"))
        for k in ("cvc5", "carcara", "ethos", "z3")
    )
    ext_trial = cast("dict[str, object]", report["external_trial"])
    controls = cast("dict[str, dict[str, object]]", report["negative_controls"])
    if all_pins_matched:
        ensure(
            report["decision"] == "qualified-wsl-trial-defer-q25ff-packaging",
            f"unexpected pinned decision: {report['decision']!r}",
        )
        gpl_audit = cast("dict[str, object]", solvers["cvc5"]["gpl_free_audit"])
        ensure(gpl_audit["gpl_free_verified"] is True, f"cvc5 must be GPL-free: {gpl_audit}")
        ensure(ext_trial["executed"] is True, f"expected external_trial execution: {ext_trial}")
        ensure(ext_trial["total_obligations"] == 12, f"expected 12 external obligations: {ext_trial}")
        ensure(ext_trial["z3_unsat_count"] == 12, f"expected 12 z3 unsat: {ext_trial}")
        ensure(ext_trial["ethos_correct_count"] == 12, f"expected 12 ethos correct: {ext_trial}")
        ensure(ext_trial["carcara_valid_hole_free_count"] == 10, f"expected 10 carcara hole-free: {ext_trial}")
        ensure(ext_trial["carcara_bv_gap_count"] == 2, f"expected 2 carcara BV gaps: {ext_trial}")
        ext_cex = cast("dict[str, object]", controls["false_neighbor_goal"]["external_counterexample"])
        ensure(ext_cex.get("confirmed") is True, f"expected external counterexample confirmation: {ext_cex}")
    else:
        ensure(
            report["decision"] == "pending-external-solver-pin",
            f"unexpected unpinned decision: {report['decision']!r}",
        )
        ensure(ext_trial["executed"] is False, f"unexpected external_trial execution: {ext_trial}")

    blockers = cast("list[str]", report["external_blockers"])
    blocker_text = " ".join(blockers).lower()
    ensure(
        "cvc5" in blocker_text and "carcara" in blocker_text and "ethos" in blocker_text,
        f"external_blockers must name cvc5/Carcara/Ethos: {blockers}",
    )

    obligations = cast("list[dict[str, object]]", report["obligations"])
    ensure(len(obligations) == 12, f"expected 12 obligations, got {len(obligations)}")
    required_fields = {
        "obligation_id",
        "source_path",
        "source_sha256",
        "dependency_sha256",
        "encoding_sha256",
        "width_bounds",
        "certificate",
        "certificate_bytes",
        "checker_unit_sha256",
    }
    by_id: dict[str, dict[str, object]] = {}
    for rec in obligations:
        missing = required_fields - set(rec)
        ensure(not missing, f"record missing fields {missing}: {rec}")
        ensure(int(cast("int", rec["certificate_bytes"])) > 0, f"expected positive certificate_bytes: {rec}")
        by_id[str(rec["obligation_id"])] = rec

    for expected_id in (
        "first_slice.framing_payload_bound",
        "first_slice.framing_dst_bound",
        "first_slice.framing_pkt_ge_4",
        "first_slice.frame_preservation_congruence",
        "first_slice.framing_payload_bitblast_u8",
        "copy_service.ring_occupancy_capacity",
        "copy_service.slot_meta_bounds",
        "copy_service.payload_len_bound",
        "copy_service.staged_frame_congruence",
        "copy_service.wrapping_ring_occupancy_mask",
        "copy_service.slot_index_mask_bound",
        "copy_service.payload_limit_case_split",
    ):
        ensure(expected_id in by_id, f"missing frozen obligation {expected_id!r}")

    baseline = cast("dict[str, object]", report["baseline_comparison"])
    by_kind = cast("dict[str, int]", baseline["by_kind"])
    for kind_name in ("QFLIA", "QFEUF", "QFSAT", "QFCdcl", "QFBV"):
        ensure(by_kind.get(kind_name, 0) > 0, f"expected {kind_name} obligations in {by_kind}")

    oof = cast("list[dict[str, object]]", report["out_of_fragment"])
    ensure(len(oof) >= 2, f"expected out_of_fragment obligations: {oof}")
    oof_ids = {str(entry.get("obligation_id")) for entry in oof}
    ensure(
        "copy_service.nonlinear_staging_stride_product" in oof_ids,
        f"missing nonlinear stride out_of_fragment obligation: {oof}",
    )
    for entry in oof:
        ensure(bool(entry.get("out_of_fragment_reason")), f"missing out_of_fragment_reason: {entry}")

    bb = cast("dict[str, dict[str, object]]", report["bitblast_comparison"])
    farkas_bytes = int(cast("int", bb["farkas_lia"]["certificate_bytes"]))
    rup_bytes = int(cast("int", bb["bitblast_rup"]["certificate_bytes"]))
    ensure(0 < farkas_bytes < rup_bytes, f"expected Farkas < RUP bytes: farkas={farkas_bytes}, rup={rup_bytes}")

    for key in (
        "false_neighbor_goal",
        "altered_bound_or_width",
        "changed_dependency_same_goal_text",
        "unsupported_rule_or_hole",
        "timed_out_search",
        "prohibited_license_metadata",
    ):
        ensure(key in controls and controls[key]["refused"] is True, f"negative control {key!r} did not refuse")
        ensure(controls[key]["obligation_open"] is True, f"negative control {key!r} must leave obligation open")

    # Verify CLI + offline bundle replay with search disabled (no-rocq mode) and negative bundle mutations.
    with tempfile.TemporaryDirectory(prefix="holdfast-smt-cli-") as tmp:
        bundle_path = Path(tmp) / "bundle.json"
        rc = smt_trial.main(["--no-rocq", "--output", str(bundle_path)])
        ensure(rc == 0, f"smt_trial.main --output exited with {rc}")
        rc_verify = smt_trial.main(["--no-rocq", "--verify-bundle", str(bundle_path)])
        ensure(rc_verify == 0, f"smt_trial.main --verify-bundle exited with {rc_verify}")

        bundle_data = json.loads(bundle_path.read_text(encoding="utf-8"))

        # Mutate dependency_sha256 with identical goal text -> must refuse.
        stale_path = Path(tmp) / "stale_dep.json"
        stale_data = json.loads(json.dumps(bundle_data))
        stale_data["obligations"][0]["dependency_sha256"] = "0" * 64
        stale_path.write_text(json.dumps(stale_data), encoding="utf-8", newline="\n")
        stale_res = smt_trial.replay_retained_bundle(ROOT, stale_path, replay_rocq=False)
        ensure(stale_res["accepted"] is False, f"expected refusal on stale dependency: {stale_res}")
        ensure(
            stale_data["obligations"][0]["obligation_id"] in cast("list[str]", stale_res["open_obligations"]),
            f"expected open obligation on stale dependency: {stale_res}",
        )

        # Mutate width_bounds -> must refuse.
        width_path = Path(tmp) / "altered_width.json"
        width_data = json.loads(json.dumps(bundle_data))
        width_data["obligations"][0]["width_bounds"][0]["width"] = "W_u16"
        width_path.write_text(json.dumps(width_data), encoding="utf-8", newline="\n")
        width_res = smt_trial.replay_retained_bundle(ROOT, width_path, replay_rocq=False)
        ensure(width_res["accepted"] is False, f"expected refusal on altered width: {width_res}")

        # Inject CeCILL-C SMTCoq license metadata -> must refuse.
        lic_path = Path(tmp) / "prohibited_lic.json"
        lic_data = json.loads(json.dumps(bundle_data))
        lic_data["license_metadata"] = {"checker": "SMTCoq", "license": "CeCILL-C"}
        lic_path.write_text(json.dumps(lic_data), encoding="utf-8", newline="\n")
        lic_res = smt_trial.replay_retained_bundle(ROOT, lic_path, replay_rocq=False)
        ensure(lic_res["accepted"] is False, f"expected refusal on CeCILL-C SMTCoq metadata: {lic_res}")
        ensure(
            smt_trial.main(["--no-rocq", "--verify-bundle", str(lic_path)]) == 1,
            "CLI --verify-bundle must return 1 on refused bundle",
        )

        with raises(smt_trial.SearchTimeoutError):
            smt_trial.synthesize_farkas_cert(
                [{"const": -4, "terms": [[0, 1]]}],
                {"const": -4, "terms": [[0, 1]]},
                max_steps=0,
            )

        with raises(smt_trial.SearchTimeoutError):
            smt_trial.synthesize_bv_rup_cert(
                8,
                {"kind": "BVUle", "e1": {"kind": "BVVar", "id": 0}, "e2": {"kind": "BVConst", "val": 254}},
                max_steps=0,
            )


def _rocq_smt_reflect_and_offline_replay() -> None:
    reflect_bytes = (ROOT / smt_trial.SMT_REFLECT_V).read_bytes()
    axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
        [("smt_reflect.v", reflect_bytes)],
        audit_imports=("smt_reflect",),
        theorem_refs=[f"SmtReflect.{name}" for name in smt_trial.SMT_REFLECT_THEOREMS],
        module_name="SmtReflect",
        audit_filename="AuditSmtReflect.v",
        prefix="holdfast-smt-reflect-",
    )
    ensure(not axioms, f"smt_reflect.v reported unexpected axioms: {axioms}")
    ensure(compile_ns > 0 and chk_ns > 0, "expected positive Rocq compile and rocqchk timings")

    report = smt_trial.qualify_smt_trial(ROOT, replay_rocq=True)
    rocq_replay = cast("dict[str, object]", report["rocq_replay"])
    ensure(rocq_replay["replayed"] is True, f"expected replayed=True: {rocq_replay}")
    ensure(rocq_replay["search_disabled"] is True, f"expected search_disabled=True: {rocq_replay}")
    ensure(rocq_replay["zero_axioms"] is True, f"expected zero_axioms=True: {rocq_replay}")
    ensure(rocq_replay["reported_axioms"] == [], f"unexpected axioms: {rocq_replay['reported_axioms']}")
    ensure(float(cast("float", rocq_replay["cold_replay_seconds"])) > 0.0, f"expected positive cold replay: {rocq_replay}")
    ensure(float(cast("float", rocq_replay["warm_replay_seconds"])) > 0.0, f"expected positive warm replay: {rocq_replay}")

    bb = cast("dict[str, dict[str, object]]", report["bitblast_comparison"])
    ensure(float(cast("float", bb["farkas_lia"]["cold_replay_seconds"])) > 0.0, f"missing Farkas cold timing: {bb}")
    ensure(float(cast("float", bb["bitblast_rup"]["cold_replay_seconds"])) > 0.0, f"missing RUP cold timing: {bb}")

    # Persist bundle and verify search-off Rocq replay from retained JSON bundle.
    with tempfile.TemporaryDirectory(prefix="holdfast-smt-bundle-") as tmp:
        bundle_path = Path(tmp) / "retained_smt_bundle.json"
        bundle_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        replay_res = smt_trial.replay_retained_bundle(ROOT, bundle_path, replay_rocq=True)
        ensure(replay_res["accepted"] is True, f"retained bundle replay failed: {replay_res}")
        ensure(replay_res["zero_axioms"] is True, f"retained bundle reported axioms: {replay_res}")
        ensure(
            int(cast("int", replay_res["replayed_count"])) == len(cast("list[object]", report["obligations"])),
            f"replayed_count mismatch: {replay_res}",
        )

        # False neighbor goal must fail Rocq replay when injected into retained bundle.
        false_bundle_path = Path(tmp) / "false_neighbor.json"
        false_bundle = json.loads(json.dumps(report))
        false_bundle["obligations"][0]["obligation"]["goal"]["const"] = -3
        false_bundle["obligations"][0]["encoding_sha256"] = smt_trial._canonical_sha256({
            "obligation": false_bundle["obligations"][0]["obligation"],
            "width_bounds": false_bundle["obligations"][0]["width_bounds"],
        })
        false_bundle_path.write_text(json.dumps(false_bundle), encoding="utf-8", newline="\n")
        false_res = smt_trial.replay_retained_bundle(ROOT, false_bundle_path, replay_rocq=True)
        ensure(false_res["accepted"] is False, f"false neighbor bundle must be refused: {false_res}")


def cases() -> list[Case]:
    return [
        Case(
            "Q25fe frozen obligations, bitblast comparison, license checks, and negative controls",
            _host_smt_trial_frozen_obligations_and_controls,
        ),
        Case(
            "Q25fe smt_reflect.v Rocq 9.3.0 + rocqchk audit and offline search-off replay",
            _rocq_smt_reflect_and_offline_replay,
            lane="toolchain",
        ),
    ]
