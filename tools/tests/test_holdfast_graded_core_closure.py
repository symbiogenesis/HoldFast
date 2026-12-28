# SPDX-License-Identifier: Apache-2.0
"""Qualify Q25fd mechanized graded core closure, clean-tree Rocq audit, and prior-work positioning."""

from __future__ import annotations

import contextlib
import io
import json
import os
import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    arena_placement,
    first_slice,
    lower_bound,
    native_packet_replay,
    native_payload_replay,
    native_service_replay,
    native_slot_replay,
    native_stage0_opt,
    native_stage0_opt_replay,
)
from toolchain import graded_core_closure as gcc
from toolchain.hashing import sha256_bytes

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
    ensure(tree_audit["word_search_importers"] == ["tools/rocq/lower_bound_words.v"],
           f"unexpected word search dependencies: {tree_audit['word_search_importers']!r}")
    slot_client = "tools/rocq/bounded_collection_slots.v"
    ensure(tree_audit["bounded_bytes_importers"] == [slot_client, "tools/rocq/bounded_collections.v", "tools/rocq/bounded_fifo.v"],
           f"unexpected byte collection dependencies: {tree_audit['bounded_bytes_importers']!r}")
    ensure(tree_audit["bounded_words_importers"] == [slot_client, "tools/rocq/bounded_fifo.v"],
           f"unexpected FIFO word dependencies: {tree_audit['bounded_words_importers']!r}")
    ensure(tree_audit["fifo_jobs_importers"] == ["tools/rocq/fifo_job_transfer.v"],
           f"unexpected FIFO job dependencies: {tree_audit['fifo_jobs_importers']!r}")
    ensure(tree_audit["emitted_slots_importers"] == ["tools/rocq/native_slot_check.v"],
           f"unexpected slot dependencies: {tree_audit['emitted_slots_importers']!r}")
    ensure(tree_audit["emitted_packet_importers"] == [
        "tools/rocq/native_packet.v",
        "tools/rocq/native_stage0_packet_helpers.v",
    ], f"unexpected packet dependencies: {tree_audit['emitted_packet_importers']!r}")
    ensure(tree_audit["emitted_payload_importers"] == ["tools/rocq/native_payload.v"],
           f"unexpected payload dependencies: {tree_audit['emitted_payload_importers']!r}")
    ensure(tree_audit["emitted_service_importers"] == [
        "tools/rocq/native_service.v",
        "tools/rocq/native_service_copy.v",
        "tools/rocq/native_service_execution.v",
        "tools/rocq/native_service_guards.v",
        "tools/rocq/native_service_history.v",
        "tools/rocq/native_service_queue.v",
    ], f"unexpected service dependencies: {tree_audit['emitted_service_importers']!r}")
    for probe in ("packet_probe", "slots_probe"):
        ensure(tree_audit[f"{probe}_importers"] == ["tools/rocq/native_stage0_opt_clients.v"],
               f"unexpected {probe} dependencies")
    ensure(tree_audit["rain_importers"] == ["tools/rocq/rain_binding.v", "tools/rocq/rain_classification.v"],
           f"unexpected rain dependencies: {tree_audit['rain_importers']!r}")
    ensure(tree_audit["arena_source_importers"] == ["tools/rocq/arena_placement.v"],
           f"unexpected arena dependencies: {tree_audit['arena_source_importers']!r}")
    ensure(tree_audit["first_slice_importers"] == [
        "tools/rocq/packet_auxiliary.v",
        "tools/rocq/packet_laws.v",
        first_slice.PACKET_SOURCE_PROOF.source,
    ], f"unexpected first-slice importers: {tree_audit['first_slice_importers']!r}")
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
    ensure(
        report["full_tree_replay"] == {"replayed": False},
        f"expected unrequested full_tree_replay to be False: {report['full_tree_replay']!r}",
    )

    with tempfile.TemporaryDirectory(prefix="holdfast-q25fd-carrier-test-") as tmp:
        carrier_file = Path(tmp) / "graded_cbv_span_carrier.v"
        with raises(FileNotFoundError):
            gcc.verify_carrier_digest(carrier_file)
        carrier_file.write_bytes(gcc.carrier_bytes())
        ensure(gcc.verify_carrier_digest(carrier_file) == digest_1, "carrier digest verification failed")
        carrier_file.write_bytes(b"(* tampered *)")
        with raises(ValueError):
            gcc.verify_carrier_digest(carrier_file)

    with raises(ValueError):
        gcc._toposort_rocq_units({
            "generated.v": b"Require Import tracked.",
            "tools/rocq/tracked.v": b"Require Import generated.",
        })
    with raises(ValueError, msg="static audit accepted a forbidden kernel feature"):
        gcc._audit_sources({"test.v": b"Definition bad := native_compute."})


def _prior_work_and_cli() -> None:
    root = TOOLS.parent
    comparison = gcc.prior_work_comparison()
    ensure(len(comparison) >= 6, f"expected >= 6 theorem comparison rows, got {len(comparison)}")
    statuses = {row["status"] for row in comparison}
    ensure(statuses == {"holdfast-specific", "re-mechanized"}, f"unexpected comparison statuses: {statuses!r}")
    for row in comparison:
        for key in ("theorem", "status", "fragment", "hypotheses", "grtt_gerty", "grad", "abel_danielsson_eriksson"):
            ensure(bool(row.get(key)), f"missing comparison field {key!r} in {row!r}")

    graded_doc = (root / "docs" / "extensions" / "graded-foundation.md").read_text(encoding="utf-8")
    section_marker = "### Theorem-level prior-work comparison"
    ensure(section_marker in graded_doc, "missing theorem-level prior-work comparison section in graded-foundation.md")
    comparison_section = graded_doc.split(section_marker, 1)[1].split("\n## ", 1)[0]
    for row in comparison:
        theorem_group = cast("str", row["theorem"])
        status = cast("str", row["status"])
        ensure(
            f"`{status}`" in comparison_section,
            f"published comparison table missing status {status!r}",
        )
        for theorem_name in theorem_group.split(" / "):
            ensure(
                f"`{theorem_name}`" in comparison_section,
                f"published comparison table missing theorem {theorem_name!r}",
            )

    strategy_doc = (root / "docs" / "assurance" / "verification-strategy.md").read_text(encoding="utf-8")
    ensure(
        "graded-foundation.md#theorem-level-prior-work-comparison" in strategy_doc,
        "verification-strategy.md must link to graded-foundation.md#theorem-level-prior-work-comparison",
    )

    stdout = io.StringIO()
    with contextlib.redirect_stdout(stdout):
        code = gcc.main(["--root", str(root), "--no-replay-rocq", "--full-tree", "--json"])
    ensure(code == 0, f"expected CLI exit 0, got {code}")
    payload = cast("dict[str, object]", json.loads(stdout.getvalue()))
    ensure(payload["carrier_sha256"] == gcc.carrier_sha256(), "CLI JSON carrier digest mismatch")
    ensure(len(cast("list[object]", payload["prior_work_comparison"])) == len(comparison), "CLI JSON comparison mismatch")
    ensure(
        payload["full_tree_replay"] == {"replayed": False},
        f"expected --no-replay-rocq --full-tree to skip replay: {payload['full_tree_replay']!r}",
    )


def _native_rocq_closure_replay() -> None:
    root = TOOLS.parent
    report = gcc.qualify_graded_core_closure(root, replay_rocq=True, full_tree=True)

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

    full_tree = cast("dict[str, object]", report["full_tree_replay"])
    ensure(full_tree["replayed"] is True, f"expected full_tree replayed=True: {full_tree!r}")
    ensure(full_tree["rocqchk_axioms"] == [], f"expected empty full-tree rocqchk axioms: {full_tree!r}")
    ensure(
        full_tree["carrier_sha256"] == gcc.carrier_sha256(),
        f"unexpected full-tree carrier digest: {full_tree!r}",
    )
    tree_audit = cast("dict[str, object]", report["rocq_tree_audit"])
    tracked_files = cast("list[str]", tree_audit["tracked_files"])
    unit_names = cast("list[str]", full_tree["unit_names"])
    expected_units = {Path(rel).stem for rel in tracked_files} | {
        gcc.CARRIER_UNIT, "FirstSlice", "Rain", "WordSearchPrelude", "bounded_bytes", "bounded_words", "emitted_slots",
        "emitted_packet", "emitted_payload", "emitted_service", "packet_probe", "slots_probe", "ArenaSource", "fifo_jobs",
        "packet_effects", "slots_effects",
    }
    ensure(set(unit_names) == expected_units, f"unexpected full-tree unit set: {unit_names!r}")
    ensure(full_tree["arena_source_sha256"] == sha256_bytes(arena_placement.Checker(root).gallina.encode()),
           "full-tree replay checked different predicates from the placement checker")
    ensure(full_tree["first_slice_gallina_sha256"] == sha256_bytes(first_slice.packet_gallina(root)),
           "full-tree replay checked different Gallina from the validator producer")
    ensure(full_tree["rain_gallina_sha256"] == sha256_bytes(gcc.rain_gallina(root)),
           "full-tree replay checked different rain gauge definitions")
    ensure(full_tree["word_search_prelude_sha256"] == sha256_bytes(lower_bound.word_prelude()),
           "full-tree replay checked different word definitions from the search proof")
    ensure(full_tree["bounded_bytes_gallina_sha256"] == sha256_bytes(gcc.bounded_bytes_gallina(root)),
           "full-tree replay checked different byte definitions from the public provider")
    ensure(full_tree["bounded_words_gallina_sha256"] == sha256_bytes(gcc.bounded_words_gallina()),
           "full-tree replay checked different word definitions from the FIFO proof")
    ensure(full_tree["fifo_jobs_gallina_sha256"] == sha256_bytes(gcc.fifo_jobs_gallina(root)),
           "full-tree replay checked different record transfers from the FIFO job client")
    service, slots = native_slot_replay.project_source(root)
    ensure(full_tree["emitted_slots_sha256"] == sha256_bytes(slots),
           "full-tree replay checked different slot commands from the copy service")
    payload = native_payload_replay.project(cast("native_payload_replay.Row", service["erased_ir"]))
    ensure(full_tree["emitted_payload_sha256"] == sha256_bytes(payload),
           "full-tree replay checked different transfers from the copy service")
    projection = native_service_replay.project(cast("native_service_replay.Row", service["erased_ir"]))
    ensure(full_tree["emitted_service_sha256"] == sha256_bytes(projection),
           "full-tree replay checked different copy service frames")
    ensure(full_tree["emitted_packet_sha256"] == sha256_bytes(native_packet_replay.project_source(root)[1]),
           "full-tree replay checked a different packet validator")
    for label, source in (("packet", "first_slice.hf"), ("slots", "copy_service.hf")):
        _, _, probe = native_stage0_opt_replay.project_client(
            root, Path("examples") / source, native_stage0_opt.optimize_stage0_ir,
        )
        ensure(full_tree[f"{label}_probe_sha256"] == probe["before_projection_sha256"],
               f"full-tree replay checked a different {label} optimizer input")
        ensure(full_tree[f"{label}_effects_sha256"] == probe["effect_proof_sha256"],
               f"full-tree replay checked a different {label} trace or resource proof")
    ensure(full_tree["unit_count"] == len(unit_names), f"unit_count mismatch: {full_tree!r}")
    ensure(full_tree["tracked_count"] == len(tracked_files), f"tracked_count mismatch: {full_tree!r}")
    elapsed_s = full_tree["elapsed_s"]
    ensure(isinstance(elapsed_s, float) and elapsed_s >= 0.0, f"invalid elapsed_s: {full_tree!r}")


def _shadow_audit_pilot() -> None:
    from toolchain import rocq_audit_shadow

    with tempfile.TemporaryDirectory(prefix="holdfast-rocq-shadow-") as tmp:
        workspace = Path(tmp)
        tree = workspace / "repo"
        rocq_dir = tree / "tools" / "rocq"
        rocq_dir.mkdir(parents=True)
        unit = rocq_dir / "sample_unit.v"
        unit.write_text("From Stdlib Require Import Arith.\nDefinition ok := O.\n", encoding="utf-8")
        shadow_dir = workspace / "shadow"

        def read_runs() -> list[dict[str, object]]:
            files = sorted(shadow_dir.glob("run-*.json"), key=lambda path: path.stat().st_mtime_ns)
            return [cast("dict[str, object]", json.loads(path.read_text(encoding="utf-8"))) for path in files]

        with patch.dict(os.environ, {rocq_audit_shadow.ENV: "", "PYTHONPATH": ""}, clear=False):
            first = gcc.audit_rocq_tree(tree, shadow=shadow_dir)
            second = gcc.audit_rocq_tree(tree, shadow=shadow_dir)
            ensure(first == second and first["tracked_count"] == 1 and first["solver_trust_axioms"] == 0,
                   f"unexpected shadow audit report: {first!r}")
            runs = read_runs()
            ensure(len(runs) == 2, f"expected 2 shadow run records, got {len(runs)}")
            r1, r2 = runs
            ensure(
                r1["prediction"] == "miss"
                and r1["actual_verdict"] == "passed"
                and r1["matched"] is None
                and r1["predicted_report_sha256"] is None
                and isinstance(r1["actual_report_sha256"], str),
                f"unexpected first shadow observation: {r1!r}",
            )
            ensure(
                r2["prediction"] == "reuse"
                and r2["actual_verdict"] == "passed"
                and r2["matched"] is True
                and r2["predicted_report_sha256"] == r2["actual_report_sha256"] == r1["actual_report_sha256"],
                f"unexpected second shadow observation: {r2!r}",
            )
            key = cast("str", r1["key"])
            passing_file = shadow_dir / f"passing-{key}.json"
            ensure(passing_file.is_file(), "passing observation receipt was not written")

            # Editing a .v file changes the input key and produces a miss.
            unit.write_text("From Stdlib Require Import Arith.\nDefinition ok := S O.\n", encoding="utf-8")
            gcc.audit_rocq_tree(tree, shadow=shadow_dir)
            r3 = read_runs()[-1]
            ensure(
                r3["key"] != key and r3["prediction"] == "miss" and r3["matched"] is None,
                f"edited Rocq source reused prior observation: {r3!r}",
            )

            # Corrupting the passing receipt causes a miss without suppressing the real audit.
            passing_file.write_text("{corrupt", encoding="utf-8")
            unit.write_text("From Stdlib Require Import Arith.\nDefinition ok := O.\n", encoding="utf-8")
            resumed = gcc.audit_rocq_tree(tree, shadow=shadow_dir)
            r4 = read_runs()[-1]
            ensure(
                resumed == first
                and r4["prediction"] == "miss"
                and r4["reason"] == "unusable passing observation"
                and r4["actual_verdict"] == "passed",
                f"corrupted shadow observation did not fall back cleanly: {r4!r}",
            )

            # A failing audit raises the real error, records failed verdict, and writes no passing entry.
            unit.write_text("Axiom forbidden_choice : False.\n", encoding="utf-8")
            with raises(ValueError):
                gcc.audit_rocq_tree(tree, shadow=shadow_dir)
            r5 = read_runs()[-1]
            fail_key = cast("str", r5["key"])
            ensure(
                r5["actual_verdict"] == "failed"
                and r5["actual_report_sha256"] is None
                and not (shadow_dir / f"passing-{fail_key}.json").exists(),
                f"failed audit wrote invalid passing observation: {r5!r}",
            )

            # Extra PYTHONPATH makes inputs unbound and writes no passing observation.
            unit.write_text("From Stdlib Require Import Arith.\nDefinition clean := O.\n", encoding="utf-8")
            pp_dir = workspace / "pythonpath_shadow"
            with patch.dict(os.environ, {"PYTHONPATH": str(workspace)}, clear=False):
                pp_report = gcc.audit_rocq_tree(tree, shadow=pp_dir)
                ensure(pp_report["tracked_count"] == 1, "shadow failed to run audit under PYTHONPATH")
            pp_runs = sorted(pp_dir.glob("run-*.json"))
            ensure(len(pp_runs) == 1, "expected 1 shadow run under PYTHONPATH")
            pp_obs = cast("dict[str, object]", json.loads(pp_runs[0].read_text(encoding="utf-8")))
            ensure(
                pp_obs["prediction"] == "miss"
                and isinstance(pp_obs["reason"], str)
                and "unbound inputs" in pp_obs["reason"]
                and not list(pp_dir.glob("passing-*.json")),
                f"unexpected PYTHONPATH shadow observation: {pp_obs!r}",
            )

            # Environment variable configuration activates shadow observation when shadow=None.
            env_dir = workspace / "env_shadow"
            with patch.dict(os.environ, {rocq_audit_shadow.ENV: str(env_dir)}, clear=False):
                env_report = gcc.audit_rocq_tree(tree)
                ensure(env_report["tracked_count"] == 1, "env shadow audit failed")
            ensure(len(list(env_dir.glob("run-*.json"))) == 1, "env shadow audit wrote no run file")


def cases() -> list[Case]:
    return [
        Case("graded core closure static tree audit and carrier digest checks",
             _static_audit_and_carrier_digest, lane="any"),
        Case("graded core closure prior-work positioning and CLI JSON output",
             _prior_work_and_cli, lane="any"),
        Case("static Rocq tree audit shadow reuse observation",
             _shadow_audit_pilot, lane="any"),
        Case("graded core closure Rocq replay, rocqchk, and seeded negative controls",
             _native_rocq_closure_replay, lane="toolchain"),
    ]
