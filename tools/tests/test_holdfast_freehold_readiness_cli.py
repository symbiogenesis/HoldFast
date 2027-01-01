# SPDX-License-Identifier: Apache-2.0
"""CLI dispatch and end-to-end qualification controls for FreeHold readiness subcommands."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import (
    copy_service_trial,
    diagnostic_session,
    env,
    extension_clients,
    freehold_pilot,
    frontend_correspondence,
    graded_core_closure,
    graded_lowering_erasure,
    lending_loop_lowering,
    lowering_inspection,
    maintenance_rehearsal,
    meta_construction,
    proof_transfer_trial,
    quotient_transfer,
    release_closure,
    release_effects,
    sync_dwarf,
    two_phase_lowering,
)
from toolchain import freehold_handoff as handoff
from toolchain.cli import holdfast_parser as cli

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _ccomp_args() -> list[str]:
    ccomp = env.resolve_ccomp()
    return ["--ccomp", str(ccomp)] if ccomp is not None else []


def _invoke(arguments: list[str]) -> tuple[int, str, str]:
    with redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
        try:
            result = cli.main(arguments)
        except SystemExit as error:
            if not isinstance(error.code, int):
                raise
            result = error.code
    return result, out.getvalue(), err.getvalue()


def _help_and_dispatch_controls() -> None:
    for subcommand, expected_tokens in (
        ("qualify-copy-service", ("--ccomp", "--no-rocq")),
        ("check-two-phase-lowering", ("--ccomp", "--no-rocq")),
        ("check-release-effects", ("WORKSPACE", "LOCK", "--receipt", "--bundle", "--no-rocq")),
        ("emit-sync-dwarf", ("source", "--output", "--ccomp")),
        ("inspect-lowering", ("source", "--output", "--snapshot", "--c-source", "--query-json")),
        ("check-frontend-correspondence", ("--ccomp", "--no-rocq")),
        ("check-lending-loops", ("--ccomp", "--no-rocq")),
        ("check-graded-erasure", ("--ccomp", "--no-rocq")),
        ("check-graded-core", ("--shadow-audit", "--no-rocq", "--full-tree")),
        ("check-hygiene", ("--no-rocq",)),
        ("run-proof-transfer-trial", ("--no-rocq",)),
        ("check-extension-clients", ("--ccomp", "--no-rocq")),
        ("check-quotient", ("--source", "--no-rocq")),
        ("diagnose-session", ("--qualify",)),
        ("derive-codec", ("--qualify", "--ccomp", "--no-rocq")),
        ("qualify-release-closure", ("--output", "--no-rocq")),
        ("rehearse-maintenance", ("--no-rocq",)),
        ("prepare-freehold", ("--output", "--ccomp", "--base", "--with-replays", "--with-clight", "--with-native")),
        ("freehold-handoff", (
            "--output", "--verify", "--export-bundle", "--packet-receipt", "--protected-entry-report", "--ccomp",
            "--simulator", "--profile", "--live", "--no-rocq",
        )),
        ("first-slice-bindings", ("receipt", "--export-bundle", "--ccomp")),
    ):
        code, out, err = _invoke([subcommand, "--help"])
        ensure(code == 0 and not err, f"{subcommand} --help failed ({code}): {err}")
        for token in expected_tokens:
            ensure(token in out, f"{subcommand} --help missing {token!r}: {out}")

    with tempfile.TemporaryDirectory(prefix="holdfast-vos-cli-dispatch-") as temporary:
        temp_dir = Path(temporary)
        fake_ccomp = temp_dir / "ccomp"
        src_path = temp_dir / "sample.hf"
        src_path.write_text("module Sample;\npublic u32 Id(u32 x) => x;\n", encoding="utf-8")
        out_dir = temp_dir / "dwarf_out"
        snap_out = temp_dir / "snap.json"

        with patch.object(freehold_pilot, "prepare", return_value={"production_admission": False}) as pilot:
            code, out, err = _invoke([
                "prepare-freehold", "--output", str(out_dir), "--ccomp", str(fake_ccomp), "--base", "a" * 40,
            ])
            ensure(code == 0 and not err and json.loads(out) == pilot.return_value, "pilot dispatch failed")
            pilot.assert_called_once_with(ROOT, out_dir, fake_ccomp, base="a" * 40, with_replays=False,
                                          with_clight=False, with_native=False)
            code, out, err = _invoke([
                "prepare-freehold", "--output", str(out_dir), "--ccomp", str(fake_ccomp),
                "--base", "a" * 40, "--with-replays",
            ])
            ensure(code == 0 and not err and json.loads(out) == pilot.return_value, "replay dispatch failed")
            pilot.assert_called_with(ROOT, out_dir, fake_ccomp, base="a" * 40, with_replays=True,
                                     with_clight=False, with_native=False)
            code, out, err = _invoke([
                "prepare-freehold", "--output", str(out_dir), "--ccomp", str(fake_ccomp),
                "--base", "a" * 40, "--with-replays", "--with-native", "--with-clight",
            ])
            ensure(code == 0 and not err and json.loads(out) == pilot.return_value, "bundle dispatch failed")
            pilot.assert_called_with(ROOT, out_dir, fake_ccomp, base="a" * 40, with_replays=True,
                                     with_clight=True, with_native=True)

        copy_rep: dict[str, object] = {"schema": 1, "item": "Q25bb", "accepted": True}
        with patch.object(copy_service_trial, "qualify_copy_service", return_value=copy_rep) as mock_copy:
            code, out, err = _invoke(["qualify-copy-service", "--ccomp", str(fake_ccomp), "--no-rocq"])
            ensure(code == 0 and not err, f"qualify-copy-service dispatch failed: {err}")
            ensure(
                mock_copy.call_args.args == (ROOT,)
                and mock_copy.call_args.kwargs == {"ccomp_path": fake_ccomp, "replay_rocq": False},
                f"unexpected qualify-copy-service call: {mock_copy.call_args}",
            )
            ensure(json.loads(out) == copy_rep, "qualify-copy-service stdout mismatch")

            with redirect_stdout(standalone := StringIO()):
                status = copy_service_trial.main(["--ccomp", str(fake_ccomp), "--skip-rocq"])
            ensure(status == code and standalone.getvalue() == out,
                   "the standalone copy trial must retain the replay flag alias and canonical report")
            mock_copy.assert_called_with(ROOT, ccomp_path=fake_ccomp, replay_rocq=False)

        tp_rep: dict[str, object] = {"schema": 1, "item": "Q25cd", "accepted": True}
        with patch.object(two_phase_lowering, "qualify_two_phase_lowering", return_value=tp_rep) as mock_tp:
            code, out, err = _invoke(["check-two-phase-lowering", "--ccomp", str(fake_ccomp), "--no-rocq"])
            ensure(code == 0 and not err, f"check-two-phase-lowering dispatch failed: {err}")
            ensure(
                mock_tp.call_args.args == (ROOT,)
                and mock_tp.call_args.kwargs == {"ccomp_path": fake_ccomp, "replay_rocq": False},
                f"unexpected check-two-phase-lowering call: {mock_tp.call_args}",
            )
            ensure(json.loads(out) == tp_rep, "check-two-phase-lowering stdout mismatch")

        rel_rep: dict[str, object] = {"schema": 1, "item": "Q25ey", "accepted": False}
        with patch.object(release_effects, "qualify_release_effects", return_value=rel_rep) as mock_rel:
            code, out, err = _invoke(["check-release-effects", "--no-rocq"])
            ensure(code == 1 and not err, f"rejected check-release-effects should exit 1, got {code}: {err}")
            ensure(
                mock_rel.call_args.args == (ROOT,)
                and mock_rel.call_args.kwargs == {"replay_rocq": False},
                f"unexpected check-release-effects call: {mock_rel.call_args}",
            )
            ensure(json.loads(out) == rel_rep, "check-release-effects stdout mismatch")

        lock = temp_dir / "release.lock"
        receipt = temp_dir / "effects.json"
        bundle = temp_dir / "release-bundle.json"
        with patch.object(release_effects, "check_locked_release_effects", return_value=rel_rep) as mock_locked:
            code, out, err = _invoke([
                "check-release-effects", str(temp_dir), str(lock), "--receipt", str(receipt), "--bundle", str(bundle),
            ])
            ensure(code == 1 and not err, f"rejected locked effect check should exit 1, got {code}: {err}")
            ensure(
                mock_locked.call_args.args == (ROOT, temp_dir, lock)
                and mock_locked.call_args.kwargs == {"replay_rocq": True, "receipt_path": receipt, "bundle_path": bundle},
                f"unexpected locked effect check call: {mock_locked.call_args}",
            )
            ensure(json.loads(out) == rel_rep, "locked effect check stdout mismatch")
            code, out, err = _invoke(["check-release-effects", str(temp_dir), "--receipt", str(receipt)])
            ensure(code == 1 and not out and "requires WORKSPACE and LOCK" in err, err)

        dwarf_rep: dict[str, object] = {"schema": sync_dwarf.MANIFEST_SCHEMA, "module": "Sample"}
        with patch.object(sync_dwarf, "emit_sync_debug_bundle", return_value=dwarf_rep) as mock_dwarf:
            code, out, err = _invoke([
                "emit-sync-dwarf",
                str(src_path),
                "--output",
                str(out_dir),
                "--ccomp",
                str(fake_ccomp),
            ])
            ensure(code == 0 and not err, f"emit-sync-dwarf dispatch failed: {err}")
            ensure(
                mock_dwarf.call_args.args == (ROOT, src_path, out_dir)
                and mock_dwarf.call_args.kwargs == {"ccomp_path": fake_ccomp},
                f"unexpected emit-sync-dwarf call: {mock_dwarf.call_args}",
            )
            ensure(json.loads(out) == dwarf_rep, "emit-sync-dwarf stdout mismatch")

        snap_rep: dict[str, object] = {"schema": 2, "view": "lowering", "status": "checked"}
        with patch.object(lowering_inspection, "export_lowering_snapshot", return_value=snap_rep) as mock_insp:
            code, out, err = _invoke(["inspect-lowering", str(src_path), "--output", str(snap_out)])
            ensure(code == 0 and not err, f"inspect-lowering dispatch failed: {err}")
            ensure(
                mock_insp.call_args.args == (ROOT, src_path)
                and mock_insp.call_args.kwargs == {"output_path": snap_out, "request": None},
                f"unexpected inspect-lowering call: {mock_insp.call_args}",
            )
            ensure(json.loads(out) == snap_rep, "inspect-lowering stdout mismatch")

        fe_rep: dict[str, object] = {"schema": 1, "item": "Q25at", "accepted": True}
        with patch.object(frontend_correspondence, "qualify_frontend_correspondence", return_value=fe_rep) as mock_fe:
            code, out, err = _invoke(["check-frontend-correspondence", "--ccomp", str(fake_ccomp), "--no-rocq"])
            ensure(code == 0 and not err, f"check-frontend-correspondence dispatch failed: {err}")
            ensure(
                mock_fe.call_args.args == (ROOT,)
                and mock_fe.call_args.kwargs == {"replay_rocq": False, "ccomp_path": fake_ccomp},
                f"unexpected check-frontend-correspondence call: {mock_fe.call_args}",
            )
            ensure(json.loads(out) == fe_rep, "check-frontend-correspondence stdout mismatch")

        ll_rep: dict[str, object] = {"schema": 1, "item": "Q25fa", "accepted": False}
        with patch.object(lending_loop_lowering, "qualify_lending_loop_lowering", return_value=ll_rep) as mock_ll:
            code, out, err = _invoke(["check-lending-loops", "--ccomp", str(fake_ccomp), "--no-rocq"])
            ensure(code == 1 and not err, f"rejected check-lending-loops should exit 1, got {code}: {err}")
            ensure(
                mock_ll.call_args.args == (ROOT,)
                and mock_ll.call_args.kwargs == {"ccomp_path": fake_ccomp, "replay_rocq": False},
                f"unexpected check-lending-loops call: {mock_ll.call_args}",
            )
            ensure(json.loads(out) == ll_rep, "check-lending-loops stdout mismatch")

        ge_rep: dict[str, object] = {"schema": 1, "item": "Q25be", "accepted": True}
        with patch.object(graded_lowering_erasure, "qualify_graded_lowering_erasure", return_value=ge_rep) as mock_ge:
            code, out, err = _invoke(["check-graded-erasure", "--ccomp", str(fake_ccomp), "--no-rocq"])
            ensure(code == 0 and not err, f"check-graded-erasure dispatch failed: {err}")
            ensure(
                mock_ge.call_args.args == (ROOT,)
                and mock_ge.call_args.kwargs == {"ccomp_path": fake_ccomp, "replay_rocq": False},
                f"unexpected check-graded-erasure call: {mock_ge.call_args}",
            )
            ensure(json.loads(out) == ge_rep, "check-graded-erasure stdout mismatch")

        gc_rep: dict[str, object] = {"unit": "graded_core_closure", "module": "GradedCoreClosure"}
        with patch.object(graded_core_closure, "qualify_graded_core_closure", return_value=gc_rep) as mock_gc:
            code, out, err = _invoke(["check-graded-core", "--no-rocq"])
            ensure(code == 0 and not err, f"check-graded-core dispatch failed: {err}")
            ensure(
                mock_gc.call_args.args == (ROOT,)
                and mock_gc.call_args.kwargs == {"replay_rocq": False},
                f"unexpected check-graded-core call: {mock_gc.call_args}",
            )
            ensure(json.loads(out) == gc_rep, "check-graded-core stdout mismatch")
            code_ft, _, err_ft = _invoke(["check-graded-core", "--no-rocq", "--full-tree"])
            ensure(code_ft == 0 and not err_ft, f"check-graded-core --full-tree dispatch failed: {err_ft}")
            ensure(
                mock_gc.call_args.args == (ROOT,)
                and mock_gc.call_args.kwargs == {"replay_rocq": False, "full_tree": True},
                f"unexpected check-graded-core --full-tree call: {mock_gc.call_args}",
            )
            shadow_dir = temp_dir / "rocq-shadow"
            code_sh, _, err_sh = _invoke(["check-graded-core", "--no-rocq", "--shadow-audit", str(shadow_dir)])
            ensure(code_sh == 0 and not err_sh, f"check-graded-core --shadow-audit dispatch failed: {err_sh}")
            ensure(
                mock_gc.call_args.args == (ROOT,)
                and mock_gc.call_args.kwargs == {
                    "replay_rocq": False,
                    "full_tree": False,
                    "shadow_audit": shadow_dir,
                },
                f"unexpected check-graded-core --shadow-audit call: {mock_gc.call_args}",
            )

        hyg_rep: dict[str, object] = {"schema": 1, "item": "Q25cy", "accepted": True}
        with patch.object(meta_construction, "qualify_hygienic_construction", return_value=hyg_rep) as mock_hyg:
            code, out, err = _invoke(["check-hygiene", "--no-rocq"])
            ensure(code == 0 and not err, f"check-hygiene dispatch failed: {err}")
            ensure(
                mock_hyg.call_args.args == (ROOT,)
                and mock_hyg.call_args.kwargs == {"replay_rocq": False},
                f"unexpected check-hygiene call: {mock_hyg.call_args}",
            )
            ensure(json.loads(out) == hyg_rep, "check-hygiene stdout mismatch")

        dc_rep: dict[str, object] = {"schema": 1, "item": "Q25cx", "accepted": True}
        with patch.object(meta_construction, "qualify_codec_derivation", return_value=dc_rep) as mock_dc:
            code, out, err = _invoke(["derive-codec", "--qualify", "--ccomp", str(fake_ccomp), "--no-rocq"])
            ensure(code == 0 and not err, f"derive-codec --qualify dispatch failed: {err}")
            ensure(
                mock_dc.call_args.args == (ROOT,)
                and mock_dc.call_args.kwargs == {"ccomp_path": fake_ccomp, "replay_rocq": False},
                f"unexpected derive-codec --qualify call: {mock_dc.call_args}",
            )
            ensure(json.loads(out) == dc_rep, "derive-codec --qualify stdout mismatch")

        ds_rep: dict[str, object] = {"qualified": True}
        with patch.object(diagnostic_session, "qualify_diagnostic_session", return_value=ds_rep) as mock_ds:
            code, out, err = _invoke(["diagnose-session", "--qualify", "--no-replay"])
            ensure(code == 0 and not err, f"diagnose-session --qualify dispatch failed: {err}")
            ensure(
                mock_ds.call_args.args == (ROOT,)
                and mock_ds.call_args.kwargs == {"replay_rocq": False},
                f"unexpected diagnose-session --qualify call: {mock_ds.call_args}",
            )
            ensure(json.loads(out) == ds_rep, "diagnose-session --qualify stdout mismatch")

        pt_rep: dict[str, object] = {"schema": 1, "item": "Q25cg", "accepted": True}
        with patch.object(proof_transfer_trial, "run_proof_transfer_trial", return_value=pt_rep) as mock_pt:
            code, out, err = _invoke(["run-proof-transfer-trial", "--no-rocq"])
            ensure(code == 0 and not err, f"run-proof-transfer-trial dispatch failed: {err}")
            ensure(
                mock_pt.call_args.args == (ROOT,)
                and mock_pt.call_args.kwargs == {"replay_rocq": False},
                f"unexpected run-proof-transfer-trial call: {mock_pt.call_args}",
            )
            ensure(json.loads(out) == pt_rep, "run-proof-transfer-trial stdout mismatch")

        ec_rep: dict[str, object] = {"schema": 1, "items": ["Q25bg", "Q25bi", "Q25bl"], "accepted": True}
        with patch.object(extension_clients, "qualify_extension_clients", return_value=ec_rep) as mock_ec:
            code, out, err = _invoke(["check-extension-clients", "--ccomp", str(fake_ccomp), "--no-rocq"])
            ensure(code == 0 and not err, f"check-extension-clients dispatch failed: {err}")
            ensure(
                mock_ec.call_args.args == (ROOT,)
                and mock_ec.call_args.kwargs == {"ccomp_path": fake_ccomp, "replay_rocq": False},
                f"unexpected check-extension-clients call: {mock_ec.call_args}",
            )
            ensure(json.loads(out) == ec_rep, "check-extension-clients stdout mismatch")

        qt_rep: dict[str, object] = {"accepted": True, "required_class": "R4"}
        with patch.object(quotient_transfer, "check_quotient_surface", return_value=qt_rep) as mock_qt:
            code, out, err = _invoke(["check-quotient", "--source", str(src_path), "--no-rocq"])
            ensure(code == 0 and not err, f"check-quotient --source dispatch failed: {err}")
            ensure(
                mock_qt.call_args.args == (ROOT, src_path.read_bytes())
                and mock_qt.call_args.kwargs == {"replay_rocq": False},
                f"unexpected check-quotient --source call: {mock_qt.call_args}",
            )
            ensure(json.loads(out) == qt_rep, "check-quotient --source stdout mismatch")

        rc_dir = temp_dir / "rel_closure"
        rc_rep: dict[str, object] = {"schema": 1, "item": "Q25bc", "accepted_locally": True}
        with patch.object(release_closure, "qualify_release_closure", return_value=rc_rep) as mock_rc:
            code, out, err = _invoke(["qualify-release-closure", "--output", str(rc_dir), "--no-rocq"])
            ensure(code == 0 and not err, f"qualify-release-closure dispatch failed: {err}")
            ensure(
                mock_rc.call_args.args == (ROOT,)
                and mock_rc.call_args.kwargs == {"output_dir": rc_dir, "replay_rocq": False},
                f"unexpected qualify-release-closure call: {mock_rc.call_args}",
            )
            ensure(json.loads(out) == rc_rep, "qualify-release-closure stdout mismatch")

        mr_rep: dict[str, object] = {"schema": 1, "item": "Q25bd", "accepted": False}
        with patch.object(maintenance_rehearsal, "rehearse_maintenance_cycle", return_value=mr_rep) as mock_mr:
            code, out, err = _invoke(["rehearse-maintenance", "--no-rocq"])
            ensure(code == 1 and not err, f"rejected rehearse-maintenance should exit 1, got {code}: {err}")
            ensure(
                mock_mr.call_args.args == (ROOT,)
                and mock_mr.call_args.kwargs == {"replay_rocq": False},
                f"unexpected rehearse-maintenance call: {mock_mr.call_args}",
            )
            ensure(json.loads(out) == mr_rep, "rehearse-maintenance stdout mismatch")

        handoff_out = temp_dir / "handoff.json"
        packet_receipt = temp_dir / "qualification.json"
        entry_report = temp_dir / "report.json"
        fake_sim = temp_dir / "sail_sim"
        fake_prof = temp_dir / "profile.json"
        vh_rep: dict[str, object] = {"schema": 1, "scope": "holdfast-freehold-handoff-v1"}
        vh_ver: dict[str, object] = {"schema": 1, "status": "matched"}
        with (
            patch.object(handoff, "build_handoff", return_value=vh_rep) as mock_vh_build,
            patch.object(handoff, "verify_handoff", return_value=vh_ver) as mock_vh_verify,
        ):
            code, out, err = _invoke([
                "freehold-handoff",
                "--output",
                str(handoff_out),
                "--verify",
                str(handoff_out),
                "--packet-receipt",
                str(packet_receipt),
                "--protected-entry-report",
                str(entry_report),
                "--ccomp",
                str(fake_ccomp),
                "--simulator",
                str(fake_sim),
                "--profile",
                str(fake_prof),
                "--live",
                "--no-rocq",
            ])
            ensure(code == 0 and not err, f"freehold-handoff dispatch failed: {err}")
            ensure(
                mock_vh_build.call_args.args == (ROOT,)
                and mock_vh_build.call_args.kwargs == {
                    "output_path": handoff_out,
                    "packet_receipt_path": packet_receipt,
                    "protected_entry_path": entry_report,
                    "ccomp_path": fake_ccomp,
                    "simulator_path": fake_sim,
                    "profile_path": fake_prof,
                    "run_live_checks": True,
                    "replay_rocq": False,
                },
                f"unexpected freehold-handoff build call: {mock_vh_build.call_args}",
            )
            ensure(
                mock_vh_verify.call_args.args == (ROOT, handoff_out),
                f"unexpected freehold-handoff verify call: {mock_vh_verify.call_args}",
            )
            ensure(json.loads(out) == vh_ver, "freehold-handoff stdout mismatch")
            mock_vh_build.reset_mock()
            mock_vh_verify.reset_mock()
            code, out, err = _invoke(["freehold-handoff", "--verify", str(handoff_out)])
            ensure(code == 0 and not err, f"freehold-handoff standalone verify failed: {err}")
            mock_vh_build.assert_not_called()
            mock_vh_verify.assert_called_once_with(ROOT, handoff_out)
            ensure(json.loads(out) == vh_ver, "freehold-handoff standalone verify stdout mismatch")

            export_dir = temp_dir / "handoff-bundle"
            mock_vh_verify.reset_mock()
            code, out, err = _invoke([
                "freehold-handoff", "--verify", str(handoff_out), "--export-bundle", str(export_dir),
            ])
            ensure(code == 0 and not err, f"freehold-handoff --export-bundle dispatch failed: {err}")
            mock_vh_verify.assert_called_once_with(
                ROOT, handoff_out, ccomp_path=None, export_bundle=export_dir,
            )
            ensure(json.loads(out) == vh_ver, "freehold-handoff --export-bundle stdout mismatch")

            bundle_dir = temp_dir / "existing-bundle"
            bundle_dir.mkdir()
            mock_vh_verify.reset_mock()
            code, out, err = _invoke([
                "freehold-handoff", "--verify", str(bundle_dir), "--ccomp", str(fake_ccomp),
            ])
            ensure(code == 0 and not err, f"freehold-handoff bundle --ccomp dispatch failed: {err}")
            mock_vh_verify.assert_called_once_with(
                ROOT, bundle_dir, ccomp_path=fake_ccomp, export_bundle=None,
            )
            ensure(json.loads(out) == vh_ver, "freehold-handoff bundle --ccomp stdout mismatch")

            code, out, err = _invoke(["freehold-handoff", "--export-bundle", str(export_dir)])
            ensure(code == 1 and not out and "--export-bundle requires --verify" in err, err)

            handoff_out.write_text("{}", encoding="utf-8")
            code, out, err = _invoke([
                "freehold-handoff", "--verify", str(handoff_out), "--ccomp", str(fake_ccomp),
            ])
            ensure(code == 1 and not out and "portable handoff bundle" in err, err)


def _qualify_copy_service_cli_end_to_end() -> None:
    ccomp_args = _ccomp_args()
    code, out, err = _invoke(["qualify-copy-service", "--no-rocq", *ccomp_args])
    ensure(code == 0 and not err, f"qualify-copy-service --no-rocq failed ({code}): {err}")
    payload = json.loads(out)
    ensure(payload.get("schema") == 1 and payload.get("item") == "Q25bb" and payload.get("accepted") is True,
           f"unexpected qualify-copy-service payload: {payload!r}")
    faults = cast("dict[str, dict[str, object]]", payload["fault_controls"])
    ensure(all(entry.get("caught") is True for entry in faults.values()), f"uncaught fault controls: {faults!r}")

    if ccomp_args:
        compcert = cast("dict[str, object]", cast("dict[str, object]", payload["frozen_c_client"])["compcert"])
        ensure(
            compcert.get("available") is True
            and compcert.get("exit_code") == 0
            and cast("int", compcert.get("assembly_line_count", 0)) > 100,
            f"unexpected copy-service CompCert report: {compcert!r}",
        )


def _check_two_phase_and_release_effects_cli_end_to_end() -> None:
    ccomp_args = _ccomp_args()
    code, out, err = _invoke(["check-two-phase-lowering", "--no-rocq", *ccomp_args])
    ensure(code == 0 and not err, f"check-two-phase-lowering --no-rocq failed ({code}): {err}")
    tp_payload = json.loads(out)
    ensure(tp_payload.get("schema") == 1 and tp_payload.get("item") == "Q25cd" and tp_payload.get("accepted") is True,
           f"unexpected check-two-phase-lowering payload: {tp_payload!r}")
    ensure(len(cast("list[object]", tp_payload["two_phase_calls"])) >= 7, "expected >=7 two_phase_calls")
    ensure(len(cast("list[object]", tp_payload["negative_controls"])) == 4, "expected 4 negative controls")

    if ccomp_args:
        csail = cast("dict[str, object]", cast("dict[str, object]", tp_payload["execution"])["compcert_sail"])
        ensure(
            csail.get("available") is True
            and csail.get("exit_code") == 0
            and cast("int", csail.get("assembly_line_count", 0)) > 50,
            f"unexpected two-phase CompCert report: {csail!r}",
        )

    code_re, out_re, err_re = _invoke(["check-release-effects", "--no-rocq"])
    ensure(code_re == 1 and not err_re, f"skipped release effect replay received verdict {code_re}: {err_re}")
    re_payload = json.loads(out_re)
    ensure(re_payload.get("schema") == 1 and re_payload.get("item") == "Q25ey" and re_payload.get("accepted") is False,
           f"unexpected check-release-effects payload: {re_payload!r}")
    ensure(re_payload["copy_service"]["call_witness"]["rocq_replayed"] is False, "skipped witness claimed replay")
    sync_corr = cast("dict[str, object]", re_payload["standalone_sync_correspondence"])
    ensure(sync_corr.get("lowering_scope") == "standalone-sync-c11", f"unexpected sync correspondence: {sync_corr!r}")


def _emit_sync_dwarf_and_inspect_lowering_cli_end_to_end() -> None:
    first_slice_hf = ROOT / "examples" / "first_slice.hf"
    copy_service_hf = ROOT / "examples" / "copy_service.hf"
    ccomp_args = _ccomp_args()
    with tempfile.TemporaryDirectory(prefix="holdfast-vos-dwarf-insp-") as temporary:
        temp_dir = Path(temporary)
        dwarf_dir = temp_dir / "sync_dwarf"
        code, out, err = _invoke(["emit-sync-dwarf", str(first_slice_hf), "--output", str(dwarf_dir), *ccomp_args])
        ensure(code == 0 and not err, f"emit-sync-dwarf failed ({code}): {err}")
        dw_payload = json.loads(out)
        ensure(
            dw_payload.get("schema") == sync_dwarf.MANIFEST_SCHEMA
            and dw_payload.get("language_code") == 0x8048
            and Path(cast("str", dw_payload["sidecar_path"])).is_file()
            and Path(cast("str", dw_payload["manifest_path"])).is_file(),
            f"unexpected emit-sync-dwarf payload: {dw_payload!r}",
        )
        verified = cast("dict[str, object]", dw_payload["verified"])
        ensure(verified.get("readelf_verified") is True, f"readelf did not verify sync DWARF: {verified!r}")

        snap_file = temp_dir / "first_slice.lowering.json"
        code_exp, out_exp, err_exp = _invoke([
            "inspect-lowering",
            str(first_slice_hf),
            "--output",
            str(snap_file),
        ])
        ensure(code_exp == 0 and not err_exp, f"inspect-lowering export failed ({code_exp}): {err_exp}")
        exp_payload = json.loads(out_exp)
        ensure(
            exp_payload.get("schema") == 2
            and exp_payload.get("view") == "lowering"
            and exp_payload.get("status") == "checked"
            and snap_file.is_file(),
            f"unexpected inspect-lowering export payload: {exp_payload!r}",
        )

        # Inline JSON query
        code_q1, out_q1, err_q1 = _invoke([
            "inspect-lowering",
            str(first_slice_hf),
            "--query-json",
            '{"operation":"lowering-receipt"}',
        ])
        ensure(code_q1 == 0 and not err_q1, f"inspect-lowering inline query failed ({code_q1}): {err_q1}")
        q1_payload = json.loads(out_q1)
        ensure(q1_payload.get("status") == "checked" and q1_payload.get("total") == 1, f"bad q1: {q1_payload!r}")

        # File-based JSON query
        query_file = temp_dir / "query_ops.json"
        query_file.write_text('{"operation": "operation-receipts"}', encoding="utf-8")
        code_q2, out_q2, err_q2 = _invoke([
            "inspect-lowering",
            str(first_slice_hf),
            "--query-json",
            str(query_file),
        ])
        ensure(code_q2 == 0 and not err_q2, f"inspect-lowering file query failed ({code_q2}): {err_q2}")
        q2_payload = json.loads(out_q2)
        ensure(q2_payload.get("status") == "checked" and cast("int", q2_payload.get("total", 0)) >= 1,
               f"bad q2: {q2_payload!r}")

        # Unsupported operation returns structured refusal
        code_bad, out_bad, err_bad = _invoke([
            "inspect-lowering",
            str(first_slice_hf),
            "--query-json",
            '{"operation":"nonexistent-op"}',
        ])
        ensure(code_bad == 0 and not err_bad, f"inspect-lowering refusal query exited {code_bad}: {err_bad}")
        bad_payload = json.loads(out_bad)
        ensure(bad_payload.get("status") == "refused" and bad_payload.get("code") == "unsupported-operation",
               f"expected unsupported-operation refusal: {bad_payload!r}")

        if ccomp_args:
            dw_ccomp = cast("dict[str, object]", dw_payload["ccomp"])
            ensure(dw_ccomp.get("available") is True and dw_ccomp.get("exit_code") == 0,
                   f"unexpected emit-sync-dwarf ccomp block: {dw_ccomp!r}")

            for label, target_hf in (("first_slice", first_slice_hf), ("copy_service", copy_service_hf)):
                out_c = temp_dir / f"{label}.c"
                out_rec = temp_dir / f"{label}_receipt.json"
                code_ls, out_ls, err_ls = _invoke([
                    "lower-sync",
                    str(target_hf),
                    "--output",
                    str(out_c),
                    "--receipt",
                    str(out_rec),
                    *ccomp_args,
                ])
                ensure(code_ls == 0 and not err_ls, f"lower-sync --ccomp failed on {label} ({code_ls}): {err_ls}")
                ls_payload = json.loads(out_ls)
                cc_compile = cast("dict[str, object]", ls_payload["compcert_compile"])
                ensure(cc_compile.get("exit_code") == 0, f"lower-sync --ccomp bad exit on {label}: {cc_compile!r}")


def _phase2_lowering_and_graded_cli_end_to_end() -> None:
    ccomp_args = _ccomp_args()

    code_fe, out_fe, err_fe = _invoke(["check-frontend-correspondence", "--no-rocq", *ccomp_args])
    ensure(code_fe == 0 and not err_fe, f"check-frontend-correspondence failed ({code_fe}): {err_fe}")
    fe_payload = json.loads(out_fe)
    ensure(fe_payload.get("item") == "Q25at" and fe_payload.get("accepted") is True, f"bad fe: {fe_payload!r}")

    code_ll, out_ll, err_ll = _invoke(["check-lending-loops", "--no-rocq", *ccomp_args])
    ensure(code_ll == 0 and not err_ll, f"check-lending-loops failed ({code_ll}): {err_ll}")
    ll_payload = json.loads(out_ll)
    ensure(ll_payload.get("item") == "Q25fa" and ll_payload.get("accepted") is True, f"bad ll: {ll_payload!r}")

    code_ge, out_ge, err_ge = _invoke(["check-graded-erasure", "--no-rocq", *ccomp_args])
    ensure(code_ge == 0 and not err_ge, f"check-graded-erasure failed ({code_ge}): {err_ge}")
    ge_payload = json.loads(out_ge)
    ensure(ge_payload.get("item") == "Q25be" and ge_payload.get("accepted") is True, f"bad ge: {ge_payload!r}")

    code_gc, out_gc, err_gc = _invoke(["check-graded-core", "--no-rocq"])
    ensure(code_gc == 0 and not err_gc, f"check-graded-core failed ({code_gc}): {err_gc}")
    gc_payload = json.loads(out_gc)
    ensure(
        gc_payload.get("unit") == "graded_core_closure" and gc_payload.get("module") == "GradedCoreClosure",
        f"bad gc: {gc_payload!r}",
    )


def _phase2_meta_and_extensions_cli_end_to_end() -> None:
    ccomp_args = _ccomp_args()

    code_hyg, out_hyg, err_hyg = _invoke(["check-hygiene", "--no-rocq"])
    ensure(code_hyg == 0 and not err_hyg, f"check-hygiene failed ({code_hyg}): {err_hyg}")
    hyg_payload = json.loads(out_hyg)
    ensure(hyg_payload.get("item") == "Q25cy" and hyg_payload.get("accepted") is True, f"bad hyg: {hyg_payload!r}")

    code_pt, out_pt, err_pt = _invoke(["run-proof-transfer-trial", "--no-rocq"])
    ensure(code_pt == 0 and not err_pt, f"run-proof-transfer-trial failed ({code_pt}): {err_pt}")
    pt_payload = json.loads(out_pt)
    pt_lock = cast("dict[str, object]", pt_payload.get("lock_audit", {}))
    ensure(
        pt_payload.get("trial") == "Q25cg" and pt_lock.get("minimal_cic_closure_clean") is True,
        f"bad pt: {pt_payload!r}",
    )

    code_ec, out_ec, err_ec = _invoke(["check-extension-clients", "--no-rocq", *ccomp_args])
    ensure(code_ec == 0 and not err_ec, f"check-extension-clients failed ({code_ec}): {err_ec}")
    ec_payload = json.loads(out_ec)
    ensure(ec_payload.get("accepted") is True and ec_payload.get("items") == ["Q25bg", "Q25bi", "Q25bl"], f"bad ec: {ec_payload!r}")


def _phase2_release_and_handoff_cli_end_to_end() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-vos-phase2-cli-") as temporary:
        temp_dir = Path(temporary)
        closure_dir = temp_dir / "release-closure"
        code_rc, out_rc, err_rc = _invoke([
            "qualify-release-closure",
            "--no-rocq",
            "--output",
            str(closure_dir),
        ])
        ensure(code_rc == 0 and not err_rc, f"qualify-release-closure failed ({code_rc}): {err_rc}")
        rc_payload = json.loads(out_rc)
        ensure(
            rc_payload.get("item") == "Q25bc"
            and rc_payload.get("accepted_locally") is True
            and rc_payload.get("package_claim_replay") is False
            and rc_payload["guarantee_endpoints"]["source-language-and-proofs"]["endpoint"] == "diagnostic-only"
            and (closure_dir / "manifest.json").is_file(),
            f"bad rc: {rc_payload!r}",
        )

        code_mr, out_mr, err_mr = _invoke(["rehearse-maintenance", "--no-rocq"])
        ensure(code_mr == 0 and not err_mr, f"rehearse-maintenance failed ({code_mr}): {err_mr}")
        mr_payload = json.loads(out_mr)
        ensure(mr_payload.get("item") == "Q25bd" and mr_payload.get("accepted") is True, f"bad mr: {mr_payload!r}")

        handoff_file = temp_dir / "handoff.json"
        code_vh, out_vh, err_vh = _invoke([
            "freehold-handoff",
            "--output",
            str(handoff_file),
            "--verify",
            str(handoff_file),
        ])
        ensure(code_vh == 0 and not err_vh, f"freehold-handoff failed ({code_vh}): {err_vh}")
        vh_payload = json.loads(out_vh)
        ensure(
            vh_payload.get("status") == "matched"
            and vh_payload.get("production_admission") is False
            and vh_payload.get("artifact_accepted") is False
            and vh_payload.get("full_machine_refinement_closed") is False,
            f"bad vh: {vh_payload!r}",
        )

        tampered = json.loads(handoff_file.read_text(encoding="utf-8"))
        tampered["production_admission"] = True
        handoff_file.write_text(json.dumps(tampered, indent=2) + "\n", encoding="utf-8")
        code_bad_vh, _, err_bad_vh = _invoke(["freehold-handoff", "--verify", str(handoff_file)])
        ensure(
            code_bad_vh == 1 and "FAIL holdfast-parser" in err_bad_vh,
            f"tampered handoff should fail with exit 1, got {code_bad_vh}: {err_bad_vh}",
        )


def cases() -> list[Case]:
    return [
        Case(
            "holdfast-parser FreeHold readiness subcommands help and dispatch",
            _help_and_dispatch_controls,
        ),
        Case(
            "holdfast-parser qualify-copy-service end-to-end (--no-rocq and optional ccomp)",
            _qualify_copy_service_cli_end_to_end,
            lane="toolchain",
        ),
        Case(
            "holdfast-parser check-two-phase-lowering and check-release-effects end-to-end",
            _check_two_phase_and_release_effects_cli_end_to_end,
            lane="toolchain",
        ),
        Case(
            "holdfast-parser emit-sync-dwarf, inspect-lowering, and lower-sync --ccomp end-to-end",
            _emit_sync_dwarf_and_inspect_lowering_cli_end_to_end,
            lane="toolchain",
        ),
        Case(
            "holdfast-parser phase-2 lowering and graded readiness subcommands end-to-end",
            _phase2_lowering_and_graded_cli_end_to_end,
            lane="toolchain",
        ),
        Case(
            "holdfast-parser phase-2 meta and extension readiness subcommands end-to-end",
            _phase2_meta_and_extensions_cli_end_to_end,
            lane="toolchain",
        ),
        Case(
            "holdfast-parser phase-2 release and handoff readiness subcommands end-to-end",
            _phase2_release_and_handoff_cli_end_to_end,
            lane="toolchain",
        ),
    ]
