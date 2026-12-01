# SPDX-License-Identifier: Apache-2.0
"""CLI dispatch and end-to-end qualification controls for VerifiedOS readiness subcommands."""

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
    lowering_inspection,
    release_effects,
    sync_dwarf,
    two_phase_lowering,
)
from toolchain.cli import holdfast_parser as cli

INDEPENDENT_CASES = True
ROOT = TOOLS.parent
VERIFIEDOS_CCOMP = Path("/root/build/lane-hf-q25ba-85b9462-20261127/ccomp-readonly/compiler/ccomp")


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
        ("check-release-effects", ("--no-rocq",)),
        ("emit-sync-dwarf", ("source", "--output", "--ccomp")),
        ("inspect-lowering", ("source", "--output", "--query-json")),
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

        snap_rep: dict[str, object] = {"schema": 1, "view": "lowering", "status": "checked"}
        with patch.object(lowering_inspection, "export_lowering_snapshot", return_value=snap_rep) as mock_insp:
            code, out, err = _invoke(["inspect-lowering", str(src_path), "--output", str(snap_out)])
            ensure(code == 0 and not err, f"inspect-lowering dispatch failed: {err}")
            ensure(
                mock_insp.call_args.args == (ROOT, src_path)
                and mock_insp.call_args.kwargs == {"output_path": snap_out},
                f"unexpected inspect-lowering call: {mock_insp.call_args}",
            )
            ensure(json.loads(out) == snap_rep, "inspect-lowering stdout mismatch")


def _qualify_copy_service_cli_end_to_end() -> None:
    code, out, err = _invoke(["qualify-copy-service", "--no-rocq"])
    ensure(code == 0 and not err, f"qualify-copy-service --no-rocq failed ({code}): {err}")
    payload = json.loads(out)
    ensure(payload.get("schema") == 1 and payload.get("item") == "Q25bb" and payload.get("accepted") is True,
           f"unexpected qualify-copy-service payload: {payload!r}")
    faults = cast("dict[str, dict[str, object]]", payload["fault_controls"])
    ensure(all(entry.get("caught") is True for entry in faults.values()), f"uncaught fault controls: {faults!r}")

    if VERIFIEDOS_CCOMP.is_file():
        code_cc, out_cc, err_cc = _invoke(["qualify-copy-service", "--no-rocq", "--ccomp", str(VERIFIEDOS_CCOMP)])
        ensure(code_cc == 0 and not err_cc, f"qualify-copy-service --ccomp failed ({code_cc}): {err_cc}")
        cc_payload = json.loads(out_cc)
        compcert = cast("dict[str, object]", cast("dict[str, object]", cc_payload["frozen_c_client"])["compcert"])
        ensure(
            compcert.get("available") is True
            and compcert.get("exit_code") == 0
            and cast("int", compcert.get("assembly_line_count", 0)) > 100,
            f"unexpected copy-service CompCert report: {compcert!r}",
        )


def _check_two_phase_and_release_effects_cli_end_to_end() -> None:
    code, out, err = _invoke(["check-two-phase-lowering", "--no-rocq"])
    ensure(code == 0 and not err, f"check-two-phase-lowering --no-rocq failed ({code}): {err}")
    tp_payload = json.loads(out)
    ensure(tp_payload.get("schema") == 1 and tp_payload.get("item") == "Q25cd" and tp_payload.get("accepted") is True,
           f"unexpected check-two-phase-lowering payload: {tp_payload!r}")
    ensure(len(cast("list[object]", tp_payload["two_phase_calls"])) >= 7, "expected >=7 two_phase_calls")
    ensure(len(cast("list[object]", tp_payload["negative_controls"])) == 4, "expected 4 negative controls")

    if VERIFIEDOS_CCOMP.is_file():
        code_cc, out_cc, err_cc = _invoke(["check-two-phase-lowering", "--no-rocq", "--ccomp", str(VERIFIEDOS_CCOMP)])
        ensure(code_cc == 0 and not err_cc, f"check-two-phase-lowering --ccomp failed ({code_cc}): {err_cc}")
        cc_payload = json.loads(out_cc)
        csail = cast("dict[str, object]", cast("dict[str, object]", cc_payload["execution"])["compcert_sail"])
        ensure(
            csail.get("available") is True
            and csail.get("exit_code") == 0
            and cast("int", csail.get("assembly_line_count", 0)) > 50,
            f"unexpected two-phase CompCert report: {csail!r}",
        )

    code_re, out_re, err_re = _invoke(["check-release-effects", "--no-rocq"])
    ensure(code_re == 0 and not err_re, f"check-release-effects --no-rocq failed ({code_re}): {err_re}")
    re_payload = json.loads(out_re)
    ensure(re_payload.get("schema") == 1 and re_payload.get("item") == "Q25ey" and re_payload.get("accepted") is True,
           f"unexpected check-release-effects payload: {re_payload!r}")
    sync_corr = cast("dict[str, object]", re_payload["standalone_sync_correspondence"])
    ensure(sync_corr.get("lowering_scope") == "standalone-sync-c11", f"unexpected sync correspondence: {sync_corr!r}")


def _emit_sync_dwarf_and_inspect_lowering_cli_end_to_end() -> None:
    first_slice_hf = ROOT / "examples" / "first_slice.hf"
    copy_service_hf = ROOT / "examples" / "copy_service.hf"
    with tempfile.TemporaryDirectory(prefix="holdfast-vos-dwarf-insp-") as temporary:
        temp_dir = Path(temporary)
        dwarf_dir = temp_dir / "sync_dwarf"
        code, out, err = _invoke(["emit-sync-dwarf", str(first_slice_hf), "--output", str(dwarf_dir)])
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
            exp_payload.get("schema") == 1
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

        if VERIFIEDOS_CCOMP.is_file():
            dwarf_cc_dir = temp_dir / "sync_dwarf_ccomp"
            code_dwcc, out_dwcc, err_dwcc = _invoke([
                "emit-sync-dwarf",
                str(first_slice_hf),
                "--output",
                str(dwarf_cc_dir),
                "--ccomp",
                str(VERIFIEDOS_CCOMP),
            ])
            ensure(code_dwcc == 0 and not err_dwcc, f"emit-sync-dwarf --ccomp failed ({code_dwcc}): {err_dwcc}")
            dwcc_payload = json.loads(out_dwcc)
            dw_ccomp = cast("dict[str, object]", dwcc_payload["ccomp"])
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
                    "--ccomp",
                    str(VERIFIEDOS_CCOMP),
                ])
                ensure(code_ls == 0 and not err_ls, f"lower-sync --ccomp failed on {label} ({code_ls}): {err_ls}")
                ls_payload = json.loads(out_ls)
                cc_compile = cast("dict[str, object]", ls_payload["compcert_compile"])
                ensure(cc_compile.get("exit_code") == 0, f"lower-sync --ccomp bad exit on {label}: {cc_compile!r}")


def cases() -> list[Case]:
    return [
        Case(
            "holdfast-parser VerifiedOS readiness subcommands help and dispatch",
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
    ]
