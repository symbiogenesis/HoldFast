# SPDX-License-Identifier: Apache-2.0
"""CLI dispatch, publication, and end-to-end qualification controls for Q25aw, Q25ay, and Q25az."""

from __future__ import annotations

import json
import sys
import tempfile
import types
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import runtime_ownership, runtime_primitives
from toolchain.cli import holdfast_parser as cli

INDEPENDENT_CASES = True
ROOT = TOOLS.parent

_SYNC_SMOKE_SOURCE = b"""module SyncCliSmoke;

public u32 ClampAdd(u32 a, u32 b)
    requires a <= 1000 && b <= 1000
{
    let sum = a + b;
    if (sum > 100) {
        return 100;
    }
    return sum;
}
"""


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
        ("check-primitives", ("--no-rocq", "--output")),
        ("check-ownership", ("--no-rocq", "--output")),
        ("lower-sync", ("source", "--output", "--receipt", "--ccomp")),
    ):
        code, out, err = _invoke([subcommand, "--help"])
        ensure(code == 0 and not err, f"{subcommand} --help failed ({code}): {err}")
        for token in expected_tokens:
            ensure(token in out, f"{subcommand} --help missing {token!r}: {out}")

    with tempfile.TemporaryDirectory(prefix="holdfast-sync-cli-dispatch-") as temporary:
        temp_dir = Path(temporary)
        prim_out = temp_dir / "primitives.json"
        own_out = temp_dir / "ownership.json"
        sync_src = temp_dir / "smoke.hf"
        sync_c = temp_dir / "smoke.c"
        sync_receipt = temp_dir / "smoke_receipt.json"
        sync_ccomp = temp_dir / "ccomp"
        sync_src.write_bytes(_SYNC_SMOKE_SOURCE)

        prim_report: dict[str, object] = {
            "schema": 1,
            "item": "Q25aw",
            "accepted": True,
            "rocq_verified": False,
        }
        with patch.object(runtime_primitives, "qualify_primitives", return_value=prim_report) as mock_prim:
            code, out, err = _invoke(["check-primitives", "--no-rocq", "--output", str(prim_out)])
            ensure(code == 0 and not err, f"check-primitives dispatch failed: {err}")
            ensure(mock_prim.call_args.args == (ROOT,) and mock_prim.call_args.kwargs == {"verify_rocq": False},
                   f"unexpected check-primitives call: {mock_prim.call_args}")
            ensure(json.loads(out) == prim_report, "check-primitives stdout changed")
            ensure(json.loads(prim_out.read_text(encoding="utf-8")) == prim_report,
                   "check-primitives --output did not write exact JSON report")

        existing = prim_out.read_bytes()
        with patch.object(runtime_primitives, "qualify_primitives", side_effect=RuntimeError("oracle refused")):
            code, out, err = _invoke(["check-primitives", "--no-rocq", "--output", str(prim_out)])
            ensure(code == 1 and not out and "oracle refused" in err, "check-primitives error not reported")
            ensure(prim_out.read_bytes() == existing, "failed check-primitives overwrote existing --output")

        missing_parent = temp_dir / "missing" / "out.json"
        with patch.object(runtime_primitives, "qualify_primitives", return_value=prim_report):
            code, out, err = _invoke(["check-primitives", "--no-rocq", "--output", str(missing_parent)])
            ensure(code == 1 and not out and "parent directory" in err and not missing_parent.parent.exists(),
                   "check-primitives created an undeclared parent directory")

        own_report: dict[str, object] = {
            "schema": 1,
            "item": "Q25ay",
            "accepted": True,
            "rocq_verified": False,
        }
        with patch.object(runtime_ownership, "qualify_ownership", return_value=own_report) as mock_own:
            code, out, err = _invoke(["check-ownership", "--no-rocq", "--output", str(own_out)])
            ensure(code == 0 and not err, f"check-ownership dispatch failed: {err}")
            ensure(mock_own.call_args.args == (ROOT,) and mock_own.call_args.kwargs == {"verify_rocq": False},
                   f"unexpected check-ownership call: {mock_own.call_args}")
            ensure(json.loads(out) == own_report, "check-ownership stdout changed")
            ensure(json.loads(own_out.read_text(encoding="utf-8")) == own_report,
                   "check-ownership --output did not write exact JSON report")

        rejected_own: dict[str, object] = {"schema": 1, "item": "Q25ay", "accepted": False}
        with patch.object(runtime_ownership, "qualify_ownership", return_value=rejected_own):
            code, out, err = _invoke(["check-ownership", "--no-rocq"])
            ensure(code == 1 and not err and json.loads(out) == rejected_own,
                   "rejected check-ownership report did not exit 1")

        captured_lower_calls: list[tuple[tuple[object, ...], dict[str, object]]] = []
        sync_report: dict[str, object] = {"schema": 1, "item": "Q25az", "accepted": True}

        def _fake_lower_file(
            root: Path,
            source_path: Path,
            *,
            output_c: Path | None = None,
            output_receipt: Path | None = None,
            ccomp_path: Path | None = None,
        ) -> dict[str, object]:
            captured_lower_calls.append(
                (
                    (root, source_path),
                    {"output_c": output_c, "output_receipt": output_receipt, "ccomp_path": ccomp_path},
                )
            )
            return sync_report

        fake_module = types.ModuleType("toolchain.sync_lowering")
        fake_module.__dict__["lower_file"] = _fake_lower_file
        with patch.dict(sys.modules, {"toolchain.sync_lowering": fake_module}):
            code, out, err = _invoke([
                "lower-sync",
                str(sync_src),
                "--output",
                str(sync_c),
                "--receipt",
                str(sync_receipt),
                "--ccomp",
                str(sync_ccomp),
            ])
        ensure(code == 0 and not err, f"lower-sync dispatch failed: {err}")
        ensure(json.loads(out) == sync_report, "lower-sync stdout changed")
        ensure(
            captured_lower_calls
            == [
                (
                    (ROOT, sync_src),
                    {"output_c": sync_c, "output_receipt": sync_receipt, "ccomp_path": sync_ccomp},
                )
            ],
            f"unexpected lower-sync arguments: {captured_lower_calls!r}",
        )


def _check_primitives_cli_end_to_end() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-primitives-cli-") as temporary:
        temp_dir = Path(temporary)
        no_rocq_out = temp_dir / "primitives-no-rocq.json"
        code, out, err = _invoke(["check-primitives", "--no-rocq", "--output", str(no_rocq_out)])
        ensure(code == 0 and not err, f"check-primitives --no-rocq failed ({code}): {err}")
        no_rocq_payload = json.loads(out)
        ensure(no_rocq_payload.get("accepted") is True, f"unexpected primitives payload: {no_rocq_payload!r}")
        ensure(no_rocq_payload.get("rocq_verified") is False, "expected rocq_verified=False with --no-rocq")
        ensure(no_rocq_payload.get("word_count_verified") is True, "WordCount verification failed")
        ensure(json.loads(no_rocq_out.read_text(encoding="utf-8")) == no_rocq_payload,
               "check-primitives --no-rocq --output mismatch")

        full_out = temp_dir / "primitives-full.json"
        code, out, err = _invoke(["check-primitives", "--output", str(full_out)])
        ensure(code == 0 and not err, f"check-primitives failed ({code}): {err}")
        full_payload = json.loads(out)
        ensure(full_payload.get("accepted") is True, f"full primitives check failed: {full_payload!r}")
        ensure(full_payload.get("rocq_verified") is True, "expected rocq_verified=True")
        ensure(full_payload.get("axioms") == [], f"unexpected axioms: {full_payload.get('axioms')!r}")
        ensure(json.loads(full_out.read_text(encoding="utf-8")) == full_payload,
               "check-primitives --output mismatch")


def _check_ownership_cli_end_to_end() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-ownership-cli-") as temporary:
        temp_dir = Path(temporary)
        no_rocq_out = temp_dir / "ownership-no-rocq.json"
        code, out, err = _invoke(["check-ownership", "--no-rocq", "--output", str(no_rocq_out)])
        ensure(code == 0 and not err, f"check-ownership --no-rocq failed ({code}): {err}")
        no_rocq_payload = json.loads(out)
        ensure(no_rocq_payload.get("accepted") is True, f"unexpected ownership payload: {no_rocq_payload!r}")
        ensure(no_rocq_payload.get("rocq_verified") is False, "expected rocq_verified=False with --no-rocq")
        ensure(json.loads(no_rocq_out.read_text(encoding="utf-8")) == no_rocq_payload,
               "check-ownership --no-rocq --output mismatch")

        full_out = temp_dir / "ownership-full.json"
        code, out, err = _invoke(["check-ownership", "--output", str(full_out)])
        ensure(code == 0 and not err, f"check-ownership failed ({code}): {err}")
        full_payload = json.loads(out)
        ensure(full_payload.get("accepted") is True, f"full ownership check failed: {full_payload!r}")
        ensure(full_payload.get("rocq_verified") is True, "expected rocq_verified=True")
        ensure(full_payload.get("axioms") == [], f"unexpected axioms: {full_payload.get('axioms')!r}")
        gate = full_payload.get("capacity_invariance_gate")
        ensure(isinstance(gate, dict) and gate.get("rocq_verified") is True,
               f"capacity invariance gate failed: {gate!r}")
        ensure(json.loads(full_out.read_text(encoding="utf-8")) == full_payload,
               "check-ownership --output mismatch")


def _lower_sync_cli_end_to_end() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-lower-sync-cli-") as temporary:
        temp_dir = Path(temporary)
        source = temp_dir / "sync_smoke.hf"
        out_c = temp_dir / "sync_smoke.c"
        out_receipt = temp_dir / "sync_smoke_receipt.json"
        source.write_bytes(_SYNC_SMOKE_SOURCE)

        code, out, err = _invoke([
            "lower-sync",
            str(source),
            "--output",
            str(out_c),
            "--receipt",
            str(out_receipt),
        ])
        ensure(code == 0 and not err, f"lower-sync failed ({code}): {err}")
        payload = json.loads(out)
        ensure(
            isinstance(payload, dict)
            and payload.get("schema") == 1
            and payload.get("module") == "SyncCliSmoke"
            and bool(payload.get("lowered_c_sha256"))
            and bool(payload.get("source_map_sha256")),
            f"lower-sync returned unexpected schema-1 receipt: {payload!r}",
        )
        ensure(out_c.is_file() and bool(out_c.read_text(encoding="utf-8").strip()),
               "lower-sync did not emit non-empty C11 output")
        ensure(out_receipt.is_file(), "lower-sync did not emit receipt JSON")
        receipt = json.loads(out_receipt.read_text(encoding="utf-8"))
        ensure(receipt == payload, f"lower-sync --receipt differs from stdout: {receipt!r}")


def cases() -> list[Case]:
    return [
        Case(
            "holdfast-parser check-primitives, check-ownership, and lower-sync help and dispatch",
            _help_and_dispatch_controls,
        ),
        Case(
            "holdfast-parser check-primitives end-to-end (--no-rocq and Rocq replay)",
            _check_primitives_cli_end_to_end,
            lane="toolchain",
        ),
        Case(
            "holdfast-parser check-ownership end-to-end (--no-rocq and Rocq replay)",
            _check_ownership_cli_end_to_end,
            lane="toolchain",
        ),
        Case(
            "holdfast-parser lower-sync end-to-end C11 and schema-1 receipt emission",
            _lower_sync_cli_end_to_end,
            lane="toolchain",
        ),
    ]
