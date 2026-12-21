# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for provenance-tagged verification statements and diff regression gates."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import kernel_verdict, minicic_checker
from toolchain import verification_statement as vs
from toolchain.cli import holdfast_parser as cli
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest


def _provenance_tags_and_digest_binding() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        spec_bytes = json.dumps({"module": "Demo", "spec_closure_sha256": "abc123"}).encode("utf-8")
        spec_path = work / "spec.json"
        spec_path.write_bytes(spec_bytes)
        spec_sha = sha256_bytes(spec_bytes)

        ob_bytes = json.dumps({"summary": {"total": 2, "unproven": 0}}).encode("utf-8")
        ob_path = work / "obligations.json"
        ob_path.write_bytes(ob_bytes)

        notes_path = work / "notes.txt"
        notes_path.write_text("Reviewed on local workstation.", encoding="utf-8")

        receipt_path = work / "receipt.json"
        receipt_path.write_text(
            json.dumps({
                "accepted": True,
                "module": "Demo",
                "claim": "production-qualified",
                "assumptions": [],
                "tainted": False,
                "dual_kernel": {"rocqchk_ok": True, "minicic_ok": True, "agreed": True},
                "spec_closure_sha256": spec_sha,
            }),
            encoding="utf-8",
        )

        stmt = vs.render_statement(
            receipt_path,
            spec_closure_path=spec_path,
            obligations_path=ob_path,
            unbound_notes_path=notes_path,
        )
        prov = cast("dict[str, str]", stmt["field_provenance"])
        ensure(prov["claim"] == "receipt" and prov["dual_kernel"] == "receipt", f"wrong receipt prov: {prov}")
        ensure(prov["spec_closure"] == "sidecar-bound", f"bound spec closure mislabeled: {prov}")
        ensure(prov["obligations_summary"] == "sidecar-unbound", f"unbound obligations mislabeled: {prov}")
        ensure(prov["unbound_notes"] == "sidecar-unbound", f"unbound notes mislabeled: {prov}")

        md = vs.format_markdown(stmt)
        ensure("[sidecar-bound]" in md and "[sidecar-unbound][UNBOUND]" in md, f"bad markdown provenance: {md}")

        # Digest mismatch on bound sidecar MUST fail closed
        spec_path.write_bytes(b'{"module":"Demo","tampered":true}')
        with raises(ValueError, msg="bound sidecar digest mismatch did not fail closed"):
            vs.render_statement(receipt_path, spec_closure_path=spec_path)


def _tainted_passive_and_diff_regressions() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        clean_receipt = work / "clean.json"
        clean_receipt.write_text(
            json.dumps({
                "accepted": True,
                "module": "Demo",
                "claim": "production-qualified",
                "assumptions": [],
                "tainted": False,
                "dual_kernel": {"rocqchk_ok": True, "minicic_ok": True, "agreed": True},
            }),
            encoding="utf-8",
        )
        tainted_receipt = work / "tainted.json"
        tainted_receipt.write_text(
            json.dumps({
                "accepted": True,
                "module": "Demo",
                "claim": "production-qualified",
                "assumptions": ["host-clock"],
                "tainted": True,
                "taint_reasons": ["unsandboxed_elaboration"],
                "dual_kernel": {"rocqchk_ok": True, "minicic_ok": False, "agreed": False},
            }),
            encoding="utf-8",
        )

        with raises(ValueError, msg="tainted receipt rendered without --passive"):
            vs.render_statement(tainted_receipt)

        base_stmt = vs.render_statement(clean_receipt)
        head_stmt = vs.render_statement(tainted_receipt, passive=True)
        md_tainted = vs.format_markdown(head_stmt)
        ensure("[TAINTED]" in md_tainted and "unsandboxed_elaboration" in md_tainted,
               f"missing [TAINTED] banner: {md_tainted}")

        base_json = work / "base_stmt.json"
        head_json = work / "head_stmt.json"
        base_json.write_text(json.dumps(base_stmt), encoding="utf-8")
        head_json.write_text(json.dumps(head_stmt), encoding="utf-8")

        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(["statement", "--diff", "--base", str(base_json), "--head", str(head_json), "--no-regressions"])
        ensure(code == 1, f"expected exit 1 on regression diff, got {code}")
        diff = json.loads(buf.getvalue())
        regressions = cast("list[str]", diff["regressions"])
        ensure(
            diff["has_regressions"] is True
            and "statement became tainted" in regressions
            and "dual-kernel agreement lost" in regressions,
            f"missing regression entries: {diff}",
        )

        # Provenance downgrade (receipt -> sidecar-unbound) also triggers regression
        sidecar = work / "replay.json"
        sidecar.write_text(json.dumps(base_stmt["dual_kernel"]), encoding="utf-8")
        downgraded_head = vs.render_statement(clean_receipt, dual_kernel_path=sidecar)
        prov_diff = vs.diff_statements(base_stmt, downgraded_head)
        prov_regressions = cast("list[str]", prov_diff["regressions"])
        ensure(
            prov_diff["has_regressions"] is True
            and any("provenance downgraded for dual_kernel" in r for r in prov_regressions),
            f"provenance downgrade not flagged: {prov_diff}",
        )

        # Equal statements pass --no-regressions with exit 0
        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(["statement", "--diff", "--base", str(base_json), "--head", str(base_json), "--no-regressions"])
        ensure(code == 0, f"identical statement diff failed: {buf.getvalue()}")


def _replay(source: Path, sidecar: Path, *, success: bool) -> dict[str, object]:
    buf = StringIO()
    with redirect_stdout(buf):
        code = cli.main(["check-minicic", str(source), "--dual"])
    ensure(code == (0 if success else 1), f"unexpected replay exit {code}: {buf.getvalue()}")
    sidecar.write_bytes(buf.getvalue().encode())
    return cast("dict[str, object]", json.loads(buf.getvalue()))


def _replay_statement_round_trip() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "Demo.v"
        sidecar = Path(tmp) / "dual.json"
        receipt = Path(tmp) / "receipt.json"
        source.write_bytes(b"Definition value : Type := Prop.\r\n")
        with patch.object(kernel_verdict, "_replay_rocq", return_value={"rocq": "1" * 64, "rocqchk": "2" * 64}):
            raw = _replay(source, sidecar, success=True)
        digest = sha256_bytes(sidecar.read_bytes())
        receipt.write_text(json.dumps({"accepted": True, "dual_kernel_sha256": digest}), encoding="utf-8")
        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(["statement", "--receipt", str(receipt), "--dual-kernel", str(sidecar)])
        ensure(code == 0, "raw replay sidecar refused")
        stmt = json.loads(buf.getvalue())
        ensure(stmt["dual_kernel"] == raw and raw["agreed"] is True, "replay was lost on render")
        ensure(stmt["field_provenance"]["dual_kernel"] == "sidecar-bound", "replay binding lost")
        ensure(str(raw["digest_sha256"]) in vs.format_markdown(stmt), "closure missing in Markdown")

        receipt.write_text("{}", encoding="utf-8")
        for failure, status in ((RuntimeError("compilation failed"), "failed"), (TimeoutError(), "exhausted")):
            with patch.object(kernel_verdict, "_replay_rocq", side_effect=failure):
                failed = _replay(source, sidecar, success=False)
            ensure(failed["rocq_status"] == status and failed["minicic_ok"] is True
                   and failed["agreed"] is False and failed["digest_sha256"] == raw["digest_sha256"],
                   "Rocq failure erased the independent verdict")
            head = vs.render_statement(receipt, dual_kernel_path=sidecar)
            diff = vs.diff_statements(stmt, head)
            ensure("dual-kernel agreement lost" in cast("list[str]", diff["regressions"]), "lost replay accepted")

        with patch.object(kernel_verdict, "_replay_rocq") as replay:
            for program, reason in ((b"Definition bad : Prop := Prop.", "rejected"),
                                    (b"Definition bad : SProp := Prop.", "unsupported")):
                source.write_bytes(program)
                refusal = _replay(source, sidecar, success=False)
                ensure(refusal["minicic_status"] == reason and refusal["rocq_status"] == "not_run"
                       and refusal["source_sha256"] == {"Demo": sha256_bytes(program)}, "wrong refusal evidence")
            source.write_bytes(b"Definition value : Type := Prop.")
            with patch.object(minicic_checker, "convertible", side_effect=minicic_checker.ExhaustedError("fuel")):
                exhausted = _replay(source, sidecar, success=False)
            ensure(exhausted["minicic_status"] == "exhausted", "fuel exhaustion treated as type refusal")
            replay.assert_not_called()

        for changes in (
            {"minicic_ok": "false"}, {"agreed": False}, {"rocq_verified": 1}, {"accepted": False},
            {"rocq_status": "not_run"}, {"assumptions": ["unexpected"]}, {"source_sha256": {"Demo": "0" * 64}},
            {"digest_sha256": "1" * 64}, {"checked_units": ["Demo", "Demo"]}, {"checker_sha256": {}},
        ):
            sidecar.write_text(json.dumps({**raw, **changes}), encoding="utf-8")
            with raises(ValueError, msg=f"accepted bad replay: {changes}"):
                vs.render_statement(receipt, dual_kernel_path=sidecar)


def _invalid_summaries() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        receipt = Path(tmp) / "receipt.json"
        receipt.write_text("{}", encoding="utf-8")
        valid = vs.render_statement(receipt)
        with raises(ValueError, msg="stale statement digest accepted"):
            vs.diff_statements(valid, {**valid, "dual_kernel": {"minicic_ok": True, "rocqchk_ok": True}})
        for bad in (None, {}, {"agreed": True}, {"minicic_ok": True, "rocqchk_ok": "false"},
                    {"minicic_ok": True, "rocqchk_ok": False, "agreed": True},
                    {"minicic_ok": True, "rocqchk_ok": True, "rocq_ok": False}):
            receipt.write_text(json.dumps({"dual_kernel": bad}), encoding="utf-8")
            with raises((ValueError, TypeError), msg="malformed receipt accepted"):
                vs.render_statement(receipt)
            core = {k: v for k, v in valid.items() if k != "statement_sha256"}
            core["dual_kernel"] = bad
            signed = {**core, "statement_sha256": json_digest(core)}
            with raises((ValueError, TypeError), msg="malformed base accepted"):
                vs.diff_statements(signed, valid)
            with raises((ValueError, TypeError), msg="malformed head accepted"):
                vs.diff_statements(valid, signed)
        receipt.write_text('{"dual_kernel":{"rocqchk_ok":false,"rocqchk_ok":true,"minicic_ok":true}}', encoding="utf-8")
        with raises(ValueError, msg="duplicate verdict keys accepted"):
            vs.render_statement(receipt)


def cases() -> list[Case]:
    return [
        Case("statement provenance tags and bound-sidecar digest checks", _provenance_tags_and_digest_binding),
        Case("statement passive taint banner and diff regressions", _tainted_passive_and_diff_regressions),
        Case("raw dual replay to verification statement preserves outcomes and identities", _replay_statement_round_trip),
        Case("malformed dual results refuse rendering and comparison", _invalid_summaries),
    ]
