# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for provenance-tagged verification statements and diff regression gates."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast

from tests.harness import Case, ensure, raises
from toolchain import verification_statement as vs
from toolchain.cli import holdfast_parser as cli
from toolchain.hashing import sha256_bytes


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
        base_prov = cast("dict[str, str]", base_stmt["field_provenance"])
        downgraded_head = dict(base_stmt)
        downgraded_head["field_provenance"] = {**base_prov, "dual_kernel": "sidecar-unbound"}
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


def cases() -> list[Case]:
    return [
        Case("statement provenance tags and bound-sidecar digest checks", _provenance_tags_and_digest_binding),
        Case("statement passive taint banner and diff regressions", _tainted_passive_and_diff_regressions),
    ]
