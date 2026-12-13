# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for the per-declaration evidence ledger and monotonic CI ratchet."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast

from tests.harness import Case, ensure
from toolchain import obligations
from toolchain.cli import holdfast_parser as cli


def _ledger_tiers_and_ratchet() -> None:
    receipt_v1: dict[str, object] = {
        "claims": [
            {"module": "Demo", "declaration": "FastPath", "status": "established", "assumptions": []},
            {
                "module": "Demo",
                "declaration": "GuardedPath",
                "status": "conditional",
                "assumptions": ["host-clock"],
            },
            {"module": "Demo", "declaration": "CheckedPath", "status": "checked-on-success"},
        ],
    }
    ledger_v1 = obligations.build_ledger("demo-pkg", receipts=[("r1.json", receipt_v1)])
    items_v1 = {
        str(row["id"]): row for row in cast("list[dict[str, object]]", ledger_v1["items"])
    }
    ensure(items_v1["Demo::FastPath"]["tier"] == "proven", f"wrong FastPath tier: {items_v1}")
    ensure(items_v1["Demo::GuardedPath"]["tier"] == "proven_conditional", f"wrong GuardedPath tier: {items_v1}")
    ensure(items_v1["Demo::CheckedPath"]["tier"] == "runtime_checked", f"wrong CheckedPath tier: {items_v1}")
    summary_v1 = cast("dict[str, object]", ledger_v1["summary"])
    ensure(summary_v1["unproven"] == 2, f"wrong unproven count: {ledger_v1}")

    # --audit-assumptions moves proven_conditional -> assumed
    audited = obligations.build_ledger("demo-pkg", receipts=[("r1.json", receipt_v1)], audit_assumptions=True)
    audited_items = {
        str(row["id"]): row for row in cast("list[dict[str, object]]", audited["items"])
    }
    ensure(audited_items["Demo::GuardedPath"]["tier"] == "assumed", f"expected assumed: {audited_items}")

    # Upgrade CheckedPath -> proven and add a new proven item -> ratchet passes (exit 0)
    receipt_v2: dict[str, object] = {
        "claims": [
            {"module": "Demo", "declaration": "FastPath", "status": "established"},
            {"module": "Demo", "declaration": "GuardedPath", "status": "conditional", "assumptions": ["host-clock"]},
            {"module": "Demo", "declaration": "CheckedPath", "status": "established"},
            {"module": "Demo", "declaration": "NewProven", "status": "established"},
        ],
    }
    ledger_v2 = obligations.build_ledger("demo-pkg", receipts=[("r2.json", receipt_v2)])
    code, report = obligations.compare_ratchet(ledger_v1, ledger_v2)
    ensure(code == 0 and report["accepted"] is True, f"valid upgrade failed ratchet: {report}")

    # Tier downgrade -> exit 1
    downgraded = obligations.build_ledger("demo-pkg", receipts=[("bad.json", {
        "claims": [
            {"module": "Demo", "declaration": "FastPath", "status": "checked-on-success"},
            {"module": "Demo", "declaration": "GuardedPath", "status": "conditional", "assumptions": ["host-clock"]},
            {"module": "Demo", "declaration": "CheckedPath", "status": "checked-on-success"},
        ],
    })])
    code, report = obligations.compare_ratchet(ledger_v1, downgraded)
    regressions = cast("list[dict[str, object]]", report["regressions"])
    ensure(code == 1 and regressions[0]["kind"] == "tier_regression", f"tier drop missed: {report}")

    # Missing item -> exit 1
    missing = obligations.build_ledger("demo-pkg", receipts=[("missing.json", {
        "claims": [
            {"module": "Demo", "declaration": "FastPath", "status": "established"},
            {"module": "Demo", "declaration": "GuardedPath", "status": "conditional", "assumptions": ["host-clock"]},
        ],
    })])
    code, report = obligations.compare_ratchet(ledger_v1, missing)
    regressions = cast("list[dict[str, object]]", report["regressions"])
    ensure(code == 1 and regressions[0]["kind"] == "missing_item", f"missing item missed: {report}")

    # Added condition on proven_conditional -> exit 1
    more_cond = obligations.build_ledger("demo-pkg", receipts=[("cond.json", {
        "claims": [
            {"module": "Demo", "declaration": "FastPath", "status": "established"},
            {
                "module": "Demo",
                "declaration": "GuardedPath",
                "status": "conditional",
                "assumptions": ["host-clock", "dma-off"],
            },
            {"module": "Demo", "declaration": "CheckedPath", "status": "checked-on-success"},
        ],
    })])
    code, report = obligations.compare_ratchet(ledger_v1, more_cond)
    regressions = cast("list[dict[str, object]]", report["regressions"])
    ensure(code == 1 and regressions[0]["kind"] == "added_conditions", f"added condition missed: {report}")

    # Unproven count growth via new uncontracted function -> exit 1
    unproven_growth = obligations.build_ledger("demo-pkg", receipts=[("growth.json", {
        "claims": [
            {"module": "Demo", "declaration": "FastPath", "status": "established"},
            {"module": "Demo", "declaration": "GuardedPath", "status": "conditional", "assumptions": ["host-clock"]},
            {"module": "Demo", "declaration": "CheckedPath", "status": "checked-on-success"},
            {"module": "Demo", "declaration": "UncontractedExtra", "status": "uncontracted"},
        ],
    })])
    code, report = obligations.compare_ratchet(ledger_v1, unproven_growth)
    regressions = cast("list[dict[str, object]]", report["regressions"])
    ensure(code == 1 and regressions[0]["kind"] == "unproven_growth", f"unproven growth missed: {report}")

    # Mismatched scope or audit_assumptions -> exit 2
    other_scope = obligations.build_ledger("other-pkg", receipts=[("r1.json", receipt_v1)])
    code, _ = obligations.compare_ratchet(ledger_v1, other_scope)
    ensure(code == 2, f"mismatched scope did not return exit 2: {code}")
    code, _ = obligations.compare_ratchet(ledger_v1, audited)
    ensure(code == 2, f"mismatched audit_assumptions did not return exit 2: {code}")


def _sanitize_control_and_bidi_characters() -> None:
    dirty = "bad\nid\u202espoof\x1b[31m"
    ledger = obligations.build_ledger(
        "scope\u202etest",
        receipts=[("r.json", {"items": [{"id": dirty, "tier": "deferred", "conditions": ["a\nb"]}]})],
    )
    rendered = obligations.format_text(ledger)
    ensure("\x1b" not in rendered and "\u202e" not in rendered, f"unsanitized control chars in output: {rendered!r}")
    ensure("\\u{202e}" in rendered and "\\u{1b}" in rendered and "\\n" in rendered,
           f"expected escaped control markers in {rendered!r}")


def _cli_source_and_receipt_ratchet() -> None:
    src_bytes = b"""module ObligationsCli;
public Nat UncontractedFn(Nat x) => x;
public Nat ContractedFn(Nat x) requires x > 0 ensures result >= 1 => x;
private record One(Nat Value) { public Nat Read() ensures result == Value => Value; }
public record Two(Nat Value) { public Nat Read() => Value; }
"""
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        hf_path = work / "demo.hf"
        hf_path.write_bytes(src_bytes)
        baseline_path = work / "baseline.json"
        receipt_path = work / "receipt.json"
        receipt_path.write_text(json.dumps({
            "claims": [{"module": "ObligationsCli", "declaration": "ContractedFn", "status": "established"}],
        }), encoding="utf-8")

        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(["obligations", "--scope", "cli-demo", "--source", str(hf_path)])
        ensure(code == 0, f"obligations source build exited {code}")
        baseline_doc = json.loads(buf.getvalue())
        baseline_path.write_text(buf.getvalue(), encoding="utf-8")
        items = {row["id"]: row for row in baseline_doc["items"]}
        ensure(items["ObligationsCli::UncontractedFn"]["tier"] == "uncontracted", f"wrong tier: {items}")
        ensure(items["ObligationsCli::ContractedFn"]["tier"] == "deferred", f"wrong tier: {items}")
        ensure(items["ObligationsCli::One.Read"]["tier"] == "deferred"
               and items["ObligationsCli::Two.Read"]["tier"] == "uncontracted",
               f"method obligations lost their owner or tier: {items}")

        # Passing both source + receipt upgrades ContractedFn -> proven -> ratchet passes
        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main([
                "obligations", "--scope", "cli-demo",
                "--source", str(hf_path),
                "--receipt", str(receipt_path),
                "--ratchet", str(baseline_path),
            ])
        ensure(code == 0, f"valid ratchet upgrade exited {code}: {buf.getvalue()}")

        # Comparing different scope against baseline exits 2
        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main([
                "obligations", "--scope", "wrong-scope",
                "--source", str(hf_path),
                "--ratchet", str(baseline_path),
            ])
        ensure(code == 2, f"expected exit 2 on scope mismatch, got {code}")


def cases() -> list[Case]:
    return [
        Case("obligations tiers, audit_assumptions, and monotonic ratchet", _ledger_tiers_and_ratchet),
        Case("obligations sanitize control and bidi formatting", _sanitize_control_and_bidi_characters),
        Case("obligations CLI from source and receipt", _cli_source_and_receipt_ratchet, lane="toolchain"),
    ]
