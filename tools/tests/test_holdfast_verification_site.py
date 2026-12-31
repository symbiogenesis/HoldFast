# SPDX-License-Identifier: Apache-2.0
"""Compare both SlotIndex paths with native observations and unsaved editor requests."""

import json
import subprocess
import tempfile
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
from pathlib import Path
from typing import Any, cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_lsp_projection import _error_code, _notice, _request
from toolchain import (
    elaborate,
    lsp,
    native_stage0_rewrite,
    parser,
    smt_trial,
    sync_lowering,
    verification_site,
)
from toolchain.cli import holdfast_parser
from toolchain.elaborate_types import Node
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

ROOT = TOOLS.parent
COPY = ROOT / "examples/copy_service.hf"
URI = "untitled:copy.hf"


def _late_hover() -> None:
    """Discard a completed proof if an edit arrived while it was being checked."""
    document = {"uri": URI}
    server = lsp.Server(checker=lambda _: None)
    server.handle(_request("initialize"))
    server.handle(_notice("initialized"))
    server.handle(_notice("textDocument/didOpen", {"textDocument": {
        **document, "languageId": "holdfast", "version": 1, "text": "63u32"}}))

    def delayed(source: bytes, offset: int) -> Node:
        ensure(source == b"63u32" and offset == 0, "wrong initial source")
        server.handle(_notice("textDocument/didChange", {"textDocument": {**document, "version": 2},
                                                        "contentChanges": [{"text": "127u32"}]}))
        return {"contents": {"kind": "plaintext", "value": "stale proof"}}

    server.verification_hover = delayed
    reply = server.handle(_request("textDocument/hover", {"textDocument": document,
                                                        "position": {"line": 0, "character": 0}}, 2))
    ensure(_error_code(reply) == -32803 and "result" not in reply[0], f"late verification published: {reply}")


def _stale_proof() -> None:
    bound = smt_trial.slot_index_obligation(63, 64)
    cert = smt_trial.synthesize_bv_rup_cert(32, cast("Node", bound["pred"]))
    ensure(cert is not None and smt_trial.check_qf_cert_py(bound, cert), "missing current certificate")
    with (patch.object(smt_trial, "synthesize_bv_rup_cert", return_value=cert),
          raises(ValueError) as refusal):
        smt_trial.replay_slot_index(ROOT, 127, 64)
    ensure("did not check" in str(refusal.exception), "a changed mask reused a stale certificate")


def _native_branch(lowered: sync_lowering.LoweredModule, *, raw: int, taken: int) -> None:
    """Observe which return ran, since comparing just the result would miss a wrong branch."""
    signature = "static inline unsigned int SlotIndex(unsigned int index) {"
    ensure(lowered.c_source.count(signature) == 1, "missing unique SlotIndex function")
    start = lowered.c_source.index(signature)
    stop = lowered.c_source.index("\n}", start)
    body = lowered.c_source[start:stop]
    ensure(body.count("    if (") == 1 and body.count("return raw;") == 1, "missing emitted branch")
    body = body.replace("    if (", "    observed_raw = raw;\n    if (").replace(
        "return raw;", "observed_taken = 1U; return raw;")
    instrumented = ("static unsigned int observed_raw = 999U, observed_taken;\n"
                    + lowered.c_source[:start] + body + lowered.c_source[stop:])
    driver = f"""
int main(void) {{
    unsigned int result = SlotIndex(64U);
    return result != 0U || observed_raw != {raw}U || observed_taken != {taken}U;
}}
"""
    sync_lowering.verify_lowered_c(replace(lowered, c_source=instrumented), driver)


def _checked_paths() -> None:
    source = COPY.read_bytes()
    changed = source.replace(b"index & 63u32", b"index & 127u32")
    with redirect_stdout(output := StringIO()):
        rc = holdfast_parser.main(["inspect-verification", str(COPY)])
    ensure(rc == 0, "batch verification failed")
    baseline = cast("Node", json.loads(output.getvalue()))
    with parser.cached_build(ROOT) as compiled:
        for current, raw, taken, verdict, fallback in (
            (source, 0, 1, "proved", "unreachable"),
            (changed, 64, 0, "refuted", "reachable"),
        ):
            report = baseline if taken else verification_site.inspect_site(ROOT, compiled, current)
            binding, claim, proof = (cast("Node", report[key]) for key in ("binding", "source", "replay"))
            offset = current.index(b"raw < CAPACITY")
            ensure(binding["source_sha256"] == sha256_bytes(current)
                   and binding["guard_span"] == [offset, offset + len(b"raw < CAPACITY")]
                   and binding["capacity"] == 64 and binding["mask"] == (63 if taken else 127),
                   "wrong operation or capacity")
            sample = {"index": 64, "raw": raw, "guard": bool(taken), "result": 0}
            ensure(claim["index_64"] == sample and claim["range"] == claim["redundancy"] == verdict
                   and claim["fallback"] == fallback, f"incorrect path at index 64: {claim}")
            ensure(cast("Node", report["compiler"])["decision"] == "retained"
                   and cast("Node", report["target"])["decision"] == "unknown",
                   "conflated the emitted guard and target evidence")
            if taken:
                ensure(proof["status"] == "checked" and proof["axioms"] == []
                       and proof["search_disabled_during_replay"] is True and bool(proof["theorems"])
                       and smt_trial.check_qf_cert_py(cast("Node", binding["obligation"]), cast("Node", proof["certificate"])),
                       "failed to audit the original range certificate")
            else:
                ensure(proof["status"] == "checked refutation" and proof["witness"] == sample
                       and "certificate" not in proof, "new mask retained old replay")
            hover = verification_site.hover(ROOT, compiled, current, offset)
            ensure(hover is not None and cast("Node", hover["contents"])["value"] == report["summary"],
                   "editor changed the batch evidence")
            parsed = parser.parse_source(compiled, current, surface=True)
            checked = elaborate.elaborate(current, parsed)
            lowered = sync_lowering.lower_module(current, parsed, checked=checked)
            ensure(cast("Node", report["compiler"])["lowered_c_sha256"] == sha256_bytes(lowered.c_source.encode()),
                   "inspected C differs from the native control")
            _native_branch(lowered, raw=raw, taken=taken)


def _stage0_replay() -> None:
    rule = native_stage0_rewrite.RULE
    args = ["inspect-verification", str(COPY), "--stage0-rule", rule]
    with redirect_stdout(output := StringIO()):
        ensure(holdfast_parser.main(args) == 0, "Stage 0 inspection failed")
    report = json.loads(output.getvalue())
    source = COPY.read_bytes()
    wide = source.replace(b"index & 63u32", b"index & 127u32")
    with parser.cached_build(ROOT) as compiled:
        neighbor = cast("dict[str, Any]", verification_site.inspect_site(ROOT, compiled, wide, stage0_rule=rule))
        for current, record, mask, decision, calls in (
            (source, report, 63, "eliminated", "inlined"), (wide, neighbor, 127, "retained", "retained"),
        ):
            proof = record["stage0"]
            cert = proof["certificate"]
            ensure(proof["status"] == "checked" and proof["axioms"] == []
                   and cert["theorem"] == rule and cert["decision"] == decision and cert["depth"] == 4256
                   and cert["premise"] == {"register": 1, "upper": mask, "limit": 64, "holds": mask == 63}
                   and {rule, "local_guard", "rewrite_call", "rewrite_sites", "rewrite_execution"} <= set(cert["theorems"]),
                   "missing specialized guard replay")
            ensure(cert["source_sha256"] == sha256_bytes(current)
                   and cert["guard"]["span"] == record["binding"]["guard_span"]
                   and cert["mask_expression"]["span"] == record["binding"]["mask_span"]
                   and record["compiler"]["decision"] == "retained" and record["target"]["decision"] == "unknown",
                   "rewrite confused the source, C, Stage 0 or target endpoints")
            ensure(len(cert["calls"]) == 5 and {row["function"] for row in cert["calls"]}
                   == {"CanSubmit", "Submit", "CanTake", "Take", "HasLiveRequestId"},
                   "incomplete consumer inventory")
            for row in cert["calls"]:
                fn = row["function"]
                expected = b"wireIdx" if fn == "HasLiveRequestId" else (
                    b"ring.Produced" if fn.endswith("Submit") else b"ring.Consumed")
                ensure(row["decision"] == calls and current[slice(*row["span"])] == b"SlotIndex(" + expected + b")"
                       and row["argument_register"] != row["result_register"], "stale call operand or span")
        with raises(ValueError) as caught:
            verification_site.inspect_site(ROOT, compiled, wide, stage0_rule=rule, retained=report)
        ensure("rewrite certificate" in str(caught.exception), "accepted stale narrow guard at wider mask")
        with raises(ValueError):
            verification_site.inspect_site(ROOT, compiled, source, stage0_rule=rule, replay=False)
        cert = report["stage0"]["certificate"]
        for change in ({"theorem": "StageSpecialize.checked"}, {"calls": cert["calls"][:-1]},
                       {"premise": {**cert["premise"], "upper": 62}}):
            with patch.dict(cert, change), raises(ValueError) as caught:
                verification_site.inspect_site(ROOT, compiled, source, stage0_rule=rule, retained=report)
            ensure("rewrite certificate" in str(caught.exception), "changed theorem, copy or premise accepted")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "inspection.json"
        path.write_text(output.getvalue(), encoding="utf-8")
        with redirect_stdout(replayed := StringIO()):
            ensure(holdfast_parser.main([*args, "--check-stage0", str(path)]) == 0, "certificate replay failed")
        ensure(json.loads(replayed.getvalue())["stage0"] == report["stage0"], "nonreproducible certificate")


def _withdraw_claims() -> None:
    source = COPY.read_bytes()
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        checked = elaborate.elaborate(source, parsed)
        lowered = sync_lowering.lower_module(source, parsed, checked=checked)
        site = verification_site._site(parsed, checked)
        maps = tuple(row for row in lowered.source_map if row["source_span"] != site.branch)
        no_guard = replace(lowered, source_map=maps, receipt={**lowered.receipt, "source_map_sha256": json_digest(maps)})
        no_ops = replace(lowered, receipt={**lowered.receipt, "operation_receipts": []})
        wrong = lowered.c_source.replace("if (((raw) < ", "if (((raw) > ")
        reversed_guard = replace(lowered, c_source=wrong,
                                 receipt={**lowered.receipt, "lowered_c_sha256": sha256_bytes(wrong.encode())})
        for broken in (no_guard, no_ops, reversed_guard):
            ensure(verification_site._compiler(site, checked, broken)["decision"] == "unknown",
                   "retained guard without matching map, operation receipt and branch")
        with patch.object(smt_trial, "replay_slot_index", side_effect=subprocess.TimeoutExpired("rocq", 1)):
            for replay, reason in ((False, "skipped"), (True, "timeout")):
                record = verification_site.inspect_site(ROOT, compiled, source, replay=replay)
                claim = cast("Node", record["source"])
                ensure(claim["range"] == claim["redundancy"] == "unresolved" and claim["fallback"] == "unknown"
                       and record["replay"] == {"status": reason}, f"{reason} replay promoted a proof")
        different = source.replace(b"CAPACITY = 64u32", b"CAPACITY = 32u32")
        changed = verification_site.inspect_site(ROOT, compiled, different)
        ensure(cast("Node", changed["binding"])["capacity"] == 32
               and cast("Node", changed["source"])["range"] == "refuted", "capacity constant was hard-coded")
        unrelated = source.replace(b"let raw = index & 63u32;", b"// let raw = index & 63u32;\n    let raw = index;")
        with raises(verification_site.UnsupportedSiteError):
            verification_site.inspect_site(ROOT, compiled, unrelated)


def cases() -> list[Case]:
    return [
        Case("discard late source verification on an overlay edit", _late_hover),
        Case("a stale slot bound certificate cannot justify the other mask", _stale_proof),
        Case("typed SlotIndex, Rocq replay, both native paths and matching hover", _checked_paths, lane="toolchain"),
        Case("Stage 0 guarded rewrite and all specialized callers on both masks", _stage0_replay, lane="toolchain"),
        Case("withdraw verification on stale, missing or skipped evidence", _withdraw_claims, lane="toolchain"),
    ]
