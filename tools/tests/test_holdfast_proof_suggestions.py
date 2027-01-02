# SPDX-License-Identifier: Apache-2.0
"""Try an independent suggestion on the [locked slice proof](../../docs/tooling/tooling-protocols.md#independent-proof-suggestions)."""

import io
import json
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from tests.test_holdfast_elaboration_cli import _invoke as invoke_cli
from tests.test_holdfast_lsp_projection import _request
from tests.test_holdfast_lsp_workspace import _open, _session
from toolchain import assurance_presets, packages, proof_suggestions
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.inspection_facts import InspectionError
from toolchain.jsonutil import canonical_bytes
from toolchain.source import SourceSnapshot

type Record = dict[str, object]
ROOT = TOOLS.parent
TOOL = ROOT / "examples/proof-suggestions/suggest.py"


def _invoke(tool: Path, request: bytes, *, timeout: float = 5) -> bytes:
    with TemporaryDirectory() as cwd:
        process = subprocess.run([sys.executable, "-I", str(tool)], cwd=cwd, input=request,
                                 capture_output=True, check=True, timeout=timeout)
    return process.stdout


def _agent(workspace: Path, lock: Path, client: Path, args: Record) -> Record:
    message = {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
               "params": {"name": "probe_proof", "arguments": args}}
    output = io.StringIO()
    with patch("sys.stdin", io.StringIO(json.dumps(message) + "\n")), patch("sys.stdout", output):
        code = holdfast_parser.main(["proof-harness", "--serve-mcp", "--proof-package",
                                     str(workspace), str(lock), str(client)])
    response = json.loads(output.getvalue())
    ensure(code == 0 and response.get("result", {}).get("isError") is False, f"agent refused: {response}")
    content = response["result"]["structuredContent"]
    ensure(isinstance(content, dict), f"expected a structured agent reply: {content}")
    return cast("Record", content)


def _trial() -> None:
    with temporary_directory() as tmp:
        workspace = tmp / "packages"
        shutil.copytree(ROOT / "stdlib/common/v1", workspace / "common/v1")
        shutil.copytree(ROOT / "examples/math-packages/slices/v1", workspace / "slices/v1")
        client = workspace / "slices/v1/Slices.hf"
        provider = workspace / "common/v1/Common.hf"
        lock = tmp / "slices.lock"
        tool = tmp / "suggest.py"
        shutil.copyfile(TOOL, tool)
        packages.lock_package(ROOT, workspace, "slices", "v1", lock)
        original, common, raw = client.read_bytes(), provider.read_bytes(), lock.read_bytes()
        prefix, step = original.split(b"< limit by ", 1)
        prefix += b"< limit by "
        _, suffix = step.split(b";", 1)
        opened = (prefix + b"?bound;" + suffix).decode()
        offset = len(prefix)
        request = proof_suggestions.request(ROOT, workspace, lock, client, opened, offset)
        payload = json.loads(request)
        ensure(b"Cancel" not in request and b"proof\\n" not in request
               and b"Common.OffsetBound(start, limit, offset)" not in request
               and len(payload["laws"]) > 1 and all(
                   set(row) == {"alias", "declaration", "requires", "ensures"}
                   and row["declaration"]["visibility"] == "public" for row in payload["laws"]),
               "tool saw private or solved inputs")
        reply = _invoke(tool, request)
        proposed = proof_suggestions.candidate(request, reply)
        if proposed is None:
            raise AssertionError("the suggestion tool found no application")
        wrong = proposed.replace("offset)", "size)")
        forged = canonical_bytes({**json.loads(reply), "candidate": wrong, "candidateHash": sha256_bytes(wrong.encode())})
        candidates = [proposed, proof_suggestions.candidate(request, forged)]
        arguments: Record = {"source": opened, "offset": offset, "candidates": candidates}
        observation = _agent(workspace, lock, client, arguments)
        restricted = _agent(workspace, lock, client, {**arguments, "premises": []})
        overlay = SourceSnapshot(client.as_uri(), 1, opened, 1)
        replies = _session(workspace, lock, [
            _open(client, opened),
            _request("holdfast/probeProof", {"textDocument": {"uri": overlay.uri, "version": 1},
                     "position": overlay.byte_to_lsp_position(offset), "candidates": candidates}, 2),
            _request("holdfast/probeProof", {"textDocument": {"uri": overlay.uri, "version": 1},
                     "position": overlay.byte_to_lsp_position(offset), "candidates": candidates, "premises": []}, 3),
        ])
        ensure(replies[2].get("result") == {**observation, "version": 1}, f"editor and agent disagree: {replies[2]}")
        ensure(replies[3].get("result") == {**restricted, "version": 1} and restricted["premiseFilter"] == []
               and all(row["fits"] is False and row["missingPremise"] is not None
                       for row in cast("list[Record]", restricted["results"])),
               f"the locked calculation retained hidden premises: {replies[3]}")
        good, bad = cast("list[Record]", observation.pop("results"))
        ensure(observation == payload["probe"] and observation["status"] == "unresolved"
               and observation["kernelReplayed"] is False and good["fits"] is True and bad["fits"] is False
               and good["candidateHash"] == sha256_bytes(proposed.encode())
               and bad["candidateHash"] == sha256_bytes(wrong.encode()) and bad["missingPremise"] is not None,
               f"unexpected proof verdicts: {observation}, {good}, {bad}")
        ensure((client.read_bytes(), provider.read_bytes(), lock.read_bytes()) == (original, common, raw),
               "probe edited locked inputs")
        with raises(subprocess.CalledProcessError):
            _invoke(tool, canonical_bytes({**payload, "schema": 2}))
        with raises(subprocess.TimeoutExpired):
            _invoke(tool, request, timeout=0)
        for change in ({"fits": True}, {"schema": True}, {"schema": 2}, {"candidate": wrong},
                       {"kernelReplayed": True}, {"candidateHash": None}):
            with raises(ValueError):
                proof_suggestions.candidate(request, canonical_bytes({**json.loads(reply), **change}))
        stale = proof_suggestions.request(ROOT, workspace, lock, client, opened.replace("?bound", "?again"), offset)
        with raises(ValueError):
            proof_suggestions.candidate(stale, reply)
        for field in ("producer", "snapshot"):
            with raises(ValueError):
                proof_suggestions.candidate(canonical_bytes({**payload, field: "a" * 64}), reply)
        for field in ("module", "lockHash", "expected", "context", "offset", "sourceHash"):
            changed = {**payload, "probe": {**payload["probe"], field: "stale"}}
            with raises(ValueError):
                proof_suggestions.candidate(canonical_bytes(changed), reply)
        provider.write_bytes(common + b"\n")
        with raises(InspectionError):
            proof_suggestions.request(ROOT, workspace, lock, client, opened, offset)
        provider.write_bytes(common)
        tool.unlink()
        with raises(subprocess.CalledProcessError):
            _invoke(tool, request)
        restored = opened.encode().replace(b"?bound", proposed.encode(), 1)
        ensure(restored == original, "suggestion changed the reviewed theorem or its proof")
        client.write_bytes(restored)
        fresh = tmp / "fresh.lock"
        packages.lock_package(ROOT, workspace, "slices", "v1", fresh)
        report = assurance_presets.evaluate_package_assurance(
            ROOT, workspace, fresh, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(fresh.read_bytes() == raw and report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"] and any(
                   claim.declaration == "SliceIndex" and claim.establishing_outcome == "kernel-proof"
                   for claim in report.claims), f"unproved repair: {report.violations}")


def _alternatives() -> None:
    with temporary_directory() as tmp:
        workspace = tmp / "packages"
        shutil.copytree(ROOT / "stdlib/common/v1", workspace / "common/v1")
        shutil.copytree(ROOT / "examples/math-packages/slices/v1", workspace / "slices/v1")
        client = workspace / "slices/v1/Slices.hf"
        provider = workspace / "common/v1/Common.hf"
        lock = tmp / "slices.lock"
        source = provider.read_bytes()
        start = source.index(b"/// Offsets in a slice")
        lemma = source[start:source.index(b"///", start + 3)]
        stricter = lemma.replace(b"OffsetBound", b"AtStart").replace(
            b"    ensures start + offset", b"    requires offset == 0\n    ensures start + offset")
        provider.write_bytes(source[:start] + stricter + source[start:])
        packages.lock_package(ROOT, workspace, "slices", "v1", lock)
        inputs = (client.read_bytes(), provider.read_bytes(), lock.read_bytes())
        arguments = ["suggest-proof", str(workspace), str(lock), str(client), "--line", "17"]
        code, out, err = invoke_cli(arguments)
        ensure(code == 0 and not err, f"independent suggestions failed: {err}")
        report = json.loads(out)
        first, second = report["attempts"]
        ensure(first["candidate"] == "Common.AtStart(start, limit, offset)" and first["fits"] is False
               and first["missingPremise"] and second["fits"] is True
               and report["candidate"] == second["candidate"] == "Common.OffsetBound(start, limit, offset)"
               and report["premiseFilter"] == "established" and report["goal"]["status"] == "unresolved"
               and report["goal"]["kernelReplayed"] is False and report["goal"]["lockHash"] == sha256_bytes(inputs[2])
               and inputs[0][slice(*report["span"])] == report["candidate"].encode(),
               f"a stricter lemma hid the fitting application: {report}")
        code, out, err = invoke_cli([*arguments, "--column", "20", "--human"])
        ensure(code == 0 and not err and "Skipped Common.AtStart" in out and "Try Common.OffsetBound" in out
               and "goal remains open" in out, f"missing proof guidance: {out}, {err}")
        code, out, err = invoke_cli([*arguments, "--column", "1"])
        ensure(code == 1 and not out and "select one expression" in err, "ignored the selected column")
        code, out, err = invoke_cli([*arguments[:-1], "39"])
        ensure(code == 0 and not err and json.loads(out)["candidate"] is None and not json.loads(out)["attempts"],
               "the limited matcher claimed a proof of a compound equality")
        ensure((client.read_bytes(), provider.read_bytes(), lock.read_bytes()) == inputs, "suggestion changed a file")
        invoke = proof_suggestions._invoke_example

        def edit_during_search(root: Path, payload: bytes) -> bytes:
            reply = invoke(root, payload)
            provider.write_bytes(inputs[1] + b"\n")
            return reply

        with patch.object(proof_suggestions, "_invoke_example", side_effect=edit_during_search):
            code, out, err = invoke_cli(arguments)
        ensure(code == 1 and not out and bool(err), "suggested a proof against a stale lock")


def cases() -> list[Case]:
    return [Case("independent suggestion, MCP and LSP probes, cold proof replay", _trial, lane="toolchain"),
            Case("a stricter imported lemma cannot hide a fitting application", _alternatives, lane="toolchain")]
