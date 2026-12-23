# SPDX-License-Identifier: Apache-2.0
"""Exercise versioned locked package proof attempts through the stdio server."""

from collections.abc import Mapping, Set
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_lsp_projection import _notice, _request
from tests.test_holdfast_lsp_workspace import _at, _change, _column, _fix, _open, _session
from toolchain import lsp_package_proof_clients as trial
from toolchain import packages
from toolchain.hashing import sha256_bytes
from toolchain.lsp import Server
from toolchain.source import SourceSnapshot


def _changed_during_attempt() -> None:
    client = Path.cwd() / "client.hf"
    provider = Path.cwd() / "provider.hf"

    def change_provider(uri: str, proof: dict[str, object], documents: Mapping[str, SourceSnapshot],
                        desynchronized: Set[str]) -> dict[str, object]:
        ensure(uri == client.as_uri() and proof["source"] == trial.OPEN and not desynchronized
               and provider.as_uri() in documents, "probe did not receive the complete open workspace")
        server.handle(_change(provider, 2, trial.DIRTY))
        return {"ok": True, "sourceHash": sha256_bytes(trial.OPEN.encode())}

    server = Server(checker=lambda _: None, workspace_probe=change_provider)
    server.handle(_request("initialize"))
    server.handle(_notice("initialized"))
    server.handle(_open(client, trial.OPEN))
    server.handle(_open(provider, trial.PROVIDER))
    [reply] = server.handle(_request("holdfast/probeProof", {
        "textDocument": {"uri": client.as_uri(), "version": 1},
        "position": {"line": 5, "character": _column(trial.OPEN.splitlines()[5], "?step")},
        "candidate": "P.Four(n)",
    }))
    ensure(cast("dict[str, object]", reply.get("error", {})).get("code") == -32801,
           "published a probe across an in-flight provider change")


def _locked_goals() -> None:
    with TemporaryDirectory(prefix="holdfast-proof-editor-") as tmp:
        workspace = Path(tmp)
        client, _ = trial.setup(workspace)
        provider = workspace / "provider" / "v1" / "editor.hf"
        lock = workspace / "lock.json"
        raw = lock.read_bytes()
        column = _column(trial.OPEN.splitlines()[5], "?step")

        def attempt(number: int, version: int = 2, *, candidate: str | None = None,
                    offset: int = 0) -> dict[str, object]:
            return _request("holdfast/probeProof", {"textDocument": {"uri": client.as_uri(), "version": version},
                            "position": {"line": 5, "character": column + offset},
                            **({"candidate": candidate} if candidate is not None else {"candidates": trial.CANDIDATES})}, number)

        replies = _session(workspace, lock, [
            _open(client, trial.DISK), attempt(2, 1), _change(client, 2, trial.OPEN),
            attempt(3), attempt(4, 1), attempt(5, offset=1), _at("hover", 6, client, 5, column + 3),
            _open(provider, trial.DIRTY), attempt(7), _at("hover", 8, client, 5, column), _fix(14, client, 5, column),
            _change(provider, 2, trial.PROVIDER), attempt(9, candidate="P.Four(n)"),
            attempt(10, candidate="P.Secret(n)"), _change(client, 3, trial.OPEN + "// extra\n"),
            attempt(11, 3), _fix(15, client, 5, column), _change(client, 4, trial.OPEN), attempt(12, 4),
            _fix(16, client, 5, column + 2), _change(client, 5, trial.DISK), attempt(13, 5), _fix(17, client, 5, column),
        ], edits=True)
        first = cast("dict[str, object]", replies[3].get("result"))
        ensure(isinstance(first, dict), f"locked proof failed: {replies[3]}")
        results = cast("list[dict[str, object]]", first["results"])
        ensure([item["fits"] for item in results] == [True, False, False, True] and results[0] == results[-1]
               and all(item["missingPremise"] is not None for item in results[1:3]), f"wrong imported evidence: {first}")
        ensure(first["status"] == "unresolved" and first["kernelReplayed"] is False and first["version"] == 2
               and first["module"] == "Editor.Client" and first["lockHash"] == sha256_bytes(raw)
               and first["sourceHash"] == sha256_bytes(trial.OPEN.encode()) and first["expected"] == "Eq(bool, <(n, 5), true)"
               and "branch fact eq_nat(n, 4)" in str(first["context"]), f"wrong package goal: {first}")
        digest = sha256_bytes(raw)
        trial._check_attempt(first, 2, digest)
        for mutation in ({"module": "Editor.Provider"}, {"lockHash": first["sourceHash"]}, {"version": 3},
                         {"kernelReplayed": True}, {"results": [results[1], results[0], *results[2:]]},
                         {"results": [results[0], {**results[1], "missingPremise": None}, *results[2:]]}):
            with raises(ValueError, msg="client replay accepted a changed observation"):
                trial._check_attempt({**first, **mutation}, 2, digest)
        ensure(replies[12]["result"] == {**first, "version": 4}, "restored source gave a different goal")
        ensure(replies[9]["result"] == {**{k: v for k, v in first.items() if k != "results"}, **results[0]},
               "single candidate differs from batch")
        ensure(cast("dict[str, object]", replies[10]["result"])["fits"] is False, "private lemma was visible")
        hover = cast("dict[str, object]", replies[6]["result"])
        ensure("Expected Eq(bool, <(n, 5), true)" in str(hover) and hover["range"] == {
            "start": {"line": 5, "character": column}, "end": {"line": 5, "character": column + 5}},
            f"wrong locked hole hover: {hover}")
        ensure(replies[16]["result"] == [{"title": "Restore proof from locked source", "kind": "quickfix",
               "edit": {"documentChanges": [{"textDocument": {"uri": client.as_uri(), "version": 4},
                         "edits": [{"range": hover["range"], "newText": "P.Four(n)"}]}]}}]
               and replies[17]["result"] == [], "proof repair lost its original span, text or version")
        for number in (2, 4, 5, 7, 8, 11, 13, 14, 15):
            ensure(cast("dict[str, object]", replies[number].get("error", {})).get("code") ==
                   (-32801 if number == 4 else -32803), f"missing refusal: {replies[number]}")
        ensure(client.read_bytes() == trial.DISK.encode() and provider.read_bytes() == trial.PROVIDER.encode()
               and lock.read_bytes() == raw, "probe changed locked inputs")
        provider.write_bytes(trial.DIRTY.encode())
        stale = _session(workspace, lock, [_open(client, trial.OPEN), attempt(2, 1)])
        ensure(cast("dict[str, object]", stale[2].get("error", {})).get("code") == -32803,
               "stale on-disk dependency supplied a goal")


def _slice_calculation() -> None:
    workspace = TOOLS.parent / "examples" / "math-packages"
    client = workspace / "slices" / "v1" / "Slices.hf"
    original = client.read_bytes()
    lemma = "Common.OffsetBound(start, limit, offset)"
    proposed = original.decode().replace(lemma, "?bound", 1)
    prefix, _ = proposed.split("?bound", 1)
    line = prefix.count("\n")
    column = _column(proposed.splitlines()[line], "?bound")
    with TemporaryDirectory(prefix="holdfast-calc-") as tmp:
        lock = Path(tmp) / "slices.lock"
        packages.lock_package(TOOLS.parent, workspace, "slices", "v1", lock)
        replies = _session(workspace, lock, [
            _open(client, proposed),
            _request("holdfast/probeProof", {"textDocument": {"uri": client.as_uri(), "version": 1},
                     "position": {"line": line, "character": column},
                     "candidates": [lemma, "Common.OffsetBound(start, limit, size)", lemma]}, 2),
            _fix(3, client, line, column),
        ], edits=True)
        result = cast("dict[str, object]", replies[2].get("result"))
        ensure(isinstance(result, dict) and result["module"] == "Client.Slices"
               and result["offset"] == len(prefix.encode()), f"imported calculation unavailable: {replies[2]}")
        facts = cast("list[dict[str, object]]", result["results"])
        ensure([item["fits"] for item in facts] == [True, False, True] and facts[0] == facts[2]
               and facts[1]["missingPremise"] is not None, f"wrong offset premise evidence: {facts}")
        span = {"start": {"line": line, "character": column}, "end": {"line": line, "character": column + 6}}
        ensure(replies[3]["result"] == [{"title": "Restore proof from locked source", "kind": "quickfix",
               "edit": {"documentChanges": [{"textDocument": {"uri": client.as_uri(), "version": 1},
                         "edits": [{"range": span, "newText": lemma}]}]}}] and client.read_bytes() == original,
               "slice calculation recovery changed checked bytes")


def cases() -> list[Case]:
    return [
        Case("LSP suppresses a package proof if an imported overlay changes during the request", _changed_during_attempt),
        Case("LSP probes a single reopened proof with fresh locked dependencies", _locked_goals, lane="toolchain"),
        Case("LSP checks imported offset premises in the locked slices calculation", _slice_calculation, lane="toolchain"),
    ]
