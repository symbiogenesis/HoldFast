# SPDX-License-Identifier: Apache-2.0
"""Exercise versioned locked package proof attempts through the stdio server."""

import re
from collections.abc import Mapping, Set
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_lsp_projection import _notice, _request
from tests.test_holdfast_lsp_workspace import (
    _at,
    _change,
    _column,
    _compare_replays,
    _fix,
    _open,
    _session,
)
from toolchain import (
    lsp_clients,
    lsp_workspace,
    lsp_workspace_clients,
    packages,
    parser,
    proof_probe,
    rocq_cache,
    solver_ledger,
)
from toolchain import lsp_package_proof_clients as trial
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
                    offset: int = 0, **options: object) -> dict[str, object]:
            return _request("holdfast/probeProof", {"textDocument": {"uri": client.as_uri(), "version": version},
                            "position": {"line": 5, "character": column + offset}, **options,
                            **({"candidate": candidate} if candidate is not None else {"candidates": trial.CANDIDATES})}, number)

        replies = _session(workspace, lock, [
            _open(client, trial.DISK), attempt(2, 1), _change(client, 2, trial.OPEN),
            attempt(3), attempt(18, premises=[]), attempt(4, 1), attempt(5, offset=1), _at("hover", 6, client, 5, column + 3),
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
        restricted = cast("dict[str, object]", replies[18]["result"])
        ensure(restricted["lockHash"] == digest and restricted["premiseFilter"] == []
               and all(not item["fits"] for item in cast("list[dict[str, object]]", restricted["results"])),
               f"locked proof accepted hidden guard: {restricted}")
        observation = {k: v for k, v in restricted.items() if k not in {"version", "module", "lockHash"}}
        arguments = {"source": trial.OPEN, "offset": first["offset"], "premises": [], "candidates": trial.CANDIDATES}
        proof_probe.validate_probe(observation, arguments, lock_hash=digest)
        with raises(ValueError):
            proof_probe.validate_probe(observation, arguments, lock_hash="0" * 64)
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


def _proof_replay() -> None:
    with TemporaryDirectory(prefix="holdfast-proof-replay-") as tmp:
        workspace = Path(tmp)
        extra = [f"FourExtra{i}" for i in range(4)]
        provider = trial.PROVIDER + "".join(
            f"public lemma {name}(Nat n) requires n == 4 ensures n < 5 proof {{}}\n" for name in extra
        )
        client, _ = lsp_workspace_clients._setup(workspace, provider=provider, client=trial.DISK)
        session = lsp_workspace._WorkspaceSession(workspace, workspace / "lock.json")
        for prefix, count, expected in (("?FourL", 1, ["FourLimit"]), ("?Fo", 8, ["FourBound", *extra, "FourLimit"])):
            source = trial.PREFIX.replace("?Fo", prefix)
            request: dict[str, object] = {
                "uri": client.as_uri(), "method": "textDocument/completion",
                "proof": {"source": source, "offset": source.encode().index(b"?Fo")},
                "overlays": {client.as_uri(): sha256_bytes(source.encode())},
            }
            result = cast("dict[str, object]", _compare_replays(session, request, provider.encode(), count))
            choices = cast("list[dict[str, object]]", result["items"])
            ensure([item["label"] for item in choices] == [f"P.{name}" for name in expected],
                   "proof replay retained a wrong premise or lost a valid proof")

        path = workspace / "provider" / "v1" / "editor.hf"
        parse = parser.parse_source

        def change_provider(build: parser.Build, data: bytes, **options: bool) -> dict[str, parser.Json]:
            if b"P.FourOther(n)" in data:
                path.write_bytes(trial.DIRTY.encode())
            return parse(build, data, **options)

        with (patch.object(parser, "parse_source", change_provider),
              raises(ValueError, msg="published proof edits after a last rejected candidate changed a provider")):
            session.lookup(request)
        path.write_bytes(provider.encode())
        ensure(session.lookup(request) == result, "failed proof request poisoned the next batch")


def _proof_alternatives() -> None:
    with TemporaryDirectory(prefix="holdfast-proof-choice-") as tmp:
        workspace = Path(tmp)
        client, _ = trial.setup(workspace)
        provider = workspace / "provider" / "v1" / "editor.hf"
        lock = workspace / "lock.json"
        raw = lock.read_bytes()
        column = _column(trial.PREFIX.splitlines()[5], "?Fo")
        replies = _session(workspace, lock, [
            _open(client, trial.PREFIX), _at("completion", 2, client, 5, column + 3), _fix(3, client, 5, column),
            _open(provider, trial.DIRTY), _fix(4, client, 5, column), _at("completion", 5, client, 5, column),
            _change(provider, 2, trial.PROVIDER), _change(client, 2, trial.PREFIX + "// extra"),
            _at("completion", 6, client, 5, column), _change(client, 3, trial.PREFIX.replace("?Fo", "?FourL")),
            _fix(7, client, 5, column + 6), _change(client, 4, trial.ALTERNATIVE),
            _at("definition", 8, client, 5, column + 2), _change(client, 5, trial.DISK), _fix(9, client, 5, column),
        ], edits=True)
        result = cast("dict[str, object]", replies[2].get("result"))
        ensure(bool(result), f"proof completion unavailable: {replies[2]}")
        choices = cast("list[dict[str, object]]", result["items"])
        names = ["P.FourBound", "P.FourLimit"]
        ensure([item["label"] for item in choices] == names, f"wrong provenances or premises: {choices}")
        for identity, version, width, expected in ((3, 1, 3, names), (7, 3, 6, names[1:])):
            span = {"start": {"line": 5, "character": column}, "end": {"line": 5, "character": column + width}}
            document = {"uri": client.as_uri(), "version": version}
            edits = [{"range": span, "newText": f"{name}(n)"} for name in ("P.Four", *expected)]
            titles = ["Restore proof from locked source", *(f"Try proof with {name}" for name in expected)]
            ensure(replies[identity].get("result") == [{"title": title, "kind": "quickfix",
                   "edit": {"documentChanges": [{"textDocument": document, "edits": [edit]}]}}
                   for title, edit in zip(titles, edits, strict=True)], f"wrong proof alternatives: {replies[identity]}")
            if identity == 3:
                ensure([item["textEdit"] for item in choices] == edits[1:], "completion changed the argument list")
        for identity in (4, 5, 6, 8):
            ensure(cast("dict[str, object]", replies[identity].get("error", {})).get("code") == -32803,
                   f"proof suggestions accepted a stale package: {replies[identity]}")
        ensure(replies[9].get("result") == [] and client.read_bytes() == trial.DISK.encode()
               and lock.read_bytes() == raw, "proof choices edited locked inputs or retained stale actions")
        session = lsp_workspace._WorkspaceSession(workspace, lock)
        request: dict[str, object] = {
            "uri": client.as_uri(), "method": "textDocument/completion",
            "proof": {"source": trial.PREFIX, "offset": trial.PREFIX.encode().index(b"?Fo")},
            "overlays": {client.as_uri(): sha256_bytes(trial.PREFIX.encode())},
        }
        with patch.object(proof_probe, "MAX_CANDIDATES", 1):
            with raises(ValueError, msg="proof search returned partial results over budget"):
                session.lookup(request)
            ensure(session.lookup({**request, "method": "textDocument/codeAction", "version": 1})
                   == cast("list[object]", replies[3]["result"])[:1], "broad search prevented exact restoration")
        with patch.object(solver_ledger, "ledger", return_value=(object(),)):
            ensure(session.lookup(request) == {"isIncomplete": True, "items": []},
                   "a solver-trusted package supplied an alternative")


_CLIENT = ("module Editor.Client;\r\nimport Editor.Provider {Four as Old, FourBound as KeepImported};\r\n"
           "theorem KeepLocal(Nat n) requires n == 4 ensures n < 5 proof {}\r\n"
           "public lemma KeepResult(Nat x) requires x == 4 ensures x < 5 proof by Old(/* 🚀 */ x);\r\n"
           "lemma KeepLater(Nat n) requires n == 4 ensures n < 5 proof {}\r\n")


def _proof_edits(workspace: Path) -> tuple[Path, str, list[dict[str, object]]]:
    client, _ = lsp_workspace_clients._setup(workspace, client=_CLIENT, provider=trial.PROVIDER)
    proposed = _CLIENT.replace("Old(/* 🚀 */ x)", "?Keep")
    column = _column(proposed.splitlines()[3], "?Keep")
    replies = _session(workspace, workspace / "lock.json", [
        _open(client, proposed), _at("completion", 2, client, 3, column + 5),
    ])
    result = cast("dict[str, object]", replies[2].get("result"))
    ensure(bool(result), f"named proof completion failed: {replies[2]}")
    choices = cast("list[dict[str, object]]", result["items"])
    return client, proposed, [cast("dict[str, object]", item["textEdit"]) for item in choices]


def _local_proof_alternatives() -> None:
    with TemporaryDirectory(prefix="holdfast-local-proof-") as tmp:
        _, _, edits = _proof_edits(Path(tmp))
        ensure([item["newText"] for item in edits]
               == ["KeepImported(/* 🚀 */ x)", "KeepLocal(/* 🚀 */ x)"],
               f"proof selected a later declaration, lost a visible alias or changed an argument: {edits}")


def _kernel_replay() -> None:
    with TemporaryDirectory(prefix="holdfast-applied-proof-") as tmp:
        workspace = Path(tmp)
        client, proposed, edits = _proof_edits(workspace)
        lock = workspace / "lock.json"
        batch = rocq_cache.BatchChecker(prefix="holdfast-editor-proof-")
        try:
            for edit, name in zip(edits, ("KeepImported", "KeepLocal"), strict=True):
                changed = lsp_clients._wire_source_edit(proposed, {"range": edit["range"], "text": edit["newText"]})
                ensure(changed == _CLIENT.replace("by Old", f"by {name}"), "editor replacement changed the statement")
                client.write_bytes(changed.encode())
                packages.lock_package(TOOLS.parent, workspace, "client", "v1", lock)
                _, _, outputs = packages.checked_modules(TOOLS.parent, workspace, lock)
                gallina = outputs["Editor.Client"].gallina
                module, = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
                proof, = re.findall(r"^Definition (\w+_KeepResult) :", gallina, re.MULTILINE)
                rocq_cache.replay_gallina("Edited", gallina, f"""
Example consume : forall n : nat, n = 4 -> Nat.ltb n 5 = true := {module}.{proof}.
Print Assumptions consume.
""", expected_reports=1, batch=batch)
            batch.verify_all()
        finally:
            batch.close()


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
        Case("LSP checks proof alternatives and refuses stale locked edits", _proof_alternatives, lane="toolchain"),
        Case("LSP shares unchanged providers within a proof completion request", _proof_replay, lane="toolchain"),
        Case("LSP checks local and aliased proofs with preserved arguments", _local_proof_alternatives, lane="toolchain"),
        Case("Rocq checks both applied proof edits against the original claim", _kernel_replay,
             slow=True, lane="toolchain"),
        Case("LSP checks imported offset premises in the locked slices calculation", _slice_calculation, lane="toolchain"),
    ]
