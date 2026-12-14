# SPDX-License-Identifier: Apache-2.0
"""Check locked workspace navigation through the language server's real stdio path."""

import hashlib
import subprocess
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.lsp_wire import frame, read_replies, server_command
from tests.test_holdfast_lsp_projection import _notice, _request
from toolchain import lsp_workspace, lsp_workspace_clients, packages
from toolchain.inspection_facts import InspectionError

_PROVIDER = "module Measure.Core;\r\npublic definition Nat /* 🚀 */ Count(Nat n) => n + 1;\r\n"
_OTHER = "module Other.Core;\npublic definition Nat Count(Nat n) => n + 2;\n"
_OUTSIDE = "module Outside;\npublic Nat Echo(Nat Count) { return Count; }\n"
_CLIENT = ("module Scale.App;\r\nimport Measure.Core as M;\r\nimport Other.Core as O;\r\n"
           "public definition Nat Count(Nat n) => n;\r\n"
           "public definition Nat Total(Nat n) => /* 🚀 */ M.Count(n) + O.Count(n) + Count(n);\r\n")


def _module(workspace: Path, package: str, module: str, source: str, dependencies: str = "") -> Path:
    folder = workspace / package / "v1"
    folder.mkdir(parents=True)
    path = folder / "Module.hf"
    path.write_bytes(source.encode("utf-8"))
    manifest = (f'name = "{package}"\nrevision = "v1"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
                f'inputs = []\n[modules]\n"{module}" = "{path.name}"\n[dependencies]\n{dependencies}')
    (folder / packages.MANIFEST).write_text(manifest, encoding="utf-8")
    return path


def _column(line: str, spelling: str) -> int:
    return len(line[:line.index(spelling)].encode("utf-16-le")) // 2


def _definition(identity: int, path: Path, line: int, character: int) -> dict[str, object]:
    return _request("textDocument/definition", {"textDocument": {"uri": path.as_uri()},
                                               "position": {"line": line, "character": character}}, identity)


def _references(identity: int, path: Path, line: int, character: int, *,
                include_declaration: bool = False) -> dict[str, object]:
    return _request("textDocument/references", {"textDocument": {"uri": path.as_uri()},
                                               "position": {"line": line, "character": character},
                                               "context": {"includeDeclaration": include_declaration}}, identity)


def _symbols(identity: int, query: object) -> dict[str, object]:
    return _request("workspace/symbol", {"query": query}, identity)


def _count_symbol(module: str, location: dict[str, object]) -> dict[str, object]:
    return {"name": "Count", "kind": 12, "containerName": module, "location": location}


def _open(path: Path, text: str) -> dict[str, object]:
    return _notice("textDocument/didOpen", {"textDocument": {"uri": path.as_uri(), "languageId": "holdfast",
                                                            "version": 1, "text": text}})


def _change(path: Path, version: int, text: str) -> dict[str, object]:
    return _notice("textDocument/didChange", {"textDocument": {"uri": path.as_uri(), "version": version},
                                             "contentChanges": [{"text": text}]})


def _session(workspace: Path, lock: Path, messages: list[dict[str, object]]) -> dict[object, dict[str, object]]:
    wire = [_request("initialize"), _notice("initialized"), *messages,
            _request("shutdown", identity=99), _notice("exit")]
    process = subprocess.run([*server_command(), "--package-definition", str(workspace), str(lock)],
                             input=b"".join(map(frame, wire)), capture_output=True, timeout=120, check=False)
    ensure(process.returncode == 0 and not process.stderr, f"workspace LSP server failed: {process.stderr!r}")
    return {reply["id"]: reply for reply in read_replies(BytesIO(process.stdout)) if "id" in reply}


def _expected(path: Path, source: str, line: int) -> dict[str, object]:
    start = _column(source.splitlines()[line], "Count")
    return _location(path, line, start)


def _location(path: Path, line: int, start: int) -> dict[str, object]:
    return {"uri": path.as_uri(), "range": {"start": {"line": line, "character": start},
                                           "end": {"line": line, "character": start + len("Count")}}}


def _locked_workspace() -> None:
    with TemporaryDirectory(prefix="holdfast-workspace-") as tmp:
        workspace = Path(tmp)
        provider = _module(workspace, "measure", "Measure.Core", _PROVIDER)
        other = _module(workspace, "other", "Other.Core", _OTHER)
        client = _module(workspace, "scale", "Scale.App", _CLIENT, 'measure = "v1"\nother = "v1"\n')
        outside = workspace.parent / "unrelated.hf"
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)

        line = _CLIENT.splitlines()[4]
        left = _column(line, "M.Count") + 2
        right = _column(line, "O.Count") + 2
        local = _column(line, "+ Count") + 2
        dirty = _PROVIDER.replace("n + 1", "n + 3")
        outside_column = _column(_OUTSIDE.splitlines()[1], "return Count") + len("return ")
        replies = _session(workspace, lock, [
            _symbols(20, "cOuNt"), _open(client, _CLIENT), _definition(2, client, 4, left), _definition(3, client, 4, right),
            _definition(4, client, 4, local), _definition(5, client, 4, _column(line, "/*")),
            _references(11, client, 4, left), _references(12, client, 4, right, include_declaration=True),
            _references(13, client, 4, local), _references(14, client, 4, _column(line, "/*")),
            _open(outside, _OUTSIDE), _definition(6, outside, 1, outside_column), _symbols(21, "echo"),
            _symbols(22, ""), _symbols(23, []),
            _references(15, outside, 1, outside_column),
            _open(provider, dirty), _definition(7, client, 4, left), _references(16, client, 4, left), _symbols(24, "count"),
            _change(provider, 2, _PROVIDER), _definition(8, client, 4, left),
            _references(17, provider, 1, _column(_PROVIDER.splitlines()[1], "Count"), include_declaration=True),
            _change(client, 2, _CLIENT.replace("M.Count", "O.Count")), _definition(9, client, 4, left),
            _references(18, client, 4, left),
            _change(client, 3, _CLIENT), _definition(10, client, 4, left), _symbols(25, "count"),
        ])
        capabilities = cast("dict[str, object]", cast("dict[str, object]", replies[1]["result"])["capabilities"])
        ensure(capabilities.get("workspaceSymbolProvider") is True, "locked workspace did not advertise symbols")
        expected_symbols = [_count_symbol("Measure.Core", _expected(provider, _PROVIDER, 1)),
                            _count_symbol("Other.Core", _expected(other, _OTHER, 1)),
                            _count_symbol("Scale.App", _expected(client, _CLIENT, 3))]
        for identity in (20, 25):
            ensure(replies[identity].get("result") == expected_symbols,
                   f"workspace resolver returned the wrong symbols: {replies[identity]}")
        ensure(replies[21].get("result") == [], "workspace symbol search included unrelated source")
        all_symbols = cast("list[dict[str, object]]", replies[22]["result"])
        ensure([symbol["name"] for symbol in all_symbols] == ["Count", "Count", "Count", "Total"],
               "workspace symbol search included a local binding or omitted a declaration")
        ensure(cast("dict[str, object]", replies[23]["error"]).get("code") == -32602,
               "workspace symbol search accepted a malformed query")
        for identity, path, source, row in ((2, provider, _PROVIDER, 1), (3, other, _OTHER, 1),
                                            (4, client, _CLIENT, 3), (8, provider, _PROVIDER, 1),
                                            (10, provider, _PROVIDER, 1)):
            ensure(replies[identity].get("result") == _expected(path, source, row),
                   f"workspace resolver returned the wrong definition: {replies[identity]}")
        for identity in (5, 6):
            ensure("result" in replies[identity] and replies[identity]["result"] is None,
                   f"outside reference returned a definition: {replies[identity]}")
        for identity in (7, 9, 16, 18, 24):
            ensure(cast("dict[str, object]", replies[identity].get("error", {})).get("code") == -32803,
                   f"definition used stale overlay data: {replies[identity]}")
        for identity, locations in ((11, [_location(client, 4, left)]),
                                    (12, [_expected(other, _OTHER, 1), _location(client, 4, right)]),
                                    (13, [_location(client, 4, local)]), (14, []),
                                    (15, [_location(outside, 1, outside_column)]),
                                    (17, [_expected(provider, _PROVIDER, 1), _location(client, 4, left)])):
            ensure(replies[identity].get("result") == locations,
                   f"workspace resolver returned the wrong references: {replies[identity]}")
        ensure(client.read_bytes() == _CLIENT.encode() and provider.read_bytes() == _PROVIDER.encode(),
               "read-only lookup changed package bytes")

        provider.write_bytes(dirty.encode())
        navigation = [_open(client, _CLIENT), _definition(2, client, 4, left), _references(3, client, 4, left),
                      _symbols(4, "count")]
        replies = _session(workspace, lock, navigation)
        for identity in (2, 3, 4):
            ensure(cast("dict[str, object]", replies[identity].get("error", {})).get("code") == -32803,
                   f"navigation used a stale lock: {replies[identity]}")
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        replies = _session(workspace, lock, navigation)
        ensure(replies[2].get("result") == _expected(provider, dirty, 1),
               f"definition unavailable after relocking: {replies[2]}")
        ensure(replies[3].get("result") == [_location(client, 4, left)],
               f"references unavailable after relocking: {replies[3]}")
        ensure(replies[4].get("result") == expected_symbols, "workspace symbols unavailable after relocking")

        unsupported = _CLIENT.replace("Other.Core as O", "Other.Core {Count as Extra}").replace("O.Count", "Extra")
        client.write_bytes(unsupported.encode())
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        replies = _session(workspace, lock, [_open(client, unsupported), *navigation[1:]])
        ensure(replies[2].get("result") == _expected(provider, dirty, 1), "incomplete scope broke definitions")
        ensure(cast("dict[str, object]", replies[3].get("error", {})).get("code") == -32803,
               f"incomplete reference coverage passed: {replies[3]}")


def _navigation_reuse() -> None:
    with TemporaryDirectory(prefix="holdfast-navigation-") as tmp:
        workspace = Path(tmp)
        provider = _module(workspace, "measure", "Measure.Core", _PROVIDER)
        source = "module Scale.App; import Measure.Core as M; public definition Nat Total(Nat n) => M.Count(n);"
        client = _module(workspace, "scale", "Scale.App", source, 'measure = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        session = lsp_workspace._WorkspaceSession(workspace, lock)
        definition: dict[str, object] = {"uri": client.as_uri(), "offset": source.index("Count"),
                                         "include_declaration": None, "overlays": {}}
        overlay = {provider.as_uri(): hashlib.sha256(_PROVIDER.encode()).hexdigest()}
        expected = _expected(provider, _PROVIDER, 1)
        with patch.object(packages, "checked_modules", wraps=packages.checked_modules) as build:
            ensure(session.lookup(definition) == expected, "missing initial definition")
            ensure(session.lookup({**definition, "include_declaration": False})
                   == [_location(client, 0, source.index("Count"))], "wrong cached reference")
            symbols = session.lookup({"query": "Count", "overlays": overlay})
            ensure(symbols == [_count_symbol("Measure.Core", expected)], "wrong cached workspace symbols")
            with raises(InspectionError, msg="desynchronized overlay reused cached facts"):
                session.lookup({**definition, "overlays": {provider.as_uri(): None}})
            with (patch.object(packages, "PRODUCER_INPUTS", (*packages.PRODUCER_INPUTS, "toolchain/lsp_workspace.py")),
                  raises(ValueError, msg="changed producer reused cached facts")):
                session.lookup(definition)

            moved = "\r\n" + _PROVIDER
            provider.write_bytes(moved.encode())
            with raises(ValueError, msg="stale dependency reused cached facts"):
                session.lookup(definition)
            provider.write_bytes(_PROVIDER.encode())
            ensure(session.lookup(definition) == expected, "restoring locked inputs failed")
            ensure(build.call_count == 1, "unchanged lock triggered repeated package elaboration")

            provider.write_bytes(moved.encode())
            packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
            with raises(InspectionError, msg="refreshed lock accepted the previous source digest"):
                session.lookup({**definition, "overlays": overlay})
            refreshed = {provider.as_uri(): hashlib.sha256(moved.encode()).hexdigest()}
            for _ in range(2):
                ensure(session.lookup({**definition, "overlays": refreshed}) == _expected(provider, moved, 2),
                       "refreshed lock retained an old source location")
            ensure(build.call_count == 2, "new lock should cause one new package elaboration")

            valid_lock = lock.read_bytes()
            lock.write_bytes(b"{}")
            with raises(ValueError, msg="invalid lock fell back to earlier navigation results"):
                session.lookup(definition)
            lock.write_bytes(valid_lock)
            ensure(session.lookup(definition) == _expected(provider, moved, 2),
                   "failed replacement poisoned the previous snapshot")


def _workspace_symbol_budget() -> None:
    with TemporaryDirectory(prefix="holdfast-workspace-symbols-") as tmp:
        workspace = Path(tmp)
        source = "module Many.Items;\n" + "".join(
            f"public definition Nat Item{index:03d}(Nat n) => n;\n" for index in range(256)
        ) + "public definition Nat Last(Nat n) => n;\n"
        _module(workspace, "many", "Many.Items", source)
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "many", "v1", lock)

        replies = _session(workspace, lock, [_symbols(2, ""), _symbols(3, "item")])
        ensure(cast("dict[str, object]", replies[2]["error"]).get("code") == -32803,
               "workspace symbol search presented an oversized result")
        symbols = cast("list[dict[str, object]]", replies[3]["result"])
        ensure([symbol["name"] for symbol in symbols] == [f"Item{index:03d}" for index in range(256)],
               "workspace symbol search did not return the exact budgeted result")


def _qualification_transcript() -> None:
    trial = lsp_workspace_clients
    with TemporaryDirectory(prefix="holdfast-definition-transcript-") as tmp:
        workspace = Path(tmp).resolve()
        client = workspace / "client" / "v1" / "editor.hf"
        provider = workspace / "provider" / "v1" / "editor.hf"
        for path, source in ((client, trial.DISK), (provider, trial.PROVIDER)):
            path.parent.mkdir(parents=True)
            path.write_bytes(source.encode("utf-8"))
        opened = _expected(provider, trial.PROVIDER, 1)
        column = _column(trial.DISK.splitlines()[2], "Count")
        use = _location(client, 2, column)
        symbols = [_count_symbol("Editor.Client", _expected(client, trial.DISK, 3)),
                   _count_symbol("Editor.Provider", opened)]
        capabilities = {"positionEncoding": "utf-16", "definitionProvider": True, "referencesProvider": True,
                        "workspaceSymbolProvider": True}
        from_client = "client_to_server"
        from_server = "server_to_client"
        frames: list[tuple[str, dict[str, object]]] = [
            (from_client, _request("initialize")),
            (from_server, {"id": 1, "result": {"capabilities": capabilities}}),
            (from_client, _open(client, trial.DISK)),
            (from_client, _definition(2, client, 2, column)),
            (from_server, {"id": 2, "result": opened}),
            (from_client, _references(3, client, 2, column)),
            (from_server, {"id": 3, "result": [use]}),
            (from_client, _symbols(20, "count")),
            (from_server, {"id": 20, "result": symbols}),
            (from_client, _change(client, 2, trial.DIRTY)),
            (from_client, _definition(4, client, 2, column)),
            (from_server, {"id": 4, "error": {"code": -32803}}),
            (from_client, _references(5, client, 2, column, include_declaration=True)),
            (from_server, {"id": 5, "error": {"code": -32803}}),
            (from_client, _symbols(21, "count")),
            (from_server, {"id": 21, "error": {"code": -32803}}),
            (from_client, _change(client, 3, trial.DISK)),
            (from_client, _definition(6, client, 2, column)),
            (from_server, {"id": 6, "result": opened}),
            (from_client, _references(7, client, 2, column, include_declaration=True)),
            (from_server, {"id": 7, "result": [use, opened]}),
            (from_client, _symbols(22, "count")),
            (from_server, {"id": 22, "result": symbols}),
        ]
        observation: dict[str, object] = {"fresh": opened, "dirty": -32803, "restored": opened, "source": trial.DISK,
                                         "references": [use], "dirty_references": -32803,
                                         "restored_references": [use, opened], "symbols": symbols,
                                         "dirty_symbols": -32803, "restored_symbols": symbols}

        def verify(records: list[tuple[str, dict[str, object]]]) -> None:
            wire = [{"index": index, "direction": direction, "message": {"jsonrpc": "2.0", **message}}
                    for index, (direction, message) in enumerate(records)]
            trial.verify_session({"exit_code": 0, "frames": wire}, observation, client.as_uri())

        verify(frames)
        controls: tuple[tuple[int, tuple[str, dict[str, object]], str], ...] = (
            (1, (from_server, {"id": 1, "result": {"capabilities": capabilities | {"positionEncoding": "utf-8"}}}),
             "server did not advertise UTF-16 navigation"),
            (5, (from_client, _notice("textDocument/didClose", {"textDocument": {"uri": client.as_uri()}})),
             "client closed the definition overlay early"),
            (10, (from_client, _definition(2, client, 2, column)), "concurrent or reused definition request id"),
            (13, (from_server, {"id": 5, "error": {"code": -32803}, "result": [use, opened]}),
             "dirty overlay retained a navigation result"),
            (15, (from_server, {"id": 21, "error": {"code": -32803}, "result": symbols}),
             "dirty overlay retained a navigation result"),
            (19, (from_client, _references(7, client, 2, column)), "wrong UTF-16 position or reference context"),
            (20, (from_server, {"id": 7, "result": [use]}), "navigation locations differ on the wire"),
            (21, (from_client, _symbols(22, "different")), "wrong workspace symbol query"),
            (22, (from_server, {"id": 22, "result": symbols[:1]}), "navigation locations differ on the wire"),
        )
        for index, replacement, expected in controls:
            changed = frames.copy()
            changed[index] = replacement
            with raises(ValueError, msg=f"invalid definition transcript accepted: {expected}") as raised:
                verify(changed)
            ensure(expected in str(raised.exception), f"unexpected transcript refusal: {raised.exception}")


def cases() -> list[Case]:
    return [
        Case("LSP locked workspace resolves definitions, references and symbols and refuses stale inputs",
             _locked_workspace, lane="toolchain"),
        Case("LSP navigation shares one checked closure and revalidates inputs", _navigation_reuse, lane="toolchain"),
        Case("LSP locked workspace symbol search refuses oversized results", _workspace_symbol_budget, lane="toolchain"),
        Case("LSP locked workspace qualification binds the editor transcript", _qualification_transcript),
    ]
