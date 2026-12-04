# SPDX-License-Identifier: Apache-2.0
"""Check locked workspace navigation through the language server's real stdio path."""

import subprocess
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from tests.lsp_wire import frame, read_replies, server_command
from tests.test_holdfast_lsp_projection import _notice, _request
from toolchain import lsp_workspace_clients, packages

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
            _open(client, _CLIENT), _definition(2, client, 4, left), _definition(3, client, 4, right),
            _definition(4, client, 4, local), _definition(5, client, 4, _column(line, "/*")),
            _references(11, client, 4, left), _references(12, client, 4, right, include_declaration=True),
            _references(13, client, 4, local), _references(14, client, 4, _column(line, "/*")),
            _open(outside, _OUTSIDE), _definition(6, outside, 1, outside_column),
            _references(15, outside, 1, outside_column),
            _open(provider, dirty), _definition(7, client, 4, left), _references(16, client, 4, left),
            _change(provider, 2, _PROVIDER), _definition(8, client, 4, left),
            _references(17, provider, 1, _column(_PROVIDER.splitlines()[1], "Count"), include_declaration=True),
            _change(client, 2, _CLIENT.replace("M.Count", "O.Count")), _definition(9, client, 4, left),
            _references(18, client, 4, left),
            _change(client, 3, _CLIENT), _definition(10, client, 4, left),
        ])
        for identity, path, source, row in ((2, provider, _PROVIDER, 1), (3, other, _OTHER, 1),
                                            (4, client, _CLIENT, 3), (8, provider, _PROVIDER, 1),
                                            (10, provider, _PROVIDER, 1)):
            ensure(replies[identity].get("result") == _expected(path, source, row),
                   f"workspace resolver returned the wrong definition: {replies[identity]}")
        for identity in (5, 6):
            ensure("result" in replies[identity] and replies[identity]["result"] is None,
                   f"outside reference returned a definition: {replies[identity]}")
        for identity in (7, 9, 16, 18):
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
        navigation = [_open(client, _CLIENT), _definition(2, client, 4, left), _references(3, client, 4, left)]
        replies = _session(workspace, lock, navigation)
        for identity in (2, 3):
            ensure(cast("dict[str, object]", replies[identity].get("error", {})).get("code") == -32803,
                   f"navigation used a stale lock: {replies[identity]}")
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        replies = _session(workspace, lock, navigation)
        ensure(replies[2].get("result") == _expected(provider, dirty, 1),
               f"definition unavailable after relocking: {replies[2]}")
        ensure(replies[3].get("result") == [_location(client, 4, left)],
               f"references unavailable after relocking: {replies[3]}")

        unsupported = _CLIENT.replace("Other.Core as O", "Other.Core {Count as Extra}").replace("O.Count", "Extra")
        client.write_bytes(unsupported.encode())
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        replies = _session(workspace, lock, [_open(client, unsupported), *navigation[1:]])
        ensure(replies[2].get("result") == _expected(provider, dirty, 1), "incomplete scope broke definitions")
        ensure(cast("dict[str, object]", replies[3].get("error", {})).get("code") == -32803,
               f"incomplete reference coverage passed: {replies[3]}")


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
        capabilities = {"positionEncoding": "utf-16", "definitionProvider": True, "referencesProvider": True}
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
            (from_client, _change(client, 2, trial.DIRTY)),
            (from_client, _definition(4, client, 2, column)),
            (from_server, {"id": 4, "error": {"code": -32803}}),
            (from_client, _references(5, client, 2, column, include_declaration=True)),
            (from_server, {"id": 5, "error": {"code": -32803}}),
            (from_client, _change(client, 3, trial.DISK)),
            (from_client, _definition(6, client, 2, column)),
            (from_server, {"id": 6, "result": opened}),
            (from_client, _references(7, client, 2, column, include_declaration=True)),
            (from_server, {"id": 7, "result": [use, opened]}),
        ]
        observation: dict[str, object] = {"fresh": opened, "dirty": -32803, "restored": opened, "source": trial.DISK,
                                         "references": [use], "dirty_references": -32803,
                                         "restored_references": [use, opened]}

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
            (8, (from_client, _definition(2, client, 2, column)), "concurrent or reused definition request id"),
            (11, (from_server, {"id": 5, "error": {"code": -32803}, "result": [use, opened]}),
             "dirty overlay retained a navigation result"),
            (15, (from_client, _references(7, client, 2, column)), "wrong UTF-16 position or reference context"),
            (16, (from_server, {"id": 7, "result": [use]}), "navigation locations differ on the wire"),
        )
        for index, replacement, expected in controls:
            changed = frames.copy()
            changed[index] = replacement
            with raises(ValueError, msg=f"invalid definition transcript accepted: {expected}") as raised:
                verify(changed)
            ensure(expected in str(raised.exception), f"unexpected transcript refusal: {raised.exception}")


def cases() -> list[Case]:
    return [
        Case("LSP locked workspace resolves definitions and references and refuses stale inputs",
             _locked_workspace, lane="toolchain"),
        Case("LSP locked workspace qualification binds the editor transcript", _qualification_transcript),
    ]
