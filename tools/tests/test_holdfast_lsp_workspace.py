# SPDX-License-Identifier: Apache-2.0
"""Check locked workspace definitions through the language server's real stdio path."""

import subprocess
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure
from tests.lsp_wire import frame, read_replies, server_command
from tests.test_holdfast_lsp_projection import _notice, _request
from toolchain import packages

_PROVIDER = "module Measure.Core;\r\npublic definition Nat /* 🚀 */ Count(Nat n) => n + 1;\r\n"
_OTHER = "module Other.Core;\npublic definition Nat Count(Nat n) => n + 2;\n"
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
        replies = _session(workspace, lock, [
            _open(client, _CLIENT), _definition(2, client, 4, left), _definition(3, client, 4, right),
            _definition(4, client, 4, local), _definition(5, client, 4, _column(line, "/*")),
            _open(outside, _CLIENT), _definition(6, outside, 4, left),
            _open(provider, dirty), _definition(7, client, 4, left),
            _change(provider, 2, _PROVIDER), _definition(8, client, 4, left),
            _change(client, 2, _CLIENT.replace("M.Count", "O.Count")), _definition(9, client, 4, left),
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
        for identity in (7, 9):
            ensure(cast("dict[str, object]", replies[identity].get("error", {})).get("code") == -32803,
                   f"definition used stale overlay data: {replies[identity]}")
        ensure(client.read_bytes() == _CLIENT.encode() and provider.read_bytes() == _PROVIDER.encode(),
               "read-only lookup changed package bytes")

        provider.write_bytes(dirty.encode())
        replies = _session(workspace, lock, [_open(client, _CLIENT), _definition(2, client, 4, left)])
        ensure(cast("dict[str, object]", replies[2].get("error", {})).get("code") == -32803,
               f"definition used a stale lock: {replies[2]}")
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        replies = _session(workspace, lock, [_open(client, _CLIENT), _definition(2, client, 4, left)])
        ensure(replies[2].get("result") == _expected(provider, dirty, 1),
               f"definition unavailable after relocking: {replies[2]}")


def cases() -> list[Case]:
    return [Case("LSP locked workspace resolves definitions and refuses stale inputs", _locked_workspace,
                 lane="toolchain")]
