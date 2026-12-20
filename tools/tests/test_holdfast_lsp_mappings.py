# SPDX-License-Identifier: Apache-2.0
"""Navigate between a locked caller and a read-only JSON input."""

from contextlib import redirect_stderr
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import Mock

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_lsp_projection import _notice, _request
from tests.test_holdfast_lsp_workspace import (
    _at,
    _capabilities,
    _change,
    _column,
    _definition,
    _location,
    _open,
    _outline,
    _references,
    _rename,
    _session,
    _symbols,
)
from toolchain import lsp_workspace, packages
from toolchain.ast import MAX_SOURCE_BYTES
from toolchain.lsp import Server

_CONFIG = '{\r\n  "Enabled": true, "Other": 64, "Capacity": 64\r\n}\r\n'
_CLIENT = ("module Example.Caller;\r\nimport Data.Config as C;\r\n"
           "public definition Nat Capacity() => 1;\r\n"
           "public definition Nat Size() => /* 🚀 */ C.Capacity() + Capacity();\r\n")
_MANIFEST = """name = "example"
revision = "v1"
edition = "math-2"
target = "rocq-gallina"
inputs = ["config.json"]
dependencies = {}
[modules]
"Example.Caller" = "Caller.hf"
[mappings]
"Data.Config" = { input = "config.json", decoder = "scalar-json-v1" }
"""


def _input(path: Path, text: str) -> dict[str, object]:
    return _notice("textDocument/didOpen", {"textDocument": {
        "uri": path.as_uri(), "languageId": "json", "version": 1, "text": text,
    }})


def _overlay() -> None:
    path = TOOLS / "config.json"
    uri = path.as_uri()
    lookup = Mock(return_value=False)
    checker, inspector = Mock(), Mock()
    server = Server(checker=checker, inspector=inspector, workspace_lookup=lookup)
    server.handle(_request("initialize", {"capabilities": _capabilities(True)}))
    server.handle(_notice("initialized"))
    with redirect_stderr(StringIO()):
        server.handle(_input(path, " " * (MAX_SOURCE_BYTES + 1)))
    ensure(uri in server.desynchronized, "an oversized input disappeared from closure freshness checks")
    server.handle(_change(path, 2, _CONFIG))
    server.handle(_notice("workspace/didChangeWatchedFiles"))
    ensure(uri not in server.desynchronized and server.documents[uri].source == _CONFIG.encode(),
           "a full replacement did not recover the input overlay")
    reply, = server.handle(_at("hover", 2, path, 1, 0))
    ensure(reply["result"] is None and lookup.call_count == 1, "unexpected fallback for unbound JSON")
    for request in (_rename(3, path, 1, 0, "Other"), _at("completion", 4, path, 1, 0)):
        reply, = server.handle(request)
        ensure(cast("dict[str, object]", reply["error"])["code"] == -32803, "input exposed an editing service")
    ensure(not checker.called and not inspector.called and lookup.call_count == 1,
           "a JSON overlay reached the HoldFast source checker or editor")


def _navigation() -> None:
    with TemporaryDirectory(prefix="holdfast-mapped-lsp-") as tmp:
        workspace = Path(tmp).resolve()
        folder = workspace / "example" / "v1"
        folder.mkdir(parents=True)
        client, config, lock = folder / "Caller.hf", folder / "config.json", workspace / "lock.json"
        client.write_bytes(_CLIENT.encode())
        config.write_bytes(_CONFIG.encode())
        (folder / packages.MANIFEST).write_bytes(_MANIFEST.encode())
        packages.lock_package(TOOLS.parent, workspace, "example", "v1", lock)

        line = _CLIENT.splitlines()[3]
        column = _column(line, "C.Capacity") + 2
        local = _column(line, "+ Capacity") + 2
        origin = _CONFIG.splitlines()[1].rindex("64")
        declared = _location(config, 1, origin, "64")
        use = _location(client, 3, column, "Capacity")
        replies = _session(workspace, lock, [
            _open(client, _CLIENT), _definition(2, client, 3, column), _input(config, _CONFIG),
            _definition(3, client, 3, local), _references(4, client, 3, column, include_declaration=True),
            _references(5, config, 1, origin + 1), _references(6, config, 1, origin + 2),
            _at("hover", 7, config, 1, origin), _outline(8, config), _symbols(9, "capacity"),
            _at("prepareRename", 10, client, 3, column), _rename(11, client, 3, column, "Count"),
            _rename(12, config, 1, origin, "Count"), _rename(13, client, 3, local, "Count"),
            _change(config, 2, _CONFIG.replace("64", "65")), _definition(14, client, 3, column),
            _symbols(15, "capacity"), _change(config, 3, _CONFIG), _definition(16, client, 3, column),
            _at("hover", 17, client, 3, column),
        ], edits=True)
        ensure(replies[2]["result"] == declared == replies[16]["result"], "definition missed its exact JSON value")
        ensure(replies[3]["result"] == _location(client, 2, _column(_CLIENT.splitlines()[2], "Capacity"), "Capacity"),
               "a local declaration was confused with an imported input")
        ensure(replies[4]["result"] == [declared, use] and replies[5]["result"] == [use] and replies[6]["result"] == [],
               "mapped references lost an occurrence or exceeded the half-open range")
        detail = "definition Nat Capacity()\nModule Data.Config\nValue 64 from config.json:2"
        for identity, site in ((7, declared), (17, use)):
            ensure(replies[identity]["result"] == {"contents": {"kind": "plaintext", "value": detail},
                                                    "range": site["range"]},
                   "input hover lacks its checked signature, value or origin")
        for identity in (8, 9):
            symbols = cast("list[dict[str, object]]", replies[identity]["result"])
            ensure({"name": "Capacity", "kind": 12, "containerName": "Data.Config", "location": declared} in symbols,
                   "mapped symbol lacks an input location")
        ensure(replies[10]["result"] is None and replies[11]["result"] is None, "mapped rename offered an edit")
        edits, = cast("list[dict[str, object]]", cast("dict[str, object]", replies[13]["result"])["documentChanges"])
        ensure(edits["textDocument"] == {"uri": client.as_uri(), "version": 1},
               "local rename included a generated source or input")
        for identity in (12, 14, 15):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == -32803,
                   "a stale input or a direct JSON edit was accepted")
        ensure(config.read_bytes() == _CONFIG.encode(), "editor preview changed the locked input")

        session = lsp_workspace._WorkspaceSession(workspace, lock)
        request: dict[str, object] = {"uri": client.as_uri(), "method": "textDocument/definition",
                                      "offset": _CLIENT.encode().index(b"C.Capacity") + 2, "overlays": {}}
        ensure(session.lookup(request) == declared, "initial mapping location missing")
        config.write_bytes(b"\n" + _CONFIG.encode())
        with raises(ValueError, msg="a stale mapping survived an input-only layout change"):
            session.lookup(request)
        packages.lock_package(TOOLS.parent, workspace, "example", "v1", lock)
        ensure(session.lookup(request) == _location(config, 2, origin, "64"), "relocking retained an obsolete input span")

        proof = "public lemma FixedCapacity() ensures C.Capacity() == 64 proof { assert C.Capacity() == 64; }"
        mixed = _CLIENT + proof + "\r\n"
        config.write_bytes(_CONFIG.encode())
        client.write_bytes(mixed.encode())
        packages.lock_package(TOOLS.parent, workspace, "example", "v1", lock)
        replies = _session(workspace, lock, [
            _open(client, mixed), _input(config, _CONFIG),
            _at("hover", 2, client, 3, column), _at("hover", 3, client, 4, proof.rindex("C.Capacity") + 2),
            _at("hover", 4, client, 3, local), _at("signatureHelp", 5, client, 3, column + len("Capacity(")),
            _references(6, config, 1, origin), _rename(7, client, 3, local, "Count"),
        ], edits=True)
        for identity in (2, 3):
            hover = cast("dict[str, object]", replies[identity]["result"])
            ensure(hover["contents"] == {"kind": "plaintext", "value": detail},
                   "proof client lost the checked input hover")
        ensure(replies[4]["result"] is None and replies[5]["result"] is None,
               "incomplete reference coverage exposed other scalar discovery")
        for identity in (6, 7):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == -32803,
                   "incomplete reference coverage exposed references or rename")


def cases() -> list[Case]:
    return [Case("LSP treats JSON input overlays as read-only", _overlay),
            Case("LSP follows checked mappings in both directions and rejects stale inputs", _navigation, lane="toolchain")]
