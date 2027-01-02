# SPDX-License-Identifier: Apache-2.0
"""Check locked workspace navigation through the language server's real stdio path."""

import hashlib
import subprocess
from contextlib import redirect_stderr
from io import BytesIO, StringIO
from pathlib import Path
from typing import cast
from unittest.mock import Mock, patch

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from tests.lsp_wire import frame, read_replies, server_command
from tests.test_holdfast_lsp_projection import _error_code, _notice, _request
from toolchain import elaborate, lsp_workspace, lsp_workspace_clients, packages, parser
from toolchain.ast import MAX_SOURCE_BYTES
from toolchain.inspection_facts import InspectionError
from toolchain.lsp import Server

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


def _at(method: str, identity: int, path: Path, line: int, character: int) -> dict[str, object]:
    return _request(f"textDocument/{method}", {"textDocument": {"uri": path.as_uri()},
                                              "position": {"line": line, "character": character}}, identity)


def _definition(identity: int, path: Path, line: int, character: int) -> dict[str, object]:
    return _at("definition", identity, path, line, character)


def _outline(identity: int, path: Path) -> dict[str, object]:
    return _request("textDocument/documentSymbol", {"textDocument": {"uri": path.as_uri()}}, identity)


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


def _capabilities(edits: bool) -> dict[str, object]:
    return {"workspace": {"workspaceEdit": {"documentChanges": edits}},
            "textDocument": {"codeAction": {"codeActionLiteralSupport": {"codeActionKind": {"valueSet": ["quickfix"]}}}}}


def _fix(identity: int, path: Path, row: int, column: int, kind: str = "quickfix") -> dict[str, object]:
    point = {"line": row, "character": column}
    return _request("textDocument/codeAction", {"textDocument": {"uri": path.as_uri()},
                                                "range": {"start": point, "end": point},
                                                "context": {"diagnostics": [], "only": [kind]}}, identity)


def _session(workspace: Path, lock: Path, messages: list[dict[str, object]], *,
             edits: bool = False) -> dict[object, dict[str, object]]:
    wire = [_request("initialize", {"capabilities": _capabilities(edits)}), _notice("initialized"), *messages,
            _request("shutdown", identity=99), _notice("exit")]
    process = subprocess.run([*server_command(), "--package-definition", str(workspace), str(lock)],
                             input=b"".join(map(frame, wire)), capture_output=True, timeout=120, check=False)
    ensure(process.returncode == 0 and not process.stderr, f"workspace LSP server failed: {process.stderr!r}")
    return {reply["id"]: reply for reply in read_replies(BytesIO(process.stdout)) if "id" in reply}


def _expected(path: Path, source: str, line: int) -> dict[str, object]:
    start = _column(source.splitlines()[line], "Count")
    return _location(path, line, start)


def _location(path: Path, line: int, start: int, spelling: str = "Count") -> dict[str, object]:
    return {"uri": path.as_uri(), "range": {"start": {"line": line, "character": start},
                                           "end": {"line": line, "character": start + len(spelling)}}}


def _oversized_provider() -> None:
    caller, provider = TOOLS / "Caller.hf", TOOLS / "Provider.hf"
    uri = provider.as_uri()
    lookup = Mock(return_value=None)
    server = Server(workspace_lookup=lookup, workspace_checker=Mock(return_value={}))
    server.handle(_request("initialize"))
    server.handle(_notice("initialized"))
    server.handle(_open(caller, _CLIENT))
    with redirect_stderr(StringIO()):
        publications = server.handle(_open(provider, " " * (MAX_SOURCE_BYTES - 1) + "é"))
    ensure(server.desynchronized == {uri} and server.documents[uri].text == "",
           "oversized provider disappeared from package freshness checks")
    ensure(any(p["params"] == {"uri": caller.as_uri(), "version": 1, "diagnostics": []} for p in publications),
           "oversized provider did not withdraw caller diagnostics")
    ensure(_error_code(server.handle(_definition(2, provider, 0, 0))) == -32801,
           "oversized provider appeared synchronized")
    server.handle(_definition(3, caller, 4, 0))
    ensure(lookup.call_args is not None and lookup.call_args.args[4] == {uri},
           "caller lookup could fall back to stale provider bytes")
    server.handle(_change(provider, 2, _PROVIDER))
    ensure(not server.desynchronized and server.documents[uri].text == _PROVIDER,
           "full replacement did not restore provider synchronization")


def _locked_workspace() -> None:
    with temporary_directory(prefix="holdfast-workspace-") as workspace:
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
                      _symbols(4, "count"), _at("hover", 5, client, 4, left),
                      _at("signatureHelp", 6, client, 4, left + 6), _outline(7, client)]
        replies = _session(workspace, lock, navigation)
        for identity in (2, 3, 4, 5, 6, 7):
            ensure(cast("dict[str, object]", replies[identity].get("error", {})).get("code") == -32803,
                   f"navigation used a stale lock: {replies[identity]}")
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        replies = _session(workspace, lock, navigation)
        ensure(replies[2].get("result") == _expected(provider, dirty, 1),
               f"definition unavailable after relocking: {replies[2]}")
        ensure(replies[3].get("result") == [_location(client, 4, left)],
               f"references unavailable after relocking: {replies[3]}")
        ensure(replies[4].get("result") == expected_symbols, "workspace symbols unavailable after relocking")
        ensure(bool(replies[5].get("result")) and bool(replies[6].get("result"))
               and replies[7].get("result") == all_symbols[-2:],
               "scalar discovery unavailable after relocking")

        unsupported = _CLIENT.replace("Other.Core as O", "Other.Core {Count as Extra}").replace("O.Count", "Extra")
        client.write_bytes(unsupported.encode())
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        replies = _session(workspace, lock, [_open(client, unsupported), *navigation[1:]])
        ensure(replies[2].get("result") == _expected(provider, dirty, 1), "incomplete scope broke definitions")
        ensure(cast("dict[str, object]", replies[3].get("error", {})).get("code") == -32803,
               f"incomplete reference coverage passed: {replies[3]}")
        ensure(replies[5]["result"] is None and replies[6]["result"] is None and replies[7]["result"] == all_symbols[-2:],
               "uncovered closure projected a scalar signature or lost its document symbols")


def _scalar_discovery() -> None:
    with temporary_directory(prefix="holdfast-discovery-") as workspace:
        provider_text = "module Measure.Core;\npublic definition Nat Count(Nat base, Nat step) => base + step;\n"
        provider = _module(workspace, "measure", "Measure.Core", provider_text)
        line = "public definition Nat Total(Nat n) => /* 🚀 */ M.Count /* ( */ (Count(n) /* , */, Zero());"
        source = ("module Scale.App;\r\nimport Measure.Core as M;\r\npublic definition Nat Count(Nat value) => value;\r\n"
                  f"public definition Nat Zero() => 0;\r\n{line}\r\n")
        client = _module(workspace, "scale", "Scale.App", source, 'measure = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        outer, inner = _column(line, "M.Count") + 2, _column(line, "Count(n)")
        second = _column(line, "Zero()")
        replies = _session(workspace, lock, [
            _open(client, source), _at("hover", 2, client, 4, outer + 1), _at("hover", 3, client, 4, inner),
            _at("hover", 4, client, 4, inner + 6), _at("hover", 5, client, 4, outer + 5),
            _at("signatureHelp", 6, client, 4, inner + 6), _at("signatureHelp", 7, client, 4, second),
            _at("signatureHelp", 8, client, 4, second + 5), _at("signatureHelp", 9, client, 4, outer + 9),
            _at("signatureHelp", 10, client, 4, second - 3), _outline(11, client),
            _open(provider, provider_text + "// changed"), _at("hover", 12, client, 4, outer),
            _at("signatureHelp", 13, client, 4, second), _outline(14, client),
            _change(provider, 2, provider_text), _at("hover", 15, client, 4, outer), _outline(16, client),
        ])
        imported = "definition Nat Count(Nat base, Nat step)"
        local = "definition Nat Count(Nat value)"
        for identity, start, width, detail in ((2, outer, 5, imported + "\nModule Measure.Core"),
                                                (3, inner, 5, local + "\nModule Scale.App"),
                                                (4, inner + 6, 1, "Nat n\nModule Scale.App")):
            expected = {"contents": {"kind": "plaintext", "value": detail},
                        "range": {"start": {"line": 4, "character": start}, "end": {"line": 4, "character": start + width}}}
            ensure(replies[identity]["result"] == expected, f"wrong locked hover: {replies[identity]}")
        ensure(replies[5]["result"] is None and replies[9]["result"] is None, "comment or whitespace selected")
        for identity, label, active in ((6, local, 0), (7, imported, 1), (8, "definition Nat Zero()", None),
                                        (10, imported, 0)):
            reply = cast("dict[str, object]", replies[identity]["result"])
            signature, = cast("list[dict[str, object]]", reply["signatures"])
            ensure(signature["label"] == label and reply.get("activeParameter") == active
                   and ("activeParameter" in reply) == (active is not None), f"incorrect nested call: {reply}")
        for identity in (12, 13, 14):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == -32803,
                   f"workspace projected stale discovery facts: {replies[identity]}")
        ensure(replies[2]["result"] == replies[15]["result"] and replies[11]["result"] == replies[16]["result"],
               "locked discovery did not recover after restoring a dependency")


def _recover_imported_call() -> None:
    with temporary_directory(prefix="holdfast-call-completion-") as workspace:
        provider = _module(workspace, "measure", "Measure.Core", _PROVIDER)
        _module(workspace, "other", "Other.Core", _OTHER)
        client = _module(workspace, "scale", "Scale.App", _CLIENT, 'measure = "v1"\nother = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        line = _CLIENT.splitlines()[4]
        left = _column(line, "M.Count") + 2
        right = _column(line, "O.Count") + 2
        prefix = _CLIENT.replace("M.Count", "M.Co")
        messages = [
            _open(client, prefix), _at("completion", 2, client, 4, left + 2),
            _at("completion", 3, client, 4, left + 1), _at("hover", 4, client, 4, left),
            _change(client, 2, prefix.replace("M.Co", "M.Cx")), _at("completion", 5, client, 4, left + 2),
            _change(client, 3, prefix.replace("O.Count", "M.Count")), _at("completion", 6, client, 4, left + 2),
            _change(client, 4, _CLIENT.replace("O.Count", "O.")), _at("completion", 7, client, 4, right),
            _open(provider, _PROVIDER + "// unsaved"), _at("completion", 8, client, 4, right),
            _change(provider, 2, _PROVIDER), _at("completion", 9, client, 4, right),
            _change(client, 5, _CLIENT), _at("completion", 10, client, 4, right),
            _definition(11, client, 4, left),
        ]
        replies = _session(workspace, lock, messages)
        for identity, start, width, module in ((2, left, 2, "Measure.Core"), (7, right, 0, "Other.Core"),
                                               (9, right, 0, "Other.Core")):
            span = {"start": {"line": 4, "character": start}, "end": {"line": 4, "character": start + width}}
            item = {"label": "Count", "kind": 3, "detail": f"definition Nat Count(Nat n)\nModule {module}",
                    "textEdit": {"range": span, "newText": "Count"}}
            ensure(replies[identity]["result"] == {"isIncomplete": True, "items": [item]},
                   f"wrong locked completion: {replies[identity]}")
        for identity in (3, 4, 5, 6, 8):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == -32803,
                   f"unsupported repair bypassed a stale overlay: {replies[identity]}")
        ensure(replies[10]["result"] == {"isIncomplete": True, "items": []}
               and replies[11]["result"] == _expected(provider, _PROVIDER, 1), "completed call retained repair state")
        provider.write_bytes((_PROVIDER + "// changed").encode())
        stale = _session(workspace, lock, messages[:2])
        ensure(cast("dict[str, object]", stale[2]["error"])["code"] == -32803,
               "stale locked dependency supplied a completion")


def _recover_argument() -> None:
    with temporary_directory(prefix="holdfast-call-fix-") as workspace:
        provider = _module(workspace, "measure", "Measure.Core", _PROVIDER)
        source = ("module Scale.App;\r\nimport Measure.Core as M;\r\n"
                  "public definition Nat Total(Nat limit) => /* 🚀 */ M.Count(M.Count(limit) + 1);\r\n")
        client = _module(workspace, "scale", "Scale.App", source, 'measure = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        partial = source.replace("Count(limit)", "Count(li)")
        column = _column(source.splitlines()[2], "limit) +") + 2
        start = _column(source.splitlines()[2], "M.Count(M") + len("M.Count(")
        messages = [_open(client, partial), _at("completion", 2, client, 2, column),
                    _fix(3, client, 2, column), _fix(4, client, 2, column - 1),
                    _fix(5, client, 2, column, "refactor"), _open(provider, _PROVIDER + "// changed"),
                    _fix(6, client, 2, column), _change(provider, 2, _PROVIDER),
                    _change(client, 8, source.replace("M.Count(limit) + 1", "")), _fix(7, client, 2, start),
                    _change(client, 9, partial + "// unrelated"), _fix(8, client, 2, column),
                    _change(client, 10, source), _fix(9, client, 2, column)]
        replies = _session(workspace, lock, messages, edits=True)
        for identity, version, cursor, text in ((3, 1, column, "mit"), (7, 8, start, "M.Count(limit) + 1")):
            point = {"line": 2, "character": cursor}
            insertion = {"range": {"start": point, "end": point}, "newText": text}
            edit = {"documentChanges": [{"textDocument": {"uri": client.as_uri(), "version": version},
                                          "edits": [insertion]}]}
            ensure(replies[identity].get("result") == [{"title": "Restore argument 1 of Count from locked source",
                                                       "kind": "quickfix", "edit": edit}],
                   f"wrong checked argument repair: {replies[identity]}")
            if identity == 3:
                item = {"label": "limit", "kind": 12, "detail": "definition Nat Count(Nat n)\nModule Measure.Core",
                        "textEdit": insertion}
                ensure(replies[2].get("result") == {"isIncomplete": True, "items": [item]},
                       f"wrong argument completion: {replies[2]}")
        for identity in (4, 6, 8):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == -32803,
                   f"locked repair ignored input changes: {replies[identity]}")
        ensure(replies[5].get("result") == replies[9].get("result") == [],
               "excluded action or already repaired source received a quick fix")
        unversioned = _session(workspace, lock, messages[:3])
        ensure(cast("dict[str, object]", unversioned[3]["error"])["code"] == -32803,
               "client lacking document versions got a workspace quick fix")


def _recover_call_delimiters() -> None:
    with temporary_directory(prefix="holdfast-delimiter-fix-") as workspace:
        provider_source = _PROVIDER.replace("(Nat n) => n + 1", "(Nat n, Nat step) => n + step")
        provider = _module(workspace, "measure", "Measure.Core", provider_source)
        source = ("module Scale.App;\r\nimport Measure.Core as M;\r\n"
                  "definition Nat Local(Nat n) => n;\r\n"
                  "public definition Nat Total(Nat n) => /* 🚀 */ M.Count(Local(n), /* comma , */ 1);\r\n")
        client = _module(workspace, "scale", "Scale.App", source, 'measure = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        line = source.splitlines()[3]
        cases = (("Local(n)", len("Local"), "(", "Local", "Nat n", "Scale.App"),
                 ("), /*", 1, ",", "Count", "Nat n, Nat step", "Measure.Core"),
                 ("1);", 1, ")", "Count", "Nat n, Nat step", "Measure.Core"))
        messages = [_open(client, source)]
        expected: list[tuple[int, dict[str, object], dict[str, object]]] = []
        for version, (spelling, index, token, name, parameters, module) in enumerate(cases, 2):
            start = source.index(spelling) + index
            column = _column(line, spelling) + index
            changed = source[:start] + source[start + 1:]
            point = {"line": 3, "character": column}
            insertion = {"range": {"start": point, "end": point}, "newText": token}
            item: dict[str, object] = {
                "label": token, "kind": 24, "detail": f"definition Nat {name}({parameters})\nModule {module}",
                "textEdit": insertion,
            }
            edit = {"documentChanges": [{"textDocument": {"uri": client.as_uri(), "version": version},
                                          "edits": [insertion]}]}
            fix: dict[str, object] = {
                "title": f"Restore '{token}' in the call to {name} from locked source", "kind": "quickfix", "edit": edit,
            }
            identity = version * 3
            messages.extend((_change(client, version, changed), _at("completion", identity, client, 3, column),
                             _fix(identity + 1, client, 3, column), _fix(identity + 2, client, 3, column - 1)))
            expected.append((identity, item, fix))
        closing = _column(line, "1);") + 1
        missing = source.replace("1);", "1;")
        messages.extend((_change(client, 5, missing + "// unrelated"), _fix(15, client, 3, closing),
                         _change(client, 6, source.replace("comma ,", "comma ")),
                         _fix(16, client, 3, _column(line, "comma ,") + len("comma ")),
                         _change(client, 7, missing), _open(provider, provider_source + "// unsaved"),
                         _fix(17, client, 3, closing)))
        replies = _session(workspace, lock, messages, edits=True)
        for identity, item, fix in expected:
            ensure(replies[identity].get("result") == {"isIncomplete": True, "items": [item]},
                   f"wrong delimiter completion: {replies[identity]}")
            ensure(replies[identity + 1].get("result") == [fix], f"wrong delimiter quick fix: {replies[identity + 1]}")
        for identity in (8, 11, 14, 15, 16, 17):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == -32803,
                   f"delimiter repair accepted changed input: {replies[identity]}")


def _recover_call_tail() -> None:
    with temporary_directory(prefix="holdfast-call-tail-") as workspace:
        provider = _PROVIDER.replace("(Nat n) => n + 1", "(Nat n, Nat step) => n + step")
        _module(workspace, "measure", "Measure.Core", provider)
        line = "public definition Nat Pick(Nat x, Nat y) => /* 🚀 */ M.Count(Local(x), /* , */ 3);"
        source = ("module Scale.App;\r\nimport Measure.Core as M;\r\n"
                  f"definition Nat Local(Nat n) => n;\r\n{line}\r\n")
        client = _module(workspace, "scale", "Scale.App", source, 'measure = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        messages = [_open(client, source)]
        cases = (("Local(x), /* , */ 3)", "Count", 0), (" /* , */ 3", "Count", 1), ("x)", "Local", 0))
        for version, (gap, _, _) in enumerate(cases, 2):
            column = _column(line, gap)
            messages.extend((_change(client, version, source.replace(line, line.replace(gap, ""))),
                             _at("signatureHelp", version * 2, client, 3, column),
                             _fix(version * 2 + 1, client, 3, column)))
        local = _column(line, "Local") + 2
        messages.extend((_change(client, 5, source.replace("Local(x)", "Lo(x)")), _fix(10, client, 3, local),
                         _change(client, 6, source.replace("Local(x), /* , */ 3)", "") + "// unrelated"),
                         _at("signatureHelp", 11, client, 3, local - 2), _fix(12, client, 3, local - 2)))
        replies = _session(workspace, lock, messages, edits=True)
        for version, (gap, name, active) in enumerate(cases, 2):
            signature = cast("dict[str, object]", replies[version * 2]["result"])
            choice, = cast("list[dict[str, object]]", signature["signatures"])
            ensure(signature["activeParameter"] == active and str(choice["label"]).startswith(f"definition Nat {name}("),
                   f"gap selected the wrong call or parameter: {signature}")
            point = {"line": 3, "character": _column(line, gap)}
            edit = {"range": {"start": point, "end": point}, "newText": gap}
            document = {"uri": client.as_uri(), "version": version}
            ensure(replies[version * 2 + 1].get("result") == [{
                "title": f"Restore the rest of the call to {name} from locked source", "kind": "quickfix",
                "edit": {"documentChanges": [{"textDocument": document, "edits": [edit]}]},
            }], f"wrong call tail: {replies[version * 2 + 1]}")
        fix, = cast("list[dict[str, object]]", replies[10]["result"])
        ensure(fix["title"] == "Restore Local from locked source", "local callee lacked a locked edit")
        for identity in (11, 12):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == -32803,
                   "call recovery accepted another overlay change")


def _compare_replays(session: lsp_workspace._WorkspaceSession, request: dict[str, object],
                     provider: bytes, alternatives: int) -> lsp_workspace.Answer:
    """Compare cached and fresh candidate checks for one provider and one caller."""
    check = lsp_workspace._PackageRequest.check

    def fresh(batch: lsp_workspace._PackageRequest, navigation: lsp_workspace.Navigation, *,
              closure: packages.Closure | None = None, inspection: packages.Inspection | None = None
              ) -> tuple[bytes, packages.Closure, dict[str, lsp_workspace.CheckedElaboration]]:
        batch.syntax.clear()
        return check(batch, navigation, closure=closure, inspection=inspection)

    # A proof request always checks the original package and parses the hole.
    # Argument requests here start with a warm navigation snapshot.
    proof = int("proof" in request)
    builds = alternatives + proof
    with (patch.object(lsp_workspace._PackageRequest, "check", fresh),
          patch.object(lsp_workspace._PackageRequest, "alternatives", lambda batch, _module, _count: batch),
          patch.object(elaborate, "_elaborate_module", wraps=elaborate._elaborate_module) as check_module,
          patch.object(parser, "parse_source", wraps=parser.parse_source) as parse):
        expected = session.lookup(request)
        ensure(parse.call_count == 2 * builds + proof, "unexpected fresh package parse count")
        ensure(check_module.call_count == 2 * builds + proof, "unexpected fresh module check count")
    with (patch.object(parser, "cached_build", wraps=parser.cached_build) as lease,
          patch.object(parser, "parse_source", wraps=parser.parse_source) as parse,
          patch.object(packages, "recheck_locked_inputs", wraps=packages.recheck_locked_inputs) as recheck,
          patch.object(elaborate, "_elaborate_module", wraps=elaborate._elaborate_module) as check_module):
        result = session.lookup(request)
        sources = [call.args[1] for call in parse.call_args_list]
        ensure(lease.call_count == 1 and sources.count(provider) == 1 and len(sources) == 1 + builds + proof,
               f"unexpected parser work for {alternatives} alternatives: {lease.call_count} leases, {len(sources)} parses")
        checks = [call.args[0].elaborator.protocol.source for call in check_module.call_args_list]
        ensure(checks.count(provider) == 1 + proof and len(checks) == 1 + builds + 2 * proof,
               f"unexpected provider or edited module checks for {alternatives} alternatives: {len(checks)}")
        ensure(recheck.call_count == 2 + (proof if alternatives == 1 else 0),
               "speculative checks skipped final lock validation or repeated it for each alternative")
    ensure(result == expected, "sharing providers changed the ordered edits")
    return result


def _provider_isolation() -> None:
    from tests.test_holdfast_elaborate import _NAT, _call, _Fixture, _import_decl, _natural
    from tests.test_holdfast_import_reads import _caller, _definition
    from toolchain.ast import HoldFastError
    from toolchain.elaborate_types import PackagePolicy, PackageScope
    from toolchain.package_navigation import Navigation

    downstream = _Fixture("Reader")
    _import_decl(downstream, "Client", items=(("Use", "Read"),))
    downstream.definition("Answer", _NAT, (), _call("Read", _natural(3)))
    inputs = [downstream.response(), _caller().response(), _definition(1).response()]
    scopes = {name: PackageScope(name, frozenset({"Provider", "Client"}))
              for name in ("Provider", "Client", "Reader")}
    replay = elaborate.ProviderReplay("Client")
    expected_nav = Navigation()
    expected = elaborate.elaborate_package(inputs, scopes=scopes, require_word_proofs=True, navigation=expected_nav)
    limit = sum(len(output.gallina.encode()) for output in expected.values())

    def check(*, checks: int, budget: int = limit) -> None:
        nav = Navigation()
        with patch.object(elaborate, "_elaborate_module", wraps=elaborate._elaborate_module) as calls:
            outputs = elaborate.elaborate_package(inputs, scopes=scopes, require_word_proofs=True, navigation=nav,
                                                  output_limit=budget, _providers=replay)
        ensure(outputs == expected and nav == expected_nav and calls.call_count == checks,
               "prefix reuse changed the emitted package, navigation or rechecked suffix")
        # A later branch must be isolated from both the first and subsequent clients.
        providers = calls.call_args_list[-1].kwargs["available_modules"]
        providers["Provider"].globals.clear()
        nav.declarations.clear()

    check(checks=3)
    check(checks=2)
    check(checks=2)
    with patch.object(elaborate._ProviderState, "fork", side_effect=RecursionError):
        check(checks=3)
    check(checks=3, budget=limit + 1)

    def refused(fragment: str, *, budget: int = limit) -> None:
        errors = []
        for providers in (None, replay):
            with raises(HoldFastError, msg="invalid provider or downstream module was accepted") as raised:
                elaborate.elaborate_package(inputs, scopes=scopes, require_word_proofs=True, navigation=Navigation(),
                                            output_limit=budget, _providers=providers)
            error = raised.exception
            errors.append((error.kind, error.message, error.source_module, error.line, error.column))
        ensure(errors[0] == errors[1] and fragment in errors[0][1], f"prefix changed refusal: {errors}")

    refused("combined package Gallina", budget=limit - 1)
    original = inputs[-1]
    inputs[-1] = _definition(12).response()
    refused("combined package Gallina")
    inputs[-1] = original[0], {**original[1], "source_sha256": "0" * 64}
    refused("source binding")
    inputs[-1] = original
    larger = _caller()
    larger.definition("Extra", _NAT, (), _natural(1))
    inputs[1] = larger.response()
    refused("combined package Gallina")
    inputs[1] = _Fixture("Client").response()
    refused("Use")
    inputs[1] = _caller().response()
    check(checks=2)
    scopes["Provider"] = PackageScope("Provider", frozenset(), policy=PackagePolicy(forbid_calls=("Missing.Use",)))
    refused("unknown module")


def _argument_replay() -> None:
    with temporary_directory(prefix="holdfast-argument-replay-") as workspace:
        provider = _module(workspace, "measure", "Measure.Core", _PROVIDER)
        names = [f"arg{i}n" for i in range(7)]
        params = ", ".join(f"Nat {name}" for name in names)
        source = ("module Scale.App; import Measure.Core as M; "
                  f"public definition Nat Pick({params}, bool arg7b) => M.Count(1);")
        client = _module(workspace, "scale", "Scale.App", source, 'measure = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        session = lsp_workspace._WorkspaceSession(workspace, lock)
        session.lookup({"query": "Count", "overlays": {}})
        for prefix, count in (("arg0", 1), ("arg", 8)):
            partial = source.replace("Count(1)", f"Count({prefix})")
            probe: dict[str, object] = {
                "uri": client.as_uri(), "method": "textDocument/completion", "source": partial,
                "offset": partial.index(");"), "overlays": {client.as_uri(): hashlib.sha256(partial.encode()).hexdigest()},
            }
            result = cast("dict[str, object]", _compare_replays(session, probe, _PROVIDER.encode(), count))
            labels = [item["label"] for item in cast("list[dict[str, object]]", result["items"])]
            ensure(labels == names[:count], "included a wrong-type argument or lost a valid binding")

        parse = parser.parse_source

        def change_provider(build: parser.Build, data: bytes, *, surface: bool = False) -> dict[str, parser.Json]:
            if b"M.Count(arg7b)" in data:
                provider.write_bytes(_PROVIDER.replace("+ 1", "+ 2").encode())
            return parse(build, data, surface=surface)

        with (patch.object(parser, "parse_source", change_provider),
              raises(ValueError, msg="published earlier matches after a provider changed during the last refusal")):
            session.lookup(probe)
        provider.write_bytes(_PROVIDER.encode())
        ensure(session.lookup(probe) == result, "failed request poisoned the restored package")


def _complete_parameter_argument() -> None:
    with temporary_directory(prefix="holdfast-parameter-") as workspace:
        provider = _module(workspace, "measure", "Measure.Core", _PROVIDER)
        line = "    /* 🚀 */ Local(M.Count(1)) + Local(limit);"
        source = ("module Scale.App;\r\nimport Measure.Core as M;\r\n"
                  "definition Nat Local(Nat litter) => litter;\r\n"
                  "public definition Nat Pick(Nat limit, bool live, Nat line) =>\r\n"
                  f"{line}\r\npublic definition Nat Later(Nat lit) => Local(lit);\r\n")
        client = _module(workspace, "scale", "Scale.App", source, 'measure = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        saved = lock.read_bytes()
        partial = source.replace("Count(1)", "Count(li)")
        column = _column(line, "1)") + 2
        local = _column(line, "M.Count") + 2
        request = [_open(client, partial), _at("completion", 2, client, 4, column)]
        replies = _session(workspace, lock, [
            *request, _fix(3, client, 4, column), _at("signatureHelp", 4, client, 4, column),
            _change(client, 2, partial.replace("Count(li)", "Count(liv)")), _fix(5, client, 4, column + 1),
            _change(client, 3, partial.replace("Local(limit)", "Local(line)")), _fix(6, client, 4, column),
            _change(client, 4, partial), _open(provider, _PROVIDER + "// dirty"),
            _fix(7, client, 4, column), _at("signatureHelp", 8, client, 4, column),
            _change(provider, 2, _PROVIDER), _change(client, 5, source.replace("M.Count(1)", "li")),
            _at("completion", 9, client, 4, local), _at("signatureHelp", 10, client, 4, local),
            _change(client, 6, source), _definition(11, client, 4, local),
        ], edits=True)
        for identity, help_id, start, signature in ((2, 4, column, "definition Nat Count(Nat n)\nModule Measure.Core"),
                                                    (9, 10, local, "definition Nat Local(Nat litter)\nModule Scale.App")):
            span = _location(client, 4, start - 2, "li")["range"]
            expected = [{"label": name, "kind": 6, "detail": f"Nat {name}\n{signature}",
                         "textEdit": {"range": span, "newText": name}} for name in ("limit", "line")]
            ensure(replies[identity].get("result") == {"isIncomplete": True, "items": expected},
                   f"wrong parameter binding or type: {replies[identity]}")
            result = cast("dict[str, object]", replies[help_id]["result"])
            first, = cast("list[dict[str, object]]", result["signatures"])
            ensure(first["label"] == signature.splitlines()[0] and result["activeParameter"] == 0,
                   f"wrong signature after changing argument width: {result}")
        fixes = cast("list[dict[str, object]]", replies[3]["result"])
        ensure([item["title"] for item in fixes] == [f"Pass {name} as argument 1 of Count" for name in ("limit", "line")],
               "quick fixes included an out-of-scope or wrong-type parameter")
        for identity in (5, 6, 7, 8):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == -32803,
                   "typed completion accepted incompatible types or stale inputs")
        ensure(replies[11]["result"] == _expected(provider, _PROVIDER, 1)
               and client.read_bytes() == source.encode() and lock.read_bytes() == saved,
               "candidate checking changed the active snapshot or package files")
        session = lsp_workspace._WorkspaceSession(workspace, lock)
        digest = hashlib.sha256(partial.encode()).hexdigest()
        probe: dict[str, object] = {"uri": client.as_uri(), "method": "textDocument/completion", "source": partial,
                                    "offset": partial.encode().index(b"li)") + 2, "overlays": {client.as_uri(): digest}}
        ensure(session.lookup(probe) == replies[2]["result"], "direct worker returned different candidates")
        reference = lsp_workspace.Navigation.reference

        def rebind(nav: lsp_workspace.Navigation, module: str, name: object, binding: str | int) -> None:
            reference(nav, module, name, binding)
            if module == "Scale.App" and binding in nav.bindings and nav.declarations[nav.bindings[binding]].name == "limit":
                site = lsp_workspace.Site.at(module, cast("dict[str, object]", name))
                other = next(place for place, declaration in nav.declarations.items() if declaration.name == "line")
                nav.references.remove((site, nav.bindings[binding]))
                nav.references.add((site, other))

        with (patch.object(lsp_workspace.Navigation, "reference", rebind),
              raises(InspectionError, msg="completion accepted changed bindings of the same type")):
            session.lookup(probe)
        with (patch.object(lsp_workspace, "_MAX_ARGUMENT_CANDIDATES", 2),
              raises(InspectionError, msg="over-budget completion returned a partial list")):
            session.lookup(probe)
        alias = client.as_uri().replace("/Module.hf", "/./Module.hf")
        with raises(InspectionError, msg="ambiguous caller overlays supplied a completion"):
            session.lookup({**probe, "overlays": {alias: hashlib.sha256(source.encode()).hexdigest(), client.as_uri(): digest}})
        with raises(InspectionError, msg="mismatched source and digest supplied a completion"):
            session.lookup({**probe, "source": partial + "// stale"})
        provider.write_bytes((_PROVIDER + "// changed").encode())
        ensure(cast("dict[str, object]", _session(workspace, lock, request)[2]["error"])["code"] == -32803,
               "stale provider supplied a completion")


def _rename(identity: int, path: Path, line: int, column: int, name: str) -> dict[str, object]:
    return _request("textDocument/rename", {"textDocument": {"uri": path.as_uri()},
                                           "position": {"line": line, "character": column}, "newName": name}, identity)


def _workspace_rename() -> None:
    with temporary_directory(prefix="holdfast-workspace-edit-") as workspace:
        provider = _module(workspace, "measure", "Measure.Core", _PROVIDER)
        other = _module(workspace, "other", "Other.Core", _OTHER)
        client = _module(workspace, "scale", "Scale.App", _CLIENT, 'measure = "v1"\nother = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        original = lock.read_bytes()
        line = _CLIENT.splitlines()[4]
        call = _column(line, "M.Count") + 2
        declaration = _column(_PROVIDER.splitlines()[1], "Count")
        parameter = _column(line, "Nat n") + 4
        prefix = [_open(client, _CLIENT), _open(provider, _PROVIDER), _rename(2, client, 4, call, "Measure")]
        unversioned = _session(workspace, lock, prefix)
        ensure(cast("dict[str, object]", unversioned[2]["error"])["code"] == -32803,
               "unversioned client received package edits")
        replies = _session(workspace, lock, [
            _open(client, _CLIENT), _rename(2, client, 4, call, "Measure"),
            _open(provider, _PROVIDER), _change(provider, 7, _PROVIDER),
            _at("prepareRename", 3, client, 4, call + 1), _rename(4, client, 4, call, "Measure"),
            _rename(5, provider, 1, declaration, "Measure"), _rename(6, client, 4, call, "Count"),
            _rename(7, client, 4, parameter, "arg"), _rename(8, client, 4, _column(line, "Total"), "Count"),
            _rename(9, client, 4, call, "if"), _rename(10, client, 4, call - 2, "Alias"),
            _open(other, _OTHER + "// unsaved"), _rename(11, client, 4, call, "Measure"),
            _at("prepareRename", 12, client, 4, call), _change(other, 2, _OTHER),
            _rename(13, client, 4, call, "Measure"), _rename(14, client, 4, call, "X" * 65_536),
            _definition(15, client, 4, call),
        ], edits=True)
        selected = _location(client, 4, call)["range"]
        expected = {"documentChanges": [
            {"textDocument": {"uri": provider.as_uri(), "version": 7},
             "edits": [{"range": _expected(provider, _PROVIDER, 1)["range"], "newText": "Measure"}]},
            {"textDocument": {"uri": client.as_uri(), "version": 1},
             "edits": [{"range": selected, "newText": "Measure"}]},
        ]}
        ensure(replies[3].get("result") == {"range": selected, "placeholder": "Count"},
               f"prepare did not select the resolved imported call: {replies[3]}")
        for identity in (4, 5, 13):
            ensure(replies[identity].get("result") == expected, f"wrong versioned package edits: {replies[identity]}")
        ensure(replies[6].get("result") == {"documentChanges": []} and replies[10]["result"] is None,
               "rename edited an unchanged spelling or module alias")
        offsets = [parameter, *(_column(line, site) + len(site) - 2 for site in ("M.Count(n)", "O.Count(n)", "+ Count(n)"))]
        parameter_edits = [{"range": _location(client, 4, start, "n")["range"], "newText": "arg"} for start in offsets]
        ensure(replies[7].get("result") == {"documentChanges": [
            {"textDocument": {"uri": client.as_uri(), "version": 1}, "edits": parameter_edits}]},
            f"parameter rename missed a use or edited another binding: {replies[7]}")
        for identity in (2, 8, 9, 11, 12, 14):
            ensure(cast("dict[str, object]", replies[identity]["error"])["code"] == (-32602 if identity == 9 else -32803),
                   f"unsafe workspace edit was offered: {replies[identity]}")
        ensure(replies[15]["result"] == _expected(provider, _PROVIDER, 1) and lock.read_bytes() == original
               and client.read_bytes() == _CLIENT.encode() and provider.read_bytes() == _PROVIDER.encode(),
               "a preview changed the active closure or the disk")
        session = lsp_workspace._WorkspaceSession(workspace, lock)
        request: dict[str, object] = {
            "uri": client.as_uri(), "offset": _CLIENT.encode().index(b"M.Count") + 2,
            "method": "textDocument/rename", "new_name": "Measure",
            "versions": {client.as_uri(): 1, provider.as_uri(): 7},
            "overlays": {path.as_uri(): hashlib.sha256(path.read_bytes()).hexdigest() for path in (client, provider)},
        }
        ensure(session.lookup(request) == expected, "worker did not check the complete rename")
        reference = lsp_workspace.Navigation.reference
        ambiguous = False

        def rebind(nav: lsp_workspace.Navigation, module: str, name: object, binding: str | int) -> None:
            reference(nav, module, name, binding)
            # Redirect the untouched imported call to a same-spelled local with the same type.
            if module == "Scale.App" and binding in nav.bindings and nav.bindings[binding].module == "Other.Core":
                use = lsp_workspace.Site.at(module, cast("dict[str, object]", name))
                local = next(site for site, decl in nav.declarations.items() if site.module == module and decl.name == "Count")
                if not ambiguous:
                    nav.references.remove((use, nav.bindings[binding]))
                nav.references.add((use, local))

        with patch.object(lsp_workspace.Navigation, "reference", rebind), raises(
            InspectionError, msg="rename accepted a changed reference between equal types"
        ) as refusal:
            session.lookup(request)
        ensure("captured or rebound" in str(refusal.exception), "wrong refusal for changed reference")
        ambiguous = True
        with patch.object(lsp_workspace.Navigation, "reference", rebind), raises(
            InspectionError, msg="rename accepted one use bound to two targets"
        ) as refusal:
            session.lookup(request)
        ensure("lost complete package coverage" in str(refusal.exception), "ambiguous use escaped coverage checks")
        other.write_bytes((_OTHER + "// stale").encode())
        stale = _session(workspace, lock, prefix, edits=True)
        ensure(cast("dict[str, object]", stale[2]["error"])["code"] == -32803,
               "a stale dependency supplied a package rename")
        unsupported = _CLIENT.replace("Other.Core as O", "Other.Core {Count as Extra}").replace("O.Count", "Extra")
        client.write_bytes(unsupported.encode())
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        refused = _session(workspace, lock, [_open(client, unsupported), *prefix[1:]], edits=True)
        ensure(cast("dict[str, object]", refused[2]["error"])["code"] == -32803,
               "incomplete reference coverage supplied a package rename")


def _snapshot_isolation() -> None:
    from tests.test_holdfast_import_reads import _definition
    from toolchain.elaborate_types import CheckedElaboration, PackageScope
    from toolchain.package_navigation import Navigation

    source, parsed = _definition(1).response()
    scope = PackageScope("measure", frozenset({"Provider"}))
    package = {"revision": "v1", "modules": {"Provider": "Provider.hf"}}
    closure = packages.Closure({"packages": {"measure": package}}, {"Provider": source}, {"Provider": scope}, set())
    compiled = parser.Build(TOOLS, TOOLS / "parser", {})
    batch = lsp_workspace._PackageRequest(TOOLS.parent, TOOLS, TOOLS / "lock.json", compiled)
    batch.syntax["Provider"] = compiled, source, parsed

    def check(
        nav: Navigation, *, inspection: packages.Inspection | None,
    ) -> tuple[bytes, packages.Closure, dict[str, CheckedElaboration]]:
        outputs, _ = packages._elaborate_sources(compiled, closure, nav, batch.syntax, inspection=inspection)
        return b"{}", closure, outputs

    with patch.object(lsp_workspace._PackageRequest, "check", side_effect=check):
        snapshot = lsp_workspace._build_snapshot(batch)
    closure.sources.clear()
    closure.scopes.clear()
    ensure(snapshot.sources == {"Provider": source} and snapshot.scopes == {"Provider": scope},
           "navigation snapshot still followed changes to its source closure")


def _navigation_reuse() -> None:
    with temporary_directory(prefix="holdfast-navigation-") as workspace:
        provider = _module(workspace, "measure", "Measure.Core", _PROVIDER)
        source = "module Scale.App; import Measure.Core as M; public definition Nat Total(Nat n) => M.Count(n);"
        client = _module(workspace, "scale", "Scale.App", source, 'measure = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
        session = lsp_workspace._WorkspaceSession(workspace, lock)
        definition: dict[str, object] = {"uri": client.as_uri(), "offset": source.index("Count"),
                                         "method": "textDocument/definition", "overlays": {}}
        overlay = {provider.as_uri(): hashlib.sha256(_PROVIDER.encode()).hexdigest()}
        expected = _expected(provider, _PROVIDER, 1)
        with patch.object(packages, "checked_modules", wraps=packages.checked_modules) as build:
            with (patch.object(lsp_workspace, "covers_scalar_uses", wraps=lsp_workspace.covers_scalar_uses) as coverage,
                  patch.object(lsp_workspace, "_scalar_discovery", wraps=lsp_workspace._scalar_discovery) as discovery,
                  patch.object(lsp_workspace.lsp_symbol_search, "extract", wraps=lsp_workspace.lsp_symbol_search.extract) as search):
                ensure(session.lookup(definition) == expected, "missing initial definition")
                trees = {call.args[0]: call.args[1]["declarations"] for call in coverage.call_args_list}
                ensure(len(trees) == discovery.call_count == search.call_count == 2
                       and all(call.args[1] is trees[call.args[0]] for call in discovery.call_args_list)
                       and all(call.args[3] is trees[call.args[1]][-1] for call in search.call_args_list),
                       "coverage, scalar discovery and symbol search decoded separate trees")
            ensure(session.lookup({**definition, "method": "textDocument/references", "include_declaration": False})
                   == [_location(client, 0, source.index("Count"))], "wrong cached reference")
            for method in ("hover", "signatureHelp", "documentSymbol"):
                offset = source.index("Count") + (6 if method == "signatureHelp" else 0)
                result = session.lookup({**definition, "method": "textDocument/" + method, "offset": offset})
                ensure(bool(result), f"missing cached {method}")
            symbols = session.lookup({"query": "Count", "overlays": overlay})
            ensure(symbols == [_count_symbol("Measure.Core", expected)], "wrong cached workspace symbols")
            filtered: dict[str, object] = {"query": 'cOuNt module:Measure.Core sig:"(Nat)->Nat"', "overlays": overlay}
            ensure(session.lookup(filtered) == symbols, "filtered search lost the checked definition")
            with raises(InspectionError, msg="filtered search accepted a dirty dependency"):
                session.lookup({**filtered, "overlays": {provider.as_uri(): "0" * 64}})
            with raises(InspectionError, msg="desynchronized overlay reused cached facts"):
                session.lookup({**definition, "overlays": {provider.as_uri(): None}})
            with (patch.object(packages, "PRODUCER_INPUTS", (*packages.PRODUCER_INPUTS, "toolchain/lsp_workspace.py")),
                  raises(ValueError, msg="changed producer reused cached facts")):
                session.lookup(definition)

            moved = "\r\n" + _PROVIDER
            provider.write_bytes(moved.encode())
            with raises(ValueError, msg="stale dependency reused cached facts"):
                session.lookup(definition)
            with raises(ValueError, msg="filtered search used stale facts"):
                session.lookup(filtered)
            provider.write_bytes(_PROVIDER.encode())
            ensure(session.lookup(definition) == expected, "restoring locked inputs failed")
            ensure(build.call_count == 1, "unchanged lock triggered repeated package elaboration")

            provider.write_bytes(moved.encode())
            packages.lock_package(TOOLS.parent, workspace, "scale", "v1", lock)
            with raises(InspectionError, msg="refreshed lock accepted the previous source digest"):
                session.lookup({**definition, "overlays": overlay})
            refreshed = {provider.as_uri(): hashlib.sha256(moved.encode()).hexdigest()}
            ensure(session.lookup({**filtered, "overlays": refreshed})
                   == [_count_symbol("Measure.Core", _expected(provider, moved, 2))], "stale filtered location")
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


def _signature_search() -> None:
    with temporary_directory(prefix="holdfast-workspace-filters-") as workspace:
        packages_root = TOOLS.parent / "stdlib"
        source = (packages_root / "sequences/byte-sequences/Search.hf").read_text(encoding="utf-8")
        search = _module(workspace, "byte-sequences", "Sequences.Search", source)
        _module(workspace, "values", "Core.Values",
                (packages_root / "core/values/Values.hf").read_text(encoding="utf-8"))
        _module(workspace, "client", "Search.Client", "module Search.Client;\npublic definition Nat Zero() => 0;\n",
                'byte-sequences = "v1"\nvalues = "v1"\n')
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "client", "v1", lock)
        lookup = 'module:Sequences.Search sig:"(in Span<byte>, byte) -> usize" effect:reads'
        ordered = lookup + " requires:forall"
        generic = 'sig:"(Option<?x>,Fn(?x)->?y)->Option<?y>"'
        replies = _session(workspace, lock, [
            _symbols(2, ordered), _symbols(3, ordered + ' ensures:"result<=keys.Length"'),
            _symbols(4, "package:byte-sequences@v1 kind:function mode:in type:Span<byte> returns:usize effect:reads(keys)"),
            _symbols(5, generic), _symbols(6, generic.replace("?y", "?x")), _symbols(7, ordered + " requires:for"),
            _symbols(8, lookup.replace("in Span", "ref Span")), _symbols(9, "returns:Usize"),
            _symbols(10, "unknown:predicate"), _symbols(11, 'sig:"(Nat'), _symbols(12, "mode:"),
            _symbols(13, "type:" + "🚀" * 1022), _symbols(14, "mode:in " * 33),
        ])
        for identity, names in (
            (2, ["LowerBound", "BinarySearch"]), (3, ["LowerBound"]),
            (4, ["LowerBound", "BinarySearch", "Find"]), (5, ["MapOption"]),
            (6, []), (7, []), (8, []), (9, []),
        ):
            rows = cast("list[dict[str, object]]", replies[identity].get("result"))
            ensure(isinstance(rows, list) and [row["name"] for row in rows] == names, str(replies[identity]))
        line, header = next((i, text) for i, text in enumerate(source.splitlines()) if "usize LowerBound(" in text)
        lower = cast("list[dict[str, object]]", replies[3]["result"])[0]
        ensure(lower["location"] == _location(search, line, _column(header, "LowerBound"), "LowerBound"),
               f"wrong filtered declaration location: {lower!r}")
        for identity in range(10, 15):
            ensure(cast("dict[str, object]", replies[identity].get("error", {})).get("code") == -32803,
                   f"invalid symbol query succeeded: {replies[identity]}")


def _workspace_symbol_budget() -> None:
    with temporary_directory(prefix="holdfast-workspace-symbols-") as workspace:
        source = "module Many.Items;\n" + "".join(
            f"public definition Nat Item{index:03d}(Nat n) => n;\n" for index in range(256)
        ) + "public definition Nat Last(Nat n) => n;\n"
        _module(workspace, "many", "Many.Items", source)
        lock = workspace / "lock.json"
        packages.lock_package(TOOLS.parent, workspace, "many", "v1", lock)

        replies = _session(workspace, lock, [_symbols(2, ""), _symbols(3, "item"), _symbols(4, "returns:Nat")])
        ensure(cast("dict[str, object]", replies[4]["error"]).get("code") == -32803,
               "filtered search exceeded its result budget")
        ensure(cast("dict[str, object]", replies[2]["error"]).get("code") == -32803,
               "workspace symbol search presented an oversized result")
        symbols = cast("list[dict[str, object]]", replies[3]["result"])
        ensure([symbol["name"] for symbol in symbols] == [f"Item{index:03d}" for index in range(256)],
               "workspace symbol search did not return the exact budgeted result")


def _qualification_transcript() -> None:
    trial = lsp_workspace_clients
    with temporary_directory(prefix="holdfast-definition-transcript-") as tmp:
        workspace = tmp.resolve()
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
        line = trial.DISK.splitlines()[2]
        argument = _column(line, "1)")
        hover = {"contents": {"kind": "plaintext",
                              "value": "definition Nat Count(Nat n, Nat step)\nModule Editor.Provider"},
                 "range": use["range"]}
        signature = {"signatures": [{"label": "definition Nat Count(Nat n, Nat step)", "documentation": "Module Editor.Provider",
                                     "parameters": [{"label": "Nat n"}, {"label": "Nat step"}]}],
                     "activeSignature": 0, "activeParameter": 1}
        outline = [{"name": "Pick", "kind": 12, "containerName": "Editor.Client",
                    "location": _location(client, 2, _column(line, "Pick"), "Pick")}, symbols[0]]
        discovery = {"hover": hover, "signature": signature, "outline": outline}
        span = {"start": {"line": 2, "character": column}, "end": {"line": 2, "character": column + 2}}
        item = {"label": "Count", "kind": 3, "detail": "definition Nat Count(Nat n, Nat step)\nModule Editor.Provider",
                "textEdit": {"range": span, "newText": "Count"}}
        proposal = {"isIncomplete": True, "items": [item]}
        capabilities = {"positionEncoding": "utf-16", "definitionProvider": True, "referencesProvider": True,
                        "renameProvider": {"prepareProvider": True},
                        "codeActionProvider": {"codeActionKinds": ["quickfix"]},
                        "workspaceSymbolProvider": True, "hoverProvider": True, "documentSymbolProvider": True,
                        "completionProvider": {"resolveProvider": False},
                        "signatureHelpProvider": {"triggerCharacters": ["(", ","]}}
        from_client = "client_to_server"
        from_server = "server_to_client"
        prepared = {"range": use["range"], "placeholder": "Count"}
        preview = {"documentChanges": [
            {"textDocument": {"uri": client.as_uri(), "version": 13},
             "edits": [{"range": use["range"], "newText": "Measure"}]},
            {"textDocument": {"uri": provider.as_uri(), "version": 1},
             "edits": [{"range": opened["range"], "newText": "Measure"}]},
        ]}
        point = {"line": 2, "character": argument}
        insertion = {"range": {"start": point, "end": point}, "newText": "1"}
        completion = {"isIncomplete": True, "items": [{"label": "1", "kind": 12,
                      "detail": "definition Nat Count(Nat n, Nat step)\nModule Editor.Provider", "textEdit": insertion}]}
        fixes = [{"title": "Restore argument 2 of Count from locked source", "kind": "quickfix",
                  "edit": {"documentChanges": [{"textDocument": {"uri": client.as_uri(), "version": 7},
                                                "edits": [insertion]}]}}]
        closing = {"line": 2, "character": argument + 1}
        closing_fixes = [{"title": "Restore ')' in the call to Count from locked source", "kind": "quickfix",
                          "edit": {"documentChanges": [{"textDocument": {"uri": client.as_uri(), "version": 9},
                                                        "edits": [{"range": {"start": closing, "end": closing}, "newText": ")"}]}]}}]
        replacement = {"range": _location(client, 2, argument, "li")["range"], "newText": "limit"}
        choices = {"isIncomplete": True, "items": [{"label": "limit", "kind": 6, "textEdit": replacement,
                   "detail": "Nat limit\ndefinition Nat Count(Nat n, Nat step)\nModule Editor.Provider"}]}
        alternatives = [{"title": "Pass limit as argument 2 of Count", "kind": "quickfix",
                         "edit": {"documentChanges": [{"textDocument": {"uri": client.as_uri(), "version": 11},
                                                       "edits": [replacement]}]}}]
        frames: list[tuple[str, dict[str, object]]] = [
            (from_client, _request("initialize", {"capabilities": _capabilities(True)})),
            (from_server, {"id": 1, "result": {"capabilities": capabilities}}),
            (from_client, _open(client, trial.DISK)),
            (from_client, _definition(2, client, 2, column)),
            (from_server, {"id": 2, "result": opened}),
            (from_client, _references(3, client, 2, column)),
            (from_server, {"id": 3, "result": [use]}),
            (from_client, _symbols(20, "count")),
            (from_server, {"id": 20, "result": symbols}),
            (from_client, _at("hover", 30, client, 2, column)),
            (from_server, {"id": 30, "result": hover}),
            (from_client, _at("signatureHelp", 31, client, 2, argument)),
            (from_server, {"id": 31, "result": signature}),
            (from_client, _outline(32, client)),
            (from_server, {"id": 32, "result": outline}),
            (from_client, _change(client, 2, trial.DIRTY)),
            (from_client, _definition(4, client, 2, column)),
            (from_server, {"id": 4, "error": {"code": -32803}}),
            (from_client, _references(5, client, 2, column, include_declaration=True)),
            (from_server, {"id": 5, "error": {"code": -32803}}),
            (from_client, _symbols(21, "count")),
            (from_server, {"id": 21, "error": {"code": -32803}}),
            (from_client, _at("hover", 33, client, 2, column)),
            (from_server, {"id": 33, "error": {"code": -32803}}),
            (from_client, _at("signatureHelp", 34, client, 2, argument)),
            (from_server, {"id": 34, "error": {"code": -32803}}),
            (from_client, _outline(35, client)),
            (from_server, {"id": 35, "error": {"code": -32803}}),
            (from_client, _change(client, 3, trial.DISK)),
            (from_client, _definition(6, client, 2, column)),
            (from_server, {"id": 6, "result": opened}),
            (from_client, _references(7, client, 2, column, include_declaration=True)),
            (from_server, {"id": 7, "result": [use, opened]}),
            (from_client, _symbols(22, "count")),
            (from_server, {"id": 22, "result": symbols}),
            (from_client, _at("hover", 36, client, 2, column)),
            (from_server, {"id": 36, "result": hover}),
            (from_client, _at("signatureHelp", 37, client, 2, argument)),
            (from_server, {"id": 37, "result": signature}),
            (from_client, _outline(38, client)),
            (from_server, {"id": 38, "result": outline}),
            (from_client, _change(client, 4, trial.PREFIX + "// unsaved\n")),
            (from_client, _at("completion", 39, client, 2, column + 2)),
            (from_server, {"id": 39, "error": {"code": -32803}}),
            (from_client, _change(client, 5, trial.PREFIX)),
            (from_client, _at("completion", 40, client, 2, column + 2)),
            (from_server, {"id": 40, "result": proposal}),
            (from_client, _change(client, 6, trial.DISK)),
            (from_client, _definition(41, client, 2, column)),
            (from_server, {"id": 41, "result": opened}),
            (from_client, _change(client, 7, trial.MISSING)),
            (from_client, _at("completion", 47, client, 2, argument)),
            (from_server, {"id": 47, "result": completion}),
            (from_client, _fix(48, client, 2, argument)),
            (from_server, {"id": 48, "result": fixes}),
            (from_client, _change(client, 8, trial.DISK)),
            (from_client, _fix(49, client, 2, argument)),
            (from_server, {"id": 49, "result": []}),
            (from_client, _change(client, 9, trial.UNCLOSED)),
            (from_client, _fix(50, client, 2, argument + 1)),
            (from_server, {"id": 50, "result": closing_fixes}),
            (from_client, _change(client, 10, trial.DISK)),
            (from_client, _change(client, 11, trial.PARTIAL)),
            (from_client, _at("completion", 51, client, 2, argument + 2)),
            (from_server, {"id": 51, "result": choices}),
            (from_client, _at("signatureHelp", 52, client, 2, argument + 2)),
            (from_server, {"id": 52, "result": signature}),
            (from_client, _fix(53, client, 2, argument + 2)),
            (from_server, {"id": 53, "result": alternatives}),
            (from_client, _change(client, 12, trial.COMPLETED)),
            (from_client, _definition(54, client, 2, column)),
            (from_server, {"id": 54, "error": {"code": -32803}}),
            (from_client, _change(client, 13, trial.DISK)),
            (from_client, _rename(42, client, 2, column, "Measure")),
            (from_server, {"id": 42, "error": {"code": -32803}}),
            (from_client, _open(provider, trial.PROVIDER)),
            (from_client, _at("prepareRename", 43, client, 2, column)),
            (from_server, {"id": 43, "result": prepared}),
            (from_client, _rename(44, client, 2, _column(line, "Pick"), "Count")),
            (from_server, {"id": 44, "error": {"code": -32803}}),
            (from_client, _rename(45, client, 2, column, "Measure")),
            (from_server, {"id": 45, "result": preview}),
            (from_client, _change(client, 14, trial.RENAMED)),
            (from_client, _change(provider, 2, trial.RENAMED_PROVIDER)),
            (from_client, _rename(46, client, 2, column, "Scale")),
            (from_server, {"id": 46, "error": {"code": -32803}}),
        ]
        observation: dict[str, object] = {"fresh": opened, "dirty": -32803, "restored": opened, "source": trial.RENAMED,
                                         "argument": completion, "fixes": fixes, "after": [], "closing_fixes": closing_fixes,
                                         "choices": choices, "partial_signature": signature, "alternatives": alternatives,
                                         "completed": trial.COMPLETED, "changed_call": -32803,
                                         "blocked": -32803, "prepared": prepared, "conflict": -32803,
                                         "preview": preview, "stale": -32803, "dependency": trial.RENAMED_PROVIDER,
                                         "refused": -32803, "proposal": proposal, "repaired": opened,
                                         "references": [use], "dirty_references": -32803,
                                         "restored_references": [use, opened], "symbols": symbols,
                                         "discovery": discovery, "dirty_discovery": dict.fromkeys(discovery, -32803),
                                         "restored_discovery": discovery,
                                         "dirty_symbols": -32803, "restored_symbols": symbols}

        def verify(records: list[tuple[str, dict[str, object]]]) -> None:
            wire = [{"index": index, "direction": direction, "message": {"jsonrpc": "2.0", **message}}
                    for index, (direction, message) in enumerate(records)]
            trial.verify_session({"exit_code": 0, "frames": wire}, observation, client.as_uri())

        verify(frames)
        with raises(ValueError, msg="a second reply reversed the final rename refusal"):
            verify([*frames, (from_server, {"id": 46, "result": preview})])
        controls: tuple[tuple[int, tuple[str, dict[str, object]], str], ...] = (
            (1, (from_server, {"id": 1, "result": {"capabilities": capabilities | {"positionEncoding": "utf-8"}}}),
             "server did not advertise UTF-16 navigation"),
            (5, (from_client, _notice("textDocument/didClose", {"textDocument": {"uri": client.as_uri()}})),
             "client closed the definition overlay early"),
            (10, (from_server, {"id": 30, "result": {**hover, "range": opened["range"]}}),
             "navigation locations differ on the wire"),
            (11, (from_client, _at("signatureHelp", 31, client, 2, column)),
             "wrong UTF-16 position or reference context"),
            (12, (from_server, {"id": 31, "result": {**signature, "activeParameter": 0}}),
             "navigation locations differ on the wire"),
            (13, (from_client, _outline(32, provider)), "wrong document outline"),
            (16, (from_client, _definition(2, client, 2, column)), "duplicate client request id"),
            (19, (from_server, {"id": 5, "error": {"code": -32803}, "result": [use, opened]}),
             "dirty overlay retained a navigation result"),
            (21, (from_server, {"id": 21, "error": {"code": -32803}, "result": symbols}),
             "dirty overlay retained a navigation result"),
            (25, (from_server, {"id": 34, "result": signature}), "dirty overlay retained a navigation result"),
            (31, (from_client, _references(7, client, 2, column)), "wrong UTF-16 position or reference context"),
            (32, (from_server, {"id": 7, "result": [use]}), "navigation locations differ on the wire"),
            (33, (from_client, _symbols(22, "different")), "wrong workspace symbol query"),
            (34, (from_server, {"id": 22, "result": symbols[:1]}), "navigation locations differ on the wire"),
            (40, (from_server, {"id": 38, "result": symbols}), "navigation locations differ on the wire"),
            (43, (from_server, {"id": 39, "result": proposal}), "dirty overlay retained a navigation result"),
            (45, (from_client, _at("completion", 40, client, 2, column)), "wrong UTF-16 position"),
            (46, (from_server, {"id": 40, "result": {**proposal, "items": []}}), "navigation locations differ"),
            (47, (from_client, _change(client, 6, trial.PREFIX)), "navigation used an unexpected overlay"),
            (51, (from_client, _at("completion", 47, client, 2, column)), "wrong UTF-16 position"),
            (53, (from_client, _fix(48, client, 2, argument - 1)), "wrong locked quick fix"),
            (54, (from_server, {"id": 48, "result": []}), "navigation locations differ on the wire"),
            (57, (from_server, {"id": 49, "result": fixes}), "navigation locations differ on the wire"),
            (59, (from_client, _fix(50, client, 2, argument)), "wrong locked quick fix"),
            (60, (from_server, {"id": 50, "result": fixes}), "navigation locations differ on the wire"),
            (63, (from_client, _at("completion", 51, client, 2, argument)), "wrong UTF-16 position"),
            (64, (from_server, {"id": 51, "result": completion}), "navigation locations differ"),
            (66, (from_server, {"id": 52, "result": {**signature, "activeParameter": 0}}), "navigation locations differ"),
            (68, (from_server, {"id": 53, "result": fixes}), "navigation locations differ"),
            (69, (from_client, _change(client, 12, trial.DISK)), "navigation used an unexpected overlay"),
            (71, (from_server, {"id": 54, "result": opened}), "dirty overlay retained a navigation result"),
            (74, (from_server, {"id": 42, "result": preview}), "dirty overlay retained a navigation result"),
            (77, (from_server, {"id": 43, "result": {"range": opened["range"], "placeholder": "Count"}}),
             "navigation locations differ on the wire"),
            (79, (from_server, {"id": 44, "result": preview}), "dirty overlay retained a navigation result"),
            (81, (from_server, {"id": 45, "result": {"documentChanges": preview["documentChanges"][:1]}}),
             "navigation locations differ on the wire"),
            (83, (from_client, _change(provider, 1, trial.RENAMED_PROVIDER)), "stale provider overlay"),
            (83, (from_client, _change(provider, 2, trial.PROVIDER)), "incomplete workspace edit application"),
            (85, (from_server, {"id": 46, "result": preview}), "dirty overlay retained a navigation result"),
        )
        for index, replacement, expected in controls:
            changed = frames.copy()
            changed[index] = replacement
            with raises(ValueError, msg=f"invalid definition transcript accepted: {expected}") as raised:
                verify(changed)
            ensure(expected in str(raised.exception), f"unexpected transcript refusal: {raised.exception}")


def cases() -> list[Case]:
    return [
        Case("LSP retains oversized provider opens as out of sync until replacement", _oversized_provider),
        Case("LSP locked workspace resolves definitions, references and symbols and refuses stale inputs",
             _locked_workspace, lane="toolchain"),
        Case("LSP navigation keeps its sources and scopes independent of the checked closure", _snapshot_isolation),
        Case("LSP navigation shares one checked closure and revalidates inputs", _navigation_reuse, lane="toolchain"),
        Case("LSP locked workspace projects scalar signatures and document symbols", _scalar_discovery, lane="toolchain"),
        Case("LSP locked workspace repairs only the missing imported callee suffix", _recover_imported_call,
             lane="toolchain"),
        Case("LSP renames only bound scalar package references across versioned buffers", _workspace_rename,
             lane="toolchain"),
        Case("LSP repairs missing or partial arguments with versioned locked edits", _recover_argument,
             lane="toolchain"),
        Case("LSP repairs checked call delimiters and refuses other missing punctuation", _recover_call_delimiters,
             lane="toolchain"),
        Case("LSP restores unfinished nested calls with active parameter help", _recover_call_tail, lane="toolchain"),
        Case("LSP rechecks typed argument alternatives and refuses stale or ambiguous inputs",
             _complete_parameter_argument, lane="toolchain"),
        Case("LSP shares unchanged providers within a typed argument request", _argument_replay, lane="toolchain"),
        Case("LSP isolates provider snapshots and rechecks the full dependency suffix", _provider_isolation),
        Case("LSP locked workspace matches offline signature and contract queries", _signature_search, lane="toolchain"),
        Case("LSP locked workspace symbol search refuses oversized results", _workspace_symbol_budget, lane="toolchain"),
        Case("LSP locked workspace qualification binds the editor transcript", _qualification_transcript),
    ]
