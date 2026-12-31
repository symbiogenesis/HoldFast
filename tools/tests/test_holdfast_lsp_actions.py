# SPDX-License-Identifier: Apache-2.0
"""Versioned, source-bound comparison edits through the real LSP protocol."""

import subprocess
import sys
import tempfile
from io import BytesIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure
from tests.test_holdfast_lsp_projection import _error_code, _notice, _request
from toolchain import authoring_preview, lsp_action_clients, lsp_actions, trace_runtime, translate
from toolchain.lsp import Server
from toolchain.protocol_json import decode_message, encode_message, read_frame

INDEPENDENT_CASES = True
_URI = "untitled:actions.hf"
_SOURCE = "// \U0001f600 keep == here\r\nmodule M;\r\npublic bool F(bool x) => x == false;\r\n"


def _initialize(versions: bool = True, kind: str = "refactor.rewrite") -> dict[str, object]:
    return _request("initialize", {"capabilities": {
        "workspace": {"workspaceEdit": {"documentChanges": versions}},
        "textDocument": {"codeAction": {"codeActionLiteralSupport": {"codeActionKind": {"valueSet": [kind]}}}}}})


def _open() -> dict[str, object]:
    return _notice("textDocument/didOpen", {"textDocument": {
        "uri": _URI, "version": 7, "languageId": "holdfast", "text": _SOURCE}})


def _range(line: int, first: int, last: int) -> dict[str, object]:
    return {"start": {"line": line, "character": first}, "end": {"line": line, "character": last}}


def _action(line: int, first: int, last: int, identity: int = 2, **context: object) -> dict[str, object]:
    return _request("textDocument/codeAction", {"textDocument": {"uri": _URI},
        "range": _range(line, first, last), "context": {"diagnostics": [], **context}}, identity)


def _stdio() -> None:
    changed = _SOURCE.replace("x == false", "true == x")
    messages = [_initialize(), _notice("initialized"), _open(), _action(2, 28, 28),
                _notice("textDocument/didChange", {"textDocument": {"uri": _URI, "version": 8},
                                                    "contentChanges": [{"text": changed}]}),
                _action(2, 25, 34, 3, only=["refactor"]), _action(0, 11, 13, 4),
                _action(2, 25, 34, 5, only=["quickfix"]), _request("shutdown", identity=6), _notice("exit")]
    completed = subprocess.run([sys.executable, str(Path(__file__).resolve().parents[1] / "run.py"), "holdfast-lsp"],
                               input=b"".join(encode_message(message) for message in messages),
                               capture_output=True, timeout=45, check=False)
    ensure(completed.returncode == 0, f"stdio action session failed: {completed.stderr!r}")
    stream, replies = BytesIO(completed.stdout), {}
    while (frame := read_frame(stream)) is not None:
        reply = decode_message(frame)
        if "id" in reply:
            replies[cast("int", reply["id"])] = reply
    capabilities = cast("dict[str, dict[str, object]]", replies[1]["result"])["capabilities"]
    ensure(capabilities["codeActionProvider"] == {"codeActionKinds": ["refactor.rewrite"]},
           "client did not negotiate checked rewrite actions")
    for identity, version, end, text in ((2, 7, 35, "!(x)"), (3, 8, 34, "(x)")):
        expected = [{"title": "Simplify Boolean comparison (HOLDFAST103)", "kind": "refactor.rewrite",
                     "edit": {"documentChanges": [{"textDocument": {"uri": _URI, "version": version},
                         "edits": [{"range": _range(2, 25, end), "newText": text}]}]}}]
        ensure(replies[identity].get("result") == expected, f"incorrect versioned action: {replies[identity]}")
    ensure(replies[4].get("result") == [] and replies[5].get("result") == [],
           "a comment or an excluded action kind produced a rewrite")


def _checked_action(text: str, target: str, kind: str) -> list[dict[str, object]]:
    server = Server(checker=lambda _: None)
    server.handle(_initialize(kind=kind))
    server.handle(_notice("initialized"))
    server.handle(_open())
    server.handle(_notice("textDocument/didChange", {"textDocument": {"uri": _URI, "version": 8},
                                                   "contentChanges": [{"text": text}]}))
    prefix = text[:text.rindex(target)]
    row, column = prefix.count("\n"), len(prefix.split("\n")[-1])
    stale = _action(row, column, column, only=[kind])
    cast("dict[str, object]", stale["params"])["textDocument"] = {"uri": _URI, "version": 7}
    ensure(_error_code(server.handle(stale)) == -32801, "old document version produced a checked edit")
    response = server.handle(_action(row, column, column, only=[kind]))[0]
    ensure("result" in response, f"action query failed: {response}")
    ensure(server.documents[_URI].text == text, "a proposed edit mutated the editor buffer")
    return cast("list[dict[str, object]]", response["result"])


def _labels_and_spelling() -> None:
    prefix = "// 😀\r\nmodule Calls;\r\npublic Nat Pack(Nat count, Nat size, bool ready) => count;\r\n"
    call = "public Nat Run(Nat n) => Pack(n, // keep,\r\n    (1 + 2), ready: true);"
    def action(title: str, kind: str, edits: list[dict[str, object]]) -> list[dict[str, object]]:
        return [{"title": title, "kind": kind, "edit": {"documentChanges": [
            {"textDocument": {"uri": _URI, "version": 8}, "edits": edits}]}}]
    count_at = call.index("n,")
    labels: list[dict[str, object]] = [{"range": _range(3, count_at, count_at), "newText": "count: "},
                                       {"range": _range(4, 4, 4), "newText": "size: "}]
    for selected, expected in (("Pack", labels), ("1 +", labels[1:])):
        ensure(_checked_action(prefix + call, selected, "refactor.rewrite")
               == action("Add argument names", "refactor.rewrite", expected), "wrong positional suffix or version")
    named = call.replace("(1 +", "size: (1 +").replace("Pack(n,", "Pack(count: n,")
    translate((prefix + named).encode())
    ensure(not _checked_action(prefix + named, "Pack", "refactor.rewrite"), "action duplicated labels")
    run = "public Nat Run() => Pcak(2, 3, true);"
    ensure(_checked_action(prefix + run, "Pcak", "quickfix")[0]["title"] == "Did you mean 'Pack'?",
           "a misspelled function name lost its checked call repair")
    for word in ("conut", "countt", "cont", "counz"):
        run = f"public Nat Run(Nat count, bool court) => {word};"
        start = run.index(word)
        expected = action("Did you mean 'count'?", "quickfix",
                          [{"range": _range(3, start, start + len(word)), "newText": "count"}])
        ensure(_checked_action(prefix + run, word, "quickfix") == expected, f"missed spelling fix for {word}")
    for source in ("public Nat Run(Nat count, Nat court) => cout;",
                   "public Nat Run(Nat amount) => count;",
                   "public Nat Run(Nat count) { const Nat Pick = conut; return Pick; }",
                   "public Nat Run(Nat count) => counz + missing;",
                   "public Nat Run(Nat count) => count;"):
        word = "conut" if "const Nat Pick" in source else source.split("=> ")[1].split()[0].rstrip(";")
        ensure(not _checked_action(prefix + source, word, "quickfix"),
               f"speculative or ambiguous edit for {source}")


def _selection_and_lifecycle() -> None:
    for expression in ("x == x", "x // retain\n == true", "(x == true) == false"):
        source = f"module M; public bool F(bool x) => {expression};".encode()
        ensure(authoring_preview.selection(source, 0, len(source)) is None,
               "a nonliteral, comment-bearing, or ambiguous range produced an edit")
    for versions, kind in ((False, "refactor"), (False, "quickfix"), (True, "source")):
        server = Server(checker=lambda _: None)
        response = server.handle(_initialize(versions, kind))[0]
        ensure("codeActionProvider" not in cast("dict[str, dict[str, object]]", response["result"])["capabilities"],
               "an unsupported client received the action capability")
        server.handle(_notice("initialized"))
        server.handle(_open())
        ensure(_error_code(server.handle(_action(2, 28, 28))) == -32803,
               "client without versioned rewrite support received an action")
    server = Server(checker=lambda _: None)
    server.handle(_initialize())
    server.handle(_notice("initialized"))
    server.handle(_open())
    ensure(_error_code(server.handle(_action(2, 30, 29))) == -32602, "reversed range produced an action")
    ensure(_error_code(server.handle(_action(0, 4, 4))) == -32602, "split surrogate produced an action")
    with patch.object(lsp_actions, "actions", side_effect=lambda *_: server.invalidate_inspections()):
        ensure(_error_code(server.handle(_action(2, 28, 28))) == -32803,
               "a late result survived dependency invalidation")


def _interpreter_mismatch() -> None:
    server = Server(checker=lambda _: None)
    server.handle(_initialize())
    server.handle(_notice("initialized"))
    server.handle(_open())
    with tempfile.TemporaryDirectory() as directory:
        library = Path(directory) / "alternate-interpreter"
        library.write_bytes(b"same version label and compiler checkout, different interpreter")
        # The isolated worker still observes its installed interpreter.
        with patch.object(trace_runtime, "configured_shared_library", return_value=library):
            ensure(_error_code(server.handle(_action(2, 28, 28))) == -32803,
                   "server published a checked edit from a different interpreter")
    response = server.handle(_action(2, 28, 28, 3))[0]
    ensure(len(cast("list[object]", response["result"])) == 1, "restoring the interpreter failed to restore edits")


def _editor_evidence(fault: str = "") -> None:
    frames: list[dict[str, object]] = []

    def send(direction: str, message: dict[str, object]) -> None:
        frames.append({"direction": direction, "index": len(frames), "message": message})

    def change(version: int, source: str) -> None:
        send("client_to_server", _notice("textDocument/didChange", {"textDocument": {
            "uri": _URI, "version": version}, "contentChanges": [{"text": source}]}))

    send("client_to_server", _initialize())
    send("server_to_client", {"jsonrpc": "2.0", "id": 1, "result": {"capabilities": {
        "codeActionProvider": {"codeActionKinds": ["refactor.rewrite"]}}}})
    send("client_to_server", _notice("textDocument/didOpen", {"textDocument": {
        "uri": _URI, "version": 0, "text": lsp_action_clients.DISK}}))
    change(2, lsp_action_clients.SOURCE)
    preview = [{"title": "Simplify Boolean comparison (HOLDFAST103)", "kind": "refactor.rewrite",
                "edit": {"documentChanges": [{"textDocument": {"uri": _URI, "version": 2},
                                              "edits": [{"range": _range(2, 32, 45), "newText": "!(keep)"}]}]}}]
    send("client_to_server", _action(2, 36 if fault == "selection" else 37, 37, only=["refactor.rewrite"]))
    send("server_to_client", {"jsonrpc": "2.0", "id": 2, "result": preview})
    change(4, lsp_action_clients.EDITED)
    for identity in (3, 4):
        if fault == "incomplete" and identity == 4:
            break
        send("client_to_server", _action(2, 37, 37, identity, only=["refactor.rewrite"]))
        send("server_to_client", {"jsonrpc": "2.0", "id": identity, "result": []})
    observation: dict[str, object] = {
        "preview": preview if fault != "detached" else [], "fresh": lsp_action_clients.EDITED,
        "stale": lsp_action_clients.SOURCE if fault == "reapplied" else lsp_action_clients.EDITED,
        "stale_version": 2 if fault == "stale" else 4, "after": [], "again": [],
    }
    lsp_action_clients.verify_session({"frames": frames, "exit_code": 0}, observation, _URI)


def _editor_evidence_refusals() -> None:
    for fault in ("selection", "incomplete", "detached", "reapplied", "stale"):
        try:
            _editor_evidence(fault)
        except ValueError:
            continue
        raise AssertionError(f"accepted editor action evidence with {fault}")


def cases() -> list[Case]:
    return [Case("checked comparison actions over stdio and unsaved overlays", _stdio),
            Case("checked argument names and typo fixes on overlays", _labels_and_spelling),
            Case("comparison selection, negotiation and generation refusal", _selection_and_lifecycle),
            Case("mixed interpreter generations with an isolated comparison worker", _interpreter_mismatch),
            Case("client application and stale refusal join editor and wire evidence", _editor_evidence),
            Case("reject detached or stale comparison action evidence", _editor_evidence_refusals)]
