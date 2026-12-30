# SPDX-License-Identifier: Apache-2.0
"""Independent compiler-result and real HTTP/LSP controls for the local demo."""

import hashlib
import json
import socket
import tempfile
import threading
import time
from collections.abc import Callable, Generator
from contextlib import ExitStack, contextmanager
from http.client import HTTPConnection
from pathlib import Path
from typing import cast
from unittest.mock import patch

import toolchain as holdfast
from tests.harness import Case, ensure, raises
from toolchain import parser, playground
from toolchain.facts import MAX_SYMBOLS
from toolchain.playground_worker import handle_compiler_request

_SOURCE = ("module Demo;\n// supplementary comment: \U0001f680\n"
           "public Nat Square(Nat x) { let result = x * x; return result; }\n"
           "public bool Small(Nat x) => x <= 5;\n")
_URI = "untitled:playground.hf"


def _refuses(operation: Callable[[], object], kind: str | None = None) -> None:
    try:
        operation()
    except holdfast.HoldFastError as error:
        ensure(kind is None or error.kind == kind, f"wrong refusal kind: {error.kind}")
        return
    raise AssertionError("accepted refused compiler input")


def _static_values() -> None:
    source = _SOURCE.encode()
    before = bytes(source)
    natural = holdfast.evaluate(source, "Square(x: 7) + 1", "Nat")
    boolean = holdfast.evaluate(source, "Small(6)", "bool")
    ensure(natural == holdfast.StaticEvaluation("Nat", 50), "console changed pure-call arithmetic")
    ensure(boolean == holdfast.StaticEvaluation("bool", False), "console changed Boolean evaluation")
    ensure(source == before, "console changed authored source bytes")
    shadow = b"module M; public const Nat __holdfast_console_result = 9;"
    ensure(holdfast.evaluate(shadow, "__holdfast_console_result + 1", "Nat").value == 10,
           "synthetic declaration captured an authored constant")
    ensure(holdfast.evaluate(source, "Small(5)", "bool").value is True, "true branch changed")
    independent = (b"module Console; public const Nat Base = 7; "
                   b"public Nat Double(Nat value) => value + value; "
                   b"public Nat Choose(bool flag, Nat left, Nat right) { "
                   b"if (flag) { return left; } else { return right; } }")
    selected = "Double(value: Base) + Choose(flag: false, left: 1, right: 3)"
    ensure(holdfast.evaluate(independent, selected, "Nat").value == 17,
           "independent named-call/branch expression has wrong value")
    ensure(holdfast.evaluate(independent, "Base <= Double(3)", "bool").value is False,
           "false result was confused with absent evaluation")
    ensure(holdfast.evaluate(independent, "Double(value: 3) == 6", "bool").value is True,
           "independent equality expression has wrong value")


def _static_refusals() -> None:
    source = _SOURCE.encode()
    for expression in ("1; public const Nat Injected = 2", "1; //", "1; module Other;",
                       "1; public Nat Escape() => 4", "1); public const Nat Injected = (2",
                       "", "import Something", "Square(7); 2"):
        _refuses(lambda expression=expression: holdfast.evaluate(source, expression, "Nat"))
    for expression in ("", "1 +"):
        with raises(holdfast.HoldFastError, msg="accepted incomplete console expression") as raised:
            holdfast.evaluate(source, expression, "Nat")
        error = raised.exception
        ensure(error.line == 1 and 1 <= error.column <= len(expression) + 1,
               "synthetic parser suffix leaked into console error coordinates")
    _refuses(lambda: holdfast.evaluate(source, "Small(1)", "Nat"), "type")
    _refuses(lambda: holdfast.evaluate(source, "missing", "Nat"), "name")
    _refuses(lambda: holdfast.evaluate(source, "9" * 4097, "Nat"), "limit")
    _refuses(lambda: holdfast.evaluate(b"module M; public Nat Wrong() => true;", "42", "Nat"), "type")
    _refuses(lambda: holdfast.evaluate(b"\xff", "42", "Nat"), "encoding")
    runtime = b"module Bad; public Nat F(Nat runtime) { const Nat C = runtime; return C; }"
    _refuses(lambda: holdfast.evaluate(runtime, "1", "Nat"), "unsupported")
    maximum = "9" * holdfast.MAX_LITERAL_DIGITS
    _refuses(lambda: holdfast.evaluate(source, f"{maximum} * 2", "Nat"), "limit")
    declarations = ["module Work; public Nat F0(Nat x) => x;"]
    declarations.extend(f"public Nat F{index}(Nat x) => F{index - 1}(x) + F{index - 1}(x);"
                        for index in range(1, 16))
    exponential = " ".join(declarations).encode()
    holdfast.translate(exponential)
    _refuses(lambda: holdfast.evaluate(exponential, "F15(0)", "Nat"), "limit")
    with patch.object(holdfast, "MAX_STATIC_WORK", 2):
        _refuses(lambda: holdfast.evaluate(b"module M; public Nat Id(Nat x) => x;", "Id(1) + 2", "Nat"), "limit")
    with raises(holdfast.HoldFastError, msg="accepted unbounded console evaluation") as raised:
        holdfast.evaluate(exponential, "F15(0)", "Nat")
    error = raised.exception
    ensure(error.line == 1 and error.column == 1 and error.message.startswith("expression:"),
           "function-body evaluation refusal was mislabeled as expression coordinates")
    with patch.object(holdfast, "MAX_OUTPUT_BYTES", 32):
        _refuses(lambda: holdfast.evaluate(source, "42", "Nat"), "limit")


@contextmanager
def _running(prepared: Path | None = None) -> Generator[playground.PlaygroundServer]:
    with tempfile.TemporaryDirectory(prefix="holdfast-http-") as temporary, ExitStack() as stack:
        fixture = Path(temporary)
        if prepared is None:
            prepared = fixture / "holdfast-parser"
            prepared.write_bytes(b"test parser identity")
            stack.enter_context(patch.object(playground.native_runtime, "parser_digest", return_value="fixture"))
        with playground.PlaygroundServer(0, mathematical_parser=prepared) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                yield server
            finally:
                server.shutdown()
                thread.join(timeout=3)
                ensure(not thread.is_alive(), "HTTP service failed to stop")


@contextmanager
def _native_running() -> Generator[playground.PlaygroundServer]:
    with parser.cached_build(Path(__file__).resolve().parents[2]) as built, _running(built.executable) as server:
        yield server


def _changed_native_runtime() -> None:
    with _running() as server, patch.object(playground.native_runtime, "parser_digest", return_value="changed") as live:
        ensure(not server.compiler_is_current(), "playground retained a compiler with different native libraries")
        live.side_effect = ValueError("unavailable native loader")
        ensure(not server.compiler_is_current(), "playground accepted an unresolved native runtime")


def _http(server: playground.PlaygroundServer, path: str, payload: object = None, *,
          method: str = "POST", headers: dict[str, str] | None = None,
          raw: bytes | None = None) -> tuple[int, dict[str, str], bytes]:
    connection = HTTPConnection("127.0.0.1", server.server_address[1], timeout=10)
    request_headers = {"Authorization": f"Bearer {server.token}", "Content-Type": "application/json",
                       "Origin": server.origin}
    request_headers.update({} if headers is None else headers)
    body = json.dumps(payload, ensure_ascii=False).encode() if raw is None else raw
    try:
        connection.request(method, path, body=None if method == "GET" else body, headers=request_headers)
        response = connection.getresponse()
        return response.status, dict(response.getheaders()), response.read()
    finally:
        connection.close()


def _post(server: playground.PlaygroundServer, path: str, payload: object) -> dict[str, object]:
    status, _headers, raw = _http(server, path, payload)
    ensure(status == 200, f"HTTP {status}: {raw!r}")
    return cast("dict[str, object]", json.loads(raw))


def _rpc(server: playground.PlaygroundServer, session_id: str, method: str,
         params: object = None, request_id: int | None = None) -> list[dict[str, object]]:
    message: dict[str, object] = {"jsonrpc": "2.0", "method": method,
                                 "params": {} if params is None else params}
    if request_id is not None:
        message["id"] = request_id
    response = _post(server, "/api/lsp", {"session": session_id, "message": message})
    return cast("list[dict[str, object]]", response["messages"])


def _http_compiler() -> None:
    with _native_running() as server:
        source_sha256 = hashlib.sha256(_SOURCE.encode()).hexdigest()
        compiled = _post(server, "/api/compile", {"source": _SOURCE})
        ensure(compiled["ok"] is True and compiled["sourceHash"] == source_sha256 and compiled["module"] == "Demo",
               "HTTP compile lost original source identity")
        ensure(compiled["gallina"] == holdfast.translate(_SOURCE.encode()).gallina,
               "HTTP compile did not expose actual compiler emission")
        ensure(compiled["editorServices"] is True and compiled["findings"] == [],
               "pure source lost editor services or acquired mathematical findings")
        dependent = _post(server, "/api/evaluate", {
            "source": _SOURCE, "expression": "At(VCons(Square(7), VNil<Nat>()), FZero<0>())", "valueType": "Nat"})
        ensure(dependent == {"ok": True, "sourceHash": source_sha256, "valueType": "Nat", "value": "49"},
               "dependent console expression was unavailable in a module of ordinary functions")
        evaluated = _post(server, "/api/evaluate",
                          {"source": _SOURCE, "expression": "Square(7)", "valueType": "Nat"})
        ensure(evaluated == {"ok": True, "sourceHash": source_sha256, "valueType": "Nat", "value": "49"},
               "isolated worker returned a fabricated expression value")
        boolean = _post(server, "/api/evaluate",
                        {"source": _SOURCE, "expression": "Small(2)", "valueType": "bool"})
        ensure(boolean["value"] == "true", "Boolean worker result uses wrong representation")
        refused = _post(server, "/api/evaluate",
                        {"source": _SOURCE, "expression": "Square(true)", "valueType": "Nat"})
        error = cast("dict[str, object]", refused["error"])
        ensure(refused["ok"] is False and error["kind"] == "type"
               and str(error["message"]).startswith("expression:") and "gallina" not in refused,
               "refused expression retained success or lost its expression context")
        broken = "module Bad; public Nat Wrong() => true;"
        refused = _post(server, "/api/compile", {"source": broken})
        ensure(refused["ok"] is False and refused["editorServices"] is True
               and refused["sourceHash"] == hashlib.sha256(broken.encode()).hexdigest(),
               "failed compiler request lost its exact source binding")
        bare = _SOURCE.replace("let result =", "Nat result =")
        preview = _post(server, "/api/authoring", {"source": bare})
        original = _post(server, "/api/compile", {"source": bare})
        ensure(preview["ok"] is True and preview["bindingPreview"] != bare and original["ok"] is False
               and original["sourceHash"] == preview["sourceHash"] == hashlib.sha256(bare.encode()).hexdigest(),
               "authoring preview changed the source consumed by compilation")
        with patch.object(playground._BATCH_WORKER, "request", side_effect=playground.subprocess.TimeoutExpired("worker", 5)):
            timeout = _post(server, "/api/compile", {"source": _SOURCE})
        ensure(timeout["ok"] is False and timeout["editorServices"] is False
               and cast("dict[str, object]", timeout["error"])["kind"] == "timeout",
               "worker timeout masqueraded as completed compilation")
        malformed = {"ok": False, "sourceHash": source_sha256,
                     "error": {"kind": [], "message": "bad", "line": 1, "column": 1}}
        worker_reply = (0, json.dumps(malformed).encode())
        with patch.object(playground._BATCH_WORKER, "request", return_value=worker_reply):
            refused = _post(server, "/api/compile", {"source": _SOURCE})
        ensure(refused["ok"] is False and cast("dict[str, object]", refused["error"])["kind"] == "internal",
               "malformed worker result escaped schema checking")


def _http_authoring() -> None:
    source = ("// supplementary comment: \U0001f680\r\nmodule Style;\r"
              "public bool bad(bool Flag)\n{\r\n    Nat count = 1;\n"
              "    return Flag == true;\r}\n")
    expected = source.replace("    Nat count", "    let Nat count")
    with _running() as server:
        response = _post(server, "/api/authoring", {"source": source})
        ensure(response["ok"] is True, f"authoring request failed: {response.get('error')}")
        ensure(response["sourceHash"] == hashlib.sha256(source.encode()).hexdigest(),
               "authoring response lost exact original source identity")
        findings = cast("list[dict[str, object]]", response["findings"])
        ensure(tuple((item["code"], item["line"], item["column"]) for item in findings)
               == (("HOLDFAST100", 3, 13), ("HOLDFAST102", 3, 13), ("HOLDFAST101", 3, 22),
                   ("HOLDFAST103", 6, 17)),
               "HTTP authoring findings differ from independent lint identities and original sites")
        ensure(response["bindingPreview"] == expected,
               "binding preview changed bytes beyond the independently expected let insertion")
        clean = "module Clean;\n/// Returns its argument.\npublic Nat Identity(Nat value) => value;\n"
        unchanged = _post(server, "/api/authoring", {"source": clean})
        ensure(unchanged["ok"] is True and unchanged["findings"] == []
               and unchanged["bindingPreview"] == clean,
               "clean authoring result changed source or invented a finding")
        repeated = _post(server, "/api/authoring", {"source": expected})
        ensure(repeated["bindingPreview"] == expected
               and not any(item["code"] == "HOLDFAST104"
                           for item in cast("list[dict[str, object]]", repeated["findings"])),
               "applying the binding preview did not remove its advisory or was not idempotent")
        for invalid in ("module Bad; public Nat bad() => true;",
                        "module Bad; public Nat bad(ref Nat value) => value;"):
            refused = _post(server, "/api/authoring", {"source": invalid})
            ensure(refused["ok"] is False and refused["sourceHash"] == hashlib.sha256(invalid.encode()).hexdigest()
                   and "findings" not in refused and "bindingPreview" not in refused,
                   "invalid authoring source retained partial findings or a candidate")
        parameters = ",".join(f"Nat p{index}" for index in range(MAX_SYMBOLS))
        unavailable = "module Limit;public Nat Read(" + parameters + ") => 0;"
        refused = _post(server, "/api/authoring", {"source": unavailable})
        ensure(refused["ok"] is False and cast("dict[str, object]", refused["error"])["kind"] == "inspection-limit"
               and "findings" not in refused and "bindingPreview" not in refused,
               "unavailable bounded inspection masqueraded as a clean authoring result")
        declaration = "module Max;public Nat Read(){Nat value=1;return value;}"
        maximum = "//" + "x" * (holdfast.MAX_SOURCE_BYTES - len(declaration) - 3) + "\n" + declaration
        ensure(len(maximum.encode()) == holdfast.MAX_SOURCE_BYTES, "candidate-bound fixture lost its exact size")
        refused = _post(server, "/api/authoring", {"source": maximum})
        ensure(refused["ok"] is False and cast("dict[str, object]", refused["error"])["kind"] == "limit"
               and "findings" not in refused and "bindingPreview" not in refused,
               "explicit-binding insertion published a candidate exceeding the compiler source budget")
        for payload in ({}, {"source": source, "path": "arbitrary"}, {"source": 12},
                        {"source": "x" * (holdfast.MAX_SOURCE_BYTES + 1)}):
            ensure(_http(server, "/api/authoring", payload)[0] == 400,
                   "HTTP authoring accepted missing/extra/non-text/oversized input")


def _authoring_worker_refusals() -> None:
    source = "// \U0001f680\r\nmodule M;\rpublic Nat Read(){Nat value=1;return value;}"
    request: dict[str, object] = {"action": "authoring", "source": source}
    with (
        patch.object(holdfast, "_tokens", wraps=holdfast._tokens) as tokens,
        patch.object(holdfast, "parse_module", wraps=holdfast.parse_module) as parse,
    ):
        response = handle_compiler_request(request, mathematical_parser=Path("/prepared/native/holdfast-parser"))
    tokens.assert_called_once_with(source.encode())
    ensure(response["ok"] is True and parse.call_count == 2, "expected checked preview and independent translation")
    ensure(all(call.args[0] == str(response["bindingPreview"]).encode() for call in parse.call_args_list),
           "preview checks used different source bytes")
    for kind in ("inspection-limit", "lint-preview", "format"):
        with patch("toolchain.playground_worker.lint_binding_preview",
                   side_effect=holdfast.HoldFastError(kind, 3, 19, "independent producer refusal")):
            refused = handle_compiler_request(request, mathematical_parser=Path("/prepared/native/holdfast-parser"))
        ensure(refused["ok"] is False and cast("dict[str, object]", refused["error"])["kind"] == kind
               and "findings" not in refused and "bindingPreview" not in refused,
               "failed preview producer published partial authoring success")
    source_sha256 = hashlib.sha256(source.encode()).hexdigest()
    finding: dict[str, object] = {"code": "HOLDFAST102", "message": "document public member", "line": 3, "column": 12}
    valid: dict[str, object] = {"ok": True, "sourceHash": source_sha256, "findings": [finding],
                               "bindingPreview": source}
    malformed = [
        {**valid, "sourceHash": "0" * 64}, {**valid, "extra": True},
        {key: value for key, value in valid.items() if key != "bindingPreview"},
        {**valid, "findings": {}}, {**valid, "findings": [None]},
        {**valid, "findings": [finding] * (playground.MAX_AUTHORING_FINDINGS + 1)},
        {**valid, "bindingPreview": 1},
        {**valid, "bindingPreview": "\U0001f680" * (holdfast.MAX_SOURCE_BYTES // 4 + 1)},
    ]
    malformed.extend({**valid, "findings": [{**finding, field: value}]} for field, value in (
        ("code", "HOLDFAST999"), ("code", []), ("message", ""), ("message", 0),
        ("line", True), ("line", 0), ("line", 99), ("column", True), ("column", 0),
        ("column", 999), ("extra", "unrecognized")))
    # The supplementary character is one compiler code point, not two columns.
    malformed.append({**valid, "findings": [{**finding, "line": 1, "column": 6}]})
    with _running() as server:
        for response in malformed:
            worker_reply = (0, json.dumps(response).encode())
            with patch.object(playground._BATCH_WORKER, "request", return_value=worker_reply):
                refused = _post(server, "/api/authoring", {"source": source})
            ensure(refused["ok"] is False and cast("dict[str, object]", refused["error"])["kind"] == "internal"
                   and "findings" not in refused and "bindingPreview" not in refused,
                   "malformed authoring worker reply escaped complete-result validation")
        with patch.object(playground._BATCH_WORKER, "request", side_effect=playground.subprocess.TimeoutExpired("worker", 5)):
            refused = _post(server, "/api/authoring", {"source": source})
        ensure(refused["ok"] is False and cast("dict[str, object]", refused["error"])["kind"] == "timeout",
               "authoring worker timeout masqueraded as completed analysis")
        recovered = _post(server, "/api/authoring", {"source": source})
        ensure(recovered["ok"] is True and "let Nat value" in str(recovered["bindingPreview"]),
               "authoring service did not recover from a refused worker reply")


def _http_authority_and_bounds() -> None:
    with _running() as server:
        for path in ("/", "/index.html", "/app.mjs", "/style.css", "/?example=vectors",
                     "/index.html?example=dependent", "/borrow-checking/", "/graded-types/",
                     "/dependent-types/", "/formal-verification/", "/documentation/", "/language/reference/",
                     "/topic.css", "/holdfast-icon.svg", "/github.svg", "/playground-preview.png", "/sitemap.xml"):
            status, headers, _raw = _http(server, path, method="GET")
            ensure(status == 200 and headers.get("Cache-Control") == "no-store"
                   and headers.get("Referrer-Policy") == "no-referrer"
                   and headers.get("X-Frame-Options") == "DENY", "asset response lacks local privacy policy")
        for path in ("/../README.md", "/%2e%2e/README.md", "/README.md", "/app.mjs?anything"):
            ensure(_http(server, path, method="GET")[0] == 404, "HTTP exposed a client-selected file")
        for headers, expected in (({"Host": "attacker.invalid"}, 403),
                                  ({"Origin": "https://attacker.invalid"}, 403),
                                  ({"Authorization": "Bearer wrong"}, 401),
                                  ({"Content-Type": "text/plain"}, 415),
                                  ({"Content-Length": "1048577"}, 413),
                                  ({"Transfer-Encoding": "chunked"}, 400)):
            raw = b"" if "Content-Length" in headers or "Transfer-Encoding" in headers else b"{}"
            ensure(_http(server, "/api/session", raw=raw, headers=headers)[0] == expected,
                   f"HTTP authority/body guard failed: {headers}")
        for raw in (b'{"source":"a","source":"b"}', b"[]", b'{"x":NaN}', b'{"x":"\xff"}',
                    b'{"x":' + b"[" * 64 + b"0" + b"]" * 64 + b"}"):
            ensure(_http(server, "/api/compile", raw=raw)[0] == 400, "HTTP accepted invalid strict JSON")
        for payload in ({}, {"source": _SOURCE, "path": "arbitrary"}, {"source": 12},
                        {"source": "x" * (holdfast.MAX_SOURCE_BYTES + 1)}):
            ensure(_http(server, "/api/compile", payload)[0] == 400, "HTTP accepted invalid compiler shape/size")
        ensure(_http(server, "/api/evaluate", {"source": _SOURCE, "expression": "1", "valueType": "usize"})[0] == 400,
               "HTTP accepted a represented expression type")
        ensure(_http(server, "/api/lsp", {"session": "missing", "message": {}})[0] == 410,
               "unknown session created an implicit LSP server")
        with patch.object(playground, "MAX_SESSIONS", 1):
            session_id = cast("str", _post(server, "/api/session", {})["session"])
            ensure(_http(server, "/api/session", {})[0] == 400, "HTTP admitted excess sessions")
            server.sessions[session_id].last_activity -= playground.SESSION_IDLE_SECONDS + 1
            ensure(_http(server, "/api/lsp", {"session": session_id, "message": {}})[0] == 410,
                   "expired session remained usable")
            ensure(isinstance(_post(server, "/api/session", {})["session"], str), "expiry did not release a slot")
        session_id = cast("str", _post(server, "/api/session", {})["session"])
        ensure(_post(server, "/api/close", {"session": session_id}) == {"closed": True},
               "explicit tab close did not release its session")
        ensure(_post(server, "/api/close", {"session": session_id}) == {"closed": True},
               "duplicate tab close is not idempotent")
        ensure(_http(server, "/api/lsp", {"session": session_id, "message": {}})[0] == 410,
               "closed tab retained language-server state")


def _http_lsp() -> None:
    with _running() as server:
        session_id = cast("str", _post(server, "/api/session", {})["session"])
        other_session_id = cast("str", _post(server, "/api/session", {})["session"])
        initialized = _rpc(server, session_id, "initialize", {"capabilities": {}}, 1)
        ensure(initialized[0]["id"] == 1 and "result" in initialized[0], "HTTP LSP initialize failed")
        _rpc(server, session_id, "initialized")
        messages = _rpc(server, session_id, "textDocument/didOpen", {
            "textDocument": {"uri": _URI, "languageId": "holdfast", "version": 1, "text": _SOURCE}})
        params = cast("dict[str, object]", messages[0]["params"])
        ensure(params["version"] == 1 and params["diagnostics"] == [], "valid unsaved source has wrong diagnostics")
        result = _rpc(server, session_id, "textDocument/hover", {
            "textDocument": {"uri": _URI}, "position": {"line": 2, "character": 12}}, 2)
        ensure("Square" in str(result[0].get("result")), "real hover lost compiler signature")
        defined = _rpc(server, session_id, "textDocument/definition", {
            "textDocument": {"uri": _URI}, "position": {"line": 2, "character": 54}}, 3)
        ensure(defined[0].get("result") == {"uri": _URI, "range": {
            "start": {"line": 2, "character": 31}, "end": {"line": 2, "character": 37}}},
            "definition did not return the independently expected local declaration")
        formatted = _rpc(server, session_id, "textDocument/formatting", {
            "textDocument": {"uri": _URI}, "options": {"tabSize": 2, "insertSpaces": True}}, 4)
        ensure(isinstance(formatted[0].get("result"), list), "formatting did not return an editor edit")
        _rpc(server, other_session_id, "initialize", {"capabilities": {}}, 10)
        _rpc(server, other_session_id, "initialized")
        missing = _rpc(server, other_session_id, "textDocument/hover", {
            "textDocument": {"uri": _URI}, "position": {"line": 2, "character": 12}}, 11)
        ensure("error" in missing[0], "LSP session leaked another tab's open document")
        broken = _SOURCE.replace("x * x", "true")
        changed = _rpc(server, session_id, "textDocument/didChange", {
            "textDocument": {"uri": _URI, "version": 2}, "contentChanges": [{"text": broken}]})
        params = cast("dict[str, object]", changed[0]["params"])
        ensure(params["version"] == 2 and bool(params["diagnostics"]), "changed unsaved source lost its error/version")
        _rpc(server, session_id, "textDocument/didChange", {
            "textDocument": {"uri": _URI, "version": 1}, "contentChanges": [{"text": _SOURCE}]})
        refused = _rpc(server, session_id, "textDocument/hover", {
            "textDocument": {"uri": _URI}, "position": {"line": 2, "character": 12}}, 12)
        ensure(refused[0].get("result") is None, "older update restored successful semantic facts")
        recovered = _rpc(server, session_id, "textDocument/didChange", {
            "textDocument": {"uri": _URI, "version": 3}, "contentChanges": [{"text": _SOURCE}]})
        ensure(cast("dict[str, object]", recovered[0]["params"])["diagnostics"] == [], "full replacement failed recovery")
        _rpc(server, session_id, "shutdown", request_id=20)
        _rpc(server, session_id, "exit")


def _absolute_read_deadline() -> None:
    with patch.object(playground, "REQUEST_READ_TIMEOUT_SECONDS", 0.2), _running() as server:
        for prefix in (b"POST /api/session HTTP/1.1\r\nHost: ",
                       (f"POST /api/session HTTP/1.1\r\nHost: {server.authority}\r\n"
                        f"Authorization: Bearer {server.token}\r\nContent-Type: application/json\r\n"
                        "Content-Length: 20\r\n\r\n{").encode()):
            with socket.create_connection(("127.0.0.1", server.server_address[1]), timeout=2) as connection:
                connection.sendall(prefix)
                start = time.monotonic()
                # Exceed the request deadline without timing out on inactivity. The server still frees the slot.
                for _ in range(6):
                    time.sleep(0.06)
                    try:
                        connection.sendall(b" ")
                    except OSError:
                        break
                try:
                    connection.shutdown(socket.SHUT_WR)
                    connection.recv(4096)
                except OSError:
                    pass
                ensure(time.monotonic() - start < 1.5, "trickled input extended the absolute read budget")
            ensure(_http(server, "/", method="GET")[0] == 200,
                   "expired read kept the synchronous service unavailable")


def _http_extended_expressions() -> None:
    source = ("module Expressions;\n"
              "public Nat Remaining(Nat total,Nat used)=>Nat.SaturatingSub(total,used);\n"
              "public bool Allowed(Nat value,bool paused)=>!paused&&(value>=3&&value<10||value==20);\n"
              "public bool Changed(bool before,bool after)=>before!=after;\n")
    source_sha256 = hashlib.sha256(source.encode()).hexdigest()
    with _native_running() as server:
        compiled = _post(server, "/api/compile", {"source": source})
        ensure(compiled["ok"] is True and compiled["sourceHash"] == source_sha256,
               "extended compilation lost source identity")
        ensure("Corelib.Init.Nat.sub v_total v_used" in str(compiled["gallina"])
               and "if v_paused then" in str(compiled["gallina"]),
               "playground did not return real subtraction and Boolean emission")
        for expression, value_type, expected in (
                ("Remaining(total: 5, used: 8)", "Nat", "0"),
                ("10 - 3 - 2", "Nat", "5"),
                ("2 + 3 * 4 - 5", "Nat", "9"),
                ("Allowed(value: 8, paused: false)", "bool", "true"),
                ("Allowed(8, true)", "bool", "false"),
                ("Allowed(20, false)", "bool", "true"),
                ("Allowed(2, false)", "bool", "false"),
                ("Changed(true, false)", "bool", "true"),
                ("!false || false && false", "bool", "true"),
                ("1 < 2 < 3", "bool", "true"),
                ("4 > 3 && 4 >= 4 && 1 != 2", "bool", "true")):
            response = _post(server, "/api/evaluate", {
                "source": source, "expression": expression, "valueType": value_type})
            ensure(response == {"ok": True, "sourceHash": source_sha256, "valueType": value_type, "value": expected},
                   f"wrong isolated expression result for {expression}: {response}")
        for expression, kind in (("!1", "type"), ("1 && true", "type"),
                                 ("false || missing", "name"), ("1 < 2 > 0", "syntax")):
            refused = _post(server, "/api/evaluate", {
                "source": source, "expression": expression, "valueType": "bool"})
            ensure(refused["ok"] is False and refused["sourceHash"] == source_sha256
                   and cast("dict[str, object]", refused["error"])["kind"] == kind,
                   f"wrong refusal for {expression}: {refused}")
        refused = _post(server, "/api/evaluate", {"source": source, "expression": "5 - 8", "valueType": "Nat"})
        ensure(refused["ok"] is False and "Nat subtraction" in str(refused["error"]),
               "ordinary Nat subtraction accepted an underflow")
        authoring = _post(server, "/api/authoring", {"source": source})
        ensure(authoring["ok"] is True and authoring["bindingPreview"] == source,
               "authoring rejected or rewrote supported operator expressions")
        session = cast("str", _post(server, "/api/session", {})["session"])
        _rpc(server, session, "initialize", {"capabilities": {}}, 1)
        _rpc(server, session, "initialized")
        opened = _rpc(server, session, "textDocument/didOpen", {"textDocument": {
            "uri": _URI, "languageId": "holdfast", "version": 1, "text": source}})
        ensure(cast("dict[str, object]", opened[0]["params"])["diagnostics"] == [],
               "new operators broke existing LSP diagnostics")
        hover = _rpc(server, session, "textDocument/hover", {
            "textDocument": {"uri": _URI}, "position": {"line": 2, "character": 13}}, 2)
        ensure("Allowed" in str(hover[0].get("result")), "operator body lost resolved function facts")
        formatted = _rpc(server, session, "textDocument/formatting", {
            "textDocument": {"uri": _URI}, "options": {"tabSize": 4, "insertSpaces": True}}, 3)
        edits = cast("list[dict[str, object]]", formatted[0].get("result"))
        ensure(len(edits) == 1 and "!paused && (value >= 3 && value < 10 || value == 20)" in str(edits[0]["newText"]),
               "real isolated LSP formatting lost canonical operator spacing")


def _http_division_and_remainder() -> None:
    source = ("module Grouping;\r\n// supplementary comment: \U0001f680\r\n"
              "public Nat Groups(Nat count,Nat size){if(size!=0){return count/size;}else{return 0;}}\r\n"
              "public Nat Leftover(Nat count,Nat size){if(size!=0){return count%size;}else{return count;}}\r\n"
              "public Nat Regroup(Nat count,Nat size){if(size!=0){return count/size*2;}else{return 0;}}\r\n")
    source_sha256 = hashlib.sha256(source.encode()).hexdigest()
    with _native_running() as server:
        compiled = _post(server, "/api/compile", {"source": source})
        ensure(compiled["ok"] is True and compiled["sourceHash"] == source_sha256,
               "division compilation lost original Unicode/CRLF source identity")
        emitted = str(compiled["gallina"])
        ensure("(Corelib.Init.Nat.div v_count v_size)" in emitted
               and "(Corelib.Init.Nat.modulo v_count v_size)" in emitted,
               "playground did not expose actual quotient/remainder terms")
        for expression, expected in (("Groups(count: 17, size: 5)", "3"),
                                     ("Leftover(17, 5)", "2"), ("Regroup(20, 3)", "12"),
                                     ("20 / (3 * 2)", "3"), ("20 % 6 * 2", "4")):
            response = _post(server, "/api/evaluate", {
                "source": source, "expression": expression, "valueType": "Nat"})
            ensure(response == {"ok": True, "sourceHash": source_sha256, "valueType": "Nat", "value": expected},
                   f"wrong isolated quotient/remainder value for {expression}: {response}")
        for expression in ("17 / false", "true % 5", "17 / 0", "17 % 0"):
            refused = _post(server, "/api/evaluate", {
                "source": source, "expression": expression, "valueType": "Nat"})
            ensure(refused["ok"] is False and refused["sourceHash"] == source_sha256
                   and cast("dict[str, object]", refused["error"])["kind"] == "type"
                   and "value" not in refused and "gallina" not in refused,
                   "invalid operands retained a successful playground result")
        recovered = _post(server, "/api/evaluate", {
            "source": source, "expression": "Leftover(17, 0)", "valueType": "Nat"})
        ensure(recovered == {"ok": True, "sourceHash": source_sha256, "valueType": "Nat", "value": "17"},
               "quotient/remainder worker failed recovery after a semantic refusal")
        authoring = _post(server, "/api/authoring", {"source": source})
        ensure(authoring["ok"] is True and authoring["bindingPreview"] == source,
               "authoring changed quotient/remainder source bytes")

        session = cast("str", _post(server, "/api/session", {})["session"])
        _rpc(server, session, "initialize", {"capabilities": {}}, 1)
        _rpc(server, session, "initialized")
        opened = _rpc(server, session, "textDocument/didOpen", {"textDocument": {
            "uri": _URI, "languageId": "holdfast", "version": 1, "text": source}})
        params = cast("dict[str, object]", opened[0]["params"])
        ensure(params["version"] == 1 and params["diagnostics"] == [],
               "quotient/remainder overlay lost its clean diagnostic version")
        hovered = _rpc(server, session, "textDocument/hover", {
            "textDocument": {"uri": _URI}, "position": {"line": 2, "character": 12}}, 2)
        ensure("Groups" in str(hovered[0].get("result")),
               "division body lost compiler-backed function signatures")
        quotient_column = source.splitlines()[2].rindex("count")
        remainder_column = source.splitlines()[3].rindex("%size") + 1
        defined = _rpc(server, session, "textDocument/definition", {
            "textDocument": {"uri": _URI}, "position": {"line": 2, "character": quotient_column}}, 3)
        ensure(defined[0].get("result") == {"uri": _URI, "range": {
            "start": {"line": 2, "character": 22}, "end": {"line": 2, "character": 27}}},
            "division operand did not resolve to its original parameter span")
        token_reply = _rpc(server, session, "textDocument/semanticTokens/full", {
            "textDocument": {"uri": _URI}}, 4)
        tokens = cast("dict[str, object]", token_reply[0].get("result"))
        data = cast("list[int]", tokens["data"])
        positions: list[tuple[int, int, int]] = []
        line, column = 0, 0
        for offset in range(0, len(data), 5):
            delta, start, length = data[offset:offset + 3]
            line += delta
            column = start if delta else column + start
            positions.append((line, column, length))
        ensure((2, quotient_column, 5) in positions and (3, remainder_column, 4) in positions,
               "quotient/remainder operands lost source-bound semantic tokens")
        formatted = _rpc(server, session, "textDocument/formatting", {
            "textDocument": {"uri": _URI}, "options": {"tabSize": 4, "insertSpaces": True}}, 5)
        edits = cast("list[dict[str, object]]", formatted[0].get("result"))
        ensure(len(edits) == 1 and "return count / size;" in str(edits[0]["newText"])
               and "return count % size;" in str(edits[0]["newText"])
               and "// supplementary comment: \U0001f680" in str(edits[0]["newText"]),
               "LSP formatting lost quotient/remainder spacing or original comments")
        broken = source.replace("count/size;", "count/false;", 1)
        changed = _rpc(server, session, "textDocument/didChange", {
            "textDocument": {"uri": _URI, "version": 2}, "contentChanges": [{"text": broken}]})
        params = cast("dict[str, object]", changed[0]["params"])
        ensure(params["version"] == 2 and bool(params["diagnostics"]),
               "division operand type error lost its current overlay diagnostics")
        invalid_hover = _rpc(server, session, "textDocument/hover", {
            "textDocument": {"uri": _URI}, "position": {"line": 2, "character": 12}}, 6)
        ensure(invalid_hover[0].get("result") is None,
               "invalid division overlay retained earlier successful symbol facts")
        recovered_overlay = _rpc(server, session, "textDocument/didChange", {
            "textDocument": {"uri": _URI, "version": 3}, "contentChanges": [{"text": source}]})
        params = cast("dict[str, object]", recovered_overlay[0]["params"])
        ensure(params["version"] == 3 and params["diagnostics"] == [],
               "quotient/remainder overlay failed recovery after an invalid edit")


def cases() -> list[Case]:
    return [Case("compiler-owned-static-natural-and-boolean-results", _static_values),
            Case("compiler-refusals-injection-and-existing-budgets", _static_refusals),
            Case("reject-changed-native-runtime", _changed_native_runtime),
            Case("real-isolated-http-compilation-and-evaluation", _http_compiler, lane="toolchain"),
            Case("real-http-extended-expressions-authoring-and-editor-services", _http_extended_expressions, lane="toolchain"),
            Case("real-http-division-remainder-values-terms-and-overlay-recovery", _http_division_and_remainder, lane="toolchain"),
            Case("real-http-authoring-findings-preview-source-and-refusals", _http_authoring),
            Case("authoring-worker-incomplete-invalid-coordinate-and-budget-controls", _authoring_worker_refusals),
            Case("http-auth-authority-strict-json-path-and-session-bounds", _http_authority_and_bounds),
            Case("absolute-http-header-and-body-read-deadline", _absolute_read_deadline),
            Case("real-http-lsp-lifecycle-overlays-navigation-and-formatting", _http_lsp)]
