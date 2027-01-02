# SPDX-License-Identifier: Apache-2.0
"""Playground elaboration, native parser identity, and HTTP and browser behavior."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import threading
from functools import cache
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import cast, override
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from tests.test_holdfast_inline_witnesses import _replay_witnesses
from tests.test_holdfast_playground import _http, _native_running, _post, _running
from toolchain import (
    HoldFastError,
    StaticEvaluation,
    authoring,
    mathematical,
    mathematical_authoring,
    parser,
    playground,
    playground_browser,
    trace_browser,
    translate,
)
from toolchain import ast as syntax
from toolchain.authoring import Finding
from toolchain.cli import holdfast_playground as playground_cli
from toolchain.commands import COMMANDS
from toolchain.mathematical import Compilation
from toolchain.playground_worker import TIMEOUT_EXIT, handle_compiler_request

_PURE = "module Simple; public Nat Value() => 42;"

INDEPENDENT_CASES = True
_SOURCE = ("module Indexed;\n// supplementary comment: \U0001f680\n"
           "public definition Vec<Nat, 2> Pair() => VCons(7, VCons(8, VNil<Nat>()));\n"
           "public definition Nat Last() => At(Pair(), FSucc(FZero<0>()));\n")
_DIGEST = hashlib.sha256(_SOURCE.encode()).hexdigest()


def _result(value: str = "8", value_type: str = "Nat") -> dict[str, object]:
    return {"ok": True, "sourceHash": _DIGEST, "valueType": value_type, "value": value}


def _reply(response: dict[str, object]) -> tuple[int, bytes]:
    return (0, json.dumps(response).encode())


def _http_whole_language_request_shape() -> None:
    with _running() as server:
        for mode in ("pure", "mathematical", "borrow", "", 1, None):
            status, _, body = _http(server, "/api/compile", {"source": _SOURCE, "mode": mode})
            ensure(status == 400 and "error" in json.loads(body),
                   f"client-selected compiler mode {mode!r} reached compilation")


def _http_dispatch_and_strict_fields() -> None:
    with _running() as server:
        parser = server.mathematical_parser
        request = {"source": _SOURCE, "expression": "Last()", "valueType": "Nat"}
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(_result())) as worker:
            ensure(_post(server, "/api/evaluate", request) == _result(),
                   "mathematical HTTP response changed its exact source or typed value")
        _, command, header, payload = worker.call_args.args
        forwarded = json.loads(payload)
        ensure(forwarded == {**request, "action": "evaluate"}
               and header == f"{len(payload)} {playground.COMPILER_TIMEOUT_SECONDS - 0.5}\n".encode(),
               "HTTP dispatch changed authored input")
        ensure(command[:3] == [sys.executable, "-I", "-c"] and len(command) == 4
               and _SOURCE not in " ".join(command) and "Last()" not in " ".join(command),
               "authored mathematical source or expression became an executable argument")
        ensure(worker.call_args.kwargs["timeout_seconds"] == playground.COMPILER_TIMEOUT_SECONDS,
               "mathematical compilation escaped the isolated worker timeout")
        compile_reply: dict[str, object] = {
            "ok": True, "sourceHash": _DIGEST, "module": "Indexed", "gallina": "Module Indexed.\nEnd Indexed.\n",
            "editorServices": False, "findings": []}
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(compile_reply)):
            ensure(_post(server, "/api/compile", {"source": _SOURCE}) == compile_reply,
                   "mathematical compilation lost its Gallina result")
        invalid_requests: tuple[tuple[str, dict[str, object]], ...] = (
            ("/api/compile", {"source": _SOURCE, "parser": str(parser)}),
            ("/api/compile", {"source": _SOURCE, "executable": str(parser)}),
            ("/api/authoring", {"source": _SOURCE, "mode": "mathematical"}),
            ("/api/evaluate", {**request, "valueType": "Vec<Nat,2>"}),
            ("/api/evaluate", {**request, "expression": "x" * 4097}),
            ("/api/compile", {"source": _SOURCE, "mode": {"name": "mathematical"}}),
        )
        with patch.object(playground._BATCH_WORKER, "request") as worker:
            for path, payload in invalid_requests:
                status, _, _ = _http(server, path, payload)
                ensure(status == 400, f"invalid mathematical request reached {path}")
            ensure(not worker.called, "malformed request launched a compiler worker")


def _worker_reply_binding() -> None:
    with _running() as server:
        request = {"source": _SOURCE, "expression": "Last()", "valueType": "Nat"}
        malformed: tuple[dict[str, object], ...] = (
            {**_result(), "sourceHash": hashlib.sha256(b"different source").hexdigest()},
            {**_result(), "mode": "mathematical"},
            _result("-1"),
            _result("true", "bool"),
            {**_result(), "value": 8},
            {"ok": False, "sourceHash": _DIGEST,
             "error": {"kind": "type", "message": "wrong length", "line": True, "column": 1}},
            {"ok": False, "sourceHash": _DIGEST,
             "error": {"kind": "invented", "message": "wrong length", "line": 1, "column": 1}},
        )
        for response in malformed:
            with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(response)):
                refused = _post(server, "/api/evaluate", request)
            ensure(refused["ok"] is False and refused["sourceHash"] == _DIGEST
                   and cast("dict[str, object]", refused["error"])["kind"] == "internal"
                   and "value" not in refused and "gallina" not in refused,
                   "malformed mathematical worker reply escaped source/type/schema validation")
        semantic_error: dict[str, object] = {"kind": "type", "message": "expression: wrong vector length",
                                            "line": 1, "column": 1}
        semantic: dict[str, object] = {"ok": False, "sourceHash": _DIGEST, "error": semantic_error}
        for kind in ("type", "inference", "protocol", "grade"):
            semantic_error["kind"] = kind
            with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(semantic)):
                ensure(_post(server, "/api/evaluate", request) == semantic,
                       "semantic mathematical refusal was replaced with a success or infrastructure error")
        with patch.object(playground._BATCH_WORKER, "request",
                          side_effect=subprocess.TimeoutExpired("worker", playground.COMPILER_TIMEOUT_SECONDS)):
            refused = _post(server, "/api/evaluate", request)
        ensure(refused["ok"] is False and refused["sourceHash"] == _DIGEST
               and cast("dict[str, object]", refused["error"])["kind"] == "timeout",
               "mathematical worker timeout retained a successful or unbound result")
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(_result())):
            ensure(_post(server, "/api/evaluate", request) == _result(),
                   "mathematical transport failed recovery after rejected worker replies")
        batch_request = playground._BATCH_WORKER.request

        def interrupted(key: object, command: list[str], header: bytes, payload: bytes, *,
                        timeout_seconds: float, max_body_bytes: int, timeout_exit: int) -> tuple[int, bytes]:
            script = ("import sys; data = sys.stdin.buffer; "
                      "data.read(int(data.readline().split()[0])); "
                      f"raise SystemExit({TIMEOUT_EXIT})")
            return batch_request((key, "interrupted"), [*command[:3], script], header, payload,
                                 timeout_seconds=timeout_seconds, max_body_bytes=max_body_bytes,
                                 timeout_exit=timeout_exit)

        with patch.object(playground._BATCH_WORKER, "request", side_effect=interrupted):
            refused = _post(server, "/api/evaluate", request)
        ensure(cast("dict[str, object]", refused["error"])["kind"] == "timeout",
               "native tool interruption lost its timeout outcome")


def _changed_grade_support_refuses() -> None:
    with _running() as server:
        support = Path(__file__).resolve().parents[1] / "rocq" / "graded_core_source.v"
        ensure(support in server.compiler_inputs, "grade checker omitted from the prepared compiler generation")
        original_hash = playground.file_sha256

        def changed(path: Path) -> str:
            return "0" * 64 if path == support else original_hash(path)

        with patch.object(playground, "file_sha256", side_effect=changed):
            ensure(_post(server, "/api/compiler-generation", {})["current"] is False,
                   "a changed grade checker retained the prepared generation")
            refused = _post(server, "/api/compile", {"source": _SOURCE})
        ensure(refused["ok"] is False and "gallina" not in refused,
               "a stale grade checker retained compilation authority")


def _native_grade_diagnostics() -> None:
    source = "module Graded; definition Nat Read(Nat n @ NatExact(1)) => n;"
    with _native_running() as server:
        accepted = _post(server, "/api/compile", {"source": source})
        ensure(accepted["ok"] is True and "Graded replay Read NatExact" in cast("str", accepted["gallina"]),
               f"graded compilation failed through the native worker: {accepted}")
        invalid = source.replace("NatExact(1)", "NatExact(0)")
        refused = _post(server, "/api/compile", {"source": invalid})
        ensure(refused["ok"] is False and cast("dict[str, object]", refused["error"])["kind"] == "grade"
               and refused["sourceHash"] == hashlib.sha256(invalid.encode()).hexdigest(),
               f"the native worker did not preserve the source-bound grade refusal: {refused}")


def _changed_parser_refuses() -> None:
    with _running() as server:
        parser = server.mathematical_parser
        initial = _post(server, "/api/compiler-generation", {})
        ensure(initial.get("current") is True, "prepared compiler generation unavailable")

        def replace_during_worker(*_args: object, **_kwargs: object) -> tuple[int, bytes]:
            parser.write_bytes(b"replaced parser with different executable bytes")
            return _reply({"ok": True, "sourceHash": _DIGEST, "module": "Indexed", "gallina": "stale terms",
                             "editorServices": False, "findings": []})

        request = {"source": _SOURCE}
        with patch.object(playground._BATCH_WORKER, "request", side_effect=replace_during_worker) as worker:
            refused = _post(server, "/api/compile", request)
        ensure(worker.call_count == 1 and refused["ok"] is False and "gallina" not in refused,
               "parser changed during compilation retained its earlier successful result")
        ensure(_post(server, "/api/compiler-generation", {}) == {**initial, "current": False},
               "changed dependency retained the prepared diagnostic generation")
        with patch.object(playground._BATCH_WORKER, "request") as worker:
            status, _, body = _http(server, "/api/compile", request)
        response = cast("dict[str, object]", json.loads(body))
        ensure(status != 200 or response.get("ok") is False,
               "changed native parser identity retained mathematical compile authority")
        ensure(not worker.called, "changed native parser launched an isolated compiler worker")
        with patch.object(playground._BATCH_WORKER, "request") as worker:
            pure = _post(server, "/api/compile", {"source": _PURE})
        ensure(pure["ok"] is False and pure["editorServices"] is False and not worker.called,
               "changed parser retained authority for ordinary functions")
        authoring = _post(server, "/api/authoring", {"source": _PURE})
        ensure(authoring["ok"] is True,
               "independent authoring unnecessarily depended on mathematical parser identity")


def _worker_mathematical_routing() -> None:
    parser = Path("/prepared/native/holdfast-parser")
    compile_input: dict[str, object] = {"source": _SOURCE, "action": "compile"}
    with (patch.object(mathematical, "parse_source") as parse,
          patch.object(mathematical, "inspect_source", return_value=Compilation("Indexed", "actual Gallina", ())) as inspect):
        response = handle_compiler_request(compile_input, mathematical_parser=parser)
    ensure(response == {"ok": True, "sourceHash": _DIGEST,
                        "module": "Indexed", "gallina": "actual Gallina", "editorServices": False, "findings": []},
           "worker changed the mathematical elaborator's actual result")
    parse.assert_called_once_with(_SOURCE.encode(), parser)
    inspect.assert_called_once_with(_SOURCE.encode(), parse.return_value, inspect_assertions=True)
    finding = Finding("HOLDFAST105", "generic type parameter 'element' should use PascalCase", 3, 36)
    with (patch.object(mathematical, "parse_source"),
          patch.object(mathematical, "inspect_source", return_value=Compilation("Indexed", "actual Gallina", (finding,)))):
        response = handle_compiler_request(compile_input, mathematical_parser=parser)
    ensure(response["findings"] == [{"code": "HOLDFAST105", "message": finding.message, "line": 3, "column": 36}],
           "worker lost the mathematical producer's original naming finding")
    evaluate_input: dict[str, object] = {"source": _SOURCE, "action": "evaluate",
                                       "expression": "Last()", "valueType": "Nat"}
    with patch("toolchain.mathematical.evaluate_source", return_value=StaticEvaluation("Nat", 8)) as evaluate_math:
        response = handle_compiler_request(evaluate_input, mathematical_parser=parser)
    ensure(response == _result(), "worker fabricated a mathematical console value")
    ensure(evaluate_math.call_args.args == (_SOURCE.encode(), "Last()", "Nat", parser),
           "worker changed the expression, result type or parser identity")
    with patch("toolchain.mathematical.evaluate_source", return_value=StaticEvaluation("bool", False)):
        response = handle_compiler_request({**evaluate_input, "valueType": "bool"}, mathematical_parser=parser)
    ensure(response == _result("false", "bool"), "false mathematical result was confused with no result")
    with (patch.object(mathematical, "parse_source"),
          patch.object(mathematical, "inspect_source", side_effect=HoldFastError("type", 3, 12, "wrong length"))):
        response = handle_compiler_request(compile_input, mathematical_parser=parser)
    ensure(response == {"ok": False, "sourceHash": _DIGEST, "editorServices": False,
                        "error": {"kind": "type", "message": "wrong length", "line": 3, "column": 12}},
           "worker lost original mathematical diagnostic positions or source identity")


def _mathematical_ref_contract_reply_validation() -> None:
    source = ("module Contracts;\npublic Unit Keep(ref Span<byte> pkt)\n"
              "    ensures pkt.Base == old(pkt.Base)\n{ return (); }\n")
    finding: dict[str, object] = {
        "code": "HOLDFAST109", "message": "ref preserves pkt.Base", "line": 3, "column": 13}
    additional = {**finding, "code": "HOLDFAST112", "message": "the checked descriptor supplies this fact"}
    reply: dict[str, object] = {"ok": True, "sourceHash": hashlib.sha256(source.encode()).hexdigest(),
                                "module": "Contracts", "gallina": "checked-source terms", "editorServices": False,
                                "findings": [finding, additional]}
    with _running() as server:
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(reply)):
            ensure(_post(server, "/api/compile", {"source": source}) == reply,
                   "valid ref contract warning prevented mathematical compilation")
        misplaced = {**reply, "findings": [{**finding, "column": 12}]}
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(misplaced)):
            result = _post(server, "/api/compile", {"source": source})
        ensure(result["ok"] is False and "findings" not in result, "a warning in whitespace reached the browser")
        for extra in ([finding, finding], [additional, finding], [{**finding, "code": "HOLDFAST134"}]):
            with patch.object(playground._BATCH_WORKER, "request", return_value=_reply({**reply, "findings": extra})):
                result = _post(server, "/api/compile", {"source": source})
            ensure(result["ok"] is False and "findings" not in result,
                   "invalid finding order or an opt-in finding reached the browser")


def _full_language_in_ordinary_modules() -> None:
    prepared = Path("/prepared/native/holdfast-parser")
    digest = hashlib.sha256(_PURE.encode()).hexdigest()
    with (patch.object(mathematical, "parse_source") as parse,
          patch.object(mathematical, "inspect_source", return_value=Compilation("Simple", "actual terms", ())) as full):
        pure = handle_compiler_request({"source": _PURE, "action": "compile"}, mathematical_parser=prepared)
        parse.assert_called_once_with(_PURE.encode(), prepared)
        full.assert_called_once_with(_PURE.encode(), parse.return_value, inspect_assertions=True)
        ensure(pure == {"ok": True, "sourceHash": digest, "module": "Simple", "gallina": translate(_PURE.encode()).gallina,
                        "editorServices": True, "findings": []},
               "ordinary functions bypassed the full elaborator or lost editor services")
    with (patch.object(mathematical, "parse_source"),
          patch.object(mathematical, "inspect_source", side_effect=HoldFastError("type", 1, 20, "full source judgment"))):
        refused = handle_compiler_request({"source": _PURE, "action": "compile"}, mathematical_parser=prepared)
    ensure(refused["ok"] is False and refused["sourceHash"] == digest and "gallina" not in refused
           and refused["error"] == {"kind": "type", "message": "full source judgment", "line": 1, "column": 20},
           "editor-service acceptance replaced the full language's refusal")
    expression = "At(VCons(Value(), VNil<Nat>()), FZero<0>())"
    request: dict[str, object] = {"source": _PURE, "action": "evaluate", "expression": expression, "valueType": "Nat"}
    with patch("toolchain.mathematical.evaluate_source", return_value=StaticEvaluation("Nat", 42)) as evaluate_full:
        evaluated = handle_compiler_request(request, mathematical_parser=prepared)
        ensure(evaluated == {"ok": True, "sourceHash": digest, "valueType": "Nat", "value": "42"}
               and evaluate_full.call_args.args == (_PURE.encode(), expression, "Nat", prepared),
               "the surrounding module restricted the language available in the console")


def _mathematical_naming_reply_validation() -> None:
    source = ("module Naming;\n// supplementary: \U0001f680\r\n"
              "public definition element Identity<element>(element value) => value;\n")
    digest = hashlib.sha256(source.encode()).hexdigest()
    finding: dict[str, object] = {
        "code": "HOLDFAST105", "message": "generic type parameter 'element' should use PascalCase",
        "line": 3, "column": 36}
    valid: dict[str, object] = {"ok": True, "sourceHash": digest, "module": "Naming",
                                "gallina": "actual checked-source terms", "editorServices": False, "findings": [finding]}
    request: dict[str, object] = {"source": source}
    malformed: tuple[dict[str, object], ...] = (
        {key: value for key, value in valid.items() if key != "findings"},
        {key: value for key, value in valid.items() if key != "editorServices"},
        {**valid, "editorServices": 0},
        {**valid, "editorServices": "false"},
        {**valid, "editorServices": True},
        {**valid, "findings": None},
        {**valid, "findings": "not a list"},
        {**valid, "findings": [{**finding, "code": "HOLDFAST100"}]},
        {**valid, "findings": [{**finding, "code": "HOLDFAST999"}]},
        {**valid, "findings": [{**finding, "line": True}]},
        {**valid, "findings": [{**finding, "line": 99}]},
        {**valid, "findings": [{**finding, "column": 999}]},
        {**valid, "findings": [{**finding, "column": 7}]},
        {**valid, "findings": [{**finding, "column": 37}]},
        {**valid, "findings": [{**finding, "message": ""}]},
        {**valid, "findings": [{**finding, "extra": "unrecognized"}]},
        {**valid, "findings": [finding, finding]},
        {**valid, "sourceHash": hashlib.sha256(b"old source").hexdigest()},
    )
    with _running() as server:
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(valid)):
            ensure(_post(server, "/api/compile", request) == valid,
                   "valid naming warnings prevented mathematical compilation")
        for response in malformed:
            with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(response)):
                refused = _post(server, "/api/compile", request)
            ensure(refused["ok"] is False and refused["sourceHash"] == digest
                   and cast("dict[str, object]", refused["error"])["kind"] == "internal"
                   and "gallina" not in refused and "findings" not in refused,
                   "invalid naming findings retained compilation output or a clean warning result")
        with patch.object(playground, "MAX_AUTHORING_FINDINGS", 0), \
                patch.object(playground._BATCH_WORKER, "request", return_value=_reply(valid)):
            refused = _post(server, "/api/compile", request)
        ensure(refused["ok"] is False and "gallina" not in refused,
               "mathematical naming findings escaped their configured count budget")
        underscored_source = source.replace("element", "T_value")
        underscored: dict[str, object] = {
            **valid, "sourceHash": hashlib.sha256(underscored_source.encode()).hexdigest(),
            "findings": [{**finding, "message": "generic type parameter 'T_value' should use PascalCase"}]}
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(underscored)):
            ensure(_post(server, "/api/compile", {**request, "source": underscored_source}) == underscored,
                   "capital-initial name with underscores was confused with PascalCase")
        capital_source = source.replace("element", "T")
        capital: dict[str, object] = {
            **valid, "sourceHash": hashlib.sha256(capital_source.encode()).hexdigest(),
            "findings": [{**finding, "message": "generic type parameter 'T' should use PascalCase", "column": 30}]}
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(capital)):
            refused = _post(server, "/api/compile", {**request, "source": capital_source})
        ensure(refused["ok"] is False and "findings" not in refused,
               "clean PascalCase type received a fabricated naming warning")
        two_source = source + "public definition item Again<item>(item value) => value;\n"
        later: dict[str, object] = {**finding, "line": 4, "column": 30,
                                    "message": "generic type parameter 'item' should use PascalCase"}
        reordered: dict[str, object] = {
            **valid, "sourceHash": hashlib.sha256(two_source.encode()).hexdigest(), "findings": [later, finding]}
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(reordered)):
            refused = _post(server, "/api/compile", {**request, "source": two_source})
        ensure(refused["ok"] is False and "findings" not in refused,
               "out-of-order worker naming coordinates bypassed complete reply validation")
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(valid)):
            ensure(_post(server, "/api/compile", request) == valid,
                   "mathematical naming transport failed recovery after malformed warnings")
        pattern_source = (
            "module Pattern;\n"
            "public definition Nat Check(bool flag) => match (flag) { None => 1, _ => 0 };\n"
        )
        pattern_digest = hashlib.sha256(pattern_source.encode()).hexdigest()
        retired_finding: dict[str, object] = {
            "code": "HOLDFAST106",
            "message": "retired pattern finding",
            "line": 2,
            "column": 58,
        }
        retired_payload: dict[str, object] = {
            "ok": True,
            "sourceHash": pattern_digest,
            "module": "Pattern",
            "gallina": "actual checked-source terms",
            "editorServices": False,
            "findings": [retired_finding],
        }
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(retired_payload)):
            refused = _post(server, "/api/compile", {"source": pattern_source})
        ensure(refused["ok"] is False and "findings" not in refused,
               "retired HOLDFAST106 finding code bypassed reply validation")


def _native_cli_startup() -> None:
    commands = [command for command in COMMANDS if command.name.startswith("holdfast-playground")]
    ensure(len(commands) == 1 and commands[0].guest_only([]),
           "unified playground did not select exactly one native-backed launch")
    with patch("toolchain.parser.cached_build") as build, patch.object(playground_cli, "PlaygroundServer") as factory:
        prepared = build.return_value.__enter__.return_value
        prepared.executable = Path("/native/lane/build/holdfast-parser")
        server = factory.return_value.__enter__.return_value
        server.launch_url = "http://127.0.0.1:12345/#token=fixture"
        ensure(playground_cli.main(["--port", "0"]) == 0,
               "mathematical playground failed its prepared native startup")
        ensure(build.call_count == 1 and factory.call_args.args == (0,)
               and factory.call_args.kwargs == {"mathematical_parser": prepared.executable},
               "native parser was rebuilt per request or not supplied to the local server")
        ensure(server.serve_forever.call_count == 1,
               "prepared mathematical playground did not enter its HTTP service")
    with patch("toolchain.parser.cached_build", side_effect=RuntimeError("native tools unavailable")), \
            patch.object(playground_cli, "PlaygroundServer") as factory:
        ensure(playground_cli.main(["--port", "0"]) == 1 and not factory.called,
               "unavailable native toolchain started a mathematical service without its parser")


def _pure_authoring_rejects_mathematical_lint() -> None:
    digest = hashlib.sha256(_PURE.encode()).hexdigest()
    clean: dict[str, object] = {"ok": True, "sourceHash": digest, "bindingPreview": _PURE, "findings": []}
    invalid: dict[str, object] = {
        **clean, "findings": [{"code": "HOLDFAST105", "message": "unsupported generic type naming finding",
                              "line": 1, "column": 1}]}
    with _running() as server:
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(invalid)):
            refused = _post(server, "/api/authoring", {"source": _PURE})
        ensure(refused["ok"] is False and cast("dict[str, object]", refused["error"])["kind"] == "internal"
               and "findings" not in refused and "bindingPreview" not in refused,
               "pure authoring accepted a mathematical-only naming finding")
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(clean)):
            ensure(_post(server, "/api/authoring", {"source": _PURE}) == clean,
                   "pure authoring failed recovery after a refused mathematical finding")


def _playground_formatting_example_assets() -> None:
    root = Path(__file__).resolve().parents[2]
    playground_dir = root / "tools/toolchain/playground"
    docs_dir = root / "docs"
    ensure(not playground_dir.exists() or not any(playground_dir.iterdir()),
           "duplicate tools/toolchain/playground asset directory must remain retired")
    html = (docs_dir / "index.html").read_text(encoding="utf-8")
    script = (docs_dir / "app.mjs").read_text(encoding="utf-8")
    highlight = (docs_dir / "compiler/highlight.mjs").read_text(encoding="utf-8")
    tokens = (docs_dir / "compiler/tokens.mjs").read_text(encoding="utf-8")
    styles = (docs_dir / "common.css").read_text(encoding="utf-8")
    ensure('href="./style.css"' in html and 'src="./app.mjs"' in html,
           "playground index.html must use relative ./style.css and ./app.mjs asset paths for GitHub Pages")
    for anchor in ("overview", "playground", "pillars", "tour", "reference", "verification", "specifications"):
        ensure(f'id="{anchor}"' in html, f"GitHub Pages index.html omitted jump target #{anchor}")
    ensure("export const EXAMPLES = {" in script and "export async function browserApi(" in script,
           "playground app.mjs omitted exported EXAMPLES or in-browser browserApi runtime")
    ensure('<option value="formatting">Raw strings &amp; checked formatting</option>' in html,
           "playground selector omitted the raw-strings and checked-formatting example")
    ensure("formatting: {" in script and ".Write($" in script and '"""' in script,
           "playground app.mjs omitted the raw-strings and checked-formatting example source")
    ensure('<option value="ergonomics">Records, properties, updates &amp; guards</option>' in html,
           "playground selector omitted the records, properties, updates and guards example")
    ensure("ergonomics: {" in script and "counter with {" in script and "previous is Succ(" in script,
           "playground app.mjs omitted the records, properties, updates and guards example source")
    ensure("export function buildHoldFastMonarchLanguage()" in highlight
           and "export const HOLDFAST_LEXICAL_PATTERNS = Object.freeze({" in highlight
           and "export function createTicketTracker(" in script
           and "export function projectGrammarSemanticTokens(" in tokens
           and "export function highlightHoldFastCodeHtml(" in highlight
           and "[^<>=\\r\\n;{}&|-]+" not in highlight
           and 'monaco.languages.setMonarchTokensProvider("holdfast", buildHoldFastMonarchLanguage())' in script
           and "genericArgs:" in highlight
           and '"typeParameter"' in highlight
           and '"delimiter.angle"' in highlight
           and ".compact-code .tok-typeParameter" in styles
           and ".compact-code .tok-angle" in styles,
           "playground script or shared styles omitted grammar-coupled Monarch, semantic token, or static card highlighting")


def _pages_workflow() -> None:
    workflow = Path(__file__).resolve().parents[2] / ".github/workflows/pages.yml"
    # Keep indentation and step boundaries so an extra command or grant requires review.
    lines = [line.rstrip() for line in workflow.read_text(encoding="utf-8").splitlines()
             if line.strip() and not line.lstrip().startswith("#")
             and not re.fullmatch(r"    timeout-minutes: \d+", line)]
    structure = "\n".join(re.sub(r"^      - name: .+$", "      -", line) for line in lines)
    header, _, jobs = structure.partition("\njobs:\n")
    build, _, deploy = jobs.partition("\n  deploy:\n")
    ensure("\non:\n  push:\n    branches: [main]\n  workflow_dispatch:\npermissions: {}\n" in header
           and header.count("permissions:") == 1,
           "Pages requires main pushes, manual dispatch and no default permissions")
    build_job, _, steps = build.partition("\n    steps:\n")
    ensure(build_job == """  build:
    runs-on: ubuntu-26.04
    permissions:
      contents: read
    env:
      PAGES_ARTIFACT: github-pages-${{ github.run_attempt }}
    outputs:
      artifact_name: ${{ env.PAGES_ARTIFACT }}""",
           "the read-only Pages build must export the artifact name for this attempt")
    ensure(steps == """      -
        uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7.0.1
        with:
          persist-credentials: false
          fetch-depth: 0
      -
        uses: $/.github/actions/setup-toolchain
      -
        run: python tools/run.py holdfast-site --prepare-monaco
      -
        run: python tools/run.py holdfast-site --output out/site --require-monaco --minify
      -
        uses: actions/upload-pages-artifact@184611a949513b20f61dfa428290541c8711cfdf # v5.0.1
        with:
          name: ${{ env.PAGES_ARTIFACT }}
          path: out/site""",
           "Pages needs full source history, no stored credentials and a verified, minified build")
    ensure(deploy == """    needs: build
    environment:
      name: github-pages
      url: ${{ steps.deployment.outputs.page_url }}
    runs-on: ubuntu-26.04
    permissions:
      pages: write
      id-token: write
    steps:
      -
        id: deployment
        uses: actions/deploy-pages@368f82528645a54fb793d4d04e342629a3f51346 # v5.0.1
        with:
          artifact_name: ${{ needs.build.outputs.artifact_name }}""",
           "only the isolated github-pages deployment may write Pages and request OIDC for the build artifact")


_NODE_SETUP = r"""
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const playgroundDir = process.argv[2];
const appPath = path.join(playgroundDir, "app.mjs");
const htmlPath = path.join(playgroundDir, "index.html");
const html = fs.readFileSync(htmlPath, "utf8");

const appUrl = pathToFileURL(appPath).href;
"""

_WORKER_SETUP = r"""
const html = await (await fetch("/index.html")).text();
const appUrl = new URL("/app.mjs", import.meta.url).href;
Object.defineProperty(globalThis, "location", {configurable: true, writable: true, value: null});
"""

_RUNTIME_SCRIPT = r"""
const mod = await import(appUrl);

const codeRegex = /<pre class="compact-code"><code>([\s\S]*?)<\/code><\/pre>/g;
const blocks = [];
let match;
while ((match = codeRegex.exec(html)) !== null) {
  const unescaped = match[1]
    .replace(/&lt;/g, "<")
    .replace(/&gt;/g, ">")
    .replace(/&amp;/g, "&")
    .replace(/&quot;/g, '"')
    .replace(/&#39;/g, "'");
  blocks.push(unescaped);
}
if (blocks.length < 7) {
  throw new Error(`Expected at least 7 .compact-code blocks, found ${blocks.length}`);
}
for (let i = 0; i < blocks.length; i += 1) {
  const rendered = mod.highlightHoldFastCodeHtml(blocks[i]);
  if (!rendered.includes("tok-keyword")) {
    throw new Error(`Compact code block ${i + 1} produced no tok-keyword spans`);
  }
}

const unparsedSnippet = [
  "// line comment",
  "/* block comment */",
  "byte Nat usize true false Zero None 'a' 'lifetime \"str\" \"\"\"raw\"\"\" 0x1f_u8 0b1010 42",
  "Read<TValue, capacity>(4)",
].join("\n");
const renderedUnparsed = mod.highlightHoldFastCodeHtml(unparsedSnippet);
const effectSource = "module Effect; public Nat F() ~> none => 1;";
const effectHtml = mod.highlightHoldFastCodeHtml("Map<Fn() -> Nat ~> Read, Unit>");
if (!effectHtml.includes('<span class="tok-operator">~&gt;</span>') ||
    !effectHtml.endsWith('<span class="tok-angle">&gt;</span>')) {
  throw new Error("Effect arrow split the surrounding generic argument list");
}
const boundedSource = effectSource.replace("~> none", "~> reads(a), !RawIO | Log");
const preview = await mod.browserApi("/api/evaluate", { source: boundedSource, expression: "F()", valueType: "Nat" });
if (!preview.ok || preview.value !== "1") throw new Error("Effect contract parsing lost its body");
for (const source of [
  effectSource.replace("~> none", "~>"),
  boundedSource.replace("~>", "effects"),
  boundedSource.replace("~>", "effect:"),
  "module Effect; public Nat Apply(Fn() -> Nat effects(Read) f) => 1;",
  "module Effect; public effects Raw = calls(Print);",
  "module Effect; public Nat F() { effects (!Raw) { return 1; } }",
  "module Effect; public Nat effects(Nat x) => x;",
]) {
  const refusal = await mod.browserApi("/api/compile", { source });
  if (refusal.ok || refusal.error.kind !== "syntax") {
    throw new Error(`Expected a syntax error for ${source}`);
  }
}
for (const source of [
  "module Effect; public Nat Apply(Fn() -> Nat ~> Read f) => 1;",
  "module Effect; public effect Raw = calls(Print);",
  "module Effect; public Nat F() { effect (!Raw) { return 1; } }",
]) {
  const refusal = await mod.browserApi("/api/compile", { source });
  if (refusal.ok || refusal.error.kind !== "unsupported" || !refusal.error.message.includes("native compiler")) {
    throw new Error(`Expected a native-only effect construct for ${source}`);
  }
}
for (const expectedClass of [
  "tok-comment",
  "tok-type",
  "tok-constant",
  "tok-string",
  "tok-number",
  "tok-function",
  "tok-typeParameter",
  "tok-parameter",
  "tok-angle",
]) {
  if (!renderedUnparsed.includes(expectedClass)) {
    throw new Error(`highlightHoldFastCodeHtml omitted ${expectedClass}`);
  }
}

const monarch = mod.buildHoldFastMonarchLanguage();
const stateNames = new Set(Object.keys(monarch.tokenizer));
for (const [stateName, rules] of Object.entries(monarch.tokenizer)) {
  for (const rule of rules) {
    if (Array.isArray(rule) && rule[0] instanceof RegExp) {
      new RegExp(rule[0].source, rule[0].flags);
    }
    const action = Array.isArray(rule) ? rule[1] : null;
    const targets = [];
    if (Array.isArray(rule) && typeof rule[2] === "string" && rule[2].startsWith("@")) {
      targets.push(rule[2]);
    } else if (action && typeof action === "object" && !Array.isArray(action) && typeof action.next === "string") {
      targets.push(action.next);
    }
    for (const target of targets) {
      if (target !== "@pop" && target !== "@push" && target !== "@popall") {
        const cleanTarget = target.replace(/^@/, "").split(".")[0];
        if (!stateNames.has(cleanTarget)) {
          throw new Error(`Monarch state ${stateName} references missing state ${target}`);
        }
      }
    }
  }
}

if (!Object.isFrozen(mod.HOLDFAST_LEXICAL_PATTERNS) || !(mod.HOLDFAST_LEXICAL_PATTERNS.callableWord instanceof RegExp)) {
  throw new Error("Expected frozen HOLDFAST_LEXICAL_PATTERNS export with shared RegExp patterns");
}
for (const op of ["&=", "|=", "^="]) {
  if (mod.HOLDFAST_LEXICAL_PATTERNS.operatorPrefix.exec(op + "1u8")?.[0] !== op) {
    throw new Error(`Browser highlighting split ${op}`);
  }
  const source = `module Bits; public u8 Mask() { var bits = 0u8; bits${op}1u8; return bits; }`;
  const result = await mod.browserApi("/api/compile", { source });
  if (result.ok || result.error?.kind !== "unsupported" || result.error.column !== source.indexOf(op) + 1 ||
      !result.error.message.includes("native compiler")) {
    throw new Error(`Browser did not direct ${op} to native checking: ${JSON.stringify(result)}`);
  }
}
const tracker = mod.createTicketTracker((snap) => snap.ok);
const t1 = tracker.next("compile");
if (!tracker.isCurrent("compile", t1, { ok: true }) || tracker.isCurrent("compile", t1, { ok: false })) {
  throw new Error("createTicketTracker failed current snapshot check");
}
tracker.invalidate("compile");
if (tracker.isCurrent("compile", t1, { ok: true })) {
  throw new Error("createTicketTracker failed invalidate check");
}

const mixedSource = "module Mixed; public Nat Read() => At(VCons(42, VNil<Nat>()), FZero<0>());";
const read = await mod.browserApi("/api/evaluate", { source: mixedSource, expression: "Read()", valueType: "Nat" });
if (!read.ok || read.value !== "42") {
  throw new Error(`Dependent builtins failed in an ordinary function: ${JSON.stringify(read)}`);
}
const ordinarySource = "module Ordinary; public Nat Value() => 42;";
const tupleSource = [
  "module Tuples;",
  "public (Nat, Unit, (Nat, Nat,),) Parts() => (10, (), (20, 12,),);",
  "public (Nat) Sum((Nat, Unit, (Nat, Nat,),) parts) {",
  "    let (x, (), rest) = parts;",
  "    let (Nat, Nat,) pair = rest;",
  "    return match (pair) { ((y, (z))) => (x + y + z) };",
  "}",
].join("\n");
for (const source of [
  tupleSource,
  tupleSource.replaceAll(",)", ")"),
  tupleSource.replace("(x, (), rest)", "(x, (), rest,\n    )")
    .replace("((y, (z)))", "((y, /* split\r\n */ (z),))"),
]) {
  const result = await mod.browserApi("/api/evaluate", { source, expression: "Sum(Parts())", valueType: "Nat" });
  if (!result.ok || result.value !== "42") {
    throw new Error(`Browser changed tuple arity or grouping: ${JSON.stringify(result)}`);
  }
}
for (const [expression, expected] of [
  ["() == ()", "true"],
  ["Parts() == (10, (), (20, 12))", "true"],
  ["Parts() != (10, (), (20, 12))", "false"],
  ["Some(Parts()) == Some((10, (), (20, 13)))", "false"],
]) {
  const result = await mod.browserApi("/api/evaluate", { source: tupleSource, expression, valueType: "bool" });
  if (!result.ok || result.value !== expected) {
    throw new Error(`Browser structural comparison failed for ${expression}: ${JSON.stringify(result)}`);
  }
}
const repeatedPairs = [
  "module Pairs; public bool Equal() {",
  "let a0 = (); let b0 = ();",
  ...Array.from({ length: 14 }, (_, i) => `let a${i + 1} = (a${i}, a${i}); let b${i + 1} = (b${i}, b${i});`),
  "return a14 == b14; }",
].join("\n");
const pairLimit = await mod.browserApi("/api/compile", { source: repeatedPairs });
if (pairLimit.ok || pairLimit.error?.kind !== "limit") {
  throw new Error("Browser structural comparison ignored the evaluation budget");
}
const nestedTuple = [
  "module Tuples;",
  "public Nat Total() {",
  "    let (",
  "        x, (y, z), // inner pattern stays on one line",
  "    ) = (10, (20, 12));",
  "    return match (Some((y, z,))) { Some((a, b),) => x + a + b, _ => 0 };",
  "}",
].join("\r\n");
const total = await mod.browserApi("/api/evaluate", { source: nestedTuple, expression: "Total()", valueType: "Nat" });
if (!total.ok || total.value !== "42") {
  throw new Error(`Browser failed to distinguish nested tuple layouts: ${JSON.stringify(total)}`);
}
const mutableTuple = await mod.browserApi("/api/compile", { source: nestedTuple.replace("let (", "var (") });
if (mutableTuple.ok || mutableTuple.error?.kind !== "unsupported" || !mutableTuple.error.message.includes("native compiler")) {
  throw new Error(`Browser failed to direct mutable destructuring to the native compiler: ${JSON.stringify(mutableTuple)}`);
}
for (const [statement, shape] of [
  ["let (a, b|,) = (1, 2);", "single-line"],
  ["var (a, b\n|) = (1, 2);", "multiline"],
  ["let (a, (b, c|,),\n) = (1, (2, 3));", "single-line"],
  ["let (a, (b,\nc|),) = (1, (2, 3));", "multiline"],
  ["let (a, (b,\nc,)|) = (1, (2, 3));", "multiline"],
  ["return match ((1, 2)) { (a, b|,) => a };", "single-line"],
  ["return (1, 2) is (a, /*\r\n*/ b|);", "multiline"],
]) {
  const [before, after] = statement.split("|");
  const prefix = "module Tuples; public Nat F() { " + before;
  const lines = prefix.split(/\r?\n/);
  const result = await mod.browserApi("/api/compile", { source: prefix + after + " }" });
  if (result.ok || result.error?.kind !== "syntax" || !result.error.message.includes(shape) ||
      result.error.line !== lines.length || result.error.column !== lines.at(-1).length + 1) {
    throw new Error(`Browser misplaced the tuple diagnostic for ${statement}: ${JSON.stringify(result)}`);
  }
}
for (const declaration of [
  "(Nat,) F() => 1;",
  "() F() => ();",
  "Nat F() => (1,);",
  "Nat F() => match (1) { (x,) => x };",
  "Nat F() { let (Nat,) x = 1; return x; }",
  "Nat F() { let (x,,) = 1; return x; }",
  "(Nat, Nat,,) F() => (1, 2);",
  "(Nat, Nat) F() => (1, 2,,);",
]) {
  const result = await mod.browserApi("/api/compile", { source: `module Tuples; public ${declaration}` });
  if (result.ok || result.error?.kind !== "syntax") {
    throw new Error(`Browser did not refuse malformed tuple ${declaration}: ${JSON.stringify(result)}`);
  }
}
const duplicateTuple = await mod.browserApi("/api/compile", {
  source: "module Tuples; public Nat F() { let (x, x) = (1, 2,); return x; }",
});
if (duplicateTuple.ok || duplicateTuple.error?.kind !== "name") {
  throw new Error(`Browser lost a duplicate tuple binding: ${JSON.stringify(duplicateTuple)}`);
}
const exactDecimal = "9007199254740993";
for (const [prefix, digits] of [
  ["", exactDecimal],
  ["0x", "20000000000001"], ["0X", "20000000000001"],
  ["0b", "1" + "0".repeat(52) + "1"], ["0B", "1" + "0".repeat(52) + "1"],
]) {
  for (const count of [255, 256, 257]) {
    const literal = prefix + digits.padStart(count, "0").split("").join("_");
    const source = `module Digits; public Nat Value() => ${literal};`;
    const result = await mod.browserApi("/api/evaluate", { source, expression: "Value()", valueType: "Nat" });
    if (count <= 256 ? !result.ok || result.value !== exactDecimal : result.ok || result.error?.kind !== "limit") {
      throw new Error(`Browser literal with prefix '${prefix}' and ${count} digits produced ${JSON.stringify(result)}`);
    }
  }
}
const genericSource = [
  "module Generics;",
  "public definition T Identity<T>(T value) => value;",
  "public bool Both(bool left, bool right) => left && right;",
  "public Nat First => 1;",
  "public Nat Middle => 2;",
  "public Nat Last => 8;",
].join("\n");
for (const [expression, valueType, value] of [
  ["Identity /* trivia */ <Nat>(42)", "Nat", "42"],
  ["Both(First < Middle, Last > 7)", "bool", "true"],
]) {
  const outcome = await mod.browserApi("/api/evaluate", { source: genericSource, expression, valueType });
  if (!outcome.ok || outcome.value !== value) {
    throw new Error(`Browser angle disambiguation changed ${expression}: ${JSON.stringify(outcome)}`);
  }
}
for (const [expression, kind, detail] of [
  ["Identity::<Nat>(42)", "syntax", "write F<T>"],
  ["Identity<Nat> + 1", "syntax", "after expression"],
  ["(Identity<Nat>) + 1", "unsupported", "require the native compiler"],
  ["Both(Identity<Nat>, true)", "unsupported", "require the native compiler"],
  ["Identity<Vec<Nat, 1>>.Value()", "unsupported", "require the native compiler"],
]) {
  const outcome = await mod.browserApi("/api/evaluate", { source: genericSource, expression, valueType: "Nat" });
  if (outcome.ok || outcome.error?.kind !== kind || !outcome.error.message.includes(detail)) {
    throw new Error(`Browser angle application ${expression} produced ${JSON.stringify(outcome)}`);
  }
}
const legacyFormat = await mod.browserApi("/api/compile", {
  source: 'module LegacyFormat; public Format F() => $"value {Identity::<Nat>(42)}";',
});
if (legacyFormat.ok || legacyFormat.error?.kind !== "syntax" || !legacyFormat.error.message.includes("write F<T>")) {
  throw new Error(`Browser interpolation accepted the legacy generic marker: ${JSON.stringify(legacyFormat)}`);
}
for (const [clause, kind, detail] of [
  ["where T : ISized", "unsupported", "require the native compiler"],
  ["where ISized(type T)", "syntax", "expected ':'"],
]) {
  const result = await mod.browserApi("/api/compile", {
    source: `module Bounds; public T Identity<T>(T value) ${clause} => value;`,
  });
  if (result.ok || result.error?.kind !== kind || !result.error.message.includes(detail)) {
    throw new Error(`Browser did not refuse ${clause}: ${JSON.stringify(result)}`);
  }
}
for (const [source, detail] of [["\uFEFF" + ordinarySource, "byte-order mark"],
                                [ordinarySource + "\n//\uD800", "surrogate"]]) {
  const refusal = await mod.browserApi("/api/evaluate", { source, expression: "Value()", valueType: "Nat" });
  if (refusal.ok || refusal.error?.kind !== "encoding" || !refusal.error.message.includes(detail)) {
    throw new Error("Browser source encoding diagnostic diverged: " + JSON.stringify(refusal));
  }
}
for (const source of [ordinarySource, mod.EXAMPLES.vectors.source]) {
  for (const [expression, valueType] of [["false && 1", "bool"], ["-1", "Nat"]]) {
    const refusal = await mod.browserApi("/api/evaluate", { source, expression, valueType });
    if (refusal.ok || refusal.error?.kind !== "type" || "value" in refusal) {
      throw new Error(`Expected ${expression} to refuse in ${source.split(";")[0]}: ${JSON.stringify(refusal)}`);
    }
  }
}
for (const [expression, kind] of [
  ["At(VCons(Value(), VNil<Nat>()), FZero<1>())", "type"],
  ["1; public const Nat Injected = 7", "syntax"],
]) {
  const refusal = await mod.browserApi("/api/evaluate", { source: ordinarySource, expression, valueType: "Nat" });
  if (refusal.ok || refusal.error?.kind !== kind || "value" in refusal) {
    throw new Error(`Invalid console expression ${expression} produced ${JSON.stringify(refusal)}`);
  }
}

const commentFormatSource = [
  "module Grouping;", "// Preserve the sum before multiplying.",
  "/// Computes the intended value.", "public Nat F()=>((1+2))*3; // result",
].join("\r\n");
const fmtSession = (await mod.browserApi("/api/session", {})).session;
const doc = { uri: "untitled:playground.hf", version: 1, text: commentFormatSource };
await mod.browserApi("/api/lsp", {session: fmtSession, message: { jsonrpc: "2.0", method: "textDocument/didOpen", params: { textDocument: doc } }});
const fmtReply = await mod.browserApi("/api/lsp", {session: fmtSession, message: { jsonrpc: "2.0", id: 1, method: "textDocument/formatting", params: { textDocument: { uri: doc.uri } } }});
const candidate = fmtReply.messages[0].result?.[0]?.newText;
if (!candidate || !candidate.includes("((1 + 2)) * 3; // result") ||
    !candidate.includes("// Preserve the sum before multiplying.\n/// Computes the intended value.")) {
  throw new Error("Browser formatter lost source grouping, comments, or documentation");
}
const afterFormat = await mod.browserApi("/api/evaluate", { source: candidate, expression: "F()", valueType: "Nat" });
if (!afterFormat.ok || afterFormat.value !== "9") throw new Error("Browser formatter changed evaluation");
await mod.browserApi("/api/close", { session: fmtSession });

const reuseSession = (await mod.browserApi("/api/session", {})).session;
const reuseLsp = async (method, params, id) => (await mod.browserApi("/api/lsp", {
  session: reuseSession, message: { jsonrpc: "2.0", method, params, ...(id === undefined ? {} : { id }) },
})).messages[0];
for (const [version, name] of [[1, "Same"], [2, "Next"]]) {
  const source = `module Reuse;\r\npublic Nat ${name}() => 42;\r\n`;
  const compiled = await mod.browserApi("/api/compile", { source });
  const textDocument = { uri: doc.uri, version };
  const encode = TextEncoder.prototype.encode;
  let diagnostic;
  try {
    TextEncoder.prototype.encode = function(text) {
      if (text?.includes("End HoldFast_Reuse.")) throw new Error("LSP emitted the checked module again");
      return encode.call(this, text);
    };
    diagnostic = version === 1
      ? await reuseLsp("textDocument/didOpen", { textDocument: { ...textDocument, text: source } })
      : await reuseLsp("textDocument/didChange", { textDocument, contentChanges: [{ text: source }] });
  } finally {
    TextEncoder.prototype.encode = encode;
  }
  const symbols = await reuseLsp("textDocument/documentSymbol", { textDocument }, version);
  if (!compiled.ok || !compiled.gallina.includes(`f_${name}`) || diagnostic.params.version !== version ||
      diagnostic.params.diagnostics.length || symbols.result.length !== 1 || symbols.result[0].name !== name) {
    throw new Error(`Browser translation reuse failed for version ${version}: ${JSON.stringify(diagnostic)}`);
  }
}
const uncompiled = { uri: doc.uri, version: 3 };
await reuseLsp("textDocument/didChange", {
  textDocument: uncompiled, contentChanges: [{text: "module Reuse; public Nat Standalone() => 43;"}],
});
const standalone = await reuseLsp("textDocument/documentSymbol", { textDocument: uncompiled }, 3);
if (standalone.result[0]?.name !== "Standalone") throw new Error("Direct LSP used facts from a different compilation");
await reuseLsp("initialize", { capabilities: {
  workspace: { workspaceEdit: { documentChanges: true } },
  textDocument: { codeAction: { codeActionLiteralSupport: {
    codeActionKind: { valueSet: ["quickfix", "refactor.rewrite"] },
  } } },
} }, 4);
const callModule = "// 😀\r\nmodule Calls;\r\npublic Nat Pack(Nat count, Nat size, bool ready) => count;\r\n";
const packCall = "public Nat Run(Nat count) => Pack(count, 3 + 2, true);";
const callDoc = { uri: doc.uri, version: 4 };
const callAt = character => ({ line: 3, character });
const callAction = async (version, column) => (await reuseLsp("textDocument/codeAction", {
  textDocument: { uri: doc.uri, version }, context: { diagnostics: [] },
  range: { start: callAt(column), end: callAt(column) },
}, 5)).result;
await reuseLsp("textDocument/didChange", {
  textDocument: callDoc, contentChanges: [{ text: callModule + packCall }],
});
const callHints = (await reuseLsp("textDocument/inlayHint", { textDocument: callDoc,
  range: { start: callAt(0), end: callAt(packCall.length) } }, 6)).result;
const naming = await callAction(4, packCall.indexOf("3 +"));
const change = naming[0]?.edit.documentChanges[0];
if (callHints.map(hint => hint.label).join(",") !== "size:,ready:" || callHints.some(hint => hint.kind !== 2)
    || change?.textDocument.version !== 4 || change.edits.map(edit => edit.newText).join("") !== "size: ready: "
    || change.edits[0].range.start.character !== packCall.indexOf("3 +")) {
  throw new Error("Argument hints or checked suffix edits lost the parameter order");
}
const misspelled = "public Nat Run(Nat count) => conut;";
await reuseLsp("textDocument/didChange", {
  textDocument: { ...callDoc, version: 5 }, contentChanges: [{ text: callModule + misspelled }],
});
const fix = await callAction(5, misspelled.indexOf("conut"));
if (fix[0]?.kind !== "quickfix" || fix[0].edit.documentChanges[0].edits[0].newText !== "count" ||
    (await callAction(4, misspelled.indexOf("conut"))).length) throw new Error("Missing or stale typo action");
const ambiguous = "public Nat Run(Nat count, Nat court) => cout;";
await reuseLsp("textDocument/didChange", {
  textDocument: { ...callDoc, version: 6 }, contentChanges: [{ text: callModule + ambiguous }],
});
if ((await callAction(6, ambiguous.indexOf("cout"))).length) throw new Error("Ambiguous typo action");
await mod.browserApi("/api/close", { session: reuseSession });

const weakRef = globalThis.WeakRef;
globalThis.WeakRef = undefined;
try {
  const fallback = await import(`${appUrl}?without-weak-ref`);
  const compiled = await fallback.browserApi("/api/compile", { source: ordinarySource });
  if (!compiled.ok || !compiled.editorServices || !fallback.projectGrammarSemanticTokens(ordinarySource).tokens.length) {
    throw new Error("Browser compilation and semantic tokens must work without weak references");
  }
} finally {
  globalThis.WeakRef = weakRef;
}

for (const [template, expected] of [
  [String.raw`{{{"}".ByteLength:d}}}\n`, "4"],
  ["{match (true) { true => 42, false => 8, }:x4}", "4"],
  ["{true:x2}", null],
  ["{15:b8}", null],
]) {
  const source = 'module Formatting; public TextBuilder<12> F(){ let TextBuilder<12> b = TextBuilder.Empty(); return b.Write($"' + template + '"); }';
  const outcome = await mod.browserApi("/api/evaluate", { source, expression: "F().Written", valueType: "Nat" });
  if (expected === null ? outcome.ok || outcome.error?.kind !== "type" : !outcome.ok || outcome.value !== expected) {
    throw new Error("Browser interpolation disagrees on " + template);
  }
}

const writeSource = [
  "module Formatting; public bool Check() {",
  "    var TextBuilder<4> original = TextBuilder.Empty();",
  '    let copy = original.Write($"xyz");',
  '    if (true) { original.Write($"é"); }',
  '    let overflow = original.Write($"xyz");',
  "    return original.Fits && original.Written == 2 && copy.Written == 3 && !overflow.Fits && overflow.Written == 2;",
  "}",
].join("\n");
const writes = await mod.browserApi("/api/evaluate", { source: writeSource, expression: "Check()", valueType: "bool" });
if (!writes.ok || writes.value !== "true") {
  throw new Error(`Browser confused a builder value with an in-place write: ${JSON.stringify(writes)}`);
}

const unchecked = await mod.browserApi("/api/compile", {
  source: "module Claims; public lemma EveryNatIsZero(Nat n) ensures n == 0 proof { assert n == 0; }",
});
if (!unchecked.ok || unchecked.sourceStatus !== "evaluation-preview" || unchecked.gallina !== null ||
    unchecked.uncheckedClaims?.[0]?.name !== "EveryNatIsZero") {
  throw new Error("A browser sample was presented as a proof");
}
for (const declaration of ["lemma Identity(Nat n) ensures n == n", "theorem Identity() ensures 1 == 1"]) {
  const result = await mod.browserApi("/api/compile", { source: `module Claims; public ${declaration} proof {}` });
  if (!result.ok || result.sourceStatus !== "evaluation-preview" || result.gallina !== null ||
      result.uncheckedClaims?.[0]?.name !== "Identity") {
    throw new Error(`Empty proof lost its unchecked obligation: ${JSON.stringify(result)}`);
  }
}
const calculation = [
  "module Claims; public lemma Bound() ensures 0 < 3",
  "proof { calc { 0; == 0 by Refl(0); < 1 by { assert 0 < 1; } <= 3; } }",
].join("\n");
const calcPreview = await mod.browserApi("/api/compile", { source: calculation });
if (!calcPreview.ok || calcPreview.sourceStatus !== "evaluation-preview" || calcPreview.gallina !== null ||
    calcPreview.uncheckedClaims?.[0]?.name !== "Bound") {
  throw new Error("Browser calculation lost its unchecked proof obligation");
}
const brokenLink = await mod.browserApi("/api/compile", { source: calculation.replace("== 0 by", "== 1 by") });
if (brokenLink.ok || brokenLink.error?.kind !== "type" || brokenLink.error.line !== 2 ||
    brokenLink.error.column !== calculation.split("\n")[1].indexOf("==") + 1) {
  throw new Error("Browser skipped an invalid intermediate step with a true endpoint");
}
const nestedLink = await mod.browserApi("/api/compile", {
  source: calculation.replace("assert 0 < 1;", "calc { 0; == 1; }"),
});
if (nestedLink.ok || nestedLink.error?.kind !== "type") {
  throw new Error("Browser skipped a false closed calculation in a step justification");
}
const calcName = "module Claims; public lemma Name(Nat calc) ensures calc == calc proof { calc { calc; == calc; } }";
const calcHtml = mod.highlightHoldFastCodeHtml(calcName);
if ((calcHtml.match(/tok-keyword">calc</g) || []).length !== 1 || !calcHtml.includes('tok-parameter">calc<')) {
  throw new Error("Browser reserved the contextual calculation keyword");
}
const closedFalse = await mod.browserApi("/api/compile", {
  source: "module Claims; public theorem Wrong()\n    ensures 1 == 2\n    proof {}",
});
if (closedFalse.ok || closedFalse.error?.kind !== "type" || closedFalse.error.line !== 2 || closedFalse.error.column !== 5) {
  throw new Error(`Closed false claim lost its ensures location: ${JSON.stringify(closedFalse)}`);
}
for (const [tail, kind] of [
  ["proof {}", "syntax"],
  ["restores true proof {}", "syntax"],
  ["ensures true ensures true proof {}", "type"],
  ["ensures true proof {", "syntax"],
  ["ensures true proof { assert true;", "syntax"],
  ["ensures true proof { calc { 1; } }", "syntax"],
  ["ensures true proof { calc { 1; != 2; } }", "syntax"],
  ["ensures true proof { calc { 1; < 2; == 2; >= 1; } }", "syntax"],
  ["ensures true proof { calc { 1; == 1 by { assert true; }; } }", "syntax"],
]) {
  const source = `module Claims; public lemma Bad() ${tail}`;
  const result = await mod.browserApi("/api/compile", { source });
  if (result.ok || result.error?.kind !== kind ||
      (kind === "type" && result.error.column !== source.indexOf("proof") + 1)) {
    throw new Error(`Browser accepted malformed proof ${tail}: ${JSON.stringify(result)}`);
  }
}
for (const expression of [
  "forall (Nat n) => n == 0",
  "forall (usize i) when i < items.Length => Valid(items[i])",
  "exists (bool selected) when selected => selected",
]) {
  const quantified = await mod.browserApi("/api/evaluate", { source: ordinarySource, expression, valueType: "bool" });
  if (quantified.ok || quantified.error?.kind !== "unsupported") {
    throw new Error(`Expected proof-checking refusal for ${expression}: ${JSON.stringify(quantified)}`);
  }
}
for (const [expression, expected] of [
  ["Some(2) is Some(x) ==> x == 2", "true"],
  ["None is Some(x) ==> 1 / x == 2", "true"],
  ["(Some(2) is Some(x) && Some(3) is Some(y)) ==> x == y", "false"],
  ["true || (Some(2) is Some(x) ==> x == 2)", "true"],
]) {
  const result = await mod.browserApi("/api/evaluate", { source: ordinarySource, expression, valueType: "bool" });
  if (!result.ok || result.value !== expected) {
    throw new Error(`Browser implication lost a pattern binding in ${expression}: ${JSON.stringify(result)}`);
  }
}
for (const expression of ["(Some(2) is Some(x) ==> x == 2) && x == 2", "None is Some(x) ==> missing == 2"]) {
  const result = await mod.browserApi("/api/evaluate", { source: ordinarySource, expression, valueType: "bool" });
  if (result.ok || result.error?.kind !== "name") {
    throw new Error(`Browser implication accepted an out-of-scope name in ${expression}`);
  }
}
const implication = "module Guarded; public bool F(Option<Nat> item) => item is Some(x) ==> x == 2;";
const consequent = implication.lastIndexOf("x");
if (!mod.projectGrammarSemanticTokens(implication).tokens.some(t => t.character === consequent && t.type === "variable")) {
  throw new Error("Browser failed to highlight the variable in an implication consequent");
}
const guardedClaim = [
  "module GuardedClaim;",
  "public lemma SomeValue()",
  "    ensures exists (Option<Nat> item) when item is Some(value) && value > 0 => value > 0",
  "proof { }",
].join("\n");
const claimPreview = await mod.browserApi("/api/compile", { source: guardedClaim });
if (!claimPreview.ok || claimPreview.sourceStatus !== "evaluation-preview" ||
    claimPreview.uncheckedClaims?.[0]?.name !== "SomeValue") {
  throw new Error(`Expected unchecked guarded claim: ${JSON.stringify(claimPreview)}`);
}
const claimTokens = mod.projectGrammarSemanticTokens(guardedClaim).tokens;
for (const occurrence of guardedClaim.split("\n")[2].matchAll(/\b(item|value)\b/g)) {
  const type = occurrence[0] === "item" ? "parameter" : "variable";
  if (!claimTokens.some(token => token.line === 2 && token.character === occurrence.index && token.type === type)) {
    throw new Error(`Missing ${type} token for ${occurrence[0]} at ${occurrence.index}`);
  }
}

const pickerHtml = html.match(/<select\b[^>]*\bid="examples"[^>]*>([\s\S]*?)<\/select>/)?.[1] ?? "";
const pickerKeys = Array.from(pickerHtml.matchAll(/<option\b[^>]*\bvalue="([^"]+)"/g), m => m[1]);
if (pickerKeys.sort().join() !== Object.keys(mod.EXAMPLES).sort().join()) {
  throw new Error("The Playground picker must offer each runnable example exactly once");
}
const parity = { examples: {} };
for (const [key, example] of Object.entries(mod.EXAMPLES)) {
  const compiled = await mod.browserApi("/api/compile", { source: example.source });
  if (!compiled.ok || (compiled.editorServices ? !compiled.gallina : compiled.gallina !== null)) {
    throw new Error(`Example ${key} failed browserApi compile: ${JSON.stringify(compiled)}`);
  }
  if (!Array.isArray(compiled.findings) || compiled.findings.length !== 0) {
    throw new Error(`Example ${key} failed browser compile lint: ${JSON.stringify(compiled.findings)}`);
  }
  const evaluated = await mod.browserApi("/api/evaluate", {
    source: example.source,
    expression: example.expression,
    valueType: example.valueType,
  });
  if (!evaluated.ok) {
    throw new Error(`Example ${key} failed browserApi evaluate: ${JSON.stringify(evaluated)}`);
  }
  const suggestions = [];
  for (const sug of example.suggestions || []) {
    const sugResult = await mod.browserApi("/api/evaluate", {
      source: example.source,
      expression: sug.expression,
      valueType: sug.valueType,
    });
    if (!sugResult.ok) {
      throw new Error(`Example ${key} suggestion ${sug.expression} failed: ${JSON.stringify(sugResult)}`);
    }
    suggestions.push({ expression: sug.expression, valueType: sug.valueType, result: sugResult });
  }
  const authoring = compiled.editorServices
    ? await mod.browserApi("/api/authoring", { source: example.source })
    : null;
  if (compiled.editorServices && (!authoring?.ok || !Array.isArray(authoring.findings) || authoring.findings.length !== 0)) {
    throw new Error(`Example ${key} failed browser authoring lint: ${JSON.stringify(authoring)}`);
  }
  parity.examples[key] = {
    source: example.source,
    expression: example.expression,
    valueType: example.valueType,
    compiled,
    evaluated,
    suggestions,
    authoring,
  };
}

const indexed = parity.examples.iteration;
const frameSizes = parity.examples.frames;
if (indexed.suggestions.map(s => s.result.value).join() !== "1,0,3,false" ||
    frameSizes.suggestions.map(s => s.result.value).join() !== "true,false,true,true") {
  throw new Error("The vector search or frame error examples changed their boundary results");
}
const outsideGrid = await mod.browserApi("/api/evaluate", {
  source: parity.examples.grid.source, expression: "Offset(3, 8, 4, 8)", valueType: "Nat",
});
if (outsideGrid.ok || !outsideGrid.error.message.includes("precondition of 'Offset' failed") ||
    !outsideGrid.error.message.includes("requires column < width (8 < 8 is false)") ||
    outsideGrid.error.clause !== "requires" || outsideGrid.error.line !== 6 || outsideGrid.error.column !== 5 ||
    outsideGrid.error.correction?.expression !== "Offset(3, 7, 4, 8)") {
  throw new Error(`Missing grid contract feedback: ${JSON.stringify(outsideGrid)}`);
}
for (const expression of ["Offset(4, 8, 4, 8)", "Offset(0, 0, 4, 0)", "Offset(3, 8, 4, 8) + 1"]) {
  const invalidGrid = await mod.browserApi("/api/evaluate", { source: parity.examples.grid.source, expression, valueType: "Nat" });
  if (invalidGrid.ok || invalidGrid.error.clause !== "requires" || invalidGrid.error.correction) {
    throw new Error(`Offered an invalid correction or changed a surrounding expression: ${expression}`);
  }
}
const emptyBuffer = await mod.browserApi("/api/evaluate", {
  source: parity.examples.modular.source, expression: "Slot(6, 5, 0)", valueType: "Nat",
});
if (emptyBuffer.ok || emptyBuffer.error.correction?.expression !== "Slot(6, 5, 1)" ||
    !emptyBuffer.error.message.includes("requires size != 0 (0 != 0 is false)")) {
  throw new Error("The circular buffer exercise lost its checked correction");
}
const observedPost = await mod.browserApi("/api/evaluate", {
  source: "module Bounds; public definition Nat PlusOne(Nat n) ensures result < n + 1 => n + 1;",
  expression: "PlusOne(4)", valueType: "Nat",
});
if (observedPost.ok || !observedPost.error.message.includes("ensures result < n + 1 (5 < 5 is false)") ||
    observedPost.error.clause !== "ensures" || observedPost.error.correction) {
  throw new Error(`Missing computed postcondition comparison: ${JSON.stringify(observedPost)}`);
}
const changedSum = parity.examples.triangle.source.replace("(3 + 3)", "(3 + 2)");
const falseStep = await mod.browserApi("/api/compile", { source: changedSum });
if (falseStep.ok || !falseStep.error.message.includes("proof assertion failed") ||
    !changedSum.split("\n")[falseStep.error.line - 1].includes("(3 + 2)")) {
  throw new Error("The calculation exercise failed to locate the first false equality");
}
const loopTokens = mod.projectGrammarSemanticTokens(indexed.source).tokens;
const loopLines = indexed.source.split("\n");
for (const name of ["item", "i"]) {
  const uses = loopTokens.filter(t => t.type === "variable" &&
    loopLines[t.line].slice(t.character, t.character + t.length) === name);
  if (uses.length !== 2 || uses[0].modifiers !== 3 || uses[1].modifiers !== 2) {
    throw new Error(`Expected a read-only declaration and use for ${name}`);
  }
}
for (const [loop, value] of [
  ["foreach (let n, let i in VCons(1, VCons(4, VCons(5, VNil<Nat>())))) { total += i * n; }", "14"],
  ["foreach (let n, let i in VNil<Nat>()) { total += i * n; }", "0"],
  ["foreach (let i in 2..5) { total += i; }", "9"],
  ["while (total < 3) decreases 3 - total { total += 1; }", "3"],
]) {
  const source = `module Weight; public Nat Sum() { var total = 0; ${loop} return total; }`;
  const result = await mod.browserApi("/api/evaluate", { source, expression: "Sum()", valueType: "Nat" });
  if (!result.ok || result.value !== value) throw new Error(`Loop result changed: ${JSON.stringify(result)}`);
}
for (const guard of ["0", "1"]) {
  const source = `module Guard; public Nat F() { while (${guard}) decreases 1 { return 1; } return 0; }`;
  const result = await mod.browserApi("/api/compile", { source });
  if (result.ok || result.error?.kind !== "type" || !result.error.message.includes("while condition must be bool")) {
    throw new Error(`Browser accepted a numeric while condition: ${JSON.stringify(result)}`);
  }
}
for (const statement of [
  "let x = 2; x = 4;",
  "const Nat x = 2; x += 1;",
  "let (x, y) = (1, 2); x = y;",
  "item = 4;",
  'let TextBuilder<4> x = TextBuilder.Empty(); x.Write($"ab");',
]) {
  const source = `module Bindings; public Nat F(Nat item) { var total = 0; ${statement} return total; }`;
  const result = await mod.browserApi("/api/compile", { source });
  if (result.ok || result.error?.kind !== "type" || !result.error.message.includes("immutable binding")) {
    throw new Error(`Browser accepted a write to an immutable binding in ${statement}: ${JSON.stringify(result)}`);
  }
}
for (const mode of ["ref", "out"]) {
  const source = [
    "module Writes;",
    `public Unit Put(${mode} Nat n) ensures n == 7 { n = 7; return (); }`,
    `public Nat Run() { var x = 2; Put(${mode} x); return x; }`,
  ].join("\n");
  const result = await mod.browserApi("/api/evaluate", { source, expression: "Run()", valueType: "Nat" });
  if (result.ok || result.error?.kind !== "unsupported" || !result.error.message.includes("native compiler")) {
    throw new Error(`Browser silently copied a ${mode} argument: ${JSON.stringify(result)}`);
  }
}
for (const [update, kind] of [["total -= 1", "type"], ["total += total", "limit"]]) {
  const source = `module Limit; public Nat Sum() { var total = 1; foreach (let i in 0..900) { ${update}; } return total; }`;
  const result = await mod.browserApi("/api/compile", { source });
  if (result.ok || result.error.kind !== kind) throw new Error(`Unchecked loop arithmetic: ${JSON.stringify(result)}`);
}
for (const [before, after, kind] of [
  ["let i in", "let item in", "name"],
  ["let i in", "let key in", "name"],
  ["let item,", "ref item,", "unsupported"],
  ["in values)", "in 0..3)", "type"],
  ["return i;", "i = 1; return i;", "type"],
  ["return 3;", "return i;", "name"],
]) {
  const result = await mod.browserApi("/api/evaluate", {
    source: indexed.source.replace(before, after), expression: "Find(Samples(), 9)", valueType: "Nat",
  });
  if (result.ok || result.error.kind !== kind) throw new Error(`Unexpected loop preview for ${after}: ${JSON.stringify(result)}`);
}

const bareLocalDiagnostic = "local declaration needs a binding keyword before its type. " +
  "Write 'let T x = e;' for an immutable local. " +
  "The wider HoldFast surface also accepts 'var T x = e;' for a mutable local";
const bareLocalPureSource = [
  "module BareLocalPure;",
  "",
  "public Nat Compute(Nat x)",
  "{",
  "    Nat current = x + 1; bool Bad = true; bool ok = Bad == true;",
  "    return current;",
  "}",
  "",
].join("\n");
const bareLocalPureCompile = await mod.browserApi("/api/compile", { source: bareLocalPureSource });
if (bareLocalPureCompile.ok || bareLocalPureCompile.editorServices || bareLocalPureCompile.error?.message !== bareLocalDiagnostic) {
  throw new Error(`Expected pure bare local to be refused under Q25ah: ${JSON.stringify(bareLocalPureCompile)}`);
}
const bareLocalPureAuthoring = await mod.browserApi("/api/authoring", { source: bareLocalPureSource });
if (!bareLocalPureAuthoring.ok || !bareLocalPureAuthoring.bindingPreview.includes("let Nat current = x + 1;")) {
  throw new Error(`Expected pure authoring preview to repair bare local: ${JSON.stringify(bareLocalPureAuthoring)}`);
}
for (const [code, token] of [["HOLDFAST101", "Bad"], ["HOLDFAST103", "=="]]) {
  const site = bareLocalPureAuthoring.findings.find(finding => finding.code === code);
  if (site?.line !== 5 || site.column !== bareLocalPureSource.split("\n")[4].indexOf(token) + 1) {
    throw new Error(`Binding preview shifted the original ${code} site`);
  }
}
parity.bareLocalPure = {
  source: bareLocalPureSource,
  compiled: bareLocalPureCompile,
  authoring: bareLocalPureAuthoring,
};

const bareLocalMathSource = [
  "module BareLocal;",
  "public record Box(Nat Value);",
  "public Nat Read(Box box)",
  "{",
  "    Nat current = box.Value;",
  "    return current;",
  "}",
].join("\n");
const bareLocalMath = await mod.browserApi("/api/compile", { source: bareLocalMathSource });
if (bareLocalMath.ok || bareLocalMath.error?.message !== bareLocalDiagnostic) {
  throw new Error(`Expected mathematical bare local to be refused under Q25ah: ${JSON.stringify(bareLocalMath)}`);
}

for (const [declaration, why] of [
  ["import Flags { State };", "requires native module resolution"],
  ["public union State { ready; }", "uppercase initial"],
  ["public union State { None(); }", "nullary constructor declaration omits '()'"],
  ["public union State { Ready; Busy; } public definition Nat Read(State s) => match (s) { ready => 1, Busy => 0 };", "binds every value"],
]) {
  const result = await mod.browserApi("/api/compile", { source: "module ConstructorCases; " + declaration });
  if (result.ok || !result.error.message.includes(why)) throw new Error(JSON.stringify(result));
}

const underscored = await mod.browserApi("/api/compile", { source: "module A_B; public Nat Read() => 0;" });
if (!underscored.gallina.includes("Module HoldFastEncoded_415f42.") || !underscored.gallina.includes("End HoldFastEncoded_415f42.")) {
  throw new Error("pure browser module name collided with a dotted module");
}

const holdfast105Source = [
  "module NamingCheck;",
  "public definition item Identity<item>(item value) => value;",
].join("\n");
const holdfast105Compiled = await mod.browserApi("/api/compile", { source: holdfast105Source });
if (!holdfast105Compiled.ok || holdfast105Compiled.findings?.length !== 1) {
  throw new Error(`Expected HOLDFAST105 finding on lowercase generic type parameter: ${JSON.stringify(holdfast105Compiled)}`);
}
parity.holdfast105 = holdfast105Compiled.findings[0];

const guardedSource = [
  "module PatternGuards;",
  "public definition bool HasRoom(Nat v) => v is Succ(prev) && prev > 0;",
  "public definition Nat Pick(Nat v) => if (true && v is Succ(n) && n is Succ(rest)) rest else 10;",
  "public Nat Read(Nat v) { if (v is Succ(n) && n > 1) { return n; } else { return 0; } }",
].join("\n");
for (const [expression, expected] of [
  ["if (5 <= 2) 2 - 5 else Nat.SaturatingSub(2, 5)", "0"],
  ["Nat.SaturatingSub(5, 2)", "3"],
  ["17 / 5", "3"], ["17 % 5", "2"],
]) {
  const result = await mod.browserApi("/api/evaluate", { source: guardedSource, expression, valueType: "Nat" });
  if (!result.ok || result.value !== expected) {
    throw new Error(`Nat arithmetic preview evaluated ${expression} incorrectly: ${JSON.stringify(result)}`);
  }
}
for (const [expression, diagnostic] of [["2 - 5", "Nat subtraction"],
    ["17 / 0", "nonzero divisor"], ["17 % 0", "nonzero divisor"]]) {
  const result = await mod.browserApi("/api/evaluate", { source: guardedSource, expression, valueType: "Nat" });
  if (result.ok || result.error?.kind !== "type" || !result.error.message.includes(diagnostic)) {
    throw new Error(`Nat arithmetic preview accepted ${expression}: ${JSON.stringify(result)}`);
  }
}
const badDivision = mod.EXAMPLES.division.source.replace("if (size != 0)", "if (count != 0)");
const guardedDivision = " { if (enabled) { return 4 / n; } else { return 0; } }";
// The only use of flag is in the first binding, beyond the 128-node scan.
const longBody = "module C; public Nat Test(bool flag) { let enabled = flag; " +
  Array.from({ length: 43 }, (_, i) => "let x" + i + " = 0 + 1; ").join("") +
  "if (enabled) { return 4 / 0; } else { return 0; } }";
for (const [source, expected] of [
  ["module C; public Nat Test(Nat n, Nat x, Nat y, Nat z, bool enabled)" + guardedDivision,
    ["Counterexample Test(0, 0, 0, 0, true)", "enabled is true"]],
  ["module C; public Nat Test(Nat n, bool enabled, Nat x, Nat y, Nat z)" + guardedDivision,
    ["Counterexample Test(0, true, 0, 0, 0)", "enabled is true"]],
  [longBody, ["Counterexample Test(true)", "enabled is true"]],
  [badDivision, ["Counterexample Groups(1, 0)", "count != 0 is true", "size != 0 is false (0 != 0)",
    "count / size has operands 1 and 0"]],
  ["module C; public Nat Test(Nat n) { let limit = n + 1; return n - limit; }",
    ["Counterexample Test(0)", "n >= limit is false (0 >= 1)"]],
  ["module C; public bool Test(Nat n, bool flag) => flag || 3 % n == 0;",
    ["Counterexample Test(0, false)", "flag is false", "3 % n has operands 3 and 0"]],
  ["module C; public Nat Test(Nat n) { if (n == 23) { return 3 / (n - 23); } else { return 0; } }",
    ["Counterexample Test(23)", "n == 23 is true", "(n - 23) != 0 is false"]],
  ["module C; public Nat Id(Nat n) => n; public Nat Test(Nat n) { if (Id(n: n) != 0) { return 1; } else { return 3 % n; } }",
    ["Counterexample Test(0)", "Id(n: n) != 0 is false", "3 % n has operands 3 and 0"]],
]) {
  const result = await mod.browserApi("/api/compile", { source });
  const replay = result.error?.counterexample;
  if (result.ok || result.error.kind !== "type" || !expected.every(text => result.error.message.includes(text)) ||
      replay?.expression !== expected[0].slice("Counterexample ".length) ||
      replay.valueType !== (source.includes("public bool Test") ? "bool" : "Nat") || result.consoleFunctions) {
    throw new Error(`Missing replayed operands: ${JSON.stringify(result)}`);
  }
}
for (const source of [
  "module C; public bool Test(Nat n) => false && 4 / n == 0;",
  "module C; public Nat Test(Nat n) { if (n != n) { return 4 / n; } else { return 0; } }",
  "module C; public Nat Test(Nat n) { if (n == 2) { return 4 / n; } else { return 4 / n; } }",
  "module C; public Nat Test(Nat a, Nat b, Nat c, Nat d, Nat e, Nat f, Nat g, Nat h, Nat i) => 4 / a;",
]) {
  const result = await mod.browserApi("/api/compile", { source });
  if (result.ok || !result.error.message.includes("nonzero divisor") || result.error.message.includes("Counterexample")
      || result.error.counterexample) {
    throw new Error(`An unreachable, different or over-budget operation produced evidence: ${JSON.stringify(result)}`);
  }
}
const repairedDivision = await mod.browserApi("/api/compile", { source: mod.EXAMPLES.division.source });
if (!repairedDivision.ok || repairedDivision.error) throw new Error("A repaired guard retained a counterexample");
const scalarControls = await mod.browserApi("/api/compile", { source: `module Inputs;
private Nat Hidden(Nat x) => x;
public Nat Open(Nat x);
public Nat Value => 0;
public definition T Identity<T>(T x) => x;
public bool Check(const Nat limit, Nat value, bool ready) => ready && value < limit;` });
if (!scalarControls.ok || scalarControls.consoleFunctions.length !== 1 ||
    scalarControls.consoleFunctions[0].name !== "Check" || scalarControls.consoleFunctions[0].result !== "bool" ||
    scalarControls.consoleFunctions[0].parameterNames.join(",") !== "limit,value,ready" ||
    scalarControls.consoleFunctions[0].parameterTypes.join(",") !== "Nat,Nat,bool") {
  throw new Error(`Wrong Console signature selection: ${JSON.stringify(scalarControls)}`);
}
const staticGuardSource = [
  "module StaticGuard;",
  "public Nat Read(Nat size) => size;",
  "public Nat Quotient(const Nat size) { let nonzero = Read(size) != 0; if (!nonzero) { return 0; }",
  "else { const Nat groupCount = 17 / Read(size); return groupCount; } }",
  "public Nat Empty() => Quotient(0);",
  "public Nat Nonempty() => Quotient(5);",
  "public Nat Choose(const Nat size, bool flag) { if (flag || size != 0) { return 11; } else { return 7; } }",
  "public Nat Dynamic(bool flag) => Choose(0, flag);",
].join("\n");
const staticGuard = await mod.browserApi("/api/compile", { source: staticGuardSource });
if (!staticGuard.ok || staticGuard.sourceStatus !== "pure-translation"
    || !staticGuard.gallina.split("Definition f_Dynamic")[1]?.includes("then (11 : Corelib.Init.Datatypes.nat) else (7 : Corelib.Init.Datatypes.nat)")) {
  throw new Error(`Guarded static specialization changed pure emission: ${JSON.stringify(staticGuard)}`);
}
for (const [expression, expected] of [["Empty()", "0"], ["Nonempty()", "3"]]) {
  const result = await mod.browserApi("/api/evaluate", { source: staticGuardSource, expression, valueType: "Nat" });
  if (!result.ok || result.value !== expected) throw new Error(`Guarded static evaluation failed: ${JSON.stringify(result)}`);
}
for (const source of [ordinarySource, guardedSource]) {
  const result = await mod.browserApi("/api/evaluate", {
    source, expression: "if (4 is Succ(prev) && prev > 1) prev else 0", valueType: "Nat",
  });
  if (!result.ok || result.value !== "3") {
    throw new Error(`Pattern guards depended on the surrounding declarations: ${JSON.stringify(result)}`);
  }
}
const guardTokens = mod.projectGrammarSemanticTokens(guardedSource).tokens;
for (const [line, sourceLine] of guardedSource.split("\n").entries()) {
  for (const occurrence of sourceLine.matchAll(/\b(n|prev|rest)\b/g)) {
    if (!guardTokens.some(token => token.line === line && token.character === occurrence.index && token.type === "variable")) {
      throw new Error(`Missing guarded pattern variable at ${line}:${occurrence.index}`);
    }
  }
}
for (const newline of ["\n", "\r", "\r\n"]) {
  const declaration = "/*\u{1f680}\u{1f30e}*/ public Nat Read(Nat value) => value;";
  const source = "module Columns;" + newline + declaration;
  const tokens = mod.projectGrammarSemanticTokens(source).tokens;
  for (const name of declaration.matchAll(/\b(Read|value)\b/g)) {
    if (!tokens.some(token => token.line === 1 && token.character === name.index && token.length === name[0].length)) {
      throw new Error("Grammar coloring must use UTF-16 columns after supplementary characters");
    }
  }
}
for (const header of ["", "module Partial;\n"]) {
  const source = `${header}public Nat Kept() => 42;\npublic Nat`;
  const before = mod.projectGrammarSemanticTokens(source);
  const compiled = await mod.browserApi("/api/compile", { source });
  const after = mod.projectGrammarSemanticTokens(source);
  const expectedLine = header ? 1 : 0;
  if (!before.tokens.some(token => token.type === "function" && token.line === expectedLine && token.character === 11) ||
      compiled.ok || compiled.error.kind !== "syntax" || (header ? compiled.error.line !== 3 : compiled.error.line !== 1) ||
      JSON.stringify(before) !== JSON.stringify(after)) {
    throw new Error(`Shared mathematical syntax changed recovery or compilation for ${JSON.stringify(source)}`);
  }
}
for (const [expression, valueType, expected] of [
  ["HasRoom(0)", "bool", "false"], ["HasRoom(2)", "bool", "true"],
  ["Pick(1)", "Nat", "10"], ["Pick(5)", "Nat", "3"], ["Read(5)", "Nat", "4"],
]) {
  const result = await mod.browserApi("/api/evaluate", { source: guardedSource, expression, valueType });
  if (!result.ok || result.value !== expected) {
    throw new Error(`Pattern guard evaluation failed for ${expression}: ${JSON.stringify(result)}`);
  }
}
for (const expression of [
  "if (0 is Succ(n) && n > 1) 1 else n",
  "if (0 is Succ(n) || n == 0) 1 else 0",
]) {
  const result = await mod.browserApi("/api/evaluate", { source: guardedSource, expression, valueType: "Nat" });
  if (result.ok || result.error?.kind !== "name") {
    throw new Error(`Pattern binding escaped in ${expression}: ${JSON.stringify(result)}`);
  }
}

class MockElement {
  constructor(tagName = "div", id = "") {
    this.tagName = tagName.toUpperCase();
    this.id = id;
    this.className = "";
    this.textContent = "";
    this._innerHTML = "";
    this.value = "";
    this.hidden = false;
    this.disabled = false;
    this.checked = true;
    this.open = false;
    this.title = "";
    this.type = "";
    this.tabIndex = 0;
    this.selectionStart = 0;
    this.selectionEnd = 0;
    this.dataset = {};
    this.attributes = new Map();
    this.children = [];
    this.listeners = new Map();
    const self = this;
    this.classList = {
      _set: new Set(),
      add(... tokens) { tokens.forEach((t) => this._set.add(t)); },
      remove(...tokens) { tokens.forEach((t) => this._set.delete(t)); },
      toggle(token, force) {
        const shouldAdd = force === undefined ? !this._set.has(token) : Boolean(force);
        if (shouldAdd) this._set.add(token);
        else this._set.delete(token);
        return shouldAdd;
      },
      contains(token) { return this._set.has(token); },
    };
  }
  get innerHTML() { return this._innerHTML; }
  set innerHTML(val) { this._innerHTML = String(val); }
  setAttribute(k, v) { this.attributes.set(k, String(v)); }
  getAttribute(k) { return this.attributes.get(k) ?? null; }
  addEventListener(type, fn) {
    if (!this.listeners.has(type)) this.listeners.set(type, []);
    this.listeners.get(type).push(fn);
  }
  dispatchEvent(type, event = {}) {
    const handlers = this.listeners.get(type) || [];
    return Promise.all(handlers.map((fn) => fn({ preventDefault() {}, target: this, ...event })));
  }
  append(...nodes) {
    this.children.push(...nodes);
    for (const node of nodes) {
      if (node && node.tagName === "SCRIPT" && typeof node.onload === "function") {
        queueMicrotask(() => node.onload());
      }
    }
  }
  replaceChildren(...nodes) {
    this.children = [...nodes];
  }
  contains(other) { return other === this || this.children.includes(other); }
  focus() {}
  scrollIntoView() {}
  setRangeText(replacement, start, end) {
    this.value = this.value.slice(0, start) + replacement + this.value.slice(end);
  }
}

const elementsById = new Map();
for (const m of html.matchAll(/\bid="([^"]+)"/g)) {
  const id = m[1];
  if (!elementsById.has(id)) {
    const el = new MockElement("div", id);
    if (id === "inspect-panel" || id === "authoring-panel") el.hidden = true;
    if (id === "examples") el.value = "squares";
    if (id === "expression") el.value = mod.EXAMPLES.squares.expression;
    if (id === "value-type") el.value = mod.EXAMPLES.squares.valueType;
    elementsById.set(id, el);
  }
}

const tabButtons = [];
for (const m of html.matchAll(/\bdata-tab="([^"]+)"/g)) {
  const btn = new MockElement("button");
  btn.dataset.tab = m[1];
  tabButtons.push(btn);
}

const loadExampleButtons = [];
for (const m of html.matchAll(/\bdata-load-example="([^"]+)"/g)) {
  const btn = new MockElement("button");
  btn.setAttribute("data-load-example", m[1]);
  loadExampleButtons.push(btn);
}

const compactCodes = blocks.map((text) => {
  const code = new MockElement("code");
  code.textContent = text;
  return code;
});

const headEl = new MockElement("head");
const bodyEl = new MockElement("body");

globalThis.document = Object.assign(new MockElement("document"), {
  head: headEl,
  body: bodyEl,
  activeElement: null,
  getElementById(id) {
    if (!elementsById.has(id)) {
      elementsById.set(id, new MockElement("div", id));
    }
    return elementsById.get(id);
  },
  createElement(tag) { return new MockElement(tag); },
  querySelector(sel) {
    const tabMatch = /^\[data-tab="([^"]+)"\]$/.exec(sel);
    if (tabMatch) return tabButtons.find((b) => b.dataset.tab === tabMatch[1]) || null;
    return null;
  },
  querySelectorAll(sel) {
    if (sel === ".compact-code code") return compactCodes;
    if (sel === "[data-tab]") return tabButtons;
    if (sel === "[data-load-example]") return loadExampleButtons;
    return [];
  },
});

const mockModel = {
  _val: mod.EXAMPLES.squares.source,
  uri: doc.uri,
  _version: 1,
  getVersionId() { return this._version; },
  getValue() { return this._val; },
  getFullModelRange() { return {}; },
  setValue(v) { this._val = String(v); this._version++; this._onChange?.(); },
  onDidChangeContent(handler) { this._onChange = handler; },
  dispose() {},
};
let markers = [];
let hintProvider, actionProvider;
const mockEditor = {
  updateOptions() {},
  setPosition() {},
  onDidChangeCursorPosition() {},
  onDidChangeCursorSelection() {},
  addCommand() {},
  hasTextFocus() { return false; },
  getPosition() { return { lineNumber: 1, column: 1 }; },
  getSelection() { return { isEmpty() { return true; } }; },
  setSelection() {},
  revealRangeInCenter() {},
  focus() {},
  pushUndoStop() {},
  executeEdits(_source, [edit]) {
    this.beforeEdit = mockModel.getValue();
    mockModel.setValue(edit.text);
  },
  trigger(_source, command) {
    if (command === "undo") mockModel.setValue(this.beforeEdit);
  },
  dispose() {},
};

const windowEvents = new Map();
globalThis.window = {
  monaco: {
    KeyMod: { CtrlCmd: 2048 },
    KeyCode: { Enter: 3 },
    MarkerSeverity: { Error: 8, Warning: 4 },
    SymbolKind: { Module: 1, Function: 11, Constant: 13, Variable: 12 },
    Uri: { parse(u) { return u; } },
    languages: {
      InlayHintKind: { Parameter: 2, Type: 1 },
      register() {},
      setMonarchTokensProvider() {},
      setLanguageConfiguration() {},
      registerHoverProvider() {},
      registerDefinitionProvider() {},
      registerReferenceProvider() {},
      registerDocumentHighlightProvider() {},
      registerDocumentSymbolProvider() {},
      registerInlayHintsProvider(_language, provider) { hintProvider = provider; },
      registerCodeActionProvider(_language, provider) { actionProvider = provider; },
      registerDocumentSemanticTokensProvider() {},
      registerDocumentFormattingEditProvider() {},
    },
    editor: {
      defineTheme() {},
      createModel(text) {
        mockModel._val = text;
        return mockModel;
      },
      create() { return mockEditor; },
      setModelMarkers(_model, _owner, next) { markers = next; },
    },
  },
  addEventListener(event, fn) { windowEvents.set(event, fn); },
  removeEventListener(event) { windowEvents.delete(event); },
};
globalThis.location = { hash: "#playground", pathname: "/HoldFast/", search: "?example=vectors" };
let exampleUrl;
globalThis.history = { replaceState(_state, _title, url) { exampleUrl = url; } };
const tabData = new Map();
globalThis.sessionStorage = {
  getItem(key) { return tabData.get(key) ?? null; },
  setItem(key, value) { tabData.set(key, value); },
  removeItem(key) { tabData.delete(key); },
};

mod.initPlaygroundUi(async () => window.monaco);
await new Promise((resolve) => setTimeout(resolve, 60));

const connLabel = elementsById.get("connection-label").textContent;
if (connLabel !== "In-browser engine ready") {
  throw new Error(`Expected connection-label 'In-browser engine ready', got '${connLabel}'`);
}
if (elementsById.get("compile-summary").textContent.includes("Connection changed")
    || elementsById.get("authoring-summary").textContent.includes("Connection changed")
    || elementsById.get("console-result").children[0]?.children.some((child) => child.textContent.includes("Connection changed"))) {
  throw new Error("First connection showed a reconnect notice in an output panel");
}
if (elementsById.get("editor-notice").hidden !== true || elementsById.get("editor").hidden !== false) {
  throw new Error("Expected Monaco editor to finish loading and hide #editor-notice");
}
for (let i = 0; i < compactCodes.length; i += 1) {
  if (!compactCodes[i].innerHTML.includes("tok-keyword")) {
    throw new Error(`UI startup failed to highlight .compact-code block ${i + 1}`);
  }
}

async function expectCurrentValue(expected) {
  await elementsById.get("evaluate-form").dispatchEvent("submit");
  const card = elementsById.get("console-result").children[0];
  const texts = card.children.map((child) => child.textContent);
  if (!texts.includes(expected)) {
    throw new Error(`UI evaluate failed for ${elementsById.get("expression").value}: ${JSON.stringify(texts)}`);
  }
}

async function expectConsoleValue(expression, expected) {
  elementsById.get("expression").value = expression;
  elementsById.get("value-type").value = "Nat";
  await expectCurrentValue(expected);
}

if (elementsById.get("examples").value !== "vectors" || mockModel.getValue() !== mod.EXAMPLES.vectors.source ||
    elementsById.get("expression").value !== "Second()" || elementsById.get("value-type").value !== "Nat" ||
    elementsById.get("example-summary").textContent !== mod.EXAMPLES.vectors.summary) {
  throw new Error("The example deep link did not initialize the editor and console to the indexed vector example");
}
await expectConsoleValue("Second()", "20");
mockModel.setValue(callModule + packCall);
await elementsById.get("compile-button").dispatchEvent("click");
const wholeCall = { startLineNumber: 4, endLineNumber: 4, startColumn: packCall.indexOf("Pack") + 1,
  endColumn: packCall.length };
const hints = await hintProvider.provideInlayHints(mockModel, wholeCall);
const labels = await actionProvider.provideCodeActions(mockModel, { ...wholeCall, endColumn: wholeCall.startColumn }, {});
if (hints.hints[0]?.kind !== 2 || labels.actions[0]?.edit.edits.length !== 3 ||
    labels.actions[0].edit.edits.some(edit => edit.versionId !== mockModel.getVersionId())) {
  throw new Error("Monaco lost the checked hint kind or the model version on argument labels");
}
const staleLabels = actionProvider.provideCodeActions(mockModel, { ...wholeCall, endColumn: wholeCall.startColumn }, {});
mockModel.setValue(callModule + misspelled);
if ((await staleLabels).actions.length) throw new Error("A stale argument naming action survived an edit");
await elementsById.get("compile-button").dispatchEvent("click");
const typoColumn = misspelled.indexOf("conut") + 1;
const fixes = await actionProvider.provideCodeActions(mockModel, { ...wholeCall, startColumn: typoColumn,
  endColumn: typoColumn }, { only: "quickfix" });
if (fixes.actions[0]?.edit.edits[0].textEdit.text !== "count") throw new Error("Missing Monaco spelling fix");
mockModel.setValue(mod.EXAMPLES.vectors.source);
elementsById.get("examples").value = "squares";
await elementsById.get("examples").dispatchEvent("change");

const indexedSquare = "At(VCons(Square(7), VNil<Nat>()), FZero<0>())";
await expectConsoleValue(indexedSquare, "49");
await elementsById.get("compile-button").dispatchEvent("click");
if (!elementsById.get("gallina-output").textContent.includes("Module HoldFast_Playground.")) {
  throw new Error(`UI compile failed: ${elementsById.get("gallina-output").textContent}`);
}
await elementsById.get("check-authoring").dispatchEvent("click");
if (!elementsById.get("binding-preview").textContent.includes("module Playground;")) {
  throw new Error("Style check did not produce a preview of the current source");
}
await tabButtons.find((tab) => tab.dataset.tab === "authoring").dispatchEvent("click");
mockModel.setValue(mod.EXAMPLES.squares.source + "\n");
if (elementsById.get("authoring-panel").hidden || !elementsById.get("check-authoring").disabled ||
    !elementsById.get("problem-count").hidden) {
  throw new Error("Editing source must keep Authoring open, clear diagnostics, and pause style actions");
}
await elementsById.get("compile-button").dispatchEvent("click");
if (elementsById.get("check-authoring").disabled) {
  throw new Error("Style actions must recover after rechecking supported source");
}
const styleCheck = elementsById.get("check-authoring");
const applyBinding = elementsById.get("apply-binding-preview");
mockModel.setValue(bareLocalPureSource);
await elementsById.get("compile-button").dispatchEvent("click");
if (styleCheck.disabled || elementsById.get("quick-check-style").disabled || !applyBinding.disabled ||
    !elementsById.get("format-button").disabled || !elementsById.get("inspect-symbol").disabled) {
  throw new Error("A bare pure local should allow checking a repair while other services remain disabled");
}
await styleCheck.dispatchEvent("click");
if (applyBinding.disabled || mockModel.getValue() !== bareLocalPureSource) {
  throw new Error("The preview must wait for the user to apply it");
}
await applyBinding.dispatchEvent("click");
if (mockModel.getValue() !== bareLocalPureAuthoring.bindingPreview || elementsById.get("undo-buffer").disabled) {
  throw new Error("Checked let insertions were not applied as one reversible edit");
}
await elementsById.get("compile-button").dispatchEvent("click");
if (elementsById.get("format-button").disabled) throw new Error("The repaired buffer did not compile");
await elementsById.get("undo-buffer").dispatchEvent("click");
if (mockModel.getValue() !== bareLocalPureSource) throw new Error("Undo lost the bare local");
await elementsById.get("compile-button").dispatchEvent("click");
await styleCheck.dispatchEvent("click");
mockModel.setValue(bareLocalMathSource);
await applyBinding.dispatchEvent("click");
await elementsById.get("compile-button").dispatchEvent("click");
if (!styleCheck.disabled || !applyBinding.disabled || mockModel.getValue() !== bareLocalMathSource) {
  throw new Error("A stale or non-pure source enabled a binding repair");
}
mockModel.setValue(bareLocalPureSource.replace("x + 1", "true"));
await elementsById.get("compile-button").dispatchEvent("click");
await styleCheck.dispatchEvent("click");
if (!applyBinding.disabled || !elementsById.get("authoring-summary").textContent.includes("unavailable")) {
  throw new Error("An ill-typed repair offered a partial edit");
}
mockModel.setValue(mod.EXAMPLES.squares.source);
await expectConsoleValue(indexedSquare, "49");

const form = elementsById.get("evaluate-form");
for (const [id, modifier] of [["value-type", "metaKey"], ["evaluate-button", "ctrlKey"]]) {
  const target = elementsById.get(id);
  form.append(target);
  document.activeElement = target;
  const previousResult = elementsById.get("console-result").children[0];
  await document.dispatchEvent("keydown", { target, key: "Enter", [modifier]: true });
  if (elementsById.get("console-panel").hidden || elementsById.get("console-result").children[0] === previousResult) {
    throw new Error(`The evaluation shortcut did not evaluate from #${id}`);
  }
}
document.activeElement = null;

await elementsById.get("reconnect-button").dispatchEvent("click");
if (!elementsById.get("download-output").disabled || elementsById.get("console-result").children[0].className !== "empty-console") {
  throw new Error("Reconnecting retained a result from the previous connection");
}

if (elementsById.get("binding-preview").textContent !== "No current preview.") {
  throw new Error("Reconnecting retained an authoring preview from the previous connection");
}

const expressionInput = elementsById.get("expression");
const resultType = elementsById.get("value-type");
const functions = elementsById.get("console-function");
const controls = elementsById.get("console-controls");
const args = elementsById.get("console-arguments");
const control = name => args.children.map(field => field.children[0].children[1])
  .find(input => input.dataset.parameter === name);
const slider = name => args.children.map(field => field.children[1])
  .find(input => input?.getAttribute("aria-label") === `Adjust ${name}`);
async function loadInputs(example) {
  elementsById.get("examples").value = example;
  await elementsById.get("examples").dispatchEvent("change");
  await elementsById.get("compile-button").dispatchEvent("click");
}
window.confirm = () => true;
await loadInputs("squares");
const chips = elementsById.get("expression-suggestions");
const squareChip = chips.children[1];
const compileConsoleSource = () => elementsById.get("compile-button").dispatchEvent("click");
const twiceSource = "module Demo; public Nat Twice(Nat n) => n * 2;";
mockModel.setValue(twiceSource);
if (chips.children.length || elementsById.get("example-summary").textContent.includes("Square")) {
  throw new Error("An edit retained the example's instructions or suggestions");
}
await compileConsoleSource();
await squareChip.dispatchEvent("click");
if (expressionInput.value !== "Twice(0)" || functions.value !== "Twice" || resultType.value !== "Nat" ||
    chips.children.length !== 2 || chips.children[1].textContent !== "Twice(0) : Nat") {
  throw new Error("Replacing the example did not supply the new module's first call");
}
await expectCurrentValue("0");
mockModel.setValue(mod.EXAMPLES.modular.source);
await compileConsoleSource();
if (controls.hidden || expressionInput.value || chips.children.length) {
  throw new Error("The Console guessed a default call for a function that requires a nonzero divisor");
}
mockModel.setValue("module Demo; public const Nat Count = 3;");
await compileConsoleSource();
if (expressionInput.value || !controls.hidden || chips.children.length) {
  throw new Error("A module without public functions retained an obsolete default call");
}
mockModel.setValue(mod.EXAMPLES.squares.source);
await compileConsoleSource();
if (expressionInput.value !== "Square(7)" || chips.children[1]?.textContent !== squareChip.textContent) {
  throw new Error("Restoring an example did not recover its default call and suggestions");
}
mockModel.setValue(mod.EXAMPLES.squares.source.replace("module Playground;", twiceSource));
await compileConsoleSource();
if (expressionInput.value !== "Square(7)") throw new Error("An edit replaced a valid default call");
await loadInputs("iteration");
mockModel.setValue(mod.EXAMPLES.iteration.source + "\n");
await compileConsoleSource();
if (expressionInput.value !== "Find(Samples(), 7)") throw new Error("An edit cleared a valid vector call");
await loadInputs("division");
const withFit = mod.EXAMPLES.division.source + "\npublic bool FitsExactly(Nat count, Nat size) => Leftover(count, size) == 0;";
mockModel.setValue(withFit);
expressionInput.value = "FitsExactly(15, 5)";
await expressionInput.dispatchEvent("input");
await compileConsoleSource();
if (expressionInput.value !== "FitsExactly(15, 5)" || resultType.value !== "bool") {
  throw new Error("A direct call typed during checking did not acquire its declared result type");
}
await expectCurrentValue("true");
resultType.value = "Nat";
await resultType.dispatchEvent("change");
await compileConsoleSource();
if (resultType.value !== "Nat") throw new Error("Rechecking source lost the explicit result type");
expressionInput.value = "FitsExactly(10 + 5, 5)";
await expressionInput.dispatchEvent("input");
if (resultType.value !== "bool" || args.children.length) throw new Error("A computed argument lost the call type");
await expectCurrentValue("true");
expressionInput.value = "FitsExactly(";
await expressionInput.dispatchEvent("input");
mockModel.setValue(twiceSource);
await compileConsoleSource();
if (expressionInput.value !== "FitsExactly(") throw new Error("A source check replaced a user's unfinished expression");
await loadInputs("logic");
const paused = control("paused");
if (controls.hidden || functions.value !== "CanProceed" || paused.type !== "checkbox" || paused.checked) {
  throw new Error("Named Boolean argument was not initialized from the example");
}
paused.checked = true;
await paused.dispatchEvent("input");
if (expressionInput.value !== "CanProceed(value: 8, paused: true)") throw new Error("Boolean input lost labels");
await expectCurrentValue("false");
await loadInputs("frames");
if (functions.children.some(option => option.value === "Size") || !slider("payload")) {
  throw new Error("Frame controls failed to distinguish the scalar call from the tuple");
}
slider("payload").value = "255";
await slider("payload").dispatchEvent("input");
await expectCurrentValue("false");
await loadInputs("division");
const count = control("count");
if (count.value !== "17" || control("size").value !== "5" || slider("count").type !== "range") {
  throw new Error("Division range did not bind the initial call");
}
const pendingValue = form.dispatchEvent("submit");
slider("count").value = "20";
await slider("count").dispatchEvent("input");
await pendingValue;
if (expressionInput.value !== "Groups(count: 20, size: 5)" || count.value !== "20" ||
    elementsById.get("console-result").children[0].className !== "empty-console") {
  throw new Error("Moving the slider retained the previous call or its pending result");
}
await expectCurrentValue("4");
count.value = "9007199254740997";
await count.dispatchEvent("input");
if (!slider("count").hidden) throw new Error("A clamped slider misrepresented a large argument");
await expectCurrentValue("1801439850948199");
for (const bad of ["", "12 + 1", "-1", "9".repeat(257)]) {
  count.value = bad;
  await count.dispatchEvent("input");
  if (expressionInput.value || elementsById.get("console-result").children[0].className !== "empty-console") {
    throw new Error("Invalid natural argument left a runnable expression or stale result");
  }
}
count.value = "17";
await count.dispatchEvent("input");
if (slider("count").hidden || slider("count").value !== "17") throw new Error("The slider failed to resynchronize");
functions.value = "Leftover";
await functions.dispatchEvent("change");
count.value = "33";
await count.dispatchEvent("input");
if (expressionInput.value !== "Leftover(17, 5)") throw new Error("Function selection lost shared arguments");
await expectCurrentValue("2");
functions.value = "HasFullGroup";
await functions.dispatchEvent("change");
if (resultType.value !== "bool") throw new Error("Function selection lost result type");
await expectCurrentValue("true");
for (const text of ["Groups(size: 2, count: 3)", "Groups(4, false)", "Groups(2)", "Groups(3, 4) + 2", "Groups("]) {
  expressionInput.value = text;
  await expressionInput.dispatchEvent("input");
  if (args.children.length || functions.value || expressionInput.value !== text) {
    throw new Error(`Console controls rewrote a free-form expression: ${text}`);
  }
}
expressionInput.value = "Groups( 1_0, size: 4, )";
await expressionInput.dispatchEvent("input");
control("size").value = "2";
await control("size").dispatchEvent("input");
if (expressionInput.value !== "Groups( 1_0, size: 2, )") throw new Error("Control changed other tokens");
await expectCurrentValue("5");
mockModel.setValue(mod.EXAMPLES.division.source + "\n");
if (!controls.hidden || args.children.length) throw new Error("An edit retained old argument controls");
await elementsById.get("compile-button").dispatchEvent("click");
if (slider("count") || control("size").value !== "2") throw new Error("Example ranges leaked into edited source");
mockModel.setValue(badDivision);
await elementsById.get("compile-button").dispatchEvent("click");
if (markers.length !== 1 || !markers[0].message.includes("Counterexample Groups(1, 0)") ||
    !markers[0].message.includes("size != 0 is false") || elementsById.get("problems-panel").hidden) {
  throw new Error("A replayed counterexample did not reach the Problems panel");
}
const diagnostics = elementsById.get("diagnostics");
const replay = diagnostics.children.find(button => button.textContent === "Try this input");
if (!replay || !controls.hidden) throw new Error("Expected a replay action and no controls after refusal");
resultType.value = "bool";
await replay.dispatchEvent("click");
if (elementsById.get("console-panel").hidden || expressionInput.value !== "Groups(1, 0)" || resultType.value !== "Nat"
    || elementsById.get("console-result").children[0].className !== "empty-console") {
  throw new Error("The replay must fill the typed call without evaluating rejected source");
}
mockModel.setValue(mod.EXAMPLES.division.source);
if (markers.length || diagnostics.contains(replay)) throw new Error("An edit retained a stale counterexample");
await elementsById.get("compile-button").dispatchEvent("click");
if (markers.length || elementsById.get("download-output").disabled) {
  throw new Error("The guard repair did not restore normal compilation");
}
if (expressionInput.value !== "Groups(1, 0)" || control("size").value !== "0") throw new Error("Repair lost the call");
await expectCurrentValue("0");
await loadInputs("grid");
await expectCurrentValue("19");
const proofNotice = elementsById.get("proof-notice");
const proofSites = elementsById.get("proof-sites");
const reviewProofs = elementsById.get("review-proofs");
if (proofNotice.hidden || !reviewProofs.textContent.includes("2 unchecked") || proofSites.children.length !== 2) {
  throw new Error("The browser run concealed unchecked claims");
}
await reviewProofs.dispatchEvent("click");
if (elementsById.get("problems-panel").hidden || elementsById.get("unchecked-proofs").hidden) {
  throw new Error("Reviewing unchecked claims did not open Problems");
}
let selectedRange;
mockEditor.setSelection = range => { selectedRange = range; };
await proofSites.children[0].dispatchEvent("click");
if (selectedRange?.startLineNumber !== 4 || selectedRange.endColumn - selectedRange.startColumn !== "Offset".length) {
  throw new Error("Unchecked claim did not select its declaration");
}
expressionInput.value = "Offset(2, 8, 4, 8)";
await expressionInput.dispatchEvent("input");
await form.dispatchEvent("submit");
const failedContract = elementsById.get("console-result").children[0];
const [showFailed, fixInput] = failedContract.children.find(child => child.className === "contract-actions").children;
await showFailed.dispatchEvent("click");
if (selectedRange.startLineNumber !== 6 || selectedRange.startColumn !== 5) {
  throw new Error("Contract feedback did not select the failed requirement");
}
await fixInput.dispatchEvent("click");
if (expressionInput.value !== "Offset(2, 7, 4, 8)" ||
    !elementsById.get("console-result").children[0].children.some(child => child.textContent === "23")) {
  throw new Error("The checked correction did not run with the repaired column");
}
mockModel.setValue(mod.EXAMPLES.grid.source + "\npublic definition item Identity<item>(item value) => value;\n");
if (!proofNotice.hidden || proofSites.children.length) throw new Error("An edit retained stale claims");
await elementsById.get("compile-button").dispatchEvent("click");
if (proofSites.children.length !== 2 || diagnostics.children.length !== 1 ||
    elementsById.get("problem-count").textContent !== "3" || markers[0]?.code !== "HOLDFAST105") {
  throw new Error("A lint warning hid unchecked claims or changed the diagnostic count");
}
expressionInput.value = "Offset(0, 0, 4, 8)";
await fixInput.dispatchEvent("click");
if (expressionInput.value !== "Offset(0, 0, 4, 8)") throw new Error("A stale correction replaced the current expression");
mockModel.setValue(mod.EXAMPLES.grid.source);
await loadInputs("squares");
await expectConsoleValue(indexedSquare, "49");
await replay.dispatchEvent("click");
if (expressionInput.value !== indexedSquare) throw new Error("A stale replay replaced an expression");
const invalid = "module Invalid; public Nat Wrong() => true;";
const refusal = await mod.browserApi("/api/compile", { source: invalid });
mockModel.setValue(invalid);
await elementsById.get("compile-button").dispatchEvent("click");
if (refusal.ok || markers.length !== 1 || !markers[0].message.includes(refusal.error.message)) {
  throw new Error(`Expected the full compiler diagnostic after editor synchronization: ${JSON.stringify(markers)}`);
}
if (elementsById.get("problems-panel").hidden || !elementsById.get("gallina-panel").hidden ||
    !elementsById.get("download-output").disabled) {
  throw new Error("A compiler refusal must show Problems and keep Gallina downloads unavailable");
}

let discardEdits = false;
let discardPrompts = 0;
window.confirm = () => { discardPrompts++; return discardEdits; };
const editedSource = elementsById.get("edited-source");
const picker = elementsById.get("examples");
if (editedSource.hidden) throw new Error("Edited source should be marked in the file tab");
picker.value = "vectors";
await picker.dispatchEvent("change");
await loadExampleButtons.find((button) => button.getAttribute("data-load-example") === "vectors").dispatchEvent("click");
if (discardPrompts !== 2 || picker.value !== "squares" || mockModel.getValue() !== invalid ||
    elementsById.get("expression").value !== indexedSquare || markers.length !== 1 || editedSource.hidden) {
  throw new Error("Cancelling an example load must preserve the source, selection, expression and diagnostics");
}

discardEdits = true;
elementsById.get("examples").value = "vectors";
await elementsById.get("examples").dispatchEvent("change");
if (elementsById.get("console-panel").hidden || elementsById.get("expression").value !== "Second()") {
  throw new Error("Loading an example must show its Console exercise");
}
await expectConsoleValue("Second()", "20");

elementsById.get("examples").value = "squares";
await elementsById.get("examples").dispatchEvent("change");
await expectConsoleValue(indexedSquare, "49");
if (discardPrompts !== 3 || !editedSource.hidden) {
  throw new Error("Loading an unedited example must clear the edited indicator and skip the prompt");
}

const keepDraft = elementsById.get("keep-draft");
const restoreDraft = elementsById.get("restore-draft");
await elementsById.get("new-program").dispatchEvent("click");
if (picker.value !== "new" || exampleUrl !== "/HoldFast/?example=new#playground") {
  throw new Error("New program did not select the starter and update the address");
}
await expectCurrentValue("6");
const custom = mod.EXAMPLES.new.source.replace("value + value", "value + value + 1");
mockModel.setValue(custom);
let warned = false;
windowEvents.get("beforeunload")?.({ preventDefault() { warned = true; } });
if (!warned || tabData.size || elementsById.get("draft-bar").hidden) {
  throw new Error("Edits must enable navigation protection without writing source before opt-in");
}
keepDraft.checked = true;
await keepDraft.dispatchEvent("change");
expressionInput.value = "Double(9)";
await expressionInput.dispatchEvent("input");
await loadInputs("squares");
if (windowEvents.has("beforeunload") || !restoreDraft.hidden || tabData.size !== 1) {
  throw new Error("A different example inherited dirty state or lost the saved draft");
}
await loadInputs("new");
if (restoreDraft.hidden || mockModel.getValue() !== mod.EXAMPLES.new.source) {
  throw new Error("A saved draft should be offered without replacing the example automatically");
}
await restoreDraft.dispatchEvent("click");
if (mockModel.getValue() !== custom || expressionInput.value !== "Double(9)" || !keepDraft.checked) {
  throw new Error("Restoring failed to recover the edited source and Console input");
}
await expectCurrentValue("19");
await loadInputs("squares");
await loadInputs("new");
await elementsById.get("discard-draft").dispatchEvent("click");
if (!restoreDraft.hidden || tabData.size || mockModel.getValue() !== mod.EXAMPLES.new.source) {
  throw new Error("Discarding a draft changed the editor or left a copy in this tab");
}
const setItem = sessionStorage.setItem;
sessionStorage.setItem = () => { throw new Error("no storage"); };
mockModel.setValue(custom);
keepDraft.checked = true;
await keepDraft.dispatchEvent("change");
if (!elementsById.get("draft-status").textContent.includes("Use Save") || !windowEvents.has("beforeunload")) {
  throw new Error("Storage failure must preserve the navigation warning and offer file download");
}
sessionStorage.setItem = setItem;
mockModel.setValue(mod.EXAMPLES.new.source);
await loadInputs("squares");

// Drive the native response through the same Monaco controller as an edit and
// deliver a previous successful compilation after the new bound or dependency.
for (const el of elementsById.values()) el.listeners.clear();
let dependencyCurrent = true;
let checkDependency;
let holdNext = false;
let releaseCompile;
let notifySent;
const nodeTimeout = globalThis.setTimeout;
globalThis.setTimeout = (callback, delay, ...args) => {
  if (delay === 3000) { checkDependency = callback; return 0; }
  return nodeTimeout(callback, delay, ...args);
};
const currentHole = "module Hole; definition Nat Val() => ?value;";
const consumedBound = `module Bound;
public Nat Small(Nat n) {
    if (n <= 4)
    {
        assert n < 5;
    }
    return n;
}`;
const changedBound = consumedBound.replace("n <= 4", "n <= 5");
const changedUnrelated = changedBound.replace("return n", "return 0");
const assertionStart = 9;
const boundGoal = "Eq(bool, <(n, 5), true)";
globalThis.fetch = async (path, options) => {
  const body = JSON.parse(options.body);
  let data;
  if (path === "/api/compiler-generation") {
    data = { current: dependencyCurrent, generation: "a".repeat(64) };
  } else if (path === "/api/compile" && holdNext) {
    holdNext = false;
    const sourceHash = await mod.sha256Hex(body.source);
    notifySent();
    await new Promise((resolve) => { releaseCompile = resolve; });
    data = { ok: true, sourceHash, module: "Old", editorServices: false, findings: [], gallina: "stale success" };
  } else if (path === "/api/compile" && body.source === currentHole) {
    data = { ok: false, sourceHash: await mod.sha256Hex(body.source), editorServices: false,
      error: { kind: "open-goals", line: 1, column: 38, message: "Provide a term" },
      goals: [{ name: "?value", status: "unresolved", expected: "Nat", context: "Empty local context",
        line: 1, column: 38 }] };
  } else if (path === "/api/compile" && body.source === consumedBound) {
    data = { ok: true, sourceHash: await mod.sha256Hex(body.source), editorServices: false, module: "Bound",
      findings: [], gallina: "current success", checkedAssertions: [
        { line: 5, column: assertionStart, expected: boundGoal, branchFacts: ["<=(n, 4)"] },
      ] };
  } else if (path === "/api/compile" && [changedBound, changedUnrelated].includes(body.source)) {
    data = { ok: false, sourceHash: await mod.sha256Hex(body.source), editorServices: false,
      error: { kind: "limit", line: 5, column: assertionStart,
        message: "Proof search limit reached" },
      assertionGoal: { status: "unresolved", expected: boundGoal, context: "branch fact <=(n, 5)",
        branchFacts: ["<=(n, 5)"] } };
  } else {
    data = await mod.browserApi(path, body);
    if (path === "/api/compile") delete data.consoleFunctions;
  }
  return { ok: true, headers: { get: () => "a".repeat(64) }, json: async () => data };
};
location.hash = "#token=local";
location.search = "?example=constructor";
let cleanedLaunchUrl;
history.replaceState = (_state, _unused, url) => { cleanedLaunchUrl = url; };
mod.initPlaygroundUi(async () => window.monaco);
await new Promise((resolve) => setTimeout(resolve, 80));
if (mockModel.getValue() !== mod.EXAMPLES.squares.source || elementsById.get("examples").value !== "squares" ||
    cleanedLaunchUrl !== "/HoldFast/?example=constructor") {
  throw new Error("An unknown example must fall back to Squares and preserve the query when clearing the token");
}
const compileButton = elementsById.get("compile-button");
const oldBound = "module Bound; public bool Small(Nat n) => n < 4;";
mockModel.setValue(oldBound);
await compileButton.dispatchEvent("click");
if (controls.hidden || functions.value !== "Small" || expressionInput.value !== "Small(0)" || resultType.value !== "bool") {
  throw new Error("A native pure source check did not recover the current call and type from the source");
}
await expectCurrentValue("true");
async function pendingCompile() {
  holdNext = true;
  const sent = new Promise((resolve) => { notifySent = resolve; });
  const finished = compileButton.dispatchEvent("click");
  await sent;
  return { finished };
}
mockModel.setValue(oldBound);
const old = await pendingCompile();
mockModel.setValue(oldBound.replace("4", ""));
if (markers.length || !elementsById.get("download-output").disabled) throw new Error("Invalid edit kept evidence");
await compileButton.dispatchEvent("click");
releaseCompile();
await old.finished;
if (!markers.length || !elementsById.get("download-output").disabled) throw new Error("Late result survived bound edit");
mockModel.setValue(consumedBound);
await compileButton.dispatchEvent("click");
if (!controls.hidden || elementsById.get("gallina-output").textContent !== "current success") {
  throw new Error("Pure argument controls obscured a native result outside the pure subset");
}
const beforePremiseEdit = await pendingCompile();
mockModel.setValue(changedBound);
await compileButton.dispatchEvent("click");
releaseCompile();
await beforePremiseEdit.finished;
if (markers.length !== 1 || markers[0].startColumn !== assertionStart || markers[0].endColumn !== assertionStart + 6 ||
    !markers[0].message.includes("Assertion (unresolved): Eq(bool, <(n, 5), true)") ||
    !markers[0].message.includes("branch fact <=(n, 5)") || !markers[0].message.includes("Proof search limit reached") ||
    !elementsById.get("download-output").disabled || elementsById.get("gallina-output").textContent.includes("stale success")) {
  throw new Error("A changed premise lost its current unresolved assertion or restored the previous proof");
}
const historyText = () => elementsById.get("diagnostics").children[0]?.children
  .find((child) => child.className === "diagnostic-history")?.textContent;
if (historyText() !== "Branch facts lost since the previous successful check\n<=(n, 4)" ||
    markers[0].message.includes("<=(n, 4)")) {
  throw new Error("The assertion did not distinguish lost branch facts from current facts");
}
mockModel.setValue(changedUnrelated);
if (historyText()) throw new Error("An edit retained proof history in the current diagnostics");
await compileButton.dispatchEvent("click");
if (historyText()) throw new Error("A multi-line edit was compared as a single guard edit");
mockModel.setValue(currentHole);
await compileButton.dispatchEvent("click");
if (markers.length !== 1 || !markers[0].message.includes("?value (unresolved): Nat") ||
    markers[0].startColumn !== 38 || markers[0].endColumn !== 44) throw new Error("Typed hole lost its text or range");
mockModel.setValue(changedBound);
await compileButton.dispatchEvent("click");
if (!historyText()) throw new Error("Returning to the single guard edit lost the comparison");
const late = await pendingCompile();
dependencyCurrent = false;
await checkDependency();
releaseCompile();
await late.finished;
if (markers.length || historyText() || !elementsById.get("download-output").disabled ||
    elementsById.get("gallina-output").textContent.includes("stale success")) {
  throw new Error("A dependency change kept named goals or republished old output");
}
"""

_PROBE_PAGE = b"""<!doctype html><meta charset="utf-8"><pre id="holdfast-browser-observation"></pre>
<script>
const worker = new Worker("/worker.mjs", {type: "module"});
function finish(data) {
  document.querySelector("pre").textContent = JSON.stringify(data);
  fetch("/done");
}
worker.onmessage = event => finish({version: navigator.userAgent, parity: event.data});
worker.onerror = event => finish({error: event.message, line: event.lineno});
</script><img src="/wait">"""


def _worker_results(browser: Path, docs: Path) -> tuple[str, str]:
    """Hold the load event until the module worker finishes its real-time checks."""
    finished = threading.Event()
    worker = _WORKER_SETUP + _RUNTIME_SCRIPT + "postMessage(parity);"
    assets = {
        "/": ("text/html", _PROBE_PAGE),
        "/worker.mjs": ("text/javascript", worker.encode()),
        "/app.mjs": ("text/javascript", (docs / "app.mjs").read_bytes()),
        "/index.html": ("text/html", (docs / "index.html").read_bytes()),
    }

    class Handler(BaseHTTPRequestHandler):
        @override
        def log_message(self, format: str, *args: object) -> None:
            """Keep the test fixture quiet."""

        def do_GET(self) -> None:
            if self.path == "/wait":
                finished.wait(15)
            elif self.path == "/done":
                finished.set()
            mime, body = assets.get(self.path.partition("?")[0], ("text/plain", b""))
            self.send_response(200 if body else 204)
            self.send_header("Content-Type", mime + "; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server, temporary_directory() as temp:
        thread = threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True)
        thread.start()
        try:
            result = trace_browser.dump_dom(
                browser, temp / "profile", f"http://127.0.0.1:{server.server_port}/",
                extra_args=("--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE 127.0.0.1",),
            )
        finally:
            finished.set()
            server.shutdown()
            thread.join()
    data = trace_browser.read_observation(result.stdout)
    if not isinstance(data, dict) or "parity" not in data:
        raise AssertionError(f"Playground worker in {browser} failed: {data}")
    engine = re.search(r"HeadlessChrome/[\d.]+", data["version"])
    version = engine[0] if engine else data["version"]
    return f"{browser.name} ({version})", json.dumps(data["parity"], sort_keys=True)


def _node_results(node: str | None, docs: Path) -> tuple[str, str]:
    if node is not None:
        host = "host"
        cmd = [node, "--input-type=module", "-", str(docs)]
    elif sys.platform == "win32" and shutil.which("wsl.exe") is not None:
        host = "WSL"
        drive = docs.drive.rstrip(":").lower()
        rel = docs.as_posix().split(":/", 1)[1]
        cmd = ["wsl.exe", "-u", "root", "-e", "node", "--input-type=module", "-", f"/mnt/{drive}/{rel}"]
    else:
        raise AssertionError("Playground tests require Node.js or an installed Chromium browser")
    done = subprocess.run(
        cmd,
        cwd=docs,
        input=_NODE_SETUP + _RUNTIME_SCRIPT + "console.log(JSON.stringify({version: process.version, parity}));",
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        timeout=30,
    )
    ensure(
        done.returncode == 0,
        f"playground app.mjs runtime or UI startup check failed (exit {done.returncode}):\n{done.stderr or done.stdout}",
    )
    data = json.loads(done.stdout)
    return f"{host} Node.js {data['version']}", json.dumps(data["parity"], sort_keys=True)


@cache
def _browser_results() -> tuple[str, str]:
    return _run_playground(os.environ.get("HOLDFAST_PLAYGROUND_RUNTIME", "auto"))


def _run_playground(mode: str) -> tuple[str, str]:
    docs = Path(__file__).resolve().parents[2] / "docs"
    if mode not in {"auto", "node", "browser", "both"}:
        raise ValueError("HOLDFAST_PLAYGROUND_RUNTIME must be auto, node, browser or both")
    node = shutil.which("node")
    if mode == "node" or (mode == "auto" and node is not None):
        return _node_results(node, docs)
    browser = playground_browser.installed_browser()
    if browser is None:
        if mode == "auto":
            return _node_results(node, docs)
        raise AssertionError("No installed Chromium browser found for Playground tests")
    worker, parity = _worker_results(browser, docs)
    if mode == "both":
        runtime, expected = _node_results(node, docs)
        ensure(parity == expected, f"Playground results differ between {worker} and {runtime}")
        worker += " and " + runtime
    return worker, parity


def _runtime_selection() -> None:
    module = sys.modules[__name__]
    with (patch.object(shutil, "which", return_value=None) as which,
          patch.object(playground_browser, "installed_browser", return_value=None) as installed):
        with raises(ValueError):
            _run_playground("unknown")
        for option in ("auto", "browser", "node", "both"):
            with raises(AssertionError):
                _run_playground(option)
        installed.return_value = Path("chrome")
        with (patch.object(module, "_worker_results", return_value=("browser", "result")) as worker,
              patch.object(module, "_node_results", return_value=("node", "result"))):
            ensure(_run_playground("auto") == ("browser", "result"), "available browser was ignored")
            which.return_value = "node"
            ensure(_run_playground("auto") == ("node", "result"), "host Node should run first")
            ensure(_run_playground("both") == ("browser and node", "result"), "comparison did not run")
            worker.return_value = ("browser", "different")
            with raises(AssertionError):
                _run_playground("both")
            worker.side_effect = ValueError("worker error")
            with raises(ValueError):
                _run_playground("browser")


def _playground_browser_runtime_and_ui_startup() -> str:
    runtime, result = _browser_results()
    parity = json.loads(result)
    prepared = Path("/prepared/native/holdfast-parser")
    for key, entry in parity["examples"].items():
        if entry["compiled"]["editorServices"]:
            source = entry["source"]
            raw = source.encode()
            ensure(entry["compiled"]["gallina"] == translate(raw).gallina,
                   f"example {key} lost canonical Gallina for ordinary functions")
            findings = authoring.lint_source(raw)
            ensure(not findings, f"example {key} failed pure lint: {findings}")
            ensure(entry["authoring"] == handle_compiler_request({"action": "authoring", "source": source},
                                                        mathematical_parser=prepared),
                   f"example {key} drifted on authoring previews or lint findings")
    bare = parity["bareLocalPure"]
    ensure(bare["authoring"] == handle_compiler_request({"action": "authoring", "source": bare["source"]},
                                               mathematical_parser=prepared),
           "bare local pure authoring preview drifted between browserApi and playground_worker")
    canonical_holdfast105 = authoring.generic_type_findings((syntax.Name("item", syntax.Site(2, 33)),))[0]
    ensure(parity["holdfast105"] == {
        "code": canonical_holdfast105.code,
        "message": canonical_holdfast105.message,
        "line": canonical_holdfast105.line,
        "column": canonical_holdfast105.column,
    }, "browserApi mathematical HOLDFAST105 finding drifted from canonical authoring.generic_type_findings")
    return f"Playground behavior verified in {runtime} for {len(parity['examples'])} examples"


def _catalog_native_parity() -> None:
    parity = json.loads(_browser_results()[1])
    with parser.cached_build(Path(__file__).resolve().parents[2]) as built:
        for key, entry in parity["examples"].items():
            source = entry["source"]
            compiled = handle_compiler_request({"action": "compile", "source": source}, mathematical_parser=built.executable)
            expected = entry["compiled"]
            for field in ("ok", "sourceHash", "module", "findings", "editorServices"):
                ensure(compiled.get(field) == expected[field], f"example {key} differs on {field}: {compiled.get('error')}")
            findings = mathematical_authoring.lint_source(built, source.encode())
            ensure(not findings, f"example {key} failed mathematical lint: {findings}")
            if expected["editorServices"]:
                ensure(compiled["gallina"] == expected["gallina"], f"example {key} differs on canonical Gallina")
            for observation in [entry, *entry["suggestions"]]:
                evaluated = handle_compiler_request({"action": "evaluate", "source": source, "expression": observation["expression"],
                                            "valueType": observation["valueType"]}, mathematical_parser=built.executable)
                ensure(evaluated == observation.get("evaluated", observation.get("result")),
                       f"example {key} differs on {observation['expression']}: {evaluated}")


def _native_goal_diagnostics() -> None:
    source = ("module Open;\r\nlemma Bound(Nat n) requires n == 4 ensures n == 4 proof {\r\n"
              "    /* \U0001f680 */ assert n == 4 by ?bound;\r\n}\r\n"
              "definition (Nat, bool) Pair() => (?item, ?item);\r\n")
    with _native_running() as server:
        for bound in ("4", "5"):
            reply = _post(server, "/api/compile", {"source": source.replace("4", bound)})
            goals = cast("list[dict[str, object]]", reply.get("goals"))
            ensure(reply["ok"] is False and "gallina" not in reply and goals is not None
                   and [(g["name"], g["expected"], g["status"], g["line"], g["column"]) for g in goals]
                   == [("?bound", f"Eq(Nat, n, {bound})", "unresolved", 3, 30),
                       ("?item", "Nat", "unresolved", 5, 35), ("?item", "bool", "unresolved", 5, 42)],
                   f"native HTTP goal source, status or exact premise changed: {reply.get('error')}, {goals}")
        repaired = source.replace(" by ?bound", "").replace("?item, ?item", "4, true")
        reply = _post(server, "/api/compile", {"source": repaired})
        ensure(reply.get("ok") is True and "goals" not in reply,
               f"repair retained stale diagnostics: {reply.get('error')}")


def _native_counterexample() -> None:
    source = """module Grouping;
public Nat Groups(Nat count, Nat size) {
    if (count != 0) { return count / size; } else { return 0; }
}
"""
    with _native_running() as server:
        broken = _post(server, "/api/compile", {"source": source})
        fixed = _post(server, "/api/compile", {"source": source.replace("count !=", "size !=")})
        assertion = _post(server, "/api/compile", {"source": "module M; public Nat F(Nat n) { assert n == 0; return n; }"})
    error = cast("dict[str, object]", broken["error"])
    message = str(error["message"])
    ensure(broken["ok"] is False and "nonzero divisor" in message and "size != 0" in message
           and "0 != 0 is false" in message and "count != 0 gives 1 != 0 (true)" in message, str(broken))
    ensure(fixed["ok"] is True and "error" not in fixed, "repair did not clear the witness")
    ensure("1 == 0 is false" in str(assertion["error"]) and "assertionGoal" in assertion, str(assertion))


def _native_pending_assertion() -> None:
    count = 9
    parameters = ", ".join(f"Nat n{index}" for index in range(count + 1))
    lines = ["module Search;", f"public Nat SearchBound({parameters}, "
             "Fn(Nat n) -> type[Eq<bool>(n0 <= n9, true)] supplied) {"]
    lines.extend("    " * (index + 1) + f"if (n{index} <= n{index + 1}) {{" for index in range(count))
    assertion = "assert n0 <= n9;"
    explicit = "assert n0 <= n9 by supplied(n9);"
    lines.append("    " * (count + 1) + assertion)
    lines.extend("    " * (index + 1) + "}" for index in reversed(range(count)))
    lines.extend(("    return n0;", "}", ""))
    exhausted = "\r\n".join(lines)
    sufficient = exhausted.replace("n0 <= n1)", "n0 <= n8)")
    changed = sufficient.replace("n8 <= n9)", "n9 <= n8)")
    repaired = exhausted.replace(assertion, explicit)

    with _native_running() as server:
        accepted = _post(server, "/api/compile", {"source": sufficient})
        ensure(accepted["ok"] is True and "assertionGoal" not in accepted,
               f"the shorter search failed: {accepted.get('error')}")
        for source, kind, detail, fact in (
            (changed, "type", "could not be established", "<=(n9, n8)"),
            (exhausted, "limit", "exhausted 256 Nat bound joins", "<=(n8, n9)"),
        ):
            refusal = _post(server, "/api/compile", {"source": source})
            error = cast("dict[str, object]", refusal.get("error"))
            goal = cast("dict[str, object]", refusal.get("assertionGoal"))
            ensure(refusal["ok"] is False and "gallina" not in refusal
                   and refusal["sourceHash"] == hashlib.sha256(source.encode()).hexdigest()
                   and error is not None and (error["kind"], error["line"], error["column"]) == (kind, 12, 41)
                   and detail in str(error["message"]) and goal is not None
                   and goal["status"] == "unresolved" and goal["expected"] == "Eq(bool, <=(n0, n9), true)"
                   and f"branch fact {fact}, " in str(goal["context"])
                   and fact in cast("list[str]", goal["branchFacts"]),
                   f"the pending assertion lost its proposition, premise, or reason: {refusal}")
        mixed = _post(server, "/api/compile", {"source": exhausted + "definition Nat Missing() => ?value;\r\n"})
        ensure(mixed.get("assertionGoal") == refusal["assertionGoal"] and mixed.get("goals") == [{
            "name": "?value", "line": 24, "column": 29, "status": "limit", "expected": None,
            "context": "Checking did not reach this site",
        }], f"the first pending assertion disappeared when a named hole followed it: {mixed}")
        fixed = _post(server, "/api/compile", {"source": repaired})
        ensure(fixed["ok"] is True and "assertionGoal" not in fixed,
               f"explicit proof under the same limit failed: {fixed.get('error')}")

    _replay_witnesses("Search", sufficient.encode(), cast("str", accepted["gallina"]), ((
        "automatic", assertion.encode(),
        "forall n0 n8 n9, Nat.leb n0 n8 = true -> Nat.leb n8 n9 = true -> Nat.leb n0 n9 = true",
    ),))
    _replay_witnesses("Search", repaired.encode(), cast("str", fixed["gallina"]), ((
        "manual", explicit.encode(), "forall n0 n9, (nat -> Nat.leb n0 n9 = true) -> Nat.leb n0 n9 = true",
    ),))


def _native_assertion_comparison() -> None:
    source = (Path(__file__).resolve().parents[2] / "examples/proofs/ProofRepair.hf").read_text(encoding="utf-8")
    edited = source.replace("if (enabled && Flip(Flip(flag)) == flag)", "if (enabled)")
    repaired = edited.replace("assert Flip(Flip(flag)) == flag;", "assert Flip(Flip(flag)) == flag by DoubleNegation(flag);")
    with _native_running() as server:
        before = _post(server, "/api/compile", {"source": source})
        after = _post(server, "/api/compile", {"source": edited})
        fixed = _post(server, "/api/compile", {"source": repaired})
    ensure(before["ok"] is True and after["ok"] is False and fixed["ok"] is True,
           f"the guard edit or lemma repair did not reach the intended result: {[r.get('error') for r in (before, after, fixed)]}")
    error = cast("dict[str, object]", after["error"])
    goal = cast("dict[str, object]", after["assertionGoal"])
    expected = goal["expected"]
    checked = cast("list[dict[str, object]]", before["checkedAssertions"])
    prior = [item for item in checked if (item["line"], item["column"]) == (error["line"], error["column"])]
    ensure(len(prior) == 1 and prior[0]["expected"] == expected and "checkedAssertions" not in after,
           f"the unresolved assertion did not retain its checked source location and proposition: {prior}, {goal}")
    removed = set(cast("list[str]", prior[0]["branchFacts"])) - set(cast("list[str]", goal["branchFacts"]))
    ensure(any("enabled" in fact and "Flip" in fact for fact in removed),
           f"the guard edit did not remove its conjunction from the assertion context: {prior}, {goal}")


def _assertion_reply_refusals() -> None:
    source = "module D; public Nat N(Nat n) { assert n < 1; return n; }"
    start = source.index("assert") + 1
    error = {"kind": "limit", "message": "Proof search limit reached", "line": 1, "column": start}
    goal = {"status": "unresolved", "expected": "Eq(bool, <(n, 1), true)", "context": "Context: n: Nat", "branchFacts": []}
    reply: dict[str, object] = {"ok": False, "sourceHash": hashlib.sha256(source.encode()).hexdigest(),
                                "editorServices": False, "error": error, "assertionGoal": goal}
    invalid_replies: tuple[dict[str, object], ...] = (
        {**reply, "assertionGoal": {**goal, "status": "checked"}},
        {**reply, "assertionGoal": {**goal, "expected": ""}},
        {**reply, "assertionGoal": {**goal, "context": "x" * 65_537}},
        {**reply, "assertionGoal": {**goal, "branchFacts": "guard"}},
        {**reply, "assertionGoal": {**goal, "branchFacts": ["guard"] * 129}},
        {**reply, "error": {**error, "kind": "unsupported"}},
        {**reply, "error": {**error, "column": start + 1}},
        {**reply, "error": {**error, "column": source.index("<") + 1}},
        {**reply, "error": {**error, "line": 2}},
        {**reply, "editorServices": True},
    )
    assertion = {"line": 1, "column": start, "expected": goal["expected"], "branchFacts": []}
    accepted = {"ok": True, "sourceHash": reply["sourceHash"], "module": "D", "gallina": "gallina",
                "editorServices": False, "findings": []}
    with _running() as server:
        with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(reply)):
            ensure(_post(server, "/api/compile", {"source": source}) == reply, "a valid assertion goal was lost")
        for invalid in invalid_replies:
            with patch.object(playground._BATCH_WORKER, "request", return_value=_reply(invalid)):
                result = _post(server, "/api/compile", {"source": source})
            ensure(result["ok"] is False and "assertionGoal" not in result, "unbound assertion goal reached the browser")
        with patch.object(playground._BATCH_WORKER, "request",
                          return_value=_reply({**accepted, "checkedAssertions": [assertion]})):
            ensure(_post(server, "/api/compile", {"source": source})["checkedAssertions"] == [assertion],
                   "a checked assertion did not reach the browser")
        for invalid_assertions in ([], [assertion, assertion], [{**assertion, "column": start + 1}],
                                   [{**assertion, "branchFacts": [""]}], [{**assertion, "branchFacts": ["x" * 16_385]}]):
            with patch.object(playground._BATCH_WORKER, "request",
                              return_value=_reply({**accepted, "checkedAssertions": invalid_assertions})):
                result = _post(server, "/api/compile", {"source": source})
            ensure(result["ok"] is False and "checkedAssertions" not in result, "invalid checked assertion reached the browser")


def _goal_reply_refusals() -> None:
    source = "module D; definition Nat N() => ?item;"
    digest = hashlib.sha256(source.encode()).hexdigest()
    goal: dict[str, object] = {"line": 1, "column": 33, "name": "?item", "status": "unresolved",
                              "expected": "Nat", "context": "Empty local context"}
    reply: dict[str, object] = {"ok": False, "sourceHash": digest, "editorServices": False,
                               "error": {"kind": "open-goals", "message": "Open goal", "line": 1, "column": 33}}
    with _running() as server:
        for invalid in ([{**goal, "name": "?it"}], [{**goal, "status": "checked"}], [{**goal, "line": True}],
                        [{**goal, "status": "unsupported"}], [{**goal, "context": "x" * 65537}],
                        [{**goal, "column": 32}], [goal, goal], []):
            with patch.object(playground._BATCH_WORKER, "request", return_value=_reply({**reply, "goals": invalid})):
                result = _post(server, "/api/compile", {"source": source})
            ensure("goals" not in result and result["ok"] is False, "malformed goals reached the browser")
        binding = server.mathematical_parser.with_suffix(".dependency")
        binding.write_bytes(b"before")
        server.compiler_inputs.append(binding)
        server.prepared_compiler_generation = server.current_compiler_generation()

        def replace_frontend(*_args: object, **_kwargs: object) -> tuple[int, bytes]:
            binding.write_bytes(b"after")
            return _reply({**reply, "goals": [goal]})

        with patch.object(playground._BATCH_WORKER, "request", side_effect=replace_frontend):
            changed = _post(server, "/api/compile", {"source": source})
        ensure("goals" not in changed and _post(server, "/api/compiler-generation", {})["current"] is False,
               "the old diagnostic survived a frontend dependency change")


def cases() -> list[Case]:
    return [Case("whole-language-http-request-shape", _http_whole_language_request_shape),
            Case("unified-http-source-routing-and-request-field-refusals", _http_dispatch_and_strict_fields),
            Case("mathematical-worker-source-type-and-schema-refusals-with-recovery", _worker_reply_binding),
            Case("mathematical-changed-parser-identity-refuses-before-worker", _changed_parser_refuses),
            Case("changed-graded-checker-refuses-before-worker", _changed_grade_support_refuses),
            Case("native-http-default-grade-checking-and-source-refusal", _native_grade_diagnostics, lane="toolchain"),
            Case("native-http-named-goals-bound-edit-and-repair", _native_goal_diagnostics, lane="toolchain"),
            Case("native-http-replayed-comparisons-and-repair", _native_counterexample, lane="toolchain"),
            Case("native-http-pending-assertion-budget-context-and-replay", _native_pending_assertion,
                 lane="toolchain"),
            Case("native-http-guard-edit-assertion-comparison", _native_assertion_comparison, lane="toolchain"),
            Case("malformed-pending-assertions", _assertion_reply_refusals),
            Case("malformed-goals-and-stale-frontend-dependency", _goal_reply_refusals),
            Case("mathematical-worker-reuses-elaborator-and-preserves-refusals", _worker_mathematical_routing),
            Case("full-language-compilation-and-evaluation-in-ordinary-modules", _full_language_in_ordinary_modules),
            Case("mathematical-naming-findings-source-shape-budget-and-recovery", _mathematical_naming_reply_validation),
            Case("mathematical-ref-contract-finding-reply-validation", _mathematical_ref_contract_reply_validation),
            Case("pure-authoring-refuses-mathematical-only-naming-finding", _pure_authoring_rejects_mathematical_lint),
            Case("mathematical-cli-prepares-native-parser-once-and-refuses-missing-tools", _native_cli_startup),
            Case("playground-formatting-example-assets", _playground_formatting_example_assets),
            Case("playground-pages-workflow", _pages_workflow),
            Case("playground-runtime-selection", _runtime_selection),
            Case("playground-browser-runtime-and-ui-startup", _playground_browser_runtime_and_ui_startup),
            Case("playground-browser-and-native-catalog-parity", _catalog_native_parity, lane="toolchain")]
