# SPDX-License-Identifier: Apache-2.0
"""Independent consumer expectations for the versioned pure inspection subset."""

import copy
import hashlib
import json
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import concrete, inspect_source, inspection
from toolchain.cli import holdfast as cli
from toolchain.inspection_facts import InspectionError, validate_inspection
from toolchain.schema import validate
from toolchain.source import SourceSnapshot

INDEPENDENT_CASES = True

SOURCE = ("module Inspect;\r\n// supplementary: 😀\r\n"
          "public Nat First(Nat value) { let result = value + 1; return result; }\r\n"
          "public Nat Second(Nat value) { return First(value); }\r\n").encode()


def _request(snapshot: inspection.Snapshot, operation: str, **fields: object) -> dict[str, object]:
    return {"schema": 7, "snapshot": snapshot.export()["snapshot"], "operation": operation, **fields}


def _symbols(value: dict[str, object]) -> list[dict[str, object]]:
    return cast("list[dict[str, object]]", value["symbols"])


def _reconstruction_and_expected_facts() -> None:
    snapshot = inspection.inspect(SOURCE)
    value = snapshot.export()
    validate(inspection.SCHEMA_PATH, value)
    ensure(value["status"] == "checked" and value["complete"] is True, "valid pure inspection unavailable")
    ensure(cast("str", value["source"]).encode() == SOURCE, "export normalized Unicode or source newlines")
    binding = cast("dict[str, object]", value["binding"])
    ensure(binding["source_sha256"] == hashlib.sha256(SOURCE).hexdigest()
           and binding["coordinate_unit"] == "utf8-byte", "consumer cannot reconstruct byte identity")
    symbols = _symbols(value)
    ensure([(symbol["name"], symbol["kind"]) for symbol in symbols] == [
        ("First", "function"), ("value", "parameter"), ("result", "variable"),
        ("Second", "function"), ("value", "parameter")], "unexpected declaration order or binding inventory")
    ensure(symbols[2]["detail"] == "result: Nat", "inferred local type did not come from compiler")
    for symbol in symbols:
        first, last = cast("list[int]", symbol["span"])
        ensure(SOURCE[first:last].decode() == symbol["name"], "byte span differs from independent source bytes")
        ensure(symbol["origin"] == {"kind": "authored", "span": [first, last]}, "authored origin changed")
    exported = snapshot.export()
    _symbols(exported)[0]["name"] = "Corrupted"
    ensure(_symbols(snapshot.export())[0]["name"] == "First", "export mutation changed retained facts")


def _semantic_byte_spans() -> None:
    source = SOURCE.replace(b"\r\npublic Nat Second", b"\rpublic Nat Second")
    document = SourceSnapshot("untitled:facts", 3, source.decode(), 9)
    response = inspect_source(source, completion_options=True)
    with (patch.object(SourceSnapshot, "diagnostic_position", side_effect=AssertionError("unexpected UTF-16 site")),
          patch.object(SourceSnapshot, "lsp_position_to_byte", side_effect=AssertionError("unexpected UTF-16 lookup")),
          patch.object(SourceSnapshot, "byte_to_lsp_position", side_effect=AssertionError("unexpected UTF-16 projection"))):
        facts = validate_inspection(document, response)
        published = inspection.inspect(source).export()
    if facts is None:
        raise AssertionError("accepted source lacks semantic facts")
    ensure(facts.snapshot_id == document.identity, "facts lost their originating revision")
    ensure(published["status"] == "checked", "source inspection required editor coordinates")
    ensure([[symbol.start, symbol.end] for symbol in facts.symbols] ==
           [symbol["span"] for symbol in _symbols(published)], "shared facts and inspection spans disagree")
    ensure([symbol.name for symbol in facts.symbols if symbol.inferred] == ["result"],
           "the compiler lost the distinction between inferred and declared types")
    use = source.index(b"value);")
    selected = facts.occurrence_at(use)
    ensure(selected is not None and selected.symbol == 4 and selected.end == use + 5
           and facts.occurrence_at(use + 4) == selected and facts.occurrence_at(use + 5) is None
           and facts.occurrence_at(0) is None, "resolved use lost its half-open byte range")
    ensure(4 in dict(facts.completions).get(use, ()),
           "value completion uses a different source coordinate system")
    literal = source.index(b"1;")
    ensure(any((start, end) == (literal, literal + 1) for start, end, _ in facts.literal_completions),
           "literal completion lost its authored byte range")


def _query_consumer() -> None:
    snapshot = inspection.inspect(SOURCE)
    symbols = _symbols(snapshot.export())
    first_value = SOURCE.index(b"value +")
    second_value = SOURCE.index(b"value);")
    for offset, expected in ((first_value, symbols[1]), (second_value, symbols[4])):
        response = snapshot.query(SOURCE, _request(snapshot, "symbol-at", offset=offset))
        validate(inspection.SCHEMA_PATH, response)
        ensure(response["items"] == [expected], "symbol-at conflated same-spelled parameters")
        references = snapshot.query(SOURCE, _request(snapshot, "references", symbol=expected["id"]))
        items = cast("list[dict[str, object]]", references["items"])
        ensure(references["total"] == 2 and [item["declaration"] for item in items] == [True, False],
               "reference query lost declaration or scoped use")
    empty = snapshot.query(SOURCE, _request(snapshot, "symbol-at", offset=first_value + len(b"value")))
    ensure(empty["status"] == "checked" and empty["items"] == [], "identifier end was not half-open")
    unicode_inside = SOURCE.index("😀".encode()) + 1
    for offset in (unicode_inside, True, -1, len(SOURCE) + 1):
        refused = snapshot.query(SOURCE, _request(snapshot, "symbol-at", offset=offset))
        ensure(refused["reason"] == "invalid-offset", "invalid UTF-8 query position accepted")


def _determinism_and_cross_snapshot_handles() -> None:
    first = inspection.inspect(SOURCE)
    again = inspection.inspect(SOURCE)
    ensure(first.publication == again.publication, "unchanged producer/input made unstable snapshot IDs")
    changed_source = SOURCE + b"// changed\r\n"
    second = inspection.inspect(changed_source)
    ensure(first.export()["snapshot"] != second.export()["snapshot"], "source edit retained snapshot identity")
    handle = _symbols(first.export())[0]["id"]
    response = second.query(changed_source, _request(second, "references", symbol=handle))
    ensure(response["status"] == "refused" and response["reason"] == "stale-or-unknown-symbol",
           "old symbol handle silently designated current declaration")
    response = second.query(changed_source, _request(first, "symbols"))
    ensure(response["reason"] == "stale-snapshot", "old snapshot query accepted")


def _nested_scope_consumer() -> None:
    source = (b"module Scope; public Nat Pick(bool flag, Nat value) { "
              b"if (flag) { let local = value; return local; } "
              b"else { let local = value + 1; return local; } }")
    snapshot = inspection.inspect(source)
    locals_ = [symbol for symbol in _symbols(snapshot.export()) if symbol["name"] == "local"]
    ensure(len(locals_) == 2 and locals_[0]["id"] != locals_[1]["id"],
           "sibling block bindings were collapsed by spelling")
    expected_offsets = [source.index(b"return local") + len(b"return "),
                        source.rindex(b"return local") + len(b"return ")]
    for symbol, offset in zip(locals_, expected_offsets, strict=True):
        response = snapshot.query(source, _request(snapshot, "symbol-at", offset=offset))
        ensure(response["items"] == [symbol], "nested block reference resolved to sibling declaration")


def _structured_types_consumer() -> None:
    source = (b"module Types;\r\n// Unicode: \xf0\x9f\x98\x80\r\npublic const Nat Limit = 3;\r\n"
              b"public const bool IsReady(const Nat threshold, bool enabled) { "
              b"let bool same = enabled; return same && threshold == Limit; }\r\n"
              b"public bool Use(Nat IsReady) { let ready = IsReady(3, true); "
              b"return ready && IsReady == 3; }\r\n")
    snapshot = inspection.inspect(source)
    value = snapshot.export()
    validate(inspection.SCHEMA_PATH, value)
    symbols = _symbols(value)
    callable_type = {"kind": "function", "result": "bool", "const": True,
                     "parameters": [{"type": "Nat", "required_static": True},
                                    {"type": "bool", "required_static": False}]}
    expected: list[object] = [
        {"kind": "scalar", "name": "Nat"}, callable_type,
        {"kind": "scalar", "name": "Nat"}, {"kind": "scalar", "name": "bool"},
        {"kind": "scalar", "name": "bool"},
        {"kind": "function", "result": "bool", "const": False,
         "parameters": [{"type": "Nat", "required_static": False}]},
        {"kind": "scalar", "name": "Nat"}, {"kind": "scalar", "name": "bool"}]
    ensure([symbol["type"] for symbol in symbols] == expected,
           "structured types lost scalar inference, explicit annotations or static-call requirements")
    sites = [(source.index(b"Limit ="), 0), (source.index(b"IsReady(const"), 1),
             (source.index(b"Limit;"), 0), (source.index(b"IsReady(3"), 1),
             (source.index(b"IsReady =="), 6), (source.index(b"return ready") + 7, 7)]
    for offset, index in sites:
        symbol = symbols[index]
        for query_offset in (offset, offset + 1):
            response = snapshot.query(source, _request(snapshot, "type-at", offset=query_offset))
            validate(inspection.SCHEMA_PATH, response)
            ensure(response["status"] == "checked" and response["items"] == [
                {"symbol": symbol["id"], "span": [offset, offset + len(cast("str", symbol["name"]))],
                 "type": expected[index]}], "type-at changed reference span, binding or structured type")
    for offset in (0, source.index(b";") + 1, source.index(b"IsReady(3") + len(b"IsReady")):
        response = snapshot.query(source, _request(snapshot, "type-at", offset=offset))
        ensure(response["status"] == "checked" and response["items"] == [],
               "type-at invented a type outside a resolved identifier")
    for offset in (True, -1, len(source) + 1, source.index(b"\xf0\x9f") + 1, source.index(b"\r\n") + 1):
        response = snapshot.query(source, _request(snapshot, "type-at", offset=offset))
        ensure(response["status"] == "refused" and response["reason"] == "invalid-offset",
               "type-at accepted malformed, interior Unicode or CRLF coordinates")
    stale = snapshot.query(source + b" ", _request(snapshot, "type-at", offset=sites[0][0]))
    ensure(stale["reason"] == "stale-input" and stale["items"] == [], "type-at reused stale types")


def _malformed_type_refusal() -> None:
    raw = {**inspect_source(SOURCE, syntax_tree=True), "concrete": concrete.parts(SOURCE)}
    scalar = {"kind": "scalar", "name": "Nat"}
    callable_type = {"kind": "function", "result": "Nat", "const": False,
                     "parameters": [{"type": "Nat", "required_static": False}]}
    replacements: list[tuple[int, object]] = [
        (0, None), (0, scalar), (1, callable_type), (1, {**scalar, "name": "u32"}),
        (1, {**scalar, "extra": True}), (0, {**callable_type, "result": "bool"}),
        (0, {**callable_type, "const": True}), (0, {**callable_type, "const": 1}),
        (0, {**callable_type, "parameters": []}),
        (0, {**callable_type, "parameters": [{"type": "Nat", "required_static": True}]}),
        (0, {**callable_type, "parameters": [{"type": "Nat", "required_static": 0}]}),
        (0, {**callable_type, "parameters": [{"type": "Nat", "required_static": False, "extra": 0}]})]
    for index, value_type in replacements:
        changed = copy.deepcopy(raw)
        cast("list[dict[str, object]]", changed["symbols"])[index]["type"] = value_type
        with patch.object(inspection, "inspect_document", return_value=changed):
            result = inspection.inspect(SOURCE).export()
        validate(inspection.SCHEMA_PATH, result)
        ensure(result["status"] == "unavailable" and result["symbols"] == [] and result["occurrences"] == [],
               "malformed or inconsistent producer types escaped as checked facts")
    missing = copy.deepcopy(raw)
    del cast("list[dict[str, object]]", missing["symbols"])[0]["type"]
    with patch.object(inspection, "inspect_document", return_value=missing):
        ensure(inspection.inspect(SOURCE).export()["status"] == "unavailable",
               "an obsolete producer response silently acquired reconstructed types")
    snapshot = inspection.inspect(SOURCE)
    old = snapshot.query(SOURCE, _request(snapshot, "type-at", schema=1, offset=0))
    ensure(old["reason"] == "schema-version" and old["items"] == [], "version-1 query accepted version-2 semantics")
    for index, value_type in ((0, scalar), (1, callable_type)):
        invalid = snapshot.export()
        _symbols(invalid)[index]["type"] = value_type
        with raises(ValueError, msg="public schema accepted a callable/scalar kind mismatch"):
            validate(inspection.SCHEMA_PATH, invalid)


def _parameter_inventory_refusal() -> None:
    source = (b"module Types; public Nat F(Nat first, bool second) { "
              b"let local = first; let tail = second; return local; }")
    raw = {**inspect_source(source, syntax_tree=True), "concrete": concrete.parts(source)}
    for retained in (0, 1):
        changed = copy.deepcopy(raw)
        function = cast("list[dict[str, object]]", changed["symbols"])[0]
        value_type = cast("dict[str, object]", function["type"])
        value_type["parameters"] = cast("list[object]", value_type["parameters"])[:retained]
        function["detail"] = "public Nat F()" if retained == 0 else "public Nat F(Nat first)"
        with patch.object(inspection, "inspect_document", return_value=changed):
            result = inspection.inspect(source).export()
        ensure(result["status"] == "unavailable" and result["symbols"] == [],
               "coordinated callable type and label edits hid trailing parameter declarations")
    changed = copy.deepcopy(raw)
    symbols = cast("list[dict[str, object]]", changed["symbols"])
    symbols[-1]["kind"] = "parameter"
    with patch.object(inspection, "inspect_document", return_value=changed):
        result = inspection.inspect(source).export()
    ensure(result["status"] == "unavailable" and result["symbols"] == [],
           "unowned parameter after local declarations escaped inventory validation")


def _binding_invalidation() -> None:
    snapshot = inspection.inspect(SOURCE)
    request = _request(snapshot, "symbols")
    for options in ({"uri": "memory:other"}, {"configuration": "changed"}, {"target": "native-other"}):
        response = snapshot.query(SOURCE, request, **options)
        ensure(response["status"] == "refused" and response["reason"] == "stale-input",
               "changed context retained current semantic evidence")
    ensure(snapshot.query(SOURCE + b" ", request)["reason"] == "stale-input", "changed source retained facts")
    producer = inspection.producer_identity()
    dependencies = cast("dict[str, object]", producer["dependencies"])
    ensure("tools/toolchain/ast.py" in dependencies and "tools/toolchain/parser/parser.mly" in dependencies
           and "tools/uv.lock" in dependencies, "producer closure omits compiler/dependency owners")
    changed = copy.deepcopy(producer)
    cast("dict[str, object]", changed["dependencies"])["tools/toolchain/ast.py"] = "0" * 64
    with patch.object(inspection, "producer_identity", return_value=changed):
        ensure(snapshot.query(SOURCE, request)["reason"] == "stale-input", "dependency edit retained facts")
    with patch.object(inspection, "producer_identity", side_effect=[producer, changed]):
        current = inspection.inspect(SOURCE).export()
    ensure(current["status"] == "refused" and current["symbols"] == [] and current["concrete"] == [],
           "mid-check producer edit published facts")


def _interpreter_binding() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        executable, library = (Path(temporary) / name for name in ("python", "libpython"))
        executable.write_bytes(b"python image")
        library.write_bytes(b"shared interpreter")
        with (patch.object(inspection.sys, "executable", str(executable)),
              patch.object(inspection.trace_runtime, "configured_shared_library", return_value=library)):
            initial = inspection.producer_identity()
            expected = {"executable": hashlib.sha256(b"python image").hexdigest(),
                        "shared-library": hashlib.sha256(b"shared interpreter").hexdigest()}
            digest = hashlib.sha256(json.dumps(expected, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
            ensure(initial["interpreter_sha256"] == digest, "inspection lost an interpreter image")
            previous = initial
            for image in (executable, library):
                image.write_bytes(b"replacement with the same Python version")
                current = inspection.producer_identity()
                ensure(current["dependencies"] == initial["dependencies"]
                       and current["interpreter_sha256"] != previous["interpreter_sha256"]
                       and current["version"] != previous["version"], "worker digest survived an interpreter change")
                previous = current


def _bounded_and_malformed_queries() -> None:
    snapshot = inspection.inspect(SOURCE)
    partial = snapshot.query(SOURCE, _request(snapshot, "symbols", limit=1))
    validate(inspection.SCHEMA_PATH, partial)
    ensure(partial["status"] == "partial" and partial["complete"] is False
           and partial["total"] == 5 and len(cast("list[object]", partial["items"])) == 1,
           "bounded query disguised truncation as complete")
    for bad in (None, [], {}, _request(snapshot, "symbols", extra=True),
                _request(snapshot, "symbols", schema=True), _request(snapshot, "symbols", schema=1),
                _request(snapshot, "symbols", limit=0), _request(snapshot, "symbols", limit=257),
                _request(snapshot, "symbols", limit=True)):
        response = snapshot.query(SOURCE, bad)
        validate(inspection.SCHEMA_PATH, response)
        ensure(response["status"] == "refused" and response["complete"] is False,
               "malformed or over-budget query accepted")
    unsupported = snapshot.query(SOURCE, _request(snapshot, "proof-state"))
    ensure(unsupported["status"] == "unsupported", "unavailable proof operation was advertised")
    for operation in ([], {}, True):
        request = _request(snapshot, "symbols")
        request["operation"] = operation
        ensure(snapshot.query(SOURCE, request)["status"] == "unsupported", "malformed operation crashed query")


def _unavailable_status_and_schema() -> None:
    for source in (b"module Broken; public Nat F(", b"module Bad; public Nat F() { return true; }"):
        snapshot = inspection.inspect(source)
        value = snapshot.export()
        validate(inspection.SCHEMA_PATH, value)
        ensure(value["status"] == "unavailable" and value["complete"] is False
               and value["symbols"] == [] and value["occurrences"] == [], "failed source published partial facts")
        response = snapshot.query(source, _request(snapshot, "symbols"))
        ensure(response["status"] == "unavailable" and response["complete"] is False,
               "unavailable facts looked like verified reference absence")
    unsupported = inspection.inspect(SOURCE, target="machine").export()
    ensure(unsupported["status"] == "unsupported", "unsupported target used a silent runtime fallback")
    with patch.object(inspection, "inspect_document", side_effect=InspectionError("exceeded 5 seconds")):
        timed = inspection.inspect(SOURCE).export()
    ensure(timed["status"] == "timed-out" and timed["symbols"] == [], "timeout retained successful status")
    for change in ({"schema": 1}, {"complete": True}, {"unknown": "field"}):
        invalid = {**timed, **change}
        with raises(ValueError, msg="independent schema validator accepted malformed inspection"):
            validate(inspection.SCHEMA_PATH, invalid)


def _export_bound() -> None:
    full = inspection.inspect(SOURCE).export()
    empty = {**full, "symbols": [], "occurrences": [], "concrete": [], "syntax": [], "expressions": [], "scopes": [],
             "status": "unavailable", "complete": False,
             "reason": "export-limit"}
    bound = len(json.dumps(empty, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode()) + 1
    with patch.object(inspection, "MAX_EXPORT_BYTES", bound):
        snapshot = inspection.inspect(SOURCE)
    value = snapshot.export()
    validate(inspection.SCHEMA_PATH, value)
    ensure(len(snapshot.publication) <= bound and value["status"] == "unavailable"
           and value["reason"] == "export-limit" and value["symbols"] == [] and value["concrete"] == [],
           "export bound published truncated facts as a successful snapshot")


def _cli_source_preservation() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-inspection-") as directory:
        path = Path(directory) / "source.hf"
        path.write_bytes(SOURCE)
        before = path.stat()
        with redirect_stdout(output := StringIO()), redirect_stderr(errors := StringIO()):
            code = cli.main(["inspect", str(path)])
        ensure(code == 0 and not errors.getvalue(), "inspection CLI failed")
        value = json.loads(output.getvalue())
        validate(inspection.SCHEMA_PATH, value)
        query = Path(directory) / "query.json"
        query.write_text(json.dumps({"schema": 7, "snapshot": value["snapshot"], "operation": "symbols"}),
                         encoding="utf-8")
        with redirect_stdout(output := StringIO()), redirect_stderr(errors := StringIO()):
            code = cli.main(["inspect", str(path), "--query", str(query)])
        ensure(code == 0 and not errors.getvalue() and json.loads(output.getvalue())["total"] == 5,
               "CLI did not accept previous same-input snapshot query")
        ensure(path.read_bytes() == SOURCE and path.stat().st_ino == before.st_ino
               and path.stat().st_mtime_ns == before.st_mtime_ns, "read-only inspection rewrote source")


def cases() -> list[Case]:
    return [Case("source-preserving-schema-and-fact-consumer", _reconstruction_and_expected_facts),
            Case("shared-facts-and-inspection-use-source-byte-spans", _semantic_byte_spans),
            Case("byte-position-and-scoped-reference-consumer", _query_consumer),
            Case("deterministic-snapshot-and-handle-lifetime", _determinism_and_cross_snapshot_handles),
            Case("nested-sibling-scope-consumer", _nested_scope_consumer),
            Case("structured-scalar-callable-and-type-at-consumer", _structured_types_consumer),
            Case("malformed-structured-types-and-version-refusal", _malformed_type_refusal),
            Case("complete-callable-parameter-inventory-refusal", _parameter_inventory_refusal),
            Case("source-config-target-and-producer-invalidation", _binding_invalidation),
            Case("Python executable and library invalidate compact editor identity", _interpreter_binding),
            Case("query-bounds-and-malformed-input-refusal", _bounded_and_malformed_queries),
            Case("unavailable-timeout-and-schema-refusal", _unavailable_status_and_schema),
            Case("bounded-export-without-partial-fact-publication", _export_bound),
            Case("source-preserving-inspection-cli", _cli_source_preservation)]
