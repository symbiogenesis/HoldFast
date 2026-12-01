# SPDX-License-Identifier: Apache-2.0
"""Checked, read-only edits for mathematical grouping and match motives."""

import hashlib
import json
import re
import sys
from typing import cast

from toolchain import HoldFastError, mathematical, parser, rocq_cache
from toolchain.ast import position
from toolchain.hashing import file_sha256
from toolchain.inspection import compiler_dependency_hashes
from toolchain.surface_syntax import nodes


def _producer(compiled: parser.Build) -> dict[str, str]:
    sources = json.dumps(compiler_dependency_hashes(), sort_keys=True).encode("ascii")
    return {"compiler_sha256": hashlib.sha256(sources).hexdigest(),
            "parser_sha256": file_sha256(compiled.executable),
            "ocamlrun_sha256": parser.interpreter_digest(compiled),
            "python": sys.version, "implementation": sys.implementation.name}


def _syntax_without_spans(value: parser.Json, group_operand: tuple[int, int] | None = None) -> parser.Json:
    if isinstance(value, list):
        return [_syntax_without_spans(item, group_operand) for item in value]
    if isinstance(value, dict):
        if group_operand and value.get("kind") == "binary" and value.get("span") == list(group_operand):
            return {"kind": "group", "value": _syntax_without_spans(value)}
        return {key: _syntax_without_spans(item, group_operand) for key, item in value.items() if key != "span"}
    return value


def _gallina_without_source_digest(translation: mathematical.Compilation, source: bytes) -> str:
    identity = f"Source SHA256: {hashlib.sha256(source).hexdigest()} *)\n"
    header, separator, body = translation.gallina.partition(identity)
    if not separator:
        raise ValueError("mathematical emission has no matching source identity")
    return header + body


def preview(compiled: parser.Build, source: bytes, line: int, column: int) -> dict[str, object]:
    """Group exactly one compiler-identified operand, preserving its complete checked term."""
    if any(type(i) is not int or i < 1 for i in (line, column)):
        raise ValueError("HOLDFAST107 requires positive one-based operator coordinates")
    producer = _producer(compiled)
    original = parser.parse_source(compiled, source, surface=True)
    checked = mathematical.inspect_source(source, original)
    spans = [(start, end) for finding, start, end in checked.precedence_operands
             if (finding.line, finding.column) == (line, column)]
    if len(spans) != 1:
        raise ValueError("select the start of one reported HOLDFAST107 bitwise operator")
    start, end = spans[0]
    replacement = b"(" + source[start:end] + b")"
    candidate = source[:start] + replacement + source[end:]
    parsed = parser.parse_source(compiled, candidate, surface=True)
    rechecked = mathematical.inspect_source(candidate, parsed)
    if (_syntax_without_spans(original["ast"], (start, end)) != _syntax_without_spans(parsed["ast"])
            or _gallina_without_source_digest(checked, source) != _gallina_without_source_digest(rechecked, candidate)):
        raise ValueError("grouping changed the checked mathematical program")
    if _producer(compiled) != producer:
        raise ValueError("mathematical preview producer changed during checking")
    return {"schema": 1, "scope": "mathematical-development", "rule": "HOLDFAST107",
            "producer": producer, "source_sha256": hashlib.sha256(source).hexdigest(),
            "line": line, "column": column, "span": [start, end],
            "replacement": replacement.decode("utf-8"), "candidate_sha256": hashlib.sha256(candidate).hexdigest()}


def validate(publication: object, compiled: parser.Build, source: bytes) -> bytes:
    """Recheck a retained edit against current source, compiler and native parser before use."""
    if not isinstance(publication, dict):
        raise TypeError("invalid mathematical preview")
    line, column = publication.get("line"), publication.get("column")
    if type(line) is not int or type(column) is not int:
        raise ValueError("invalid mathematical preview coordinates")
    if publication.get("source_sha256") != hashlib.sha256(source).hexdigest():
        raise ValueError("stale or changed mathematical preview")
    recreate = preview_motive if publication.get("rule") == "boolean-match-motive" else preview
    expected = recreate(compiled, source, line, column)
    if json.dumps(expected, sort_keys=True) != json.dumps(publication, sort_keys=True, allow_nan=False):
        raise ValueError("stale or changed mathematical preview")
    start, end = cast("list[int]", expected["span"])
    return source[:start] + cast("str", expected["replacement"]).encode("utf-8") + source[end:]


def _boolean_arm_types(cases: object) -> dict[bool, str]:
    if not isinstance(cases, list) or len(cases) != 2:
        return {}
    types: dict[bool, str] = {}
    for case in cases:
        if not isinstance(case, dict) or case.get("guard") is not None:
            return {}
        pattern, value = case.get("pattern"), case.get("value")
        if not isinstance(pattern, dict) or not isinstance(value, dict):
            return {}
        if pattern.get("kind") != "bool_pattern" or not isinstance(flag := pattern.get("value"), bool):
            return {}
        if value.get("kind") == "nat" and not value.get("suffix"):
            types[flag] = "Nat"
        elif value.get("kind") == "bool":
            types[flag] = "bool"
        else:
            return {}
    return types


def preview_motive(compiled: parser.Build, source: bytes, line: int, column: int) -> dict[str, object]:
    """Reconstruct and replay a result-type family for a selected Boolean match."""
    producer = _producer(compiled)
    original = parser.parse_source(compiled, source, surface=True)
    selected = []
    for node in nodes(original["ast"]):
        if node.get("kind") != "match_expression" or node.get("motive") is not None:
            continue
        start = cast("int", cast("list[parser.Json]", node["span"])[0])
        site = position(source[:start].decode("utf-8"))
        if (site.line, site.column) == (line, column):
            selected.append(node)
    if len(selected) != 1:
        raise ValueError("select a match expression with an omitted motive")
    match = selected[0]
    match_end = cast("int", cast("list[parser.Json]", match["span"])[1])
    end = position(source[:match_end].decode("utf-8"))
    cases = cast("list[parser.Json]", match.get("cases"))
    arm_types = _boolean_arm_types(cases)
    if set(arm_types) != {False, True} or arm_types[False] == arm_types[True]:
        raise ValueError("motive preview requires distinct literal types in two unguarded Boolean arms")

    try:
        mathematical.inspect_source(source, original)
    except HoldFastError as error:
        if error.kind != "type" or not (line, column) <= (error.line, error.column) <= (end.line, end.column):
            raise
    else:
        raise ValueError("the original match already checks without a motive")

    scrutinee = cast("dict[str, parser.Json]", match["value"])
    value_end = cast("int", cast("list[parser.Json]", scrutinee["span"])[1])
    first_arm = cast("dict[str, parser.Json]", cases[0])
    first_arm_start = cast("int", cast("list[parser.Json]", first_arm["span"])[0])
    delimiter = re.fullmatch(rb"\s*\)\s*(\{)\s*", source[value_end:first_arm_start])
    if delimiter is None:
        raise ValueError("motive preview requires an unambiguous insertion before the first arm")
    offset = value_end + delimiter.start(1)
    binder = "motiveValue"
    while binder.encode("ascii") in source:
        binder += "_"
    text = (
        f" as {binder} : type[match ({binder}) {{ true => type {arm_types[True]}, "
        f"false => type {arm_types[False]}, }}] "
    )
    if source[offset - 1:offset].isspace():
        text = text.lstrip()
    candidate = source[:offset] + text.encode("ascii") + source[offset:]
    parsed = parser.parse_source(compiled, candidate, surface=True)
    checked = mathematical.inspect_source(candidate, parsed)
    try:
        rocq_cache.replay_gallina("MotivePreview", checked.gallina, "", expected_reports=0)
    except AssertionError as error:
        raise HoldFastError("motive-preview", line, column, "the proposed motive failed Rocq replay") from error
    if _producer(compiled) != producer:
        raise ValueError("mathematical preview producer changed during checking")
    return {
        "schema": 1, "scope": "mathematical-development", "rule": "boolean-match-motive",
        "producer": producer, "line": line, "column": column, "span": [offset, offset], "replacement": text,
        "source_sha256": hashlib.sha256(source).hexdigest(), "candidate_sha256": hashlib.sha256(candidate).hexdigest(),
        "gallina_sha256": hashlib.sha256(checked.gallina.encode("utf-8")).hexdigest(), "kernel_checked": True,
    }
