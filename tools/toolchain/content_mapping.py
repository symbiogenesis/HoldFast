# SPDX-License-Identifier: Apache-2.0
"""Translate retained JSON values to ordinary mathematical definitions and byte origins."""

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Never, cast

from toolchain.ast import MAX_SOURCE_BYTES
from toolchain.freehold_inputs import Facts, InputError, JsonPath, project
from toolchain.jsonutil import exceeds_nesting, unique_object
from toolchain.source import SourceIndex

type Spans = dict[JsonPath, tuple[int, int]]

MAX_FACTS = 128
MAX_VALUES = 8192
MAX_DEPTH = 24
_NAME = re.compile(r"[A-Z][a-zA-Z0-9]{0,63}")
# Walk the already validated JSON in insertion order. Keep byte positions even for
# escaped keys, repeated equal values and multibyte strings preceding a selection.
_TOKEN = re.compile(rb'"(?:[^"\\]++|\\.)*+"|[{}\[\]]|[-a-z0-9]++')


@dataclass(frozen=True)
class MappedModule:
    path: Path
    raw: bytes
    source: bytes
    origins: dict[str, tuple[int, int]]
    values: dict[str, int | bool]


def _reject_number(value: str) -> Never:
    raise ValueError(f"expected JSON integers, got {value[:32]}")


def _spans(raw: bytes, root: object) -> Spans:
    tokens = _TOKEN.finditer(raw)
    spans: Spans = {}

    def visit(path: JsonPath, value: object) -> None:
        if len(spans) >= MAX_VALUES:
            raise ValueError("mapped JSON exceeds the value limit")
        token = next(tokens)
        spans[path] = token.span()
        if isinstance(value, dict):
            for key, child in value.items():
                key.encode("utf-8")
                next(tokens)
                visit((*path, key), child)
        elif isinstance(value, list):
            for index, child in enumerate(value):
                visit((*path, index), child)
        else:
            if isinstance(value, str):
                value.encode("utf-8")
            return
        spans[path] = token.start(), next(tokens).end()

    visit((), root)
    return spans


def _located(path: Path, raw: bytes, spans: Spans, key: JsonPath, message: str) -> ValueError:
    while key not in spans:
        key = key[:-1]
    start, end = spans[key]
    line, column = SourceIndex(raw).line_col(start)
    return ValueError(f"{path}:{line}:{column} (bytes {start}..{end}): {message}")


def _scalars(root: object, path: Path, raw: bytes, spans: Spans) -> Facts:
    if not isinstance(root, dict):
        raise _located(path, raw, spans, (), "expected an object of named scalar values")
    facts: Facts = {}
    for name, value in cast("dict[str, object]", root).items():
        if not _NAME.fullmatch(name) or not isinstance(value, int) or not 0 <= value < 2**32:
            raise _located(path, raw, spans, (name,), "expected a PascalCase name and a boolean or 32-bit natural")
        facts[name] = value, (name,)
    return facts


def map_input(module: str, decoder: str, path: Path, raw: bytes) -> MappedModule:
    """The path labels diagnostics. All decoding uses only the supplied bytes."""
    if len(raw) > MAX_SOURCE_BYTES or exceeds_nesting(raw, MAX_DEPTH):
        raise ValueError(f"{path}: mapped JSON exceeds the size or depth limit")
    try:
        root = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                          parse_float=_reject_number, parse_constant=_reject_number)
        spans = _spans(raw, root)
    except ValueError as error:
        raise ValueError(f"{path}: invalid mapped JSON: {str(error)[:256]}") from error
    try:
        facts = _scalars(root, path, raw, spans) if decoder == "scalar-json-v1" else project(decoder, root)
    except InputError as error:
        raise _located(path, raw, spans, error.path, str(error)) from error
    if not 1 <= len(facts) <= MAX_FACTS:
        raise ValueError(f"{path}: expected 1 to {MAX_FACTS} mapped definitions")
    lines = [f"module {module};"]
    origins: dict[str, tuple[int, int]] = {}
    for name, (value, key) in sorted(facts.items()):
        if not _NAME.fullmatch(name) or key not in spans:
            raise ValueError(f"{path}: invalid mapped definition or missing origin")
        kind = "bool" if type(value) is bool else "Nat"
        lines.append(f"public definition {kind} {name}() => {str(value).lower()};")
        origins[name] = spans[key]
    source = ("\n\n".join(lines) + "\n").encode("ascii")
    if len(source) > MAX_SOURCE_BYTES:
        raise ValueError(f"{path}: mapped source exceeds the module byte limit")
    return MappedModule(path, raw, source, origins, {name: value for name, (value, _) in facts.items()})
