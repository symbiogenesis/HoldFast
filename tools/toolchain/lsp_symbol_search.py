# SPDX-License-Identifier: Apache-2.0
"""Match [signature and contract filters](../../docs/tooling/authoring-tools.md#search-by-signature-and-contract)
against the immutable facts of a checked workspace.
"""

import re
from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain.inspection_facts import InspectionError
from toolchain.signature_fields import search_fields

if TYPE_CHECKING:
    from toolchain.contract_diff import Node

_TOKEN = re.compile(r"\??[A-Za-z_][A-Za-z_0-9]*|[0-9][A-Za-z_0-9]*|->|=>|<=|>=|==|!=|&&|\|\||\S")
_FIELD = re.compile(r"([A-Za-z]+):")
_VALUE = re.compile(r'(?:"([^"]+)"|([^\s"]+))(?=\s|$)')
_MAX_TERMS = 32
_MAX_UNITS = 2048


def _tokens(text: str) -> tuple[str, ...]:
    return tuple(match[0] for match in _TOKEN.finditer(text))


def _normalize(text: str) -> str:
    return " ".join(_tokens(text))


@dataclass(frozen=True, slots=True)
class Fields:
    package: str
    module: str
    kind: str
    name: str
    parameters: tuple[str, ...]
    modes: frozenset[str]
    result: str | None
    signature: tuple[str, ...]
    generics: frozenset[str]
    effects: tuple[str, ...]
    contracts: tuple[tuple[str, str], ...]


def extract(package: str, module: str, source: bytes, declaration: Node) -> Fields:
    """Share the offline reference's extraction, retaining no mutable syntax nodes."""
    row = search_fields(source, declaration)
    parameters = cast("list[dict[str, object]]", row["parameters"])
    result = cast("str | None", row["result"])
    args = ", ".join(str(param["spelling"]) for param in parameters)
    contracts = cast("dict[str, list[str]]", row["contracts"])
    return Fields(
        package, module, str(declaration["kind"]), str(cast("Node", declaration["name"])["text"]).casefold(),
        tuple(_normalize(str(param["type"])) for param in parameters),
        frozenset(mode for param in parameters for mode in cast("list[str]", param["modes"])),
        _normalize(result) if result is not None else None,
        _tokens(f"({args}) -> {result}") if result is not None else (),
        frozenset(cast("list[str]", row["generics"])),
        tuple(_normalize(effect) for effect in cast("list[str]", row["effects"])),
        tuple((role, " " + _normalize(value) + " ") for role, values in contracts.items() for value in values),
    )


def _signature(fields: Fields, pattern: tuple[str, ...]) -> bool:
    if len(pattern) != len(fields.signature):
        return False
    bindings: dict[str, str] = {}
    used: set[str] = set()
    for expected, actual in zip(pattern, fields.signature, strict=True):
        if not expected.startswith("?") or expected == "?":
            if expected != actual:
                return False
        elif expected in bindings:
            if bindings[expected] != actual:
                return False
        else:
            if actual not in fields.generics or actual in used:
                return False
            bindings[expected] = actual
            used.add(actual)
    return True


def _predicate(field: str, value: str) -> Callable[[Fields], bool]:
    if not field:
        folded = value.casefold()
        return lambda row: folded in row.name
    if field == "module":
        return lambda row: value == row.module
    if field == "package":
        return lambda row: value in (row.package, row.package.partition("@")[0])
    if field == "kind":
        return lambda row: value == row.kind
    if field == "mode":
        return lambda row: value in row.modes
    if field == "sig":
        pattern = _tokens(value)
        return lambda row: _signature(row, pattern)
    normalized = _normalize(value)
    if field == "returns":
        return lambda row: normalized == row.result
    if field == "type":
        return lambda row: normalized == row.result or normalized in row.parameters
    if field == "effect":
        return lambda row: any(effect == normalized or effect.split(" ", 2)[:2] == [normalized, "("]
                               for effect in row.effects)
    if field in {"requires", "ensures", "restores"}:
        phrase = " " + normalized + " "
        return lambda row: any(role == field and phrase in clause for role, clause in row.contracts)
    raise InspectionError(f"Unknown symbol search field {field}")


def filters(query: str) -> list[Callable[[Fields], bool]]:
    if ":" not in query:
        return []
    if len(query.encode("utf-16-le")) > 2 * _MAX_UNITS:
        raise InspectionError("Symbol search exceeds its query budget")
    terms = []
    rest = query.strip()
    while rest:
        field = _FIELD.match(rest)
        match = _VALUE.match(rest, field.end() if field else 0)
        if match is None or not (value := (match[1] or match[2]).strip()):
            raise InspectionError("Expected a symbol filter value with balanced quotes")
        if len(terms) >= _MAX_TERMS:
            raise InspectionError("Too many symbol search terms")
        terms.append(_predicate(field[1].lower() if field else "", value))
        rest = rest[match.end():].lstrip()
    return terms
