# SPDX-License-Identifier: Apache-2.0
"""Immutable resolved pure facts, checked against the exact source snapshot."""

from dataclasses import dataclass, replace
from typing import cast

from toolchain import concrete
from toolchain.ast import (
    DECIMAL,
    IDENTIFIER,
    KEYWORDS,
    MAX_LITERAL_DIGITS,
    MAX_SOURCE_BYTES,
    UNSUPPORTED,
    HoldFastError,
    Name,
    Site,
    ValueType,
)
from toolchain.documentation import DocumentationSource
from toolchain.facts import MAX_COMPLETION_OPTIONS, MAX_OCCURRENCES, MAX_SYMBOLS, PureType
from toolchain.protocol_json import encode_message
from toolchain.source import SourceSnapshot

type Position = tuple[int, int]


class InspectionError(ValueError):
    """The current source cannot supply a complete bounded inspection result."""


@dataclass(frozen=True)
class _Symbol:
    name: str
    kind: str
    detail: str
    value_type: PureType
    start: Position
    end: Position
    type_hint: str | None
    documentation: str | None
    required_static: bool = False


@dataclass(frozen=True)
class Occurrence:
    symbol: int
    start: Position
    end: Position
    declaration: bool


@dataclass(frozen=True)
class Inspection:
    snapshot: str
    symbols: tuple[_Symbol, ...]
    occurrences: tuple[Occurrence, ...]
    completions: tuple[tuple[Position, tuple[int, ...]], ...] = ()
    literal_completions: tuple[tuple[Position, Position, tuple[int, ...]], ...] = ()

    def occurrence_at(self, position: Position | None) -> Occurrence | None:
        if position is None:
            return None
        return next((item for item in self.occurrences if item.start <= position < item.end), None)


def _object(value: object, fields: set[str], *optional: str) -> dict[str, object]:
    if not isinstance(value, dict) or not fields <= value.keys() <= fields.union(optional):
        raise InspectionError("Invalid pure prototype inspection object")
    return cast("dict[str, object]", value)


def _integer(value: object) -> int:
    if type(value) is not int or not 0 <= value < 2 ** 31:
        raise InspectionError("Invalid pure prototype inspection integer")
    return value


def _value_type(value: object) -> ValueType:
    if value not in ("Nat", "bool"):
        raise InspectionError("Invalid pure prototype scalar type")
    return cast("ValueType", value)


def _pure_type(value: object, kind: object) -> PureType:
    if kind != "function":
        record = _object(value, {"kind", "name"})
        if record["kind"] != "scalar":
            raise InspectionError("Invalid pure prototype scalar type kind")
        return PureType(_value_type(record["name"]))
    record = _object(value, {"kind", "result", "parameters", "const"})
    raw = record["parameters"]
    if (record["kind"] != "function" or type(record["const"]) is not bool
            or not isinstance(raw, list) or len(raw) > MAX_SYMBOLS):
        raise InspectionError("Invalid pure prototype callable type")
    parameters: list[tuple[ValueType, bool]] = []
    for item in raw:
        parameter = _object(item, {"type", "required_static"})
        if type(parameter["required_static"]) is not bool:
            raise InspectionError("Invalid pure prototype static parameter type")
        parameters.append((_value_type(parameter["type"]), parameter["required_static"]))
    return PureType(_value_type(record["result"]), tuple(parameters), record["const"])


def _span(snapshot: SourceSnapshot, lines: list[str], name: str,
          record: dict[str, object]) -> tuple[Position, Position]:
    line, column = _integer(record["line"]), _integer(record["column"])
    if not 1 <= line <= len(lines) or column < 1:
        raise InspectionError("Pure prototype inspection site is outside source")
    text, start = lines[line - 1], column - 1
    end = start + len(name)
    if (text[start:end] != name
            or (start and (text[start - 1].isascii() and (text[start - 1].isalnum() or text[start - 1] == "_")))
            or (end < len(text) and (text[end].isascii() and (text[end].isalnum() or text[end] == "_")))):
        raise InspectionError("Pure prototype inspection identifier differs from source")
    # Convert normalized Unicode code-point sites to LSP UTF-16 only in the shared adapter.
    first = snapshot.diagnostic_position(line, column)
    last = snapshot.diagnostic_position(line, column + len(name))
    return (first["line"], first["character"]), (last["line"], last["character"])


def _validate(snapshot: SourceSnapshot, raw: dict[str, object]) -> Inspection | None:
    encode_message(raw)
    if raw.get("status") == "unavailable":
        record = _object(raw, {"status", "reason"})
        if record["reason"] in {"syntax", "name", "type", "unsupported", "limit", "encoding"}:
            return None
        raise InspectionError("Pure prototype inspection unavailable or exceeds its bounds")
    record = _object(raw, {"status", "symbols", "occurrences"}, "completions", "literal_completions")
    symbols_raw, occurrences_raw = record["symbols"], record["occurrences"]
    if (record["status"] != "ok" or not isinstance(symbols_raw, list)
            or not isinstance(occurrences_raw, list) or len(symbols_raw) > MAX_SYMBOLS
            or len(occurrences_raw) > MAX_OCCURRENCES):
        raise InspectionError("Pure prototype inspection exceeds its bounds or has invalid status")
    lines = snapshot.text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    documentation = DocumentationSource(snapshot.source)
    symbols: list[_Symbol] = []
    for value in symbols_raw:
        symbol = _object(value, {"name", "kind", "detail", "type", "line", "column"}, "documentation", "inferred")
        name, kind, detail = symbol["name"], symbol["kind"], symbol["detail"]
        if (not isinstance(name, str) or not IDENTIFIER.fullmatch(name)
                or name in KEYWORDS | UNSUPPORTED or kind not in {"function", "parameter", "variable", "constant"}
                or not isinstance(detail, str) or not detail or len(detail) > MAX_SOURCE_BYTES):
            raise InspectionError("Invalid pure prototype inspection symbol")
        if "inferred" in symbol and (symbol["inferred"] is not False or kind != "variable"):
            raise InspectionError("Invalid pure prototype local inference flag")
        value_type = _pure_type(symbol["type"], kind)
        first, last = _span(snapshot, lines, name, symbol)
        if symbols and first <= symbols[-1].start:
            raise InspectionError("Pure prototype inspection declarations are unordered or duplicated")
        type_hint = None
        if kind == "variable":
            # The compiler supplies local types and whether they were annotated. This adapter projects both.
            if detail != f"{name}: {value_type.result}":
                raise InspectionError("Invalid pure prototype inferred local type")
            type_hint = f": {value_type.result}"
            if symbol.get("inferred") is False:
                type_hint = None
        elif kind == "parameter":
            if detail not in {f"{name}: {value_type.result}", f"const {name}: {value_type.result}"}:
                raise InspectionError("Invalid pure prototype parameter detail")
        elif kind == "constant":
            natural_prefix = f"const Nat {name} = "
            natural = detail.removeprefix(natural_prefix)
            valid_natural = (detail.startswith(natural_prefix)
                             and 1 <= len(natural) <= MAX_LITERAL_DIGITS
                             and natural.isascii() and natural.isdecimal()
                             and (natural == "0" or not natural.startswith("0")))
            if not valid_natural and detail not in {
                    f"const bool {name} = true", f"const bool {name} = false",
                    f"const Nat {name}", f"const bool {name}"}:
                raise InspectionError("Invalid pure prototype constant detail")
            if not detail.startswith(f"const {value_type.result} {name}"):
                raise InspectionError("Pure prototype constant type differs from its label")
        doc = None
        if "documentation" in symbol:
            site = Site(_integer(symbol["line"]), _integer(symbol["column"]))
            doc = documentation.validate(symbol["documentation"], Name(name, site), cast("str", kind))
        symbols.append(_Symbol(name, cast("str", kind), detail, value_type, first, last, type_hint, doc,
                               kind == "constant"))
    owned_parameters: set[int] = set()
    for index, symbol in enumerate(symbols):
        parameters = symbol.value_type.parameters
        if parameters is None:
            continue
        end = index + 1
        while end < len(symbols) and symbols[end].kind == "parameter":
            end += 1
        declared = symbols[index + 1:end]
        if len(declared) != len(parameters):
            raise InspectionError("Pure prototype callable parameter inventory differs from its type")
        owned_parameters.update(range(index + 1, end))
        labels: list[str] = []
        for offset, (parameter, (value_type, required_static)) in enumerate(
                zip(declared, parameters, strict=True), start=1):
            prefix = "const " if required_static else ""
            if (parameter.kind != "parameter" or parameter.value_type != PureType(value_type)
                    or parameter.detail != f"{prefix}{parameter.name}: {value_type}"):
                raise InspectionError("Pure prototype callable type differs from its parameters")
            labels.append(f"{prefix}{value_type} {parameter.name}")
            symbols[index + offset] = replace(parameter, required_static=required_static)
        prefix = "const " if symbol.value_type.const else ""
        expected = f"public {prefix}{symbol.value_type.result} {symbol.name}({', '.join(labels)})"
        if symbol.detail != expected:
            raise InspectionError("Pure prototype callable type differs from its label")
    if any(symbol.kind == "parameter" and index not in owned_parameters
           for index, symbol in enumerate(symbols)):
        raise InspectionError("Pure prototype parameter has no callable owner")
    occurrences: list[Occurrence] = []
    declarations: set[int] = set()
    for value in occurrences_raw:
        occurrence = _object(value, {"symbol", "line", "column", "declaration"})
        identity = _integer(occurrence["symbol"])
        declaration = occurrence["declaration"]
        if identity >= len(symbols) or type(declaration) is not bool:
            raise InspectionError("Invalid pure prototype inspection occurrence link")
        symbol = symbols[identity]
        first, last = _span(snapshot, lines, symbol.name, occurrence)
        if occurrences and first < occurrences[-1].end:
            raise InspectionError("Pure prototype inspection occurrences overlap or are unordered")
        if declaration:
            if identity in declarations or first != symbol.start:
                raise InspectionError("Invalid pure prototype inspection declaration link")
            declarations.add(identity)
        elif first == symbol.start:
            raise InspectionError("Pure prototype declaration mislabeled as reference")
        occurrences.append(Occurrence(identity, first, last, declaration))
    if len(declarations) != len(symbols):
        raise InspectionError("Pure prototype inspection omits declaration occurrences")
    completions: list[tuple[Position, tuple[int, ...]]] = []
    count = 0

    def completion_candidates(raw_ids: list[object], start: Position,
                              value_type: PureType, required_static: bool) -> tuple[int, ...]:
        nonlocal count
        count += len(raw_ids)
        if count > MAX_COMPLETION_OPTIONS:
            raise InspectionError("Pure prototype completion options exceed bounds")
        candidates = tuple(_integer(identity) for identity in raw_ids)
        if tuple(sorted(set(candidates))) != candidates:
            raise InspectionError("Invalid pure prototype completion identities")
        names: set[str] = set()
        for identity in candidates:
            if identity >= len(symbols):
                raise InspectionError("Unknown pure prototype completion identity")
            candidate = symbols[identity]
            if (candidate.kind == "function" or candidate.value_type != value_type
                    or candidate.start >= start or candidate.name in names
                    or (required_static and not candidate.required_static)):
                raise InspectionError("Incompatible pure prototype completion value")
            names.add(candidate.name)
        return candidates

    if "completions" in record:
        choices_raw = record["completions"]
        if not isinstance(choices_raw, list) or len(choices_raw) > MAX_OCCURRENCES:
            raise InspectionError("Pure prototype completion sites exceed bounds")
        uses = {item.start: item for item in occurrences if not item.declaration}
        for value in choices_raw:
            choice = _object(value, {"line", "column", "symbols"})
            point = snapshot.diagnostic_position(_integer(choice["line"]), _integer(choice["column"]))
            start = point["line"], point["character"]
            selected = uses.get(start)
            candidates_raw = choice["symbols"]
            if (selected is None or symbols[selected.symbol].kind == "function"
                    or not isinstance(candidates_raw, list) or not candidates_raw
                    or (completions and start <= completions[-1][0])):
                raise InspectionError("Invalid pure prototype completion site")
            target = symbols[selected.symbol]
            candidates = completion_candidates(candidates_raw, start, target.value_type, target.required_static)
            if selected.symbol not in candidates:
                raise InspectionError("Pure prototype completion omits its selected binding")
            completions.append((start, candidates))
    literal_completions: list[tuple[Position, Position, tuple[int, ...]]] = []
    if "literal_completions" in record:
        # Bind whole literals with the compiler tokenizer. The resolver decides type, scope and static eligibility.
        choices_raw = record["literal_completions"]
        if (not isinstance(choices_raw, list)
                or len(choices_raw) + len(completions) > MAX_OCCURRENCES):
            raise InspectionError("Pure prototype literal completion sites exceed bounds")
        try:
            tokens = {tuple(cast("list[int]", piece["span"])): piece["text"]
                      for piece in concrete.parts(snapshot.source)
                      if piece["kind"] in {"decimal", "keyword"}}
        except HoldFastError as error:
            raise InspectionError("Literal completion token context is unavailable") from error
        for value in choices_raw:
            choice = _object(value, {"line", "column", "spelling", "type", "required_static", "symbols"})
            spelling = choice["spelling"]
            value_type = _value_type(choice["type"])
            required_static, candidates_raw = choice["required_static"], choice["symbols"]
            if (not isinstance(spelling, str) or type(required_static) is not bool
                    or not isinstance(candidates_raw, list)
                    or (value_type == "Nat" and DECIMAL.fullmatch(spelling) is None)
                    or (value_type == "bool" and spelling not in {"true", "false"})):
                raise InspectionError("Invalid pure prototype literal completion context")
            point = snapshot.diagnostic_position(_integer(choice["line"]), _integer(choice["column"]))
            start = point["line"], point["character"]
            end = start[0], start[1] + len(spelling)
            first, last = snapshot.position_byte_offset(*start), snapshot.position_byte_offset(*end)
            if (tokens.get((first, last)) != spelling
                    or (literal_completions and start <= literal_completions[-1][0])):
                raise InspectionError("Literal completion differs from its complete source token")
            candidates = completion_candidates(candidates_raw, start, PureType(value_type), required_static)
            literal_completions.append((start, end, candidates))
    return Inspection(snapshot.identity, tuple(symbols), tuple(occurrences), tuple(completions),
                      tuple(literal_completions))


def validate_inspection(snapshot: SourceSnapshot, raw: dict[str, object]) -> Inspection | None:
    """Validate an untrusted response once into immutable, source-bound facts."""
    try:
        return _validate(snapshot, raw)
    except (ValueError, TypeError, KeyError) as error:
        raise InspectionError("Invalid pure prototype inspection result") from error
