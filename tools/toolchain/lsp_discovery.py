# SPDX-License-Identifier: Apache-2.0
"""Bounded value and callable discovery from checked pure compiler facts."""

from bisect import bisect_right
from dataclasses import dataclass
from typing import cast

from toolchain import concrete
from toolchain.ast import HoldFastError
from toolchain.inspection_facts import Inspection, InspectionError
from toolchain.lsp_services import Position, lsp_range
from toolchain.source import SourceSnapshot

METHODS = frozenset({"textDocument/completion", "textDocument/signatureHelp"})


def _parameter_labels(inspection: Inspection, identity: int) -> list[str]:
    symbol = inspection.symbols[identity]
    parameters = symbol.value_type.parameters
    if parameters is None:
        raise InspectionError("Callable discovery requires a function type")
    return [f"{'const ' if required_static else ''}{value_type} {parameter.name}"
            for parameter, (value_type, required_static) in zip(
                inspection.symbols[identity + 1:identity + 1 + len(parameters)], parameters, strict=True)]


def _completion(snapshot: SourceSnapshot, inspection: Inspection, position: Position) -> object:
    cursor = snapshot.lsp_position_to_byte(*position)
    selected = next((item for item in inspection.occurrences
                     if not item.declaration and item.start <= cursor <= item.end), None)
    if selected is None:
        literal = next((item for item in inspection.literal_completions
                        if item[0] <= cursor <= item[1]), None)
        if literal is None:
            return {"isIncomplete": False, "items": []}
        start, end, choices = literal
        prefix, callable_use, parameters = "", False, []
        symbol = None
    else:
        start, end = selected.start, selected.end
        symbol = inspection.symbols[selected.symbol]
        prefix = snapshot.source[start:cursor].decode("ascii")
        callable_use = symbol.kind == "function"
        parameters = _parameter_labels(inspection, selected.symbol) if callable_use else []
        choices = next((identities for site, identities in inspection.completions
                        if site == start), ())
    items: list[dict[str, object]] = []
    for identity, candidate in enumerate(inspection.symbols):
        if callable_use and symbol is not None and (candidate.kind != "function" or candidate.start > symbol.start
                or candidate.value_type != symbol.value_type or not candidate.name.startswith(prefix)
                or _parameter_labels(inspection, identity) != parameters):
            continue
        if not callable_use and (identity not in choices or not candidate.name.startswith(prefix)):
            continue
        item: dict[str, object] = {"label": candidate.name, "kind": 3 if callable_use else (
                                      21 if candidate.kind == "constant" else 6), "detail": candidate.detail,
                                  "textEdit": {"range": lsp_range(snapshot, start, end),
                                               "newText": candidate.name}}
        if candidate.documentation is not None:
            item["documentation"] = {"kind": "plaintext", "value": candidate.documentation}
        items.append(item)
    return {"isIncomplete": True, "items": items}


@dataclass(frozen=True, slots=True)
class _Call:
    callee: int
    parameter: int


@dataclass(frozen=True, slots=True)
class CallIndex:
    """The innermost checked call changes only just after a call delimiter."""

    inspection: Inspection
    offsets: tuple[int, ...]
    calls: tuple[_Call | None, ...]

    def at(self, cursor: int) -> _Call | None:
        return self.calls[bisect_right(self.offsets, cursor) - 1]


def index_calls(snapshot: SourceSnapshot, inspection: Inspection) -> CallIndex:
    """Keep an initial empty state and at most one change per concrete token."""
    if inspection.snapshot_id != snapshot.identity:
        raise InspectionError("Callable facts differ from the current snapshot")
    resolved = {item.start: item.symbol
                for item in inspection.occurrences
                if not item.declaration and inspection.symbols[item.symbol].kind == "function"}
    try:
        pieces = concrete.parts(snapshot.source)
    except (ValueError, HoldFastError) as error:
        raise InspectionError("Callable token context unavailable or exceeds bounds") from error
    offsets = [0]
    calls: list[_Call | None] = [None]
    stack: list[tuple[bool, _Call | None]] = []
    active = None
    previous = -1
    for token in pieces:
        if token["kind"] not in concrete.TOKEN_KINDS:
            continue
        first, last = cast("list[int]", token["span"])
        spelling = token["text"]
        if spelling == "(":
            identity = resolved.get(previous)
            stack.append((identity is not None, active))
            if identity is not None:
                active = _Call(identity, 0)
        elif spelling == "," and stack and stack[-1][0] and active is not None:
            active = _Call(active.callee, active.parameter + 1)
        elif spelling == ")":
            if not stack:
                raise InspectionError("Unbalanced callable token context")
            _, active = stack.pop()
        if active is not calls[-1]:
            offsets.append(last)
            calls.append(active)
        previous = first
    if stack:
        raise InspectionError("Unbalanced callable token context")
    return CallIndex(inspection, tuple(offsets), tuple(calls))


def project_discovery(snapshot: SourceSnapshot, inspection: Inspection | None, method: str,
                      position: Position | None, *, calls: CallIndex | None = None) -> object:
    """Project current checked call identities; completion publishes only explicit edits."""
    if inspection is not None and inspection.snapshot_id != snapshot.identity:
        raise InspectionError("Callable facts differ from the current snapshot")
    if position is None:
        raise InspectionError("Callable discovery requires a position")
    if inspection is None:
        return {"isIncomplete": True, "items": []} if method == "textDocument/completion" else None
    if method == "textDocument/completion":
        return _completion(snapshot, inspection, position)
    if method != "textDocument/signatureHelp":
        raise InspectionError("Unknown callable discovery method")
    cursor = snapshot.lsp_position_to_byte(*position)
    if calls is None:
        calls = index_calls(snapshot, inspection)
    elif calls.inspection is not inspection:
        raise InspectionError("Call index differs from the current inspection")
    selected = calls.at(cursor)
    if selected is None:
        return None
    symbol = inspection.symbols[selected.callee]
    parameters = _parameter_labels(inspection, selected.callee)
    signature: dict[str, object] = {"label": symbol.detail,
                                    "parameters": [{"label": label} for label in parameters]}
    if symbol.documentation is not None:
        signature["documentation"] = {"kind": "plaintext", "value": symbol.documentation}
    result: dict[str, object] = {"signatures": [signature], "activeSignature": 0}
    if parameters:
        result["activeParameter"] = min(selected.parameter, len(parameters) - 1)
    return result
