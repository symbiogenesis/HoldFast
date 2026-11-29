# SPDX-License-Identifier: Apache-2.0
"""Bounded value and callable discovery from checked pure compiler facts."""

from dataclasses import dataclass
from typing import cast

from toolchain import concrete
from toolchain.ast import HoldFastError
from toolchain.lsp_services import Inspection, InspectionError, Position, lsp_range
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
    selected = next((item for item in inspection.occurrences
                     if not item.declaration and item.start <= position <= item.end), None)
    if selected is None:
        literal = next((item for item in inspection.literal_completions
                        if item[0] <= position <= item[1]), None)
        if literal is None:
            return {"isIncomplete": False, "items": []}
        start, end, choices = literal
        prefix, callable_use, parameters = "", False, []
        symbol = None
    else:
        start, end = selected.start, selected.end
        symbol = inspection.symbols[selected.symbol]
        first = snapshot.position_byte_offset(*start)
        cursor = snapshot.position_byte_offset(*position)
        prefix = snapshot.source[first:cursor].decode("ascii")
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
                                  "textEdit": {"range": lsp_range(start, end),
                                               "newText": candidate.name}}
        if candidate.documentation is not None:
            item["documentation"] = {"kind": "plaintext", "value": candidate.documentation}
        items.append(item)
    return {"isIncomplete": True, "items": items}


@dataclass(frozen=True)
class _CallSite:
    open_end: int
    close_start: int
    callee: int
    comma_offsets: tuple[int, ...]


def _call_sites(snapshot: SourceSnapshot, inspection: Inspection) -> list[_CallSite]:
    resolved = {snapshot.position_byte_offset(*item.start): item.symbol
                for item in inspection.occurrences
                if not item.declaration and inspection.symbols[item.symbol].kind == "function"}
    try:
        tokens = [piece for piece in concrete.parts(snapshot.source)
                  if piece["kind"] in concrete.TOKEN_KINDS]
    except (ValueError, HoldFastError) as error:
        raise InspectionError("Callable token context unavailable or exceeds bounds") from error
    stack: list[tuple[int, int | None, list[int]]] = []
    result: list[_CallSite] = []
    previous: dict[str, object] | None = None
    for token in tokens:
        first, last = cast("list[int]", token["span"])
        spelling = token["text"]
        if spelling == "(":
            identity = None if previous is None else resolved.get(cast("list[int]", previous["span"])[0])
            stack.append((last, identity, []))
        elif spelling == "," and stack:
            stack[-1][2].append(first)
        elif spelling == ")":
            if not stack:
                raise InspectionError("Unbalanced callable token context")
            start, identity, comma_offsets = stack.pop()
            if identity is not None:
                result.append(_CallSite(start, first, identity, tuple(comma_offsets)))
        previous = token
    if stack:
        raise InspectionError("Unbalanced callable token context")
    return result


def project_discovery(snapshot: SourceSnapshot, inspection: Inspection | None, method: str,
                      position: Position | None) -> object:
    """Project current checked call identities; completion publishes only explicit edits."""
    if inspection is not None and inspection.snapshot != snapshot.identity:
        raise InspectionError("Callable facts differ from the current snapshot")
    if position is None:
        raise InspectionError("Callable discovery requires a position")
    if inspection is None:
        return {"isIncomplete": True, "items": []} if method == "textDocument/completion" else None
    if method == "textDocument/completion":
        return _completion(snapshot, inspection, position)
    if method != "textDocument/signatureHelp":
        raise InspectionError("Unknown callable discovery method")
    cursor = snapshot.position_byte_offset(*position)
    selected = min((call for call in _call_sites(snapshot, inspection) if call.open_end <= cursor <= call.close_start),
                   key=lambda call: call.close_start - call.open_end, default=None)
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
        result["activeParameter"] = min(sum(offset < cursor for offset in selected.comma_offsets), len(parameters) - 1)
    return result
