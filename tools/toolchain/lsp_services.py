# SPDX-License-Identifier: Apache-2.0
"""Project the pure compiler's validated resolution facts into LSP results."""

from toolchain.compiler_services import inspect_document as inspect_document
from toolchain.inspection_facts import Inspection, InspectionError, Position, validate_inspection
from toolchain.source import SourceSnapshot

SEMANTIC_TOKEN_TYPES = ("function", "parameter", "variable")
SEMANTIC_TOKEN_MODIFIERS = ("declaration", "readonly")
METHODS = frozenset({"textDocument/hover", "textDocument/definition",
                     "textDocument/references", "textDocument/documentSymbol", "textDocument/inlayHint",
                     "textDocument/semanticTokens/full"})
type QueryRange = tuple[Position, Position]


def lsp_range(start: Position, end: Position) -> dict[str, object]:
    return {"start": {"line": start[0], "character": start[1]},
            "end": {"line": end[0], "character": end[1]}}


def _location(uri: str, start: Position, end: Position) -> dict[str, object]:
    return {"uri": uri, "range": lsp_range(start, end)}


def project_worker_inspection(snapshot: SourceSnapshot, response: dict[str, object], method: str,
                              position: Position | None, include_declaration: bool = False,
                              requested_range: QueryRange | None = None) -> object:
    """Project only complete current facts; malformed producer data is a refusal."""
    return project_inspection(snapshot, validate_inspection(snapshot, response), method,
                              position, include_declaration, requested_range)


def project_inspection(snapshot: SourceSnapshot, inspection: Inspection | None, method: str,
                       position: Position | None, include_declaration: bool = False,
                       requested_range: QueryRange | None = None) -> object:
    """Project validated facts; the caller binds their lifetime to the exact snapshot."""
    if inspection is not None and inspection.snapshot != snapshot.identity:
        raise InspectionError("Inspection facts differ from the current snapshot")
    empty: object = [] if method in {
        "textDocument/references", "textDocument/documentSymbol", "textDocument/inlayHint"} else None
    if method == "textDocument/semanticTokens/full":
        empty = {"data": []}
    if inspection is None:
        return empty
    if method == "textDocument/semanticTokens/full":
        data: list[int] = []
        previous_line, previous_start = 0, 0
        for occurrence in inspection.occurrences:
            symbol = inspection.symbols[occurrence.symbol]
            line, start = occurrence.start
            token_type = {"function": 0, "parameter": 1, "variable": 2, "constant": 2}[symbol.kind]
            modifiers = int(occurrence.declaration) | (0 if symbol.kind == "function" else 2)
            data.extend((line - previous_line,
                         start - previous_start if line == previous_line else start,
                         occurrence.end[1] - start, token_type, modifiers))
            previous_line, previous_start = line, start
        return {"data": data}
    if method == "textDocument/inlayHint":
        if requested_range is None:
            raise InspectionError("Pure prototype hints require a source range")
        first, last = requested_range
        return [{"position": {"line": symbol.end[0], "character": symbol.end[1]},
                 "label": symbol.type_hint, "kind": 1}
                for symbol in inspection.symbols
                if symbol.type_hint is not None and first <= symbol.start and symbol.end <= last]
    if method == "textDocument/documentSymbol":
        kinds = {"function": 12, "constant": 14, "parameter": 13, "variable": 13}
        return [{"name": symbol.name, "kind": kinds[symbol.kind],
                 "location": _location(snapshot.uri, symbol.start, symbol.end)}
                for symbol in inspection.symbols]
    selected = inspection.occurrence_at(position)
    if selected is None:
        return empty
    symbol = inspection.symbols[selected.symbol]
    if method == "textDocument/hover":
        doc = "" if symbol.documentation is None else "\n\n" + symbol.documentation
        return {"contents": {"kind": "plaintext", "value": symbol.detail + doc + "\nHoldFast pure prototype (unqualified)"},
                "range": lsp_range(selected.start, selected.end)}
    if method == "textDocument/definition":
        return _location(snapshot.uri, symbol.start, symbol.end)
    return [_location(snapshot.uri, occurrence.start, occurrence.end)
            for occurrence in inspection.occurrences
            if occurrence.symbol == selected.symbol and (include_declaration or not occurrence.declaration)]
