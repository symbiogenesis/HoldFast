# SPDX-License-Identifier: Apache-2.0
"""Project the pure compiler's validated resolution facts into LSP results."""

from toolchain.inspection_facts import Inspection, InspectionError, validate_inspection
from toolchain.lsp_arguments import calls
from toolchain.source import SourceSnapshot

SEMANTIC_TOKEN_TYPES = ("function", "parameter", "variable")
SEMANTIC_TOKEN_MODIFIERS = ("declaration", "readonly")
METHODS = frozenset({"textDocument/hover", "textDocument/definition",
                     "textDocument/references", "textDocument/documentSymbol", "textDocument/inlayHint",
                     "textDocument/semanticTokens/full"})
type Position = tuple[int, int]
type QueryRange = tuple[Position, Position]


def lsp_range(snapshot: SourceSnapshot, start: int, end: int) -> dict[str, object]:
    return {"start": snapshot.byte_to_lsp_position(start), "end": snapshot.byte_to_lsp_position(end)}


def _location(snapshot: SourceSnapshot, start: int, end: int) -> dict[str, object]:
    return {"uri": snapshot.uri, "range": lsp_range(snapshot, start, end)}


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
    if inspection is not None and inspection.snapshot_id != snapshot.identity:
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
            line, start = snapshot.index.byte_to_utf16_position(occurrence.start)
            _, end = snapshot.index.byte_to_utf16_position(occurrence.end)
            token_type = {"function": 0, "parameter": 1, "variable": 2, "constant": 2}[symbol.kind]
            modifiers = int(occurrence.declaration) | (0 if symbol.kind == "function" else 2)
            data.extend((line - previous_line,
                         start - previous_start if line == previous_line else start,
                         end - start, token_type, modifiers))
            previous_line, previous_start = line, start
        return {"data": data}
    if method == "textDocument/inlayHint":
        if requested_range is None:
            raise InspectionError("Pure prototype hints require a source range")
        start_byte = snapshot.lsp_position_to_byte(*requested_range[0])
        end_byte = snapshot.lsp_position_to_byte(*requested_range[1])
        hints = [(symbol.end, {"position": snapshot.byte_to_lsp_position(symbol.end),
                               "label": f": {symbol.value_type.result}", "kind": 1})
                 for symbol in inspection.symbols
                 if symbol.inferred and start_byte <= symbol.start and symbol.end <= end_byte]
        hints.extend((arg.start, {"position": snapshot.byte_to_lsp_position(arg.start),
                                  "label": inspection.symbols[arg.parameter].name + ":",
                                  "kind": 2, "paddingRight": True})
                     for call in calls(snapshot, inspection) for arg in call.positional
                     if arg.hint and start_byte <= arg.start and arg.end <= end_byte)
        return [hint for _, hint in sorted(hints, key=lambda entry: entry[0])]
    if method == "textDocument/documentSymbol":
        kinds = {"function": 12, "constant": 14, "parameter": 13, "variable": 13}
        return [{"name": symbol.name, "kind": kinds[symbol.kind],
                 "location": _location(snapshot, symbol.start, symbol.end)}
                for symbol in inspection.symbols]
    selected = None if position is None else inspection.occurrence_at(snapshot.lsp_position_to_byte(*position))
    if selected is None:
        return empty
    symbol = inspection.symbols[selected.symbol]
    if method == "textDocument/hover":
        doc = "" if symbol.documentation is None else "\n\n" + symbol.documentation
        return {"contents": {"kind": "plaintext", "value": symbol.detail + doc + "\nHoldFast pure prototype (unqualified)"},
                "range": lsp_range(snapshot, selected.start, selected.end)}
    if method == "textDocument/definition":
        return _location(snapshot, symbol.start, symbol.end)
    return [_location(snapshot, occurrence.start, occurrence.end)
            for occurrence in inspection.occurrences
            if occurrence.symbol == selected.symbol and (include_declaration or not occurrence.declaration)]
