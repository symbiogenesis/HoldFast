# SPDX-License-Identifier: Apache-2.0
"""Explicit incomplete-source completion edits from one checked compiler repair."""

import subprocess
from collections.abc import Callable
from dataclasses import replace
from typing import cast

from toolchain.compiler_worker import run_json_worker
from toolchain.completion import repair_span
from toolchain.lsp_discovery import project_discovery
from toolchain.lsp_services import (
    InspectionError,
    Position,
    validate_inspection,
)
from toolchain.protocol_json import encode_message
from toolchain.source import SourceSnapshot

type Completer = Callable[[bytes, int], dict[str, object]]


def inspect_recovery(source: bytes, cursor: int) -> dict[str, object]:
    """Use the checkout's isolated compiler worker with a fixed two-repair budget."""
    try:
        return run_json_worker(
            source, "--complete-at", str(cursor),
            mismatch_message="Completion repair differs from the current source",
        )
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        raise InspectionError("Completion repair worker unavailable or exceeded its budget") from error


def _project_recovery(snapshot: SourceSnapshot, position: Position,
                      raw: dict[str, object]) -> dict[str, object]:
    """Validate repaired facts, then translate only their selected edit to the original overlay."""
    encode_message(raw)
    empty: dict[str, object] = {"isIncomplete": True, "items": []}
    if raw == {"status": "unavailable"}:
        return empty
    if set(raw) != {"status", "span", "literal", "facts"} or raw["status"] != "recovered":
        raise InspectionError("Invalid completion repair response")
    cursor_byte = snapshot.lsp_position_to_byte(*position)
    span = repair_span(snapshot.source, cursor_byte)
    literal = raw["literal"]
    span_raw = raw["span"]
    if (span is None or not isinstance(span_raw, list) or len(span_raw) != 2
            or any(type(value) is not int for value in span_raw) or span_raw != list(span)
            or not isinstance(literal, str) or literal not in {"0", "false"}
            or not isinstance(raw["facts"], dict)):
        raise InspectionError("Completion repair differs from the selected source site")
    start_byte, end_byte = span
    repaired = snapshot.source[:start_byte] + cast("str", literal).encode("ascii") + snapshot.source[end_byte:]
    candidate = replace(snapshot, text=repaired.decode("utf-8"))
    facts = validate_inspection(candidate, cast("dict[str, object]", raw["facts"]))
    if facts is None:
        raise InspectionError("Completion repair lacks checked facts")
    point = candidate.byte_to_lsp_position(start_byte)
    selected = (point["line"], point["character"])
    result = cast("dict[str, object]", project_discovery(candidate, facts, "textDocument/completion", selected))
    prefix = snapshot.source[start_byte:cursor_byte].decode("ascii")
    start, end = snapshot.byte_to_lsp_position(start_byte), snapshot.byte_to_lsp_position(end_byte)
    items: list[dict[str, object]] = [
        {**value, "textEdit": {"range": {"start": start, "end": end}, "newText": value["label"]}}
        for value in cast("list[dict[str, object]]", result["items"])
        if cast("str", value["label"]).startswith(prefix)]
    return {"isIncomplete": True, "items": items}


def project_recovery(snapshot: SourceSnapshot, position: Position,
                     raw: dict[str, object]) -> dict[str, object]:
    """Treat malformed compiler responses as failed inspection, preserving the original overlay."""
    try:
        return _project_recovery(snapshot, position, raw)
    except (ValueError, TypeError, KeyError) as error:
        raise InspectionError("Invalid source-bound completion repair") from error
