# SPDX-License-Identifier: Apache-2.0
"""Versioned actions checked against complete pure source."""

from dataclasses import replace
from typing import cast

from toolchain.ast import MAX_SOURCE_BYTES, HoldFastError
from toolchain.compiler_services import Inspector
from toolchain.compiler_worker import run_json_worker
from toolchain.completion import one_edit, repair_span
from toolchain.hashing import sha256_bytes
from toolchain.inspection import producer_identity
from toolchain.inspection_facts import Inspection, InspectionError, validate_inspection
from toolchain.lsp_arguments import calls
from toolchain.lsp_rename import valid_name
from toolchain.lsp_services import QueryRange, lsp_range
from toolchain.source import SourceSnapshot

METHOD = "textDocument/codeAction"
KIND = "refactor.rewrite"
FIX_KIND = "quickfix"


def supports(kinds: object, action: str = KIND) -> bool:
    if not isinstance(kinds, list) or not all(isinstance(kind, str) for kind in kinds):
        raise ValueError("expected a list of code action kinds")
    return any(not kind or kind == action or action.startswith(kind + ".") for kind in kinds)


def _action(snapshot: SourceSnapshot, title: str, kind: str, edits: list[dict[str, object]]) -> dict[str, object]:
    document = {"uri": snapshot.uri, "version": snapshot.version}
    return {"title": title, "kind": kind, "edit": {"documentChanges": [{"textDocument": document, "edits": edits}]}}


def argument_names(snapshot: SourceSnapshot, selection: QueryRange,
                   facts: Inspection, inspector: Inspector) -> list[dict[str, object]]:
    first, last = (snapshot.lsp_position_to_byte(*point) for point in selection)
    call = next((site for site in calls(snapshot, facts)
                 if site.start <= first < site.end and last <= site.end), None)
    if call is None:
        return []
    # On the callee, label every positional argument. Inside a call, keep the earlier prefix.
    arguments = [arg for arg in call.positional if first <= arg.end]
    if not arguments:
        return []
    source = snapshot.source
    edits: list[dict[str, object]] = []
    updated = bytearray()
    cursor = 0
    labels: list[tuple[int, int]] = []
    for arg in arguments:
        name = facts.symbols[arg.parameter].name + ": "
        updated.extend(source[cursor:arg.start])
        labels.append((len(updated), arg.parameter))
        if len(updated) + len(name) + len(source) - arg.start > MAX_SOURCE_BYTES:
            return []
        updated.extend(name.encode("ascii"))
        edits.append({"range": lsp_range(snapshot, arg.start, arg.start), "newText": name})
        cursor = arg.start
    updated.extend(source[cursor:])
    candidate = replace(snapshot, text=updated.decode("utf-8"))
    checked = validate_inspection(candidate, inspector(candidate.source))
    if checked is None:
        return []
    if len(checked.occurrences) != len(facts.occurrences) + len(labels):
        raise InspectionError("Adding argument labels changed the resolved inventory")
    for offset, identity in labels:
        target = checked.occurrence_at(offset)
        if target is None or target.declaration or target.symbol != identity:
            raise InspectionError("Argument name did not resolve to its parameter")
    return [_action(snapshot, "Add argument names", KIND, edits)]


def spelling(snapshot: SourceSnapshot, selection: QueryRange) -> list[dict[str, object]]:
    cursor, end = (snapshot.lsp_position_to_byte(*point) for point in selection)
    source = snapshot.source
    try:
        span = repair_span(source, cursor)
    except HoldFastError:
        return []
    if span is None or end > span[1] or span[1] - span[0] < 3:
        return []
    first, last = span
    try:
        result = run_json_worker(source, "--suggest-name", str(cursor))
        if result == {"status": "unavailable"}:
            return []
        name = result.get("name")
        if (set(result) != {"status", "name", "span", "facts"} or result["status"] != "suggested"
                or result["span"] != [first, last] or not isinstance(name, str) or not valid_name(name)
                or not one_edit(source[first:last].decode("ascii"), name) or not isinstance(result["facts"], dict)):
            raise InspectionError("Spelling suggestion differs from the selected identifier")
        changed = source[:first] + name.encode("ascii") + source[last:]
        candidate = replace(snapshot, text=changed.decode("utf-8"))
        facts = validate_inspection(candidate, cast("dict[str, object]", result["facts"]))
        target = facts.occurrence_at(first) if facts is not None else None
        if target is None or target.declaration or target.start != first or target.end != first + len(name):
            return []
    except (ValueError, KeyError, TypeError) as error:
        raise InspectionError("Invalid source-bound spelling suggestion") from error
    return [_action(snapshot, f"Did you mean '{name}'?", FIX_KIND,
                    [{"range": lsp_range(snapshot, first, last), "newText": name}])]


def actions(snapshot: SourceSnapshot, selection: QueryRange) -> list[dict[str, object]]:
    selection_start, selection_end = (snapshot.lsp_position_to_byte(*point) for point in selection)
    source = snapshot.source
    try:
        result = run_json_worker(
            source, "--comparison-action", str(selection_start), str(selection_end),
            mismatch_message="Comparison preview differs from the selected source",
        )
        if result.pop("selection") != [selection_start, selection_end]:
            raise InspectionError("Comparison preview differs from the selected source")
        if result == {"edit": None}:
            return []
        if set(result) != {"producer", "edit"} or result["producer"] != producer_identity()["version"]:
            raise InspectionError("Stale comparison preview producer")
        edit = result["edit"]
        if not isinstance(edit, dict) or set(edit) != {"span", "replacement", "candidate_sha256"}:
            raise InspectionError("Invalid comparison preview edit")
        span, replacement = edit["span"], edit["replacement"]
        if (not isinstance(span, list) or len(span) != 2 or any(type(offset) is not int for offset in span)
                or not isinstance(replacement, str)):
            raise InspectionError("Invalid comparison preview span or text")
        begin, end = cast("list[int]", span)
        if not (0 <= begin < end <= len(source)
                and selection_start < end and begin < max(selection_end, selection_start + 1)):
            raise InspectionError("Comparison preview edit misses the requested range")
        updated = source[:begin] + replacement.encode("utf-8") + source[end:]
        if sha256_bytes(updated) != edit["candidate_sha256"]:
            raise InspectionError("Comparison preview differs from the checked candidate")
        location = {"start": snapshot.byte_to_lsp_position(begin), "end": snapshot.byte_to_lsp_position(end)}
    except (KeyError, ValueError, TypeError) as error:
        raise InspectionError("Invalid source-bound comparison action") from error
    return [_action(snapshot, "Simplify Boolean comparison (HOLDFAST103)", KIND,
                    [{"range": location, "newText": replacement}])]
