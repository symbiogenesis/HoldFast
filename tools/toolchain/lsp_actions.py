# SPDX-License-Identifier: Apache-2.0
"""Project the pure compiler's checked Boolean comparison edit into an LSP action."""

from typing import cast

from toolchain.compiler_worker import run_json_worker
from toolchain.hashing import sha256_bytes
from toolchain.inspection import producer_identity
from toolchain.lsp_services import InspectionError, QueryRange
from toolchain.source import SourceSnapshot

METHOD = "textDocument/codeAction"
KIND = "refactor.rewrite"


def supports(kinds: object, action: str = KIND) -> bool:
    if not isinstance(kinds, list) or not all(isinstance(kind, str) for kind in kinds):
        raise ValueError("expected a list of code action kinds")
    return any(not kind or kind == action or action.startswith(kind + ".") for kind in kinds)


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
    return [{"title": "Simplify Boolean comparison (HOLDFAST103)", "kind": KIND,
             "edit": {"documentChanges": [{"textDocument": {"uri": snapshot.uri, "version": snapshot.version},
                                           "edits": [{"range": location, "newText": replacement}]}]}}]
