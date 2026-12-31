# SPDX-License-Identifier: Apache-2.0
"""Bounded single-expression repair using the existing pure parser and resolver."""

from typing import cast

from toolchain import inspect_source
from toolchain.ast import HoldFastError, byte_line_starts, source_text
from toolchain.concrete import parts


def repair_span(source: bytes, cursor: int) -> tuple[int, int] | None:
    """Select one whole identifier or an empty insertion boundary, never trivia text."""
    source_text(source)
    if type(cursor) is not int or not 0 <= cursor <= len(source):
        raise ValueError("completion cursor is outside the source")
    prefix = source[:cursor].decode("utf-8")
    if prefix.endswith("\r") and source[cursor:cursor + 1] == b"\n":
        raise ValueError("completion cursor splits CRLF")
    pieces = parts(source)
    for piece in pieces:
        first, last = cast("list[int]", piece["span"])
        if piece["kind"] == "identifier" and first <= cursor <= last:
            return first, last
        if piece["kind"] in {"line-comment", "documentation-comment"} and first <= cursor <= last:
            return None
        if first < cursor < last and piece["kind"] != "whitespace":
            return None
    return cursor, cursor


def recover(source: bytes, cursor: int) -> dict[str, object]:
    """Check at most two literal repairs; ambiguous or unrepaired input supplies no facts."""
    unavailable: dict[str, object] = {"status": "unavailable"}
    try:
        span = repair_span(source, cursor)
    except HoldFastError:
        return unavailable
    if span is None:
        return unavailable
    first, last = span
    repairs: list[dict[str, object]] = []
    for literal in ("0", "false"):
        repaired = source[:first] + literal.encode("ascii") + source[last:]
        try:
            facts = inspect_source(repaired, completion_options=True)
        except HoldFastError:
            continue
        line = repaired[:first].decode("utf-8").replace("\r\n", "\n").replace("\r", "\n").split("\n")
        contexts = cast("list[dict[str, object]]", facts["literal_completions"])
        if any(item["line"] == len(line) and item["column"] == len(line[-1]) + 1
               and item["spelling"] == literal for item in contexts):
            repairs.append({"literal": literal, "facts": facts})
    if len(repairs) != 1:
        return unavailable
    return {"status": "recovered", "span": [first, last], **repairs[0]}


def one_edit(left: str, right: str) -> bool:
    """Allow one insertion, deletion, substitution or adjacent transposition."""
    if left == right or abs(len(left) - len(right)) > 1:
        return False
    if len(left) > len(right):
        left, right = right, left
    for i, char in enumerate(left):
        if char != right[i]:
            if len(left) != len(right):
                return left[i:] == right[i + 1:]
            return (left[i + 1:] == right[i + 1:]
                    or (left[i:i + 2] == right[i:i + 2][::-1] and left[i + 2:] == right[i + 2:]))
    return True


def suggest_name(source: bytes, cursor: int) -> dict[str, object]:
    """Check a bounded neighborhood of the unresolved identifier in the complete module."""
    unavailable: dict[str, object] = {"status": "unavailable"}
    try:
        span = repair_span(source, cursor)
    except HoldFastError:
        return unavailable
    if span is None or span[1] - span[0] < 3:
        return unavailable
    first, last = span
    try:
        inspect_source(source)
    except HoldFastError as error:
        if error.kind != "name" or byte_line_starts(source)[error.line - 1] + error.column - 1 != first:
            return unavailable
    else:
        return unavailable
    word = source[first:last].decode("ascii")
    neighbors = {cast("str", token["text"]) for token in parts(source)
                 if token["kind"] == "identifier" and one_edit(word, cast("str", token["text"]))}
    if len(neighbors) > 8:
        return unavailable
    result: dict[str, object] | None = None
    for name in sorted(neighbors):
        try:
            facts = inspect_source(source[:first] + name.encode("ascii") + source[last:])
        except HoldFastError as error:
            if error.kind == "limit":
                return unavailable
            continue
        if result is not None:
            return unavailable
        result = {"status": "suggested", "name": name, "span": [first, last], "facts": facts}
    return unavailable if result is None else result
