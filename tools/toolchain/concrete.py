# SPDX-License-Identifier: Apache-2.0
"""Project source-preserving pieces from the pure compiler's token stream."""

import re
from typing import cast

from toolchain import _tokens
from toolchain.ast import HoldFastError, byte_line_starts

MAX_CONCRETE_PARTS = 16_384
TOKEN_KINDS = frozenset({"keyword", "identifier", "decimal", "punctuation"})
TRIVIA_KINDS = frozenset({"whitespace", "line-comment", "documentation-comment"})
_LINE_COMMENT = re.compile(rb"//[^\r\n]*")


def parts(source: bytes) -> list[dict[str, object]]:
    """Partition successful pure source without normalizing spelling or trivia."""
    source.decode("utf-8")  # Preserve decoding errors before compiler diagnostics.
    # Only line comments can contain non-ASCII, so token columns count bytes on their own line.
    lines = byte_line_starts(source)
    result: list[dict[str, object]] = []

    def append(kind: str, first: int, last: int) -> None:
        if len(result) >= MAX_CONCRETE_PARTS:
            raise HoldFastError("limit", 1, 1, "concrete inspection exceeds piece limit")
        result.append({"kind": kind, "text": source[first:last].decode("utf-8"), "span": [first, last]})

    cursor = 0
    for token in _tokens(source):
        first = len(source) if token.kind == "eof" else lines[token.line - 1] + token.column - 1
        while cursor < first:
            last = cursor
            if source[cursor] in b" \t\r\n":
                while last < first and source[last] in b" \t\r\n":
                    last += 1
                kind = "whitespace"
            elif comment := _LINE_COMMENT.match(source, cursor, first):
                last = comment.end()
                kind = "documentation-comment" if source.startswith(b"///", cursor) else "line-comment"
            else:
                raise ValueError("pure token producer left uncovered nontrivia source")
            append(kind, cursor, last)
            cursor = last
        if token.kind == "eof":
            break
        last = first + len(token.text.encode("utf-8"))
        if cursor != first or source[first:last].decode("utf-8") != token.text:
            raise ValueError("pure token producer differs from source spelling")
        append({"name": "identifier", "symbol": "punctuation"}.get(token.kind, token.kind), first, last)
        cursor = last
    return result


def validate(source: bytes, value: object) -> list[dict[str, object]]:
    """Check bounded worker pieces and exact contiguous reconstruction before export."""
    if not isinstance(value, list) or len(value) > MAX_CONCRETE_PARTS:
        raise ValueError("invalid concrete inspection piece inventory")
    cursor = 0
    result: list[dict[str, object]] = []
    for item in value:
        if not isinstance(item, dict) or set(item) != {"kind", "text", "span"}:
            raise ValueError("invalid concrete inspection piece")
        piece = cast("dict[str, object]", item)
        kind, spelling, span = piece["kind"], piece["text"], piece["span"]
        if (not isinstance(kind, str) or kind not in TOKEN_KINDS | TRIVIA_KINDS
                or not isinstance(spelling, str) or not spelling
                or not isinstance(span, list) or len(span) != 2
                or any(type(offset) is not int for offset in span)):
            raise ValueError("invalid concrete inspection piece fields")
        first, last = cast("list[int]", span)
        if first != cursor or not first < last <= len(source) or spelling.encode("utf-8") != source[first:last]:
            raise ValueError("concrete inspection does not reconstruct source")
        if first and source[first - 1:first + 1] == b"\r\n":
            raise ValueError("concrete inspection splits CRLF")
        if kind == "whitespace" and any(character not in " \t\r\n" for character in spelling):
            raise ValueError("concrete whitespace contains nontrivia")
        if kind in {"line-comment", "documentation-comment"} and (
                not spelling.startswith("//") or "\r" in spelling or "\n" in spelling
                or (kind == "documentation-comment") != spelling.startswith("///")):
            raise ValueError("concrete comment kind differs from spelling")
        result.append(piece)
        cursor = last
    if cursor != len(source):
        raise ValueError("concrete inspection omits source")
    if result != parts(source):
        raise ValueError("concrete inspection differs from the bounded pure token producer")
    return result
