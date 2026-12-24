# SPDX-License-Identifier: Apache-2.0
"""Remove layout indentation from the published Playground and article HTML."""

import re
from html.parser import HTMLParser
from typing import override

_WHITESPACE_SENSITIVE_TAGS = {"pre", "textarea", "script", "style", "code", "svg", "math", "template"}
_LINE_INDENTATION = re.compile(r"(?<=\n)[ \t]+")


class _LayoutIndentationStripper(HTMLParser):
    def __init__(self, source: str) -> None:
        super().__init__(convert_charrefs=False)
        self.source = source
        self.line_starts = [0, *(match.end() for match in re.finditer("\n", source))]
        self.open_literal_tags: list[str] = []
        self.output_parts: list[str] = []
        self.copied_until = 0

    @override
    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag in _WHITESPACE_SENSITIVE_TAGS:
            self.open_literal_tags.append(tag)

    @override
    def handle_endtag(self, tag: str) -> None:
        if self.open_literal_tags and self.open_literal_tags[-1] == tag:
            self.open_literal_tags.pop()

    @override
    def handle_data(self, data: str) -> None:
        if self.open_literal_tags or "\n" not in data or data.strip(" \t\r\n"):
            return
        unindented = _LINE_INDENTATION.sub("", data)
        if unindented == data:
            return
        line, column = self.getpos()
        start = self.line_starts[line - 1] + column
        self.output_parts.extend((self.source[self.copied_until:start], unindented))
        self.copied_until = start + len(data)


def minify_html(data: bytes) -> bytes:
    """Strip indentation in whitespace-only text nodes, retaining inline separators and line breaks."""
    source = data.decode("utf-8")
    parser = _LayoutIndentationStripper(source)
    parser.feed(source)
    parser.close()
    parser.output_parts.append(source[parser.copied_until:])
    return "".join(parser.output_parts).encode("utf-8")
