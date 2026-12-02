# SPDX-License-Identifier: Apache-2.0
"""Rewrite Markdown destinations while retaining the authored document."""

import re
from collections import defaultdict
from collections.abc import Callable, Iterator
from typing import cast

from markdown_it import MarkdownIt
from markdown_it.helpers import parseLinkDestination, parseLinkLabel
from markdown_it.rules_block import StateBlock, reference
from markdown_it.rules_inline import StateInline, image, link
from markdown_it.token import Token

_WHITESPACE = re.compile(r"[ \t\n]*")

type _Edit = tuple[int, int, str]


def _record_destination(md: MarkdownIt, token: Token, text: str, start: int, limit: int) -> None:
    span = _WHITESPACE.match(text, start, limit)
    if span is None:
        raise ValueError("invalid source range for a parsed Markdown destination")
    start = span.end()
    destination = parseLinkDestination(text, start, limit)
    if destination.ok:
        token.meta["site_destination"] = (start, destination.pos, md.normalizeLink(destination.str))


def _inline_destination(rule: Callable[[StateInline, bool], bool], image_rule: bool) -> Callable[[StateInline, bool], bool]:
    kind = "image" if image_rule else "link_open"

    def capture(state: StateInline, silent: bool) -> bool:
        start = state.pos
        first_token = len(state.tokens)
        result = rule(state, silent)
        if result and not silent:
            token = next(token for token in state.tokens[first_token:] if token.type == kind)
            if image_rule:
                token.meta["site_label_start"] = start + 2
            if "label" not in token.meta:
                label_end = parseLinkLabel(state, start + image_rule, not image_rule)
                _record_destination(state.md, token, state.src, label_end + 2, state.pos - 1)
        return result

    return capture


def _reference_destination(state: StateBlock, start_line: int, end_line: int, silent: bool) -> bool:
    result = reference(state, start_line, end_line, silent)
    if result and not silent:
        token = state.tokens[-1]
        token.content = "\n".join(
            state.src[state.bMarks[line] + state.tShift[line]:state.eMarks[line]]
            for line in range(start_line, state.line)
        )
        _record_destination(state.md, token, token.content, len(token.meta["label"]) + 3, len(token.content))
    return result


def _destinations(token: Token, offset: int = 0) -> Iterator[_Edit]:
    if "site_destination" in token.meta:
        start, end, url = cast("_Edit", token.meta["site_destination"])
        yield start + offset, end + offset, url
    child_offset = offset + token.meta.get("site_label_start", 0)
    for child in token.children or ():
        yield from _destinations(child, child_offset)


def _destination_edits(parser: MarkdownIt, token: Token, rewrite_url: Callable[[str], str]) -> dict[int, list[_Edit]]:
    edits: dict[int, list[_Edit]] = defaultdict(list)
    for start, end, old in sorted(_destinations(token)):
        new = rewrite_url(old)
        if new == old:
            continue
        new = parser.normalizeLink(new).replace("&", "&amp;")
        if token.content[start] == "<" or any(char in new for char in "()"):
            new = f"<{new}>"
        line = token.content.count("\n", 0, start)
        line_start = token.content.rfind("\n", 0, start) + 1
        edits[line].append((start - line_start, end - line_start, new))
    return edits


def _source_edits(source: str, column: int, inline: str, edits: list[_Edit], table: bool) -> tuple[int, list[_Edit]]:
    # A block map identifies the original lines. The inline parser sees their
    # content after list or quote prefixes and table pipe escapes are removed.
    start = len(inline) - len(inline.lstrip(" \t"))
    pattern = []
    for left, right, _ in edits:
        pattern.extend((re.escape(inline[start:left]), f"({re.escape(inline[left:right])})"))
        start = right
    pattern.append(re.escape(inline[start:]))
    expression = "".join(pattern)
    if table:
        expression = expression.replace(r"\|", r"\\?\|")
    match = re.compile(expression).search(source, column)
    if match is None:
        raise ValueError("could not locate parsed Markdown content in its source line")
    return match.end(), [(*match.span(index), new) for index, (_, _, new) in enumerate(edits, 1)]


def rewrite_markdown(markdown: str, rewrite_url: Callable[[str], str]) -> str:
    """Change parsed links and images without touching code, prose or formatting."""
    parser = MarkdownIt("commonmark", {"inline_definitions": True, "store_labels": True}).enable(["table", "strikethrough"])
    parser.inline.ruler.at("link", _inline_destination(link, False))
    parser.inline.ruler.at("image", _inline_destination(image, True))
    parser.block.ruler.at("reference", _reference_destination)
    segments = re.split(r"(\r\n?|\n)", markdown)
    lines = segments[::2]
    blocks = []
    table = False
    for token in parser.parse(markdown):
        table = token.type == "table_open" or (table and token.type != "table_close")
        if token.type in {"inline", "definition"} and token.map is not None:
            blocks.append((token.map[0], token.content, table, _destination_edits(parser, token, rewrite_url)))

    active_lines = {start + offset for start, _, _, edits in blocks for offset in edits}
    columns: dict[int, int] = defaultdict(int)
    changes: dict[int, list[_Edit]] = defaultdict(list)
    for start, content, table, edits in blocks:
        for offset, inline in enumerate(content.split("\n")):
            line = start + offset
            if line in active_lines:
                columns[line], found = _source_edits(lines[line], columns[line], inline, edits.get(offset, []), table)
                changes[line].extend(found)
    for line, edits in changes.items():
        for start, end, replacement in reversed(edits):
            lines[line] = lines[line][:start] + replacement + lines[line][end:]
    segments[::2] = lines
    return "".join(segments)
