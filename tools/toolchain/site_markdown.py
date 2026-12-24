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

type _LinkEdit = tuple[int, int, str]


def _record_destination(parser: MarkdownIt, token: Token, text: str, start: int, limit: int) -> None:
    whitespace = _WHITESPACE.match(text, start, limit)
    if whitespace is None:
        raise ValueError("invalid source range for a parsed Markdown destination")
    start = whitespace.end()
    destination = parseLinkDestination(text, start, limit)
    if destination.ok:
        token.meta["site_destination"] = (start, destination.pos, parser.normalizeLink(destination.str))


def _capture_inline_destination(
    rule: Callable[[StateInline, bool], bool], *, is_image: bool,
) -> Callable[[StateInline, bool], bool]:
    token_type = "image" if is_image else "link_open"

    def capture(state: StateInline, silent: bool) -> bool:
        start = state.pos
        first_token_index = len(state.tokens)
        matched = rule(state, silent)
        if matched and not silent:
            token = next(token for token in state.tokens[first_token_index:] if token.type == token_type)
            if is_image:
                token.meta["site_label_start"] = start + 2
            if "label" not in token.meta:
                label_end = parseLinkLabel(state, start + is_image, not is_image)
                _record_destination(state.md, token, state.src, label_end + 2, state.pos - 1)
        return matched

    return capture


def _capture_reference_destination(state: StateBlock, start_line: int, end_line: int, silent: bool) -> bool:
    matched = reference(state, start_line, end_line, silent)
    if matched and not silent:
        token = state.tokens[-1]
        token.content = "\n".join(
            state.src[state.bMarks[line] + state.tShift[line]:state.eMarks[line]]
            for line in range(start_line, state.line)
        )
        _record_destination(state.md, token, token.content, len(token.meta["label"]) + 3, len(token.content))
    return matched


def _iter_destinations(token: Token, offset: int = 0) -> Iterator[_LinkEdit]:
    if "site_destination" in token.meta:
        start, end, url = cast("_LinkEdit", token.meta["site_destination"])
        yield start + offset, end + offset, url
    child_offset = offset + token.meta.get("site_label_start", 0)
    for child in token.children or ():
        yield from _iter_destinations(child, child_offset)


def _link_edits_by_line(parser: MarkdownIt, token: Token, rewrite_url: Callable[[str], str]) -> dict[int, list[_LinkEdit]]:
    edits_by_line: dict[int, list[_LinkEdit]] = defaultdict(list)
    for start, end, original_url in sorted(_iter_destinations(token)):
        replacement = rewrite_url(original_url)
        if replacement == original_url:
            continue
        replacement = parser.normalizeLink(replacement).replace("&", "&amp;")
        if token.content[start] == "<" or any(char in replacement for char in "()"):
            replacement = f"<{replacement}>"
        line = token.content.count("\n", 0, start)
        line_start = token.content.rfind("\n", 0, start) + 1
        edits_by_line[line].append((start - line_start, end - line_start, replacement))
    return edits_by_line


def _map_edits_to_source(
    source_line: str, search_start: int, inline_text: str, edits: list[_LinkEdit], in_table: bool,
) -> tuple[int, list[_LinkEdit]]:
    # A block map identifies the original lines. The inline parser sees their
    # content after list or quote prefixes and table pipe escapes are removed.
    start = len(inline_text) - len(inline_text.lstrip(" \t"))
    pattern_parts = []
    for link_start, link_end, _ in edits:
        pattern_parts.extend((re.escape(inline_text[start:link_start]), f"({re.escape(inline_text[link_start:link_end])})"))
        start = link_end
    pattern_parts.append(re.escape(inline_text[start:]))
    expression = "".join(pattern_parts)
    if in_table:
        expression = expression.replace(r"\|", r"\\?\|")
    match = re.compile(expression).search(source_line, search_start)
    if match is None:
        raise ValueError("could not locate parsed Markdown content in its source line")
    return match.end(), [(*match.span(index), replacement) for index, (_, _, replacement) in enumerate(edits, 1)]


def rewrite_markdown(markdown: str, rewrite_url: Callable[[str], str]) -> str:
    """Change parsed links and images without touching code, prose or formatting."""
    parser = MarkdownIt("commonmark", {"inline_definitions": True, "store_labels": True}).enable(["table", "strikethrough"])
    parser.inline.ruler.at("link", _capture_inline_destination(link, is_image=False))
    parser.inline.ruler.at("image", _capture_inline_destination(image, is_image=True))
    parser.block.ruler.at("reference", _capture_reference_destination)
    segments = re.split(r"(\r\n?|\n)", markdown)
    lines = segments[::2]
    inline_blocks = []
    in_table = False
    for token in parser.parse(markdown):
        in_table = token.type == "table_open" or (in_table and token.type != "table_close")
        if token.type in {"inline", "definition"} and token.map is not None:
            inline_blocks.append((token.map[0], token.content, in_table, _link_edits_by_line(parser, token, rewrite_url)))

    lines_to_edit = {start + offset for start, _, _, edits in inline_blocks for offset in edits}
    search_columns: dict[int, int] = defaultdict(int)
    source_edits: dict[int, list[_LinkEdit]] = defaultdict(list)
    for start, content, in_table, edits in inline_blocks:
        for offset, inline in enumerate(content.split("\n")):
            line = start + offset
            if line in lines_to_edit:
                search_columns[line], mapped_edits = _map_edits_to_source(
                    lines[line], search_columns[line], inline, edits.get(offset, []), in_table
                )
                source_edits[line].extend(mapped_edits)
    for line, edits in source_edits.items():
        for start, end, replacement in reversed(edits):
            lines[line] = lines[line][:start] + replacement + lines[line][end:]
    segments[::2] = lines
    return "".join(segments)
