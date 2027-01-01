# SPDX-License-Identifier: Apache-2.0
"""Cross-check compiler and editor positions against authored byte boundaries."""

import hashlib

from tests.harness import Case, ensure, raises
from toolchain.source import SourceIndex, SourceSnapshot


def _source_digest() -> None:
    snapshot = SourceSnapshot("memory:index", 1, "aé😀\r\n", 1)
    digest = snapshot.source_sha256
    ensure(digest is snapshot.source_sha256 and digest == hashlib.sha256(snapshot.text.encode()).hexdigest(),
           "snapshot did not retain the full digest of its exact UTF-8 bytes")
    reopened = SourceSnapshot("memory:copy", 2, snapshot.text, 3)
    ensure(reopened.source_sha256 == digest and reopened.identity != snapshot.identity,
           "source digest and editor identity must bind different inputs")
    edited = SourceSnapshot(snapshot.uri, 2, "aé😀\n", 2)
    ensure(edited.source_sha256 != digest, "source digest ignored a line ending change")


def _coordinates() -> None:
    text = "aé😀\r\n\rA\u0301\u2028\n"
    source = text.encode("utf-8")
    snapshot = SourceSnapshot("memory:index", 1, text, 1)
    index = snapshot.index
    ensure(index is snapshot.index and index == SourceIndex(source), "snapshot lost its byte index")
    # Byte offset, one-based compiler line and column, zero-based UTF-16 character.
    expected = ((0, 1, 1, 0), (1, 1, 2, 1), (3, 1, 3, 2), (7, 1, 4, 4),
                (9, 2, 1, 0), (10, 3, 1, 0), (11, 3, 2, 1), (13, 3, 3, 2),
                (16, 3, 4, 3), (17, 4, 1, 0))
    for offset, line, column, character in expected:
        ensure(index.line_col(offset) == (line, column), f"wrong compiler site at {offset}")
        ensure(index.byte_offset(line, column) == offset, f"lost compiler boundary at {offset}")
        ensure(index.byte_to_utf16_position(offset) == (line - 1, character), f"wrong UTF-16 site at {offset}")
        ensure(index.utf16_position_to_byte(line - 1, character) == offset, f"lost UTF-16 boundary at {offset}")
        ensure(snapshot.diagnostic_position(line, column) == {"line": line - 1, "character": character},
               f"wrong diagnostic projection at {offset}")
    for offset in set(range(len(source))) - {row[0] for row in expected}:
        with raises(ValueError):
            index.line_col(offset)
    ensure(SourceIndex(b"").byte_offset(1, 1) == 0, "empty input lost its only boundary")


def _refusals() -> None:
    with raises(UnicodeDecodeError):
        SourceIndex(b"\x80")
    snapshot = SourceSnapshot("memory:index", 1, "😀\r\nabc", 1)
    index = snapshot.index
    for offset in (-1, True, 5, 10):
        with raises(ValueError):
            index.byte_to_utf16_position(offset)
    for site in ((0, 1), (3, 1), (1, 0), (1, 3), (True, 1), (1, True)):
        with raises(ValueError):
            index.byte_offset(*site)
    for position in ((-1, 0), (0, -1), (0, 1), (2, 0), (True, 0), (0, True)):
        with raises(ValueError):
            index.utf16_position_to_byte(*position, clamp=True)
    with raises(ValueError):
        index.utf16_position_to_byte(0, 3)
    ensure(snapshot.lsp_position_to_byte(0, 3) == 4, "LSP did not clamp to the boundary before CRLF")
    with raises(ValueError):
        index.byte_offset(2, 5)
    with raises(ValueError):
        index.utf16_position_to_byte(1, 4)
    ensure(index.byte_offset(2, 4) == index.utf16_position_to_byte(1, 4, clamp=True) == 9,
           "ASCII columns after a supplementary character and CRLF lost the exact line end")


def cases() -> list[Case]:
    return [Case("source-snapshot-retains-exact-byte-digest", _source_digest),
            Case("source-index-compiler-and-editor-boundaries", _coordinates),
            Case("source-index-invalid-positions-and-clamping", _refusals)]
