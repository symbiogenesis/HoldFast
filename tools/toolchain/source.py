# SPDX-License-Identifier: Apache-2.0
"""Immutable diagnostic source identities and explicit source coordinate units."""

import json
from bisect import bisect_left, bisect_right
from dataclasses import dataclass, field
from functools import cached_property
from typing import TypeGuard

from toolchain.ast import MAX_SOURCE_BYTES, byte_line_starts
from toolchain.hashing import sha256_bytes

MAX_URI_BYTES = 4096


def valid_source_offset(offset: object, source: bytes) -> TypeGuard[int]:
    """Check a byte boundary in already validated UTF-8, treating CRLF as indivisible."""
    return (
        type(offset) is int and 0 <= offset <= len(source)
        and (offset == len(source) or source[offset] & 0xC0 != 0x80)
        and (offset == 0 or source[offset - 1:offset + 1] != b"\r\n")
    )


def _normalized(text: str) -> str:
    return text.replace("\r\n", "\n").replace("\r", "\n")


@dataclass(frozen=True, slots=True)
class _EncodedColumns:
    """Non-ASCII boundaries indexed by zero-based code point, including the line end."""

    utf8: tuple[int, ...]
    utf16: tuple[int, ...]

    @classmethod
    def build(cls, text: str) -> _EncodedColumns:
        utf8, utf16 = [0], [0]
        for character in text:
            utf8.append(utf8[-1] + len(character.encode("utf-8")))
            utf16.append(utf16[-1] + (2 if ord(character) > 0xFFFF else 1))
        return cls(tuple(utf8), tuple(utf16))


@dataclass(frozen=True, slots=True)
class SourceIndex:
    """Index exact UTF-8 bytes once for compiler sites and UTF-16 clients.

    Columns count Unicode code points for compiler sites, and code units for
    UTF-16. CRLF forms one indivisible line break. No file or session identity
    is needed for these conversions.
    """

    source: bytes
    _starts: tuple[int, ...] = field(init=False, repr=False, compare=False)
    # On ASCII lines the byte, code point and UTF-16 columns coincide. Only the length matters.
    _columns: tuple[int | _EncodedColumns, ...] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        if not isinstance(self.source, bytes):
            raise TypeError("source index requires immutable bytes")
        lines = _normalized(self.source.decode("utf-8")).split("\n")
        object.__setattr__(self, "_starts", byte_line_starts(self.source))
        columns = tuple(len(line) if line.isascii() else _EncodedColumns.build(line) for line in lines)
        object.__setattr__(self, "_columns", columns)

    @property
    def physical_line_count(self) -> int:
        """Count authored lines, excluding an empty final cursor line after a terminator."""
        return len(self._starts) - int(self._starts[-1] == len(self.source))

    def line_col(self, offset: int) -> tuple[int, int]:
        """Convert a byte boundary to a one-based line and code-point column."""
        if not valid_source_offset(offset, self.source):
            raise ValueError("invalid UTF-8 source boundary")
        line = bisect_right(self._starts, offset) - 1
        columns = self._columns[line]
        column = offset - self._starts[line]
        if isinstance(columns, _EncodedColumns):
            column = bisect_left(columns.utf8, column)
        return line + 1, column + 1

    def byte_offset(self, line: int, column: int) -> int:
        """Convert a one-based compiler site to an exact byte boundary."""
        if (type(line) is not int or not 1 <= line <= len(self._starts)
                or type(column) is not int or column < 1):
            raise ValueError("producer diagnostic outside source")
        columns = self._columns[line - 1]
        if isinstance(columns, int):
            if column <= columns + 1:
                return self._starts[line - 1] + column - 1
        elif column <= len(columns.utf8):
            return self._starts[line - 1] + columns.utf8[column - 1]
        raise ValueError("producer diagnostic outside source")

    def byte_to_utf16_position(self, offset: int) -> tuple[int, int]:
        """Convert a byte boundary to a zero-based line and UTF-16 character."""
        line, column = self.line_col(offset)
        columns = self._columns[line - 1]
        return line - 1, column - 1 if isinstance(columns, int) else columns.utf16[column - 1]

    def utf16_position_to_byte(self, line: int, character: int, *, clamp: bool = False) -> int:
        """Convert a zero-based UTF-16 position, optionally clamping past line end."""
        if (type(line) is not int or not 0 <= line < len(self._starts)
                or type(character) is not int or character < 0):
            raise ValueError("invalid UTF-16 source position")
        columns = self._columns[line]
        if isinstance(columns, int):
            if not clamp and character > columns:
                raise ValueError("invalid UTF-16 source boundary")
            return self._starts[line] + min(character, columns)
        if clamp:
            character = min(character, columns.utf16[-1])
        column = bisect_left(columns.utf16, character)
        if column == len(columns.utf16) or columns.utf16[column] != character:
            raise ValueError("invalid UTF-16 source boundary")
        return self._starts[line] + columns.utf8[column]


@dataclass(frozen=True)
class SourceSnapshot:
    uri: str
    version: int
    text: str
    generation: int

    def __post_init__(self) -> None:
        if not self.uri or len(self.uri.encode("utf-8")) > MAX_URI_BYTES:
            raise ValueError("document URI is empty or exceeds limit")
        if len(self.source) > MAX_SOURCE_BYTES:
            raise ValueError("document exceeds pure prototype source limit")
        if (type(self.version) is not int or not -(2 ** 31) <= self.version < 2 ** 31
                or type(self.generation) is not int or self.generation < 1):
            raise ValueError("invalid document version or generation")

    @cached_property
    def source(self) -> bytes:
        return self.text.encode("utf-8")

    @cached_property
    def source_sha256(self) -> str:
        """Bind the exact UTF-8 bytes independently of the editor session."""
        return sha256_bytes(self.source)

    @cached_property
    def identity(self) -> str:
        fields = [self.uri, self.version, self.generation, self.text]
        return sha256_bytes(json.dumps(fields, ensure_ascii=False).encode("utf-8"))

    @cached_property
    def index(self) -> SourceIndex:
        return SourceIndex(self.source)

    def byte_to_lsp_position(self, offset: int) -> dict[str, int]:
        """Convert a UTF-8 boundary to LSP UTF-16, never an interior byte/CRLF."""
        line, character = self.index.byte_to_utf16_position(offset)
        return {"line": line, "character": character}

    def lsp_position_to_byte(self, line: int, character: int) -> int:
        """Convert an LSP UTF-16 position to UTF-8, clamping past line end."""
        if any(type(value) is not int or not 0 <= value < 2 ** 31
               for value in (line, character)):
            raise ValueError("source position requires unsigned 31-bit coordinates")
        return self.index.utf16_position_to_byte(line, character, clamp=True)

    def diagnostic_position(self, line: int, column: int) -> dict[str, int]:
        """Convert a one-based compiler site in code points to an LSP UTF-16 position."""
        return self.byte_to_lsp_position(self.index.byte_offset(line, column))
