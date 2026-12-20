# SPDX-License-Identifier: Apache-2.0
"""Bounded length-framed UTF-8 JSON; message semantics belong to each protocol."""

import json
from typing import Protocol, cast

from toolchain.jsonutil import exceeds_nesting, finite_float, unique_object

MAX_HEADER_BYTES = 8192
MAX_BODY_BYTES = 1_048_576
MAX_JSON_DEPTH = 64


class FrameError(ValueError):
    """The stream cannot safely continue at another frame boundary."""


class MessageError(ValueError):
    """Valid JSON that cannot represent one message object."""


class ByteReader(Protocol):
    def read(self, size: int = ..., /) -> bytes: ...
    def readline(self, size: int = ..., /) -> bytes: ...


def _complete_header_line(stream: ByteReader, first: bytes, limit: int) -> bytes:
    """Complete a bounded header line when the reader can return fragments."""
    fragments = bytearray(first)
    readline = stream.readline
    remaining = limit - len(first)
    while remaining > 0:
        chunk = readline(remaining)
        if not chunk:
            break
        fragments += chunk
        if chunk.endswith(b"\n"):
            break
        remaining -= len(chunk)
    return bytes(fragments)


def read_frame(stream: ByteReader, *, fragmented_headers: bool = False, protocol_prefix: str = "") -> bytes | None:
    headers: dict[str, str] = {}
    total = 0
    while True:
        line = stream.readline(MAX_HEADER_BYTES + 1 - total)
        if not line and total == 0:
            return None
        total += len(line)
        if total > MAX_HEADER_BYTES or not line.endswith(b"\r\n"):
            if fragmented_headers and line and not line.endswith(b"\n"):
                previous = total - len(line)
                line = _complete_header_line(stream, line, MAX_HEADER_BYTES + 1 - previous)
                total = previous + len(line)
            if total > MAX_HEADER_BYTES or not line.endswith(b"\r\n"):
                raise FrameError(f"truncated or oversized {protocol_prefix}frame header")
        if line == b"\r\n":
            break
        try:
            name, separator, value = line[:-2].decode("ascii").partition(":")
        except UnicodeError as error:
            raise FrameError(f"non-ASCII {protocol_prefix}frame header") from error
        name, value = name.lower(), value.strip()
        if not separator or not name or name in headers:
            raise FrameError(f"malformed or duplicate {protocol_prefix}frame header")
        headers[name] = value
    length = headers.get("content-length", "")
    if not length.isascii() or not length.isdecimal() or len(length) > 8:
        raise FrameError("one decimal Content-Length is required")
    remaining = int(length)
    if remaining > MAX_BODY_BYTES:
        raise FrameError(f"{protocol_prefix}frame body exceeds limit")
    content_type = headers.get("content-type", "").lower().replace(" ", "")
    if "charset=" in content_type and content_type.split("charset=", 1)[1] not in {"utf-8", "utf8"}:
        raise FrameError(f"only UTF-8 {protocol_prefix}content is supported")
    if not remaining:
        return b""
    chunk = stream.read(remaining)
    if len(chunk) == remaining:
        return chunk
    chunks: list[bytes] = []
    while chunk:
        chunks.append(chunk)
        remaining -= len(chunk)
        if not remaining:
            return b"".join(chunks)
        chunk = stream.read(remaining)
    raise FrameError(f"truncated {protocol_prefix}frame body")


def _reject_constant(value: str) -> object:
    raise ValueError(f"non-finite JSON value: {value}")


def decode_message(raw: bytes) -> dict[str, object]:
    return decode_object(raw, max_bytes=MAX_BODY_BYTES)


def decode_object(raw: bytes, *, max_bytes: int) -> dict[str, object]:
    if len(raw) > max_bytes:
        raise FrameError("frame body exceeds limit")
    if exceeds_nesting(raw, MAX_JSON_DEPTH):
        raise FrameError("JSON nesting exceeds limit")

    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                       parse_float=finite_float, parse_constant=_reject_constant)
    if not isinstance(value, dict):
        raise MessageError("one JSON object is required")
    return cast("dict[str, object]", value)


def encode_body(message: dict[str, object]) -> bytes:
    raw = json.dumps(message, ensure_ascii=False, allow_nan=False,
                     separators=(",", ":")).encode("utf-8")
    if len(raw) > MAX_BODY_BYTES:
        raise FrameError("reply exceeds limit")
    return raw


def encode_message(message: dict[str, object]) -> bytes:
    raw = encode_body(message)
    return f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw
