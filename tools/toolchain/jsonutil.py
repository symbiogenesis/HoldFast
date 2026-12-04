# SPDX-License-Identifier: Apache-2.0
"""Shared JSON encoding and decoder checks for the toolchain."""

import json
import math
import re
from collections.abc import Callable

from toolchain.hashing import sha256_bytes

_NESTING_RE = re.compile(
    rb'(?:[^"\[\]{}]++|"[^"\\]*+(?:\\.[^"\\]*+)*+")*+'
    rb'(?:(?P<opening>[\[{]+)|(?P<closing>[\]}]+)|(?P<unclosed>")|\Z)'
)


def canonical_bytes(value: object) -> bytes:
    """Encode compact, sorted ASCII JSON for byte bounds and content bindings."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False).encode("ascii")


def json_digest(value: object) -> str:
    return sha256_bytes(canonical_bytes(value))


def unique_object[T](pairs: list[tuple[str, T]], *,
                     duplicate_error: Callable[[str], Exception] | None = None) -> dict[str, T]:
    """Keep member order and reject repeats, with the caller's diagnostic if supplied."""
    result: dict[str, T] = {}
    for key, value in pairs:
        if key in result:
            if duplicate_error is not None:
                raise duplicate_error(key)
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def finite_float(value: str) -> float:
    """Reject finite JSON spellings that overflow the host float representation."""
    parsed = float(value)
    if not math.isfinite(parsed):
        raise ValueError(f"JSON number exceeds finite precision: {value}")
    return parsed


def exceeds_nesting(raw: bytes, limit: int) -> bool:
    """Check container depth before decoding. The JSON decoder validates syntax."""
    if raw.count(b"[") + raw.count(b"{") <= limit:
        return False
    depth = 0
    # Scan past complete strings and other nonstructural bytes, then count delimiter runs.
    # The end marker consumes the trailing nonstructural bytes in one match.
    for match in _NESTING_RE.finditer(raw):
        marker = match.lastgroup
        if marker == "opening":
            depth += match.end(marker) - match.start(marker)
            if depth > limit:
                return True
        elif marker == "closing":
            depth -= match.end(marker) - match.start(marker)
        elif marker == "unclosed":
            break
    return False
