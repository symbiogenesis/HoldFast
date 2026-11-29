# SPDX-License-Identifier: Apache-2.0
"""Shared cases and assertions. Each test module exports cases() for the
[behavioral runner](../README.md#validation-profiles).
"""

from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Literal
from unittest import TestCase

TOOLS = Path(__file__).resolve().parents[1]
raises = TestCase().assertRaises

type Lane = Literal["any", "host", "guest", "toolchain"]


@dataclass(frozen=True)
class Case:
    """A test passes by returning None and fails by raising.
    Slow cases need --slow. Any runs on either OS, host on Windows, guest on Linux/WSL.
    The toolchain lane also needs the Sail opam switch on Linux.
    """

    name: str
    fn: Callable[[], None]
    slow: bool = False
    lane: Lane = "any"


def ensure(cond: bool, msg: str) -> None:
    """Raise `AssertionError(msg)` if `cond` is false, even under `python -O`."""
    if not cond:
        raise AssertionError(msg)
