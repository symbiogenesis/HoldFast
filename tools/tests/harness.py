# SPDX-License-Identifier: Apache-2.0
"""Shared cases and assertions. Each test module exports cases() for the
[behavioral runner](../README.md#validation-profiles).
"""

from collections.abc import Callable, Generator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Literal
from unittest import TestCase

TOOLS = Path(__file__).resolve().parents[1]
raises = TestCase().assertRaises

type Lane = Literal["any", "host", "guest", "toolchain", "target"]


@contextmanager
def temporary_directory(*, prefix: str | None = None) -> Generator[Path]:
    """Yield a fresh test directory and remove it on exit."""
    with TemporaryDirectory(prefix=prefix) as directory:
        yield Path(directory)


@dataclass(frozen=True)
class Case:
    """A test passes by returning None or a short result note and fails by raising.
    Slow cases need --slow. Any runs on either OS, host on Windows, guest on Linux/WSL.
    Toolchain uses the pinned parser and proof tools. Target runs live simulator cases.
    Successful cases can share a final check that runs once per worker slice.
    """

    name: str
    fn: Callable[[], str | None]
    slow: bool = False
    lane: Lane = "any"
    final_check: Callable[[], None] | None = None


def ensure(cond: bool, msg: str) -> None:
    """Raise `AssertionError(msg)` if `cond` is false, even under `python -O`."""
    if not cond:
        raise AssertionError(msg)
