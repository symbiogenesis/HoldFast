# SPDX-License-Identifier: Apache-2.0
"""Check the [rain gauge qualification](../../docs/language/application-profile.md#rain-gauge-application)."""

from tests.harness import Case, ensure
from toolchain import hosted_rain


def _bounded() -> None:
    lowered = hosted_rain.checked_source()
    ensure(hosted_rain.run_bounded(lowered) == "65536 inputs, 9 widths", "bounded ABI changed")


def cases() -> list[Case]:
    return [
        Case("rain gauge source, queue laws and bounded ABI", _bounded, lane="toolchain"),
    ]
