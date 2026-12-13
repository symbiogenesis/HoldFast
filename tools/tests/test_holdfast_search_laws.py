# SPDX-License-Identifier: Apache-2.0
"""Kernel replay for the bounded lower bound search and its failure cases."""

from tests.harness import TOOLS, Case
from toolchain import rocq_cache

_THEOREMS = (
    "split_range", "extend_point", "frame", "monotone", "midpoint_safe",
    "advance_preserves", "retreat_preserves", "search_correct", "lower_bound",
    "authored_cut", "first_equal", "miss", "overflow_control", "off_by_one_control", "stalled_control",
)


def _search_laws() -> None:
    source = (TOOLS / "rocq" / "lower_bound.v").read_text(encoding="utf-8")
    audit = "\n".join(f"Print Assumptions LowerBound.{name}." for name in _THEOREMS)
    rocq_cache.replay_gallina("SearchLaws", source, audit, expected_reports=len(_THEOREMS))


def cases() -> list[Case]:
    return [Case("bounded search range laws and failure controls", _search_laws, lane="toolchain")]
