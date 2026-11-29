# SPDX-License-Identifier: Apache-2.0
"""Collect verdicts in memory for inspection before printing.
Each rule prints ok <rule>: ... or FAIL <rule>: <count> <label>. Findings indent seven spaces.
"""

from collections.abc import Iterable


class Reporter:
    """Collects a run's output and counts its findings."""

    def __init__(self) -> None:
        self.findings = 0
        self.out: list[str] = []

    def line(self, text: str = "") -> None:
        self.out.append(text)

    def extend(self, other: Reporter) -> None:
        self.findings += other.findings
        self.out.extend(other.out)

    def report(self, rule: str, label: str, items: Iterable[object],
               ok: str = "", pad: str = "", count: int | None = None) -> None:
        """Record a rule verdict, skipping falsy items. Override len(found) with count for grouped
        findings such as the [type gate](cli/typecheck.py)'s capped samples.
        """
        found = [str(i) for i in items if i]
        if found:
            total = len(found) if count is None else count
            self.findings += total
            self.out.append(f"{pad}FAIL {rule}: {total} {label}")
            self.out.extend(f"{pad}       {f}" for f in found)
        else:
            self.out.append(f"{pad}ok {rule}: {ok or label}")
