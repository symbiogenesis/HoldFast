# SPDX-License-Identifier: Apache-2.0
"""Collect verdicts in memory for inspection before printing.
Each rule prints ok <rule>: ... or FAIL <rule>: <count> <label>. Findings indent seven spaces.
"""

from collections.abc import Iterable


class Reporter:
    """Collects a run's output and counts its findings."""

    def __init__(self) -> None:
        self.findings = 0
        self.lines: list[str] = []

    def line(self, text: str = "") -> None:
        self.lines.append(text)

    def extend(self, other: Reporter) -> None:
        self.findings += other.findings
        self.lines.extend(other.lines)

    def report(self, rule: str, label: str, items: Iterable[object],
               success_message: str = "", indent: str = "", count: int | None = None) -> None:
        """Record a rule verdict, skipping falsy items. Override len(messages) with count for grouped
        findings such as the [type gate](cli/typecheck.py)'s capped samples.
        """
        messages = [str(item) for item in items if item]
        if messages:
            total = len(messages) if count is None else count
            self.findings += total
            self.lines.append(f"{indent}FAIL {rule}: {total} {label}")
            self.lines.extend(f"{indent}       {finding}" for finding in messages)
        else:
            self.lines.append(f"{indent}ok {rule}: {success_message or label}")
