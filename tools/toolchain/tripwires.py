# SPDX-License-Identifier: Apache-2.0
"""Enforce two-phase soundness bug containment (Phase 0 tripwire -> Phase 1 cleanup)."""

from __future__ import annotations

import datetime
import re
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

BUG_ID_RE = re.compile(r"^(?:ELAB|LOAN|LOWER|MINICIC|ROCQ|RT)-[A-Z][A-Z0-9_]*-[0-9a-f]{8,12}$")
_MARKER_RE = re.compile(r"PHASE0_TRIPWIRE(?::([A-Za-z0-9_-]+))?")


@dataclass(frozen=True)
class Tripwire:
    """One active Phase-0 fail-closed soundness containment guard."""

    bug_id: str
    subsystem: str
    opened: str
    owner: str
    rationale: str
    regression_test: str
    tracking_ref: str


# Active Phase-0 containment guards (must be empty when all soundness issues have Phase-1 fixes).
ACTIVE_TRIPWIRES: tuple[Tripwire, ...] = (
    Tripwire(
        bug_id="ELAB-CALL_STATE-45a26964",
        subsystem="Expression elaboration",
        opened="2026-12-22",
        owner="holdfast-team",
        rationale="Later operands can see stale storage and conditional writes can escape a skipped path.",
        regression_test="tools/tests/test_holdfast_value_order.py::_later_read",
        tracking_ref="docs/language/core-design.md",
    ),
)


def _default_scan_roots(root: Path) -> tuple[Path, ...]:
    return tuple(p for p in (root / "tools" / "toolchain", root / "tools" / "rocq") if p.is_dir())


def _iter_source_files(scan_roots: Sequence[Path]) -> list[Path]:
    files: list[Path] = []
    self_path = Path(__file__).resolve()
    for base in scan_roots:
        if not base.is_dir():
            continue
        files.extend(
            candidate
            for candidate in sorted(base.rglob("*"))
            if candidate.is_file() and candidate.suffix in {".py", ".v"} and candidate.resolve() != self_path
        )
    return files


def _validate_regression_test(root: Path, tripwire: Tripwire) -> list[str]:
    findings: list[str] = []
    rel_part, _, fn_part = tripwire.regression_test.partition("::")
    if not rel_part or Path(rel_part).is_absolute() or ".." in Path(rel_part).parts:
        return [f"{tripwire.bug_id}: invalid regression_test path {tripwire.regression_test!r}"]
    test_path = (root / rel_part).resolve()
    if not test_path.is_relative_to(root.resolve()) or not test_path.is_file():
        return [f"{tripwire.bug_id}: missing regression_test file {rel_part}"]
    text = test_path.read_text(encoding="utf-8")
    tag = f"[PHASE0_TRIPWIRE:{tripwire.bug_id}]"
    active_lines = [
        line for line in text.splitlines()
        if tag in line and not line.lstrip().startswith("#")
    ]
    if not active_lines:
        findings.append(f"{tripwire.bug_id}: regression_test {rel_part} lacks active assertion for {tag}")
    if fn_part and f"def {fn_part}" not in text:
        findings.append(f"{tripwire.bug_id}: regression_test {rel_part} missing function {fn_part!r}")
    if "@unittest.skip" in text or "skip=True" in text:
        findings.append(f"{tripwire.bug_id}: regression_test {rel_part} contains skipped test marker")
    return findings


def check_tree(
    root: Path,
    *,
    tripwires: Sequence[Tripwire] | None = None,
    scan_roots: Sequence[Path] | None = None,
) -> dict[str, object]:
    """Validate active tripwire registry and reject orphaned PHASE0_TRIPWIRE markers."""
    entries = tuple(ACTIVE_TRIPWIRES if tripwires is None else tripwires)
    roots = tuple(_default_scan_roots(root) if scan_roots is None else scan_roots)
    findings: list[str] = []
    seen_ids: set[str] = set()

    for entry in entries:
        if not BUG_ID_RE.fullmatch(entry.bug_id):
            findings.append(f"invalid tripwire bug_id {entry.bug_id!r}")
        if entry.bug_id in seen_ids:
            findings.append(f"duplicate tripwire bug_id {entry.bug_id!r}")
        seen_ids.add(entry.bug_id)
        try:
            datetime.date.fromisoformat(entry.opened)
        except ValueError:
            findings.append(f"{entry.bug_id}: invalid ISO opened date {entry.opened!r}")
        for field_name, val in (
            ("subsystem", entry.subsystem),
            ("owner", entry.owner),
            ("rationale", entry.rationale),
            ("tracking_ref", entry.tracking_ref),
        ):
            if not val.strip():
                findings.append(f"{entry.bug_id}: missing {field_name}")
        findings.extend(_validate_regression_test(root, entry))

    active_ids = {entry.bug_id for entry in entries}
    for path in _iter_source_files(roots):
        text = path.read_text(encoding="utf-8")
        for match in _MARKER_RE.finditer(text):
            marker_id = match.group(1)
            if marker_id is None:
                findings.append(f"{path}: bare PHASE0_TRIPWIRE marker without bug ID")
            elif marker_id not in active_ids:
                findings.append(f"{path}: unregistered PHASE0_TRIPWIRE:{marker_id}")

    accepted = not findings
    return {
        "schema": 1,
        "mode": "tree",
        "status": "passed" if accepted else "failed",
        "accepted": accepted,
        "active_count": len(entries),
        "active_ids": sorted(active_ids),
        "findings": findings,
    }


def check_phase1_cleanup(
    root: Path,
    resolved_bug_id: str,
    *,
    test_ref: Path | None = None,
    tripwires: Sequence[Tripwire] | None = None,
    scan_roots: Sequence[Path] | None = None,
) -> dict[str, object]:
    """Verify a resolved bug ID left zero Phase-0 tripwire stubs in trusted sources."""
    entries = tuple(ACTIVE_TRIPWIRES if tripwires is None else tripwires)
    roots = tuple(_default_scan_roots(root) if scan_roots is None else scan_roots)
    findings: list[str] = []

    if not BUG_ID_RE.fullmatch(resolved_bug_id):
        findings.append(f"invalid resolved bug ID {resolved_bug_id!r}")
    if any(entry.bug_id == resolved_bug_id for entry in entries):
        findings.append(f"{resolved_bug_id} is still registered in ACTIVE_TRIPWIRES")

    for path in _iter_source_files(roots):
        text = path.read_text(encoding="utf-8")
        if resolved_bug_id in text:
            findings.append(f"{path}: residual {resolved_bug_id} reference after Phase-1 cleanup")

    if test_ref is not None:
        if not test_ref.is_file():
            findings.append(f"missing flipped regression test file {test_ref}")
        else:
            test_text = test_ref.read_text(encoding="utf-8")
            if f"[PHASE0_TRIPWIRE:{resolved_bug_id}]" in test_text:
                findings.append(f"{test_ref}: test still expects [PHASE0_TRIPWIRE:{resolved_bug_id}] refusal")

    accepted = not findings
    return {
        "schema": 1,
        "mode": "phase1-cleanup",
        "resolved_bug_id": resolved_bug_id,
        "status": "passed" if accepted else "failed",
        "accepted": accepted,
        "findings": findings,
    }
