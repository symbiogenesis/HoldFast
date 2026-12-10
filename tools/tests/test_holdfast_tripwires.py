# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for two-phase soundness bug containment (tripwires)."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import tripwires
from toolchain.cli import holdfast_parser as cli

ROOT = TOOLS.parent


def _clean_repo_tree_passes() -> None:
    buf = StringIO()
    with redirect_stdout(buf):
        code = cli.main(["check-tripwires"])
    ensure(code == 0, f"clean repo tree failed check-tripwires: {buf.getvalue()}")
    payload = json.loads(buf.getvalue())
    ensure(payload["accepted"] is True and payload["active_count"] == 0, f"unexpected tripwire payload: {payload}")


def _synthetic_phase0_and_phase1_controls() -> None:
    bug_id = "ELAB-DIV_ZERO-12345678abcd"
    with tempfile.TemporaryDirectory() as tmp:
        fake_root = Path(tmp)
        tc = fake_root / "tools" / "toolchain"
        tests_dir = fake_root / "tools" / "tests"
        tc.mkdir(parents=True)
        tests_dir.mkdir(parents=True)
        test_file = tests_dir / "test_phase0_demo.py"
        test_file.write_text(
            f'def _refuse_bug() -> None:\n    msg = "[PHASE0_TRIPWIRE:{bug_id}]"\n    assert msg\n',
            encoding="utf-8",
        )
        src_file = tc / "sample.py"
        src_file.write_text(f"# [PHASE0_TRIPWIRE:{bug_id}] temporary guard\n", encoding="utf-8")

        active = (
            tripwires.Tripwire(
                bug_id=bug_id,
                subsystem="elaborator",
                opened="2026-12-09",
                owner="holdfast-team",
                rationale="Prevent unguarded division lowering",
                regression_test="tools/tests/test_phase0_demo.py::_refuse_bug",
                tracking_ref="issue#1",
            ),
        )
        ok_res = tripwires.check_tree(fake_root, tripwires=active, scan_roots=(tc,))
        ensure(ok_res["accepted"] is True and ok_res["active_count"] == 1, f"valid active tripwire failed: {ok_res}")

        # Orphaned marker without registry entry fails
        orphan_res = tripwires.check_tree(fake_root, tripwires=(), scan_roots=(tc,))
        ensure(orphan_res["accepted"] is False and bool(orphan_res["findings"]),
               f"orphaned tripwire passed: {orphan_res}")

        # Missing regression assertion fails
        test_file.write_text("def _refuse_bug() -> None:\n    pass\n", encoding="utf-8")
        missing_test = tripwires.check_tree(fake_root, tripwires=active, scan_roots=(tc,))
        ensure(missing_test["accepted"] is False, f"missing regression tag passed: {missing_test}")

        # Phase 1 cleanup fails while residual reference remains in toolchain source
        dirty_p1 = tripwires.check_phase1_cleanup(fake_root, bug_id, test_ref=test_file, tripwires=(), scan_roots=(tc,))
        ensure(dirty_p1["accepted"] is False, f"phase1 cleanup accepted residual bug ID: {dirty_p1}")

        # Phase 1 cleanup passes once stub is removed and test is flipped
        src_file.write_text("# clean permanent fix\n", encoding="utf-8")
        clean_p1 = tripwires.check_phase1_cleanup(fake_root, bug_id, test_ref=test_file, tripwires=(), scan_roots=(tc,))
        ensure(clean_p1["accepted"] is True, f"clean phase1 cleanup failed: {clean_p1}")


def cases() -> list[Case]:
    return [
        Case("tripwires clean repo tree passes", _clean_repo_tree_passes),
        Case("tripwires phase-0 and phase-1 controls", _synthetic_phase0_and_phase1_controls),
    ]
