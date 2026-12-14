# SPDX-License-Identifier: Apache-2.0
"""Locked finite maps and the two-update roster proof."""

import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import assurance_presets, packages
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent
WORKSPACE = ROOT / "examples" / "math-packages"


def _replay() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "roster.lock"
        packages.lock_package(ROOT, WORKSPACE, "roster", "v1", lock)
        _, _, modules = packages.checked_modules(ROOT, WORKSPACE, lock, linked_proofs=True)
        client = modules["Roster.Shifts"]
        ensure(client.proof_unit is not None and client.proof_unit.dependencies == ("Math.Maps",),
               "the roster proof lost its dependency on the finite map library")
        ensure(client.gallina.count("_ReadOutside") == 2, "expected a frame lemma application for each fill")

        policy = assurance_presets.parse_policy({"preset": "safe"})
        report = assurance_presets.evaluate_package_assurance(
            ROOT, WORKSPACE, lock, policy, replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True,
               f"linked proof replay failed: {report.violations}")
        ensure(not report.coverage["assumptions"], "the roster proof introduced assumptions")
        checked = {claim.declaration for claim in report.claims if claim.establishing_outcome == "kernel-proof"}
        expected = {"SizePreserved", "ReadInside", "ReadOutside", "ReadSet", "ReadOther",
                    "OtherShiftsUnchanged", "ShiftBoundaries"}
        ensure(expected <= checked, f"missing kernel proofs: {sorted(expected - checked)}")


def _refusals() -> None:
    with TemporaryDirectory() as directory:
        workspace = shutil.copytree(WORKSPACE, Path(directory) / "packages")
        provider = workspace / "finite-maps/v1/Maps.hf"
        client = workspace / "roster/v1/Shifts.hf"
        lock = Path(directory) / "roster.lock"
        packages.lock_package(ROOT, workspace, "roster", "v1", lock)
        original = provider.read_text(encoding="utf-8")
        provider.write_text(original.replace("key < limit", "key <= limit", 1), encoding="utf-8")
        with raises(ValueError) as stale:
            packages.checked_modules(ROOT, workspace, lock)
        ensure("stale package lock" in str(stale.exception), str(stale.exception))

        def refuse(module: str, reason: str) -> None:
            packages.lock_package(ROOT, workspace, "roster", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
            message = failure.exception.message
            ensure(failure.exception.kind == "type" and module in message and reason in message,
                   f"expected {reason}, got {failure.exception}")

        refuse("Math.Maps", "not definitionally equal")
        provider.write_text(original, encoding="utf-8")
        shifts = client.read_text(encoding="utf-8")
        for change, replacement, reason in (
            ("Maps.Read(Tuesday(), 12) == 0", "Maps.Read(Tuesday(), 12) == 1", "not definitionally equal"),
            ("Maps.Read(Tuesday(), 17)", "Maps.Read(Tuesday(), 24)", "call precondition"),
            (" && !(start + 5 <= hour && hour < start + 9)", "", "does not establish"),
        ):
            client.write_text(shifts.replace(change, replacement), encoding="utf-8")
            refuse("Roster.Shifts", reason)


def cases() -> list[Case]:
    return [
        Case("generic finite map laws and quantified two-shift frame", _replay, lane="toolchain"),
        Case("stale maps, changed bounds and invalid client assertions", _refusals, lane="toolchain"),
    ]
