# SPDX-License-Identifier: Apache-2.0
"""Check imported range and comparison laws against a separate slice client."""

import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import assurance_presets, packages
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent
WORKSPACE = ROOT / "examples/math-packages"


def _linked_laws() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "slices.lock"
        packages.lock_package(ROOT, WORKSPACE, "slices", "v1", lock)
        _, _, modules = packages.checked_modules(ROOT, WORKSPACE, lock, linked_proofs=True)
        client = modules["Client.Slices"]
        ensure(client.proof_unit is not None and client.proof_unit.dependencies == ("Math.Common",),
               "the slice client lost its locked provider")
        for name in ("OffsetBound", "Before", "SplitLength", "InIntersection", "EmptyLength"):
            ensure(f"_{name}" in client.gallina, f"the client did not apply {name}")
        report = assurance_presets.evaluate_package_assurance(
            ROOT, WORKSPACE, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"common laws lacked kernel evidence: {report.violations}")
        proved = {claim.declaration for claim in report.claims if claim.establishing_outcome == "kernel-proof"}
        expected = {"InRange", "LengthEnd", "EmptyLength", "SplitLength", "OffsetBound", "InIntersection",
                    "LessThan", "Reflexive", "Transitive", "Total", "Antisymmetric", "Before", "Ordered", "Reversed",
                    "SliceIndex", "PrefixMiss", "SplitSlice", "WindowEdges"}
        ensure(expected <= proved, f"missing kernel proofs: {sorted(expected - proved)}")


def _refusals() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory) / "packages"
        for name in ("common", "slices"):
            shutil.copytree(WORKSPACE / name, workspace / name)
        lock = Path(directory) / "slices.lock"
        provider = workspace / "common/v1/Common.hf"
        client = workspace / "slices/v1/Slices.hf"
        laws = provider.read_bytes()
        caller = client.read_bytes()
        packages.lock_package(ROOT, workspace, "slices", "v1", lock)
        provider.write_bytes(laws.replace(b"index < limit", b"index <= limit", 1))
        with raises(ValueError) as stale:
            packages.checked_modules(ROOT, workspace, lock)
        ensure("stale package lock" in str(stale.exception), str(stale.exception))

        def refuse(module: str) -> None:
            packages.lock_package(ROOT, workspace, "slices", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
            ensure(failure.exception.kind == "type" and module in failure.exception.message,
                   f"wrong refusal for {module}: {failure.exception}")

        refuse("Math.Common")
        provider.write_bytes(laws.replace(b"if (a <= b) b", b"if (a <= b) a", 1))
        refuse("Math.Common")
        provider.write_bytes(laws)
        for old, new in (
            (b"offset < Common.Length", b"offset <= Common.Length"),
            (b"pivot < query", b"pivot <= query"),
            (b"cut <= start + count", b"cut <= start + count + 1"),
            (b"Common.IntersectionLength(1, 7, 7, 9) == 0", b"Common.IntersectionLength(1, 7, 7, 9) == 1"),
        ):
            client.write_bytes(caller.replace(old, new))
            refuse("Client.Slices")


def cases() -> list[Case]:
    return [
        Case("locked common range and order laws with a slice client", _linked_laws, lane="toolchain"),
        Case("stale range provider and invalid bounds in both packages", _refusals, lane="toolchain"),
    ]
