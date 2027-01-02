# SPDX-License-Identifier: Apache-2.0
"""Check imported range and comparison laws against a separate slice client."""

import shutil

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import assurance_presets, packages
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent


def _linked_laws() -> None:
    with temporary_directory() as directory:
        lock = directory / "slices.lock"
        packages.lock_package(ROOT, ROOT, "slices", "v1", lock)
        _, _, modules = packages.checked_modules(ROOT, ROOT, lock, linked_proofs=True)
        client = modules["Client.Slices"]
        ensure(client.proof_unit is not None and client.proof_unit.dependencies == ("Core.Ranges",),
               "the slice client lost its locked provider")
        for name in ("OffsetBound", "LessThanViaUpperBound", "SplitLength", "InIntersection", "EmptyLength"):
            ensure(f"_{name}" in client.gallina, f"the client did not apply {name}")
        report = assurance_presets.evaluate_package_assurance(
            ROOT, ROOT, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"common laws lacked kernel evidence: {report.violations}")
        proved = {claim.declaration for claim in report.claims if claim.establishing_outcome == "kernel-proof"}
        expected = {"InRange", "StartPlusLength", "EmptyLength", "SplitLength", "OffsetBound", "InIntersection",
                    "LessThan", "Reflexive", "Transitive", "Total", "Antisymmetric", "LessThanViaUpperBound", "MinMaxOrdered", "MinMaxReversed",
                    "SliceIndex", "PrefixMiss", "SplitSlice", "WindowEdges"}
        ensure(expected <= proved, f"missing kernel proofs: {sorted(expected - proved)}")


def _refusals() -> None:
    with temporary_directory() as directory:
        workspace = directory / "packages"
        shutil.copytree(ROOT / "stdlib/core/ranges", workspace / "ranges")
        shutil.copytree(ROOT / "examples/library-clients/slices", workspace / "slices")
        lock = directory / "slices.lock"
        provider = workspace / "ranges/Ranges.hf"
        client = workspace / "slices/Slices.hf"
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

        refuse("Core.Ranges")
        provider.write_bytes(laws.replace(b"if (left <= right) right", b"if (left <= right) left", 1))
        refuse("Core.Ranges")
        provider.write_bytes(laws.replace(b"requires right <= left", b"", 1))
        refuse("Core.Ranges")
        provider.write_bytes(laws)
        for old, new in (
            (b"offset < Ranges.Length", b"offset <= Ranges.Length"),
            (b"pivot < query", b"pivot <= query"),
            (b"cut <= start + count", b"cut <= start + count + 1"),
            (b"Ranges.IntersectionLength(1, 7, 7, 9) == 0", b"Ranges.IntersectionLength(1, 7, 7, 9) == 1"),
        ):
            client.write_bytes(caller.replace(old, new))
            refuse("Client.Slices")


def cases() -> list[Case]:
    return [
        Case("locked common range and order laws with a slice client", _linked_laws, lane="toolchain"),
        Case("stale range provider and invalid bounds in both packages", _refusals, lane="toolchain"),
    ]
