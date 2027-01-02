# SPDX-License-Identifier: Apache-2.0
"""Replay [matrix contractions](../../stdlib/math/matrices/Matrices.hf) with an independent graph client."""

import shutil

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import assurance_presets, packages
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent


def _paths() -> None:
    with temporary_directory() as directory:
        lock = directory / "connections.lock"
        packages.lock_package(ROOT, ROOT, "connections", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            ROOT, ROOT, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"matrix replay failed: {report.violations}")
        checked = {(claim.module, claim.declaration) for claim in report.claims
                   if claim.establishing_outcome == "kernel-proof"}
        for module, laws in (
            ("Math.Matrices", ("TransposeTwice", "SelectComposition", "ContractMappedInputs", "TransposeContract", "ContractEmptyAxis", "FoldStepCount")),
            ("Graph.Connections", ("Counts", "Transfers", "Ordered")),
        ):
            missing = {law for law in laws if (module, law) not in checked}
            ensure(not missing, f"missing proofs for {module}: {missing}")


def _refusals() -> None:
    with temporary_directory() as workspace:
        shutil.copytree(ROOT / "stdlib/math/matrices", workspace / "matrices")
        shutil.copytree(ROOT / "examples/library-clients/connections", workspace / "connections")
        lock = workspace / "connections.lock"
        provider = workspace / "matrices/Matrices.hf"
        client = workspace / "connections/Connections.hf"
        for path, old, new, module in (
            (provider, b"advance(seed, FZero<k>())", b"seed", "Math.Matrices"),
            (client, b"Via(Sources(), Destinations());", b"Via(Sources(), Sources());", "Graph.Connections"),
            (client, b"let first = FZero<1>();", b"let first = FZero<2>();", "Graph.Connections"),
            (client, b"count + Flag(a) * Flag(b)", b"count + Flag(a) + Flag(b)", "Graph.Connections"),
            (client, b"== 54\n", b"== 39\n", "Graph.Connections"),
        ):
            source = path.read_bytes()
            ensure(source.count(old) == 1, f"ambiguous matrix mutation: {old!r}")
            path.write_bytes(source.replace(old, new))
            packages.lock_package(ROOT, workspace, "connections", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
            ensure(failure.exception.kind == "type" and module in failure.exception.message,
                   f"wrong rejection for {old!r}: {failure.exception}")
            path.write_bytes(source)


def cases() -> list[Case]:
    return [
        Case("kernel replay of typed contraction laws and path counts", _paths, lane="toolchain"),
        Case("reject skipped hubs, incompatible dimensions and incorrect path counts", _refusals, lane="toolchain"),
    ]
