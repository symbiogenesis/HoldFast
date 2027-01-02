# SPDX-License-Identifier: Apache-2.0
"""Check the [binary prefix map](../../stdlib/math/tries/Tries.hf) and its fixed-width routing client."""

import shutil
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import assurance_presets, packages
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent


def _routing() -> None:
    with temporary_directory() as directory:
        lock = directory / "routing.lock"
        packages.lock_package(ROOT, ROOT, "routing", "v1", lock)
        _, _, modules = packages.checked_modules(ROOT, ROOT, lock, linked_proofs=True)
        ensure(modules["Math.Tries"].gallina.count("_FirstSomeAssociative") == 2,
               "both branches of longest-prefix lookup must apply the shared fallback law")
        report = assurance_presets.evaluate_package_assurance(
            ROOT, ROOT, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"routing replay failed: {report.violations}")
        checked = {(claim.module, claim.declaration) for claim in report.claims
                   if claim.establishing_outcome == "kernel-proof"}
        for module, laws in (
            ("Core.Values", ("FirstSomeWhenPresent", "FirstSomeWhenAbsent", "FirstSomeAssociative")),
            ("Math.Tries", ("Rebase", "ReadUpdate", "ReadOther", "ExactWins", "LongestPrefixCorrect", "RemoveSingleton",
                            "SameReflexive", "SameSound")),
            ("Routing.Table", ("Override", "Unrelated", "Withdrawal")),
        ):
            missing = {law for law in laws if (module, law) not in checked}
            ensure(not missing, f"missing proofs for {module}: {missing}")


def _refusals() -> None:
    with temporary_directory() as workspace:
        for package in (Path("core/values"), Path("math/tries")):
            shutil.copytree(ROOT / "stdlib" / package, workspace / package.name)
        shutil.copytree(ROOT / "examples/library-clients/routing", workspace / "routing")
        lock = workspace / "routing.lock"
        provider = workspace / "tries/Tries.hf"
        client = workspace / "routing/Table.hf"
        for path, old, new, module in (
            (workspace / "values/Values.hf", b"None => fallback, Some(value) => item,",
             b"None => fallback, Some(value) => fallback,", "Core.Values"),
            (provider, b"Low(q) => Same(k, q), _ => false", b"Low(q) => Same(k, q), _ => true", "Math.Tries"),
            (provider, b"Update<T>(parts.LowChild, k, item)", b"Update<T>(parts.HighChild, k, item)", "Math.Tries"),
            (provider, b"Prefer(parts.Item, fallback)", b"Prefer(fallback, parts.Item)", "Math.Tries"),
            (provider, b"(None, Empty, Empty) => Empty<T>()", b"(None, Empty, Empty) => Node<T>(item, l, r)",
             "Math.Tries"),
            (client, b"Vec<bool, 4> address) =>", b"Vec<bool, 3> address) =>", "Routing.Table"),
            (client, b"    requires !Same(Stop(), other)\n", b"", "Routing.Table"),
        ):
            source = path.read_bytes()
            ensure(source.count(old) == 1, f"mutation is ambiguous: {old!r}")
            path.write_bytes(source.replace(old, new))
            packages.lock_package(ROOT, workspace, "routing", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
            ensure(failure.exception.kind == "type" and module in failure.exception.message,
                   f"wrong rejection for {old!r}: {failure.exception}")
            path.write_bytes(source)


def cases() -> list[Case]:
    return [
        Case("kernel replay of sparse updates, pruning and longest prefix routing", _routing, lane="toolchain"),
        Case("reject lost branches, stale fallback, unpruned leaves and invalid routes", _refusals, lane="toolchain"),
    ]
