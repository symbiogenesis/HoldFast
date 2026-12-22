# SPDX-License-Identifier: Apache-2.0
"""Exercise explicit [key policies](../../examples/math-packages/key-policies/v1/Keys.hf) across a package lock."""

import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import assurance_presets, packages
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent
WORKSPACE = ROOT / "examples/math-packages"


def _policy_client() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        for name in ("key-policies", "key-client"):
            shutil.copytree(WORKSPACE / name, workspace / name)
        lock = workspace / "tags.lock"
        packages.lock_package(ROOT, workspace, "key-client", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            ROOT, workspace, lock, assurance_presets.parse_policy({"preset": "safe"}), replay=True,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"unproved key policy laws: {report.violations}")
        proved = {claim.declaration for claim in report.claims if claim.establishing_outcome == "kernel-proof"}
        ensure({"SameBucket", "InBounds", "NoFalseMiss", "TagExamples"} <= proved, "missing policy proofs")
        provider = workspace / "key-policies/v1/Keys.hf"
        client = workspace / "key-client/v1/Tags.hf"
        for path, before, after in (
            (provider, b"key <= 90", b"key <= 91"),
            (provider, b"Code(policy, key) % capacity", b"0"),
            (client, b" && Keys.Equal(policy, stored, query)", b""),
            (client, b"Keys.AsciiFold()", b"Keys.Exact()"),
        ):
            original = path.read_bytes()
            ensure(before in original, f"missing mutation site {before}")
            path.write_bytes(original.replace(before, after))
            with raises(ValueError) as stale:
                packages.checked_modules(ROOT, workspace, lock)
            ensure("stale package lock" in str(stale.exception), str(stale.exception))
            packages.lock_package(ROOT, workspace, "key-client", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
            ensure(failure.exception.kind == "type", str(failure.exception))
            path.write_bytes(original)
            packages.lock_package(ROOT, workspace, "key-client", "v1", lock)


def cases() -> list[Case]:
    return [Case("explicit key policies, collisions, proof reuse and stale locks", _policy_client, lane="toolchain")]
