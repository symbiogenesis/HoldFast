# SPDX-License-Identifier: Apache-2.0
"""Verify the offline GitFanout package against the reviewed revision."""

import tempfile
from pathlib import Path

from gitfanout.pin import verify
from tests.harness import TOOLS, Case, ensure
from toolchain.checks import snapshot_findings


def _snapshot() -> None:
    verify(TOOLS)
    with tempfile.TemporaryDirectory(prefix="holdfast-gitfanout-") as folder:
        root = Path(folder)
        package = root / "tools" / "gitfanout"
        package.mkdir(parents=True)
        manifest = package.parent / "gitfanout-pin.json"
        manifest.write_bytes((TOOLS / manifest.name).read_bytes())
        for source in (TOOLS / "gitfanout").glob("*.py"):
            (package / source.name).write_bytes(source.read_bytes())
        indexed = frozenset(path.relative_to(root).as_posix() for path in root.rglob("*") if path.is_file())
        ensure(not snapshot_findings(root, indexed, "GitFanout"), "a clean snapshot must verify")
        ensure(bool(snapshot_findings(root, indexed - {"tools/gitfanout/manager.py"}, "GitFanout")),
               "untracked manager accepted")
        ensure(bool(snapshot_findings(root, indexed - {"tools/gitfanout-pin.json"}, "GitFanout")),
               "untracked manifest accepted")
        (package / "manager.py").write_bytes(b"# locally changed\n")
        ensure(bool(snapshot_findings(root, indexed, "GitFanout")), "changed snapshot accepted")


def cases() -> list[Case]:
    return [Case("GitFanout source pin and tracked files", _snapshot)]
