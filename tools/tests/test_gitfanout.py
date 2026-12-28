# SPDX-License-Identifier: Apache-2.0
"""Verify the offline GitFanout package against the reviewed revision."""

import tempfile
from pathlib import Path

from gitfanout.pin import verify
from tests.harness import TOOLS, Case, ensure
from toolchain.checks import gitfanout_findings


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
        ensure(not gitfanout_findings(root, indexed), "a clean snapshot must verify")
        ensure(bool(gitfanout_findings(root, indexed - {"tools/gitfanout/manager.py"})),
               "untracked manager accepted")
        ensure(bool(gitfanout_findings(root, indexed - {"tools/gitfanout-pin.json"})),
               "untracked manifest accepted")
        (package / "manager.py").write_bytes(b"# locally changed\n")
        ensure(bool(gitfanout_findings(root, indexed)), "changed snapshot accepted")


def cases() -> list[Case]:
    return [Case("GitFanout source pin and tracked files", _snapshot)]
