# SPDX-License-Identifier: Apache-2.0
"""Keep worktree checks that launch uncached system and Python commands together."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

from tests.fanout_fixture import committed_sandbox
from tests.harness import TOOLS, Case, ensure
from tests.test_worktree import FILES, _commit, _git, _refused
from toolchain.cli.worktree import worktree

INDEPENDENT_CASES = True


def _git_dir_override() -> None:
    with (
        committed_sandbox(FILES) as (root, base),
        committed_sandbox(FILES, message="different repository HEAD") as (foreign, _),
    ):
        created = worktree.create(root, "override-lane", base)
        path = Path(str(created["path"]))
        _commit(path, "different worker HEAD")
        before = [_git(where, "show-ref") for where in (root, foreign)]
        script = (
            "import sys; from pathlib import Path; sys.path.insert(0, sys.argv[1]); "
            "from toolchain.cli.worktree import worktree; worktree.find_root = lambda: Path(sys.argv[2]); "
            "raise SystemExit(worktree.main(sys.argv[3:]))"
        )
        for args in (
            ["create", "blocked-lane", "--base", "HEAD"],
            ["verify", str(path), "--base", base, "--exact"],
        ):
            done = subprocess.run(
                [sys.executable, "-c", script, str(TOOLS), str(root), *args],
                cwd=root,
                env={**os.environ, "VOS_GIT_DIR": str(foreign / ".git")},
                capture_output=True,
                text=True,
                stdin=subprocess.DEVNULL,
                check=False,
                timeout=60,
            )
            ensure(
                done.returncode == 1 and "unset VOS_GIT_DIR" in done.stderr,
                "an administrative override must fail with guidance before interpreting any checkout",
            )
        ensure(
            before == [_git(where, "show-ref") for where in (root, foreign)],
            "override refusal preserves both repositories' refs",
        )
        ensure(
            not (root / ".worktrees" / "blocked-lane").exists(),
            "override cannot allocate a checkout",
        )


def _junction() -> None:
    with committed_sandbox(FILES) as (root, base), tempfile.TemporaryDirectory(prefix="holdfast-outside-") as td:
        outside = Path(td).resolve()
        link = root / ".worktrees"
        done = subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(link), str(outside)],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            check=False,
            timeout=30,
        )
        ensure(done.returncode == 0, f"junction fixture failed: {done.stderr!r}")
        try:
            _refused(lambda: worktree.create(root, "safe-lane", base), "must not redirect")
            ensure(not list(outside.iterdir()), "a junction cannot write outside the primary")
        finally:
            link.rmdir()


def cases() -> list[Case]:
    return [
        Case("git-dir-override", _git_dir_override),
        Case("junction", _junction, lane="host"),
    ]
