# SPDX-License-Identifier: Apache-2.0
"""Bind GitFanout to HoldFast's host Git and native guest build layout."""

from pathlib import Path

from toolchain import proofenv
from toolchain.corpus import find_root
from toolchain.fanout_api import worktree


def _lane_fields(path: Path) -> tuple[str | None, str | None]:
    """Use Git's own lane name for the guest build path, independent of VOS_LANE."""
    if not (path / ".git").exists():
        return None, None
    lane = proofenv.lane_of(path, declared=False)
    return lane, proofenv.lane_root(lane).as_posix()


worktree.configure(
    find_root=find_root,
    lane_fields=_lane_fields,
    git_env=proofenv.git_env,
    git_executable=proofenv.git_executable,
)


def main(argv: list[str] | None = None) -> int:
    return worktree.main(argv, prog="run.py worktree")
