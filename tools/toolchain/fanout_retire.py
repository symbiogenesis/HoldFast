# SPDX-License-Identifier: Apache-2.0
"""Retain HoldFast's native guest outputs during GitFanout retirement."""

import json
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath
from typing import cast

from toolchain import proofenv
from toolchain.fanout_api import native, retire


def _guest(record: retire.LaneRecord, batch: str, root: Path) -> dict[str, object]:
    if sys.platform != "win32":
        return retain_native(record.lane, record.lane_root, batch)
    code = (
        "import json,sys;sys.path.insert(0,'tools');"
        "from toolchain.fanout_retire import retain_native;"
        "print(json.dumps(retain_native(**json.load(sys.stdin))))"
    )
    payload = {"lane": record.lane, "lane_root": record.lane_root, "batch": batch}
    try:
        done = subprocess.run(
            ["wsl", "-u", "root", "-e", "python3", "-B", "-c", code],
            cwd=root,
            input=json.dumps(payload),
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )
    except OSError as exc:
        raise retire.RetirementError(f"native output retention could not launch WSL: {exc}") from exc
    if done.returncode:
        raise retire.RetirementError(f"native output retention refused: {done.stderr.strip()}")
    result = json.loads(done.stdout)
    if not isinstance(result, dict):
        raise retire.RetirementError("native output retention returned invalid evidence")
    return cast("dict[str, object]", result)


def _native_locks(source: Path) -> set[Path]:
    """Select the lane root, adjacent lock, and all `*.lock` entries beneath `source`."""
    if not retire._lexists(source):
        return set()
    lock_paths: set[Path] = {source}
    if source.is_dir():
        lock_paths.update(path for path in retire._tree_safe(source) if path.name.endswith(".lock"))
    adjacent = source.parent / f"{source.name}.lock"
    if retire._lexists(adjacent):
        lock_paths.add(adjacent)
    return lock_paths


def retain_native(lane: str, lane_root: str, batch: str) -> dict[str, object]:
    """Run only on the native guest; retain `lane-<lane>` while holding live locks."""
    if sys.platform == "win32":
        raise retire.RetirementError("native output retention must run through the guest")

    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", lane) or lane in {".", ".."}:
        raise retire.RetirementError("invalid native lane")
    if not re.fullmatch(r"[a-f0-9]{20}", batch):
        raise retire.RetirementError("invalid native batch")
    source = Path(lane_root)
    if not PurePosixPath(lane_root).is_absolute() or source.name != f"lane-{lane}":
        raise retire.RetirementError("native lane root does not match the handoff")
    retire._plain(source)
    kind = proofenv.filesystem(source)
    if not kind or kind in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS:
        raise retire.RetirementError(
            f"retention requires a persistent native filesystem: {source} ({kind})"
        )
    destination = source.parent / "fanout-retained" / batch / lane
    retire._plain(destination)
    targets = [(source, destination / "lane")] if source.exists() else []
    native.move_locked(targets, lambda: _native_locks(source))
    return {"archive": str(destination), "retained": [str(after) for _, after in targets]}
