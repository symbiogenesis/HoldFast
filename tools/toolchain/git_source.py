# SPDX-License-Identifier: Apache-2.0
"""Read a pinned Python package from a local clone or an exact Git fetch."""

import json
import ntpath
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from toolchain.jsonutil import unique_object


def read_pin(path: Path, url: str, required: set[str]) -> tuple[str, dict[str, str]]:
    project = url.rsplit("/", 1)[-1]
    if path.is_symlink() or path.parent.is_symlink() or path.parent.is_junction() or not path.is_file():
        raise ValueError(f"missing or redirected {project} pin: {path}")
    pin = json.loads(path.read_bytes(), object_pairs_hook=unique_object)
    if (not isinstance(pin, dict) or pin.keys() != {"repository", "revision", "files"}
            or pin["repository"] != url):
        raise ValueError(f"invalid {project} pin: {path}")
    revision, files = pin["revision"], pin["files"]
    if not isinstance(revision, str) or not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError(f"expected a full {project} commit ID")
    if not isinstance(files, dict) or not required <= files.keys():
        raise ValueError(f"incomplete {project} manifest: {path}")
    hashes: dict[str, str] = {}
    for name, value in files.items():
        if (not isinstance(name, str) or not re.fullmatch(r"[a-z_][a-z_0-9]*\.py", name)
                or ntpath.isreserved(name)
                or not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value)):
            raise ValueError(f"invalid {project} file or digest in {path}")
        hashes[name] = value
    return revision, hashes


def git(*args: str) -> bytes:
    # Git hooks may select a different checkout or object database.
    env = os.environ.copy()
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR", "GIT_NAMESPACE",
                "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"):
        env.pop(key, None)
    env.update(GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    executable = shutil.which("git.exe" if sys.platform == "win32" else "git")
    if executable is None or not Path(executable).is_absolute():
        raise ValueError("Git executable must be available on an absolute PATH entry")
    return subprocess.run([executable, "--no-replace-objects", *args], check=True, env=env,
                          capture_output=True, stdin=subprocess.DEVNULL, timeout=120).stdout


def repository(url: str, revision: str, scratch: Path, *, sibling: Path | None = None,
               offline: bool = False) -> Path:
    project = url.rsplit("/", 1)[-1]
    key = project.upper()
    if configured := os.environ.get(f"{key}_REPO", ""):
        return Path(configured)
    if sibling is not None and (sibling / ".git").exists():
        try:
            resolved = git("-C", str(sibling), "rev-parse", "--verify", "--quiet", f"{revision}^{{commit}}")
        except subprocess.CalledProcessError:
            pass  # The sibling may predate the selected commit.
        else:
            if resolved.strip() == revision.encode():
                return sibling
    if offline or os.environ.get(f"{key}_OFFLINE") == "1":
        raise ValueError(f"missing {project} cache, set {key}_REPO to a clone with the pinned commit")
    repo = scratch / "git"
    git("clone", "--bare", "--depth=1", "--no-tags", f"--revision={revision}", "--", url, str(repo))
    return repo
