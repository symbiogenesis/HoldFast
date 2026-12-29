# SPDX-License-Identifier: Apache-2.0
"""Authenticate GitFanout's standalone loader before importing the package."""

import os
import re
import subprocess
import tempfile
from pathlib import Path
from types import ModuleType
from typing import cast

from toolchain import git_source
from toolchain.hashing import sha256_bytes

_REPOSITORY = "https://github.com/symbiogenesis/GitFanout"


def _require_git() -> None:
    """Check the bootstrap tool before accessing GitFanout's own version guard."""
    requirement = "Git 2.53 or newer is required for GitFanout"
    try:
        version = git_source.git("version").decode("ascii", errors="replace").strip()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        raise ValueError(f"{requirement}, unable to check Git: {error}") from error
    match = re.fullmatch(r"git version ([0-9]+)\.([0-9]+)(?:\.[0-9]+(?:[.+~-]\S+)?)?(?: .+)?", version)
    if (not match or (int(match[1]), int(match[2])) < (2, 53)
            or re.match(r"git version 2\.53\.0[.~-]rc", version)):
        raise ValueError(f"{requirement}, found {version!r}")


def prepare(root: Path, repo: Path | None = None, *, offline: bool = False,
            activate: bool = False) -> Path:
    root = root.resolve()
    revision, files = git_source.read_pin(root / "tools/gitfanout-pin.json", _REPOSITORY,
                                         {"__init__.py", "bootstrap.py"})
    cache = Path("out") / "gitfanout" / revision
    loader = cache / "gitfanout" / "bootstrap.py"

    def launch(blob: bytes, source: Path | None = None, *, seed: Path | None = None) -> Path:
        if sha256_bytes(blob) != files["bootstrap.py"]:
            raise ValueError("GitFanout loader differs from the pin")
        module = ModuleType("gitfanout.bootstrap")
        exec(compile(blob, str(root / loader), "exec"), vars(module))  # noqa: S102 - authenticated bytes only
        return cast(Path, module.prepare(root, source, seed=seed, activate=activate))

    primary = root.parent.parent if root.parent.name == ".worktrees" else root
    candidates = [root]
    if primary != root and repo is None and not os.environ.get("GITFANOUT_REPO", ""):
        candidates.append(primary)
    for checkout in candidates:
        if (checkout / cache).exists():
            path = checkout / loader
            if path.resolve() != path or not path.is_file():
                raise ValueError("missing or redirected GitFanout loader")
            return launch(path.read_bytes(), seed=checkout if checkout != root else None)

    _require_git()
    with tempfile.TemporaryDirectory() as tmp:
        source = repo or git_source.repository(_REPOSITORY, revision, Path(tmp),
                                               sibling=primary.parent / "GitFanout", offline=offline)
        blob = git_source.git("-C", str(source), "cat-file", "blob", f"{revision}:src/gitfanout/bootstrap.py")
        return launch(blob, source)


def activate(*, offline: bool = False) -> Path:
    return prepare(Path(__file__).resolve().parents[1], offline=offline, activate=True)
