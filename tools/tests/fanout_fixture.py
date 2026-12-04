# SPDX-License-Identifier: Apache-2.0
"""Real Git fixtures shared by worktree, retirement, and fanout test modules."""

import argparse
import stat
import subprocess
import tempfile
from collections.abc import Callable, Generator
from contextlib import contextmanager
from functools import cache
from pathlib import Path

from tests.harness import ensure
from toolchain.cli import fanout, worktree

FILES = {
    ".gitignore": "/.worktrees/\n/out/\n",
    "README.md": "base\n",
    "docs/language/reference.md": "# Reference\n",
    "tools/run.py": "raise SystemExit(0)\n",
}

type Skeleton = tuple[tuple[str, ...], tuple[tuple[str, bytes, int], ...]]


def _raw_git(root: Path, *args: str) -> None:
    done = subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        stdin=subprocess.DEVNULL,
        check=False,
        timeout=60,
    )
    if done.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} exited {done.returncode}: {done.stderr.strip()}")


@cache
def git_skeleton() -> Skeleton:
    """Capture a fresh `git init` directory template once per worker process."""
    with tempfile.TemporaryDirectory(prefix="holdfast-test-init-") as td:
        admin = Path(td).resolve() / ".git"
        _raw_git(admin.parent, "init", "-q")
        if not (admin / "HEAD").is_file():
            raise RuntimeError(f"git init wrote no repository at {admin}")
        directories: list[str] = []
        written: list[tuple[str, bytes, int]] = []
        for dirpath, _dirnames, filenames in admin.walk():
            if dirpath != admin:
                directories.append(dirpath.relative_to(admin).as_posix())
            for name in filenames:
                path = dirpath / name
                written.append(
                    (
                        path.relative_to(admin).as_posix(),
                        path.read_bytes(),
                        stat.S_IMODE(path.stat().st_mode),
                    )
                )
    return tuple(sorted(directories)), tuple(sorted(written))


@contextmanager
def sandbox_tree(files: dict[str, str]) -> Generator[Path]:
    """Create a temporary Git-tracked repository containing `files`."""
    with tempfile.TemporaryDirectory(prefix="holdfast-test-") as td:
        root = Path(td).resolve()
        for rel, text in files.items():
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8", newline="")
        if any(Path(rel).parts[:1] == (".git",) for rel in files):
            _raw_git(root, "init", "-q")
        else:
            directories, written = git_skeleton()
            admin = root / ".git"
            admin.mkdir()
            for rel in directories:
                (admin / rel).mkdir(parents=True, exist_ok=True)
            for rel, data, mode in written:
                (admin / rel).write_bytes(data)
                (admin / rel).chmod(mode)
        _raw_git(root, "add", "-A")
        yield root


def git(root: Path, *args: str) -> str:
    done = subprocess.run(
        ["git", "-C", str(root), *args],
        check=False,
        capture_output=True,
        encoding="utf-8",
        stdin=subprocess.DEVNULL,
        timeout=60,
    )
    ensure(done.returncode == 0, f"fixture Git failed: {done.stderr}")
    return done.stdout.strip()


def commit(root: Path, name: str) -> str:
    git(root, "commit", "--allow-empty", "-qm", name)
    return git(root, "rev-parse", "HEAD")


@contextmanager
def fixture() -> Generator[tuple[Path, Path]]:
    with sandbox_tree(FILES) as root:
        git(root, "config", "user.name", "Fanout test")
        git(root, "config", "user.email", "fanout@example.invalid")
        git(root, "config", "commit.gpgsign", "false")
        base = commit(root, "base")
        git(root, "branch", "-M", "main")
        record = worktree.create(root, "worker", base)
        lane = Path(str(record["path"]))
        yield root, lane


def init(
    root: Path,
    lane: Path | None = None,
    *,
    batch: str = "example",
    full: bool = False,
    guest: bool = False,
    jobs: int | None = None,
    qualify: list[str] | None = None,
) -> tuple[fanout.Batch, Path]:
    args = argparse.Namespace(
        batch=batch,
        worktree=[] if lane is None else [lane],
        host_worktree=[],
        full=full,
        guest=guest,
        jobs=jobs,
        qualify=[] if qualify is None else qualify,
        defer=["separate review"],
    )
    return fanout.initialize(root, args), root / f"out/fanout/{batch}/state.json"


def finish_args(paths: list[str] | None = None, message: str | None = None) -> argparse.Namespace:
    return argparse.Namespace(path=[] if paths is None else paths, message=message)


def refuses(action: Callable[[], object], fragment: str) -> None:
    try:
        action()
    except ValueError as err:
        ensure(fragment in str(err), f"expected {fragment!r}: {err}")
    else:
        raise AssertionError(f"expected refusal: {fragment}")
