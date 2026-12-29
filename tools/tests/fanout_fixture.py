# SPDX-License-Identifier: Apache-2.0
"""Real Git fixtures shared by worktree, retirement, and fanout test modules."""

import stat
import subprocess
import tempfile
from collections.abc import Callable, Generator
from contextlib import contextmanager
from functools import cache
from pathlib import Path

from tests.harness import ensure
from toolchain import proofenv
from toolchain.cli import fanout
from toolchain.cli.worktree import worktree
from toolchain.fanout_api import manager

FILES = {
    ".gitignore": "/.worktrees/\n/out/\n",
    "README.md": "base\n",
    "docs/language/reference.md": "# Reference\n",
    "tools/run.py": "raise SystemExit(0)\n",
}

type Skeleton = tuple[tuple[str, ...], tuple[tuple[str, bytes, int], ...]]


def _raw_git(root: Path, *args: str) -> None:
    done = subprocess.run(
        [proofenv.git_executable(), "-C", str(root), *args],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        stdin=subprocess.DEVNULL,
        check=False,
        timeout=60,
    )
    if done.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} exited {done.returncode}: {done.stderr.strip()}")


def _capture_tree(root: Path, *, check_portable: bool = False) -> Skeleton:
    """Capture directories and file payloads/modes relative to ``root``."""
    directories: list[str] = []
    written: list[tuple[str, bytes, int]] = []
    root_native = str(root).encode("utf-8") if check_portable else b""
    root_posix = root.as_posix().encode("utf-8") if check_portable else b""
    for dirpath, _dirnames, filenames in root.walk():
        if dirpath != root:
            directories.append(dirpath.relative_to(root).as_posix())
        for name in filenames:
            path = dirpath / name
            rel = path.relative_to(root).as_posix()
            data = path.read_bytes()
            if check_portable and (root_native in data or (root_posix != root_native and root_posix in data)):
                raise RuntimeError(f"fixture tree captured absolute root path in {rel}")
            written.append((rel, data, stat.S_IMODE(path.stat().st_mode)))
    return tuple(sorted(directories)), tuple(sorted(written))


def _materialize_tree(root: Path, skeleton: Skeleton) -> None:
    """Write a captured ``Skeleton`` into ``root``."""
    directories, written = skeleton
    root.mkdir(parents=True, exist_ok=True)
    for rel in directories:
        (root / rel).mkdir(parents=True, exist_ok=True)
    for rel, data, mode in written:
        target = root / rel
        target.write_bytes(data)
        target.chmod(mode)


@cache
def git_skeleton() -> Skeleton:
    """Capture a fresh `git init` directory template once per worker process."""
    with tempfile.TemporaryDirectory(prefix="holdfast-test-init-") as td:
        admin = Path(td).resolve() / ".git"
        _raw_git(admin.parent, "init", "-q")
        if not (admin / "HEAD").is_file():
            raise RuntimeError(f"git init wrote no repository at {admin}")
        return _capture_tree(admin)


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
            _materialize_tree(root / ".git", git_skeleton())
        _raw_git(root, "add", "-A")
        yield root


def git(root: Path, *args: str) -> str:
    done = subprocess.run(
        [proofenv.git_executable(), "-C", str(root), *args],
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


@cache
def committed_repo_skeleton(
    files: tuple[tuple[str, str], ...],
    *,
    message: str = "fixture",
    branch: str | None = None,
    configured: bool = False,
    with_worker: bool = False,
) -> tuple[Skeleton, str]:
    """Capture a committed Git repository (and optional relative worker worktree) once per worker."""
    with tempfile.TemporaryDirectory(prefix="holdfast-test-committed-") as td:
        root = Path(td).resolve()
        for rel, text in files:
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8", newline="")
        _materialize_tree(root / ".git", git_skeleton())
        _raw_git(root, "add", "-A")
        if configured:
            git(root, "config", "user.name", "Fanout test")
            git(root, "config", "user.email", "fanout@example.invalid")
            git(root, "config", "commit.gpgsign", "false")
            base = commit(root, message)
        else:
            git(
                root,
                "-c",
                "user.name=Worktree test",
                "-c",
                "user.email=worktree@example.invalid",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "--allow-empty",
                "-qm",
                message,
            )
            base = git(root, "rev-parse", "HEAD")
        if branch is not None:
            git(root, "branch", "-M", branch)
        if with_worker:
            worktree.create(root, "worker", base)
        return _capture_tree(root, check_portable=True), base


@contextmanager
def committed_sandbox(
    files: dict[str, str],
    *,
    message: str = "fixture",
    branch: str | None = None,
    configured: bool = False,
    with_worker: bool = False,
) -> Generator[tuple[Path, str]]:
    """Materialize a cached committed Git repository (and optional worker lane) in a fresh tempdir."""
    skeleton, base = committed_repo_skeleton(
        tuple(sorted(files.items())),
        message=message,
        branch=branch,
        configured=configured,
        with_worker=with_worker,
    )
    with tempfile.TemporaryDirectory(prefix="holdfast-test-") as td:
        root = Path(td).resolve()
        _materialize_tree(root, skeleton)
        yield root, base


@contextmanager
def fixture() -> Generator[tuple[Path, Path]]:
    with committed_sandbox(
        FILES,
        message="base",
        branch="main",
        configured=True,
        with_worker=True,
    ) as (root, _base):
        yield root, root / ".worktrees" / "worker"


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
    args = manager.BatchArgs(
        batch=batch,
        worktree=[] if lane is None else [lane],
        host_worktree=[],
        full=full,
        guest=guest,
        jobs=jobs,
        qualify=[] if qualify is None else qualify,
        defer=["separate review"],
    )
    return fanout.manager.initialize(root, args), root / f"out/fanout/{batch}/state.json"


def finish_args(paths: list[str] | None = None, message: str | None = None) -> manager.BatchArgs:
    return manager.BatchArgs(path=[] if paths is None else paths, message=message)


def refuses(action: Callable[[], object], fragment: str) -> None:
    try:
        action()
    except ValueError as err:
        ensure(fragment in str(err), f"expected {fragment!r}: {err}")
    else:
        raise AssertionError(f"expected refusal: {fragment}")
