# SPDX-License-Identifier: Apache-2.0
"""Complete an explicit fan-out batch on local main with candidate validation and safe retirement."""

import argparse
import json
import re
import subprocess
import sys
from collections.abc import Generator
from contextlib import contextmanager
from dataclasses import asdict
from pathlib import Path
from typing import NotRequired, TypedDict, cast

from toolchain import fanout_retire, hashing
from toolchain.cli import validate, worktree
from toolchain.corpus import find_root

_COMMIT = re.compile(r"[0-9a-f]{40}")
_PROFILES = frozenset({"default", "full"})
_STATUSES = frozenset({"initialized", "integrating", "integrated", "retiring", "complete"})


class FanoutError(ValueError):
    """Batch completion cannot continue without an explicit correction."""


class Batch(TypedDict):
    """Local completion journal for fan-out integration, validation, and retirement."""

    version: int
    batch: str
    root: str
    base: str
    branch: str
    profile: str
    guest_validate: bool
    jobs: int | None
    qualify: list[str]
    deferred: list[str]
    lanes: list[dict[str, object]]
    revision: NotRequired[str]
    validated_revision: NotRequired[str]
    changed_paths: NotRequired[list[str]]
    retired: dict[str, object]
    status: str


def _git(root: Path, *args: str) -> str:
    return worktree._git(root, *args).decode("utf-8").strip()


def _no_git_op(root: Path) -> None:
    admin = Path(_git(root, "rev-parse", "--absolute-git-dir"))
    for name in ("MERGE_HEAD", "CHERRY_PICK_HEAD", "REVERT_HEAD", "rebase-merge", "rebase-apply"):
        if (admin / name).exists():
            raise ValueError(f"finish or abort the existing Git operation first: {name}")


def _clean(root: Path) -> None:
    status = _git(root, "status", "--porcelain", "--untracked-files=all")
    if status:
        raise ValueError(f"checkout has uncommitted inputs: {root}\n{status}")
    _no_git_op(root)


def _location(root: Path, name: str) -> Path:
    if not worktree._SLUG.fullmatch(name) or name in worktree._RESERVED:
        raise ValueError("batch must be a portable lowercase lane-style name")
    target = root / "out" / "fanout" / name
    for part in (root / "out", root / "out" / "fanout", target):
        if part.is_symlink() or part.is_junction() or part.resolve() != part:
            raise ValueError(f"batch directory must not redirect: {part}")
    if not worktree._git(root, "check-ignore", "--no-index", "--", "out/fanout/", allowed=(0, 1)):
        raise ValueError("out/fanout must be ignored before recording a batch")
    return target


@contextmanager
def _exclusive(root: Path) -> Generator[None]:
    """All batches in one integration checkout share a process-lifetime lock."""
    directory = _location(root, "lock").parent
    directory.mkdir(parents=True, exist_ok=True)
    lock = directory / ".lock"
    if lock.is_symlink() or lock.is_junction() or lock.resolve() != lock:
        raise ValueError(f"integration lock must not redirect: {lock}")
    with lock.open("a+b") as stream:
        if stream.tell() == 0:
            stream.write(b"0")
            stream.flush()
        stream.seek(0)
        if sys.platform == "win32":
            import msvcrt

            try:
                msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
            except OSError as err:
                raise ValueError("another fanout command owns this integration checkout") from err
        else:
            import fcntl

            try:
                fcntl.flock(stream.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError as err:
                raise ValueError("another fanout command owns this integration checkout") from err
        try:
            yield
        finally:
            if sys.platform == "win32":
                stream.seek(0)
                msvcrt.locking(stream.fileno(), msvcrt.LK_UNLCK, 1)
            else:
                fcntl.flock(stream.fileno(), fcntl.LOCK_UN)


def _save(path: Path, state: Batch) -> None:
    fanout_retire.write_json(path, state)


def _load(path: Path, root: Path) -> Batch:
    value = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(value, dict) or value.get("version") != 1:
        raise ValueError("unsupported fanout journal")
    if value.get("root") != str(root) or value.get("batch") != path.parent.name:
        raise ValueError("journal belongs to a different integration checkout or batch")
    for key in ("base", "branch", "profile", "status"):
        if not isinstance(value.get(key), str) or not value[key]:
            raise ValueError(f"invalid batch {key}")
    if not _COMMIT.fullmatch(str(value["base"])):
        raise ValueError("invalid batch base revision")
    if value["profile"] not in _PROFILES:
        raise ValueError(f"invalid validation profile: {value['profile']}")
    if value["status"] not in _STATUSES:
        raise ValueError(f"invalid batch status: {value['status']}")
    if type(value.get("guest_validate")) is not bool:
        raise FanoutError("invalid guest validation flag")
    jobs = value.get("jobs")
    if jobs is not None and (type(jobs) is not int or jobs < 1):
        raise FanoutError("invalid validation job count")
    for key in ("revision", "validated_revision"):
        if key in value and (
            not isinstance(value[key], str) or not _COMMIT.fullmatch(value[key])
        ):
            raise ValueError(f"invalid local {key}")
    for key in ("qualify", "deferred", "lanes"):
        if not isinstance(value.get(key), list):
            raise FanoutError(f"invalid batch {key}")
    if not all(isinstance(item, str) for item in value["qualify"]):
        raise ValueError("invalid qualification commands")
    for command in value["qualify"]:
        validate._qualification(command)
    if not all(isinstance(item, str) for item in value["deferred"]):
        raise ValueError("invalid deferred checks")
    if "changed_paths" in value:
        changed = value["changed_paths"]
        if not isinstance(changed, list) or not all(isinstance(item, str) for item in changed):
            raise ValueError("invalid changed_paths list")
    if not isinstance(value.get("retired"), dict):
        raise FanoutError("invalid retirement journal")
    for lane in value["lanes"]:
        fanout_retire.validate_record(lane)
    return cast("Batch", value)


def _checkout(root: Path, state: Batch) -> None:
    if state["branch"] != "main":
        raise ValueError("completion requires main; initialize a new batch on main")
    top = _git(root, "rev-parse", "--show-toplevel")
    if top != root.as_posix() and Path(top).resolve() != root:
        raise ValueError("integration root is no longer a checkout")
    if _git(root, "symbolic-ref", "--short", "HEAD") != state["branch"]:
        raise ValueError("integration branch changed since batch initialization")
    _git(root, "merge-base", "--is-ancestor", state["base"], "HEAD")


def initialize(root: Path, args: argparse.Namespace, *, allow_dirty: bool = False) -> Batch:
    if _git(root, "symbolic-ref", "--short", "HEAD") != "main":
        raise ValueError(
            "initialize completion on main; select the worktree as a worker to merge and retire"
        )
    path = _location(root, args.batch) / "state.json"
    if path.exists():
        raise ValueError(f"batch already exists: {path}")
    if args.jobs is not None and args.jobs < 1:
        raise ValueError("--jobs must be positive")
    if args.full and args.guest:
        raise ValueError("--full already includes guest validation on Windows; omit --guest")
    for command in args.qualify:
        validate._qualification(command)
    _no_git_op(root) if allow_dirty else _clean(root)
    paths = [*args.worktree, *args.host_worktree]
    if len({str(worker.resolve()) for worker in paths}) != len(paths):
        raise ValueError("a worktree may appear only once in a batch")
    for worker in paths:
        if worker.resolve() == root:
            raise ValueError("integration checkout cannot be its own worker")
        _clean(worker)
    records = worktree.registered(root) if paths else []
    lanes = [
        asdict(fanout_retire.snapshot(root, worker, owned=owned, _records=records))
        for owned, selected in ((True, args.worktree), (False, args.host_worktree))
        for worker in selected
    ]
    state: Batch = {
        "version": 1,
        "batch": args.batch,
        "root": str(root),
        "base": _git(root, "rev-parse", "HEAD"),
        "branch": _git(root, "symbolic-ref", "--short", "HEAD"),
        "profile": "full" if args.full else "default",
        "guest_validate": bool(args.guest),
        "jobs": args.jobs,
        "qualify": list(args.qualify),
        "deferred": list(args.defer),
        "lanes": lanes,
        "retired": {},
        "status": "initialized",
    }
    _save(path, state)
    return state


def _merge_message(root: Path, lane: fanout_retire.LaneRecord) -> str:
    name = lane.branch or lane.lane
    latest = _git(root, "log", "-1", "--no-merges", "--format=%s", f"HEAD..{lane.head}")
    return f"Merge {name}: {latest}" if latest else f"Merge {name}"


def integrate(root: Path, state: Batch, path: Path) -> None:
    _checkout(root, state)
    for raw in state["lanes"]:
        lane = fanout_retire.validate_record(raw)
        if lane.path in state["retired"]:
            continue
        _clean(Path(lane.path))
        current = fanout_retire.snapshot(root, Path(lane.path), owned=lane.owned)
        if current != lane:
            raise ValueError(f"worker handoff changed; create a new batch: {lane.path}")
        if _git(root, "merge-base", lane.head, "HEAD") == lane.head:
            continue
        _clean(root)
        _git(root, "merge", "--no-ff", "-m", _merge_message(root, lane), lane.head)
        state["status"] = "integrating"
        _save(path, state)
    state["status"] = "integrated"
    _save(path, state)


def _prepare(root: Path, paths: list[str], message: str | None) -> None:
    """Repair derived plan summary; leave other findings to the integrator."""
    if bool(paths) != bool(message):
        raise ValueError("--path and --message must be supplied together")
    normalized: list[str] = []
    if paths:
        if _git(root, "diff", "--cached", "--name-only"):
            raise ValueError("index already contains staged changes; commit or unstage them first")
        for relative in paths:
            target = root / relative
            if (
                Path(relative).is_absolute()
                or not target.resolve().is_relative_to(root)
                or target.is_dir()
                or target.is_symlink()
                or target.is_junction()
            ):
                raise ValueError(
                    f"--path must name an individual file inside this checkout: {relative}"
                )
            normalized.append(target.relative_to(root).as_posix())
        print(_git(root, "status", "--short", "--untracked-files=all"), flush=True)
        for relative in normalized:
            print(_git(root, "--literal-pathspecs", "diff", "HEAD", "--", relative), flush=True)
            if not _git(root, "--literal-pathspecs", "ls-files", "--", relative):
                target = root / relative
                try:
                    preview = target.read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    print(
                        f"new binary file: {relative} ({target.stat().st_size} bytes; "
                        f"SHA-256 {hashing.file_sha256(target)})",
                        flush=True,
                    )
                else:
                    print(f"new file: {relative}\n{preview}", flush=True)
        _git(root, "--literal-pathspecs", "add", "--", *normalized)
    result = subprocess.run(
        [sys.executable, str(root / "tools" / "run.py"), "check", "--fix"],
        cwd=root,
        check=False,
        timeout=300,
    )
    if result.returncode:
        raise ValueError("repair/check reported findings; resolve them before finish")
    if paths:
        for relative in normalized:
            print(_git(root, "--literal-pathspecs", "diff", "--", relative), flush=True)
        _git(root, "--literal-pathspecs", "add", "--", *normalized)
        if _git(root, "diff", "--cached", "--name-only"):
            _git(root, "commit", "-m", cast("str", message))
    try:
        _clean(root)
    except ValueError as err:
        raise ValueError(
            f"{err}\nInspect diffs and commit explicitly by path before rerunning fanout finish."
        ) from err


def _changed_paths(root: Path, base: str, revision: str) -> list[str]:
    if base == revision:
        return []
    raw = worktree._git(root, "diff", "--name-only", "-z", "--no-renames", base, revision, "--")
    paths = sorted(set(raw.decode("utf-8").removesuffix("\0").split("\0")))
    return [] if paths == [""] else paths


def _validation_commands(root: Path, state: Batch) -> list[tuple[str, list[str]]]:
    host_cmd = [sys.executable, str(root / "tools" / "run.py"), "validate", "--candidate"]
    if state["profile"] == "full":
        host_cmd.append("--full")
    if state["jobs"] is not None:
        host_cmd.extend(["--jobs", str(state["jobs"])])
    for command in state["qualify"]:
        host_cmd.extend(["--qualify", command])
    commands: list[tuple[str, list[str]]] = [("candidate validation", host_cmd)]
    if state["guest_validate"] and state["profile"] != "full" and sys.platform == "win32":
        guest_cmd = [
            "wsl",
            "-u",
            "root",
            "-e",
            "python3",
            "-B",
            "tools/run.py",
            "validate",
            "--candidate",
        ]
        if state["jobs"] is not None:
            guest_cmd.extend(["--jobs", str(state["jobs"])])
        commands.append(("guest candidate validation", guest_cmd))
    return commands


def _validate(root: Path, state: Batch) -> None:
    for label, command in _validation_commands(root, state):
        print(f"Running {label}: {' '.join(command)}", flush=True)
        result = subprocess.run(command, cwd=root, check=False)
        if result.returncode:
            raise ValueError(f"{label} exited {result.returncode}; lanes were not retired")


def _settled(root: Path, state: Batch, revision: str) -> None:
    _checkout(root, state)
    _clean(root)
    if _git(root, "rev-parse", "HEAD") != revision:
        raise ValueError("integration revision changed during local validation or retirement")


def finish(root: Path, state: Batch, path: Path, args: argparse.Namespace) -> bool:
    _checkout(root, state)
    if state["status"] == "complete":
        _clean(root)
        revision = state.get("revision")
        if revision is None or revision != _git(root, "rev-parse", "HEAD"):
            raise ValueError("completed batch inputs changed; initialize a new batch")
        return True
    retiring = state["status"] == "retiring"
    if not retiring:
        integrate(root, state, path)
    validated = state.get("validated_revision")
    head = _git(root, "rev-parse", "HEAD")
    if retiring and not args.path and not args.message and validated == head:
        _clean(root)
        revision = head
    else:
        _prepare(root, args.path, args.message)
        revision = _git(root, "rev-parse", "HEAD")
    state["changed_paths"] = _changed_paths(root, state["base"], revision)
    if validated != revision:
        _validate(root, state)
        _settled(root, state, revision)
        state["validated_revision"] = revision
    else:
        _settled(root, state, revision)
    state["revision"] = revision
    state["status"] = "retiring"
    _save(path, state)
    for index, raw in enumerate(state["lanes"]):
        if index > 0:
            _settled(root, state, revision)
        lane = fanout_retire.validate_record(raw)
        if lane.path not in state["retired"]:
            state["retired"][lane.path] = fanout_retire.retire(
                root,
                lane,
                revision,
                path.parent / "retained",
            )
            _save(path, state)
    if state["lanes"]:
        _settled(root, state, revision)
    state["status"] = "complete"
    _save(path, state)
    return True


def complete(root: Path, args: argparse.Namespace, path: Path) -> Batch:
    """Initialize, integrate, repair, run candidate validation and retire in one command."""
    if bool(args.path) != bool(args.message):
        raise ValueError("--path and --message must be supplied together")
    if args.path and (args.worktree or args.host_worktree):
        raise ValueError(
            "--path and --message cannot be combined with worker lanes in complete; "
            "merge clean lanes first, then resume with fanout finish --path ... --message ..."
        )
    state = initialize(root, args, allow_dirty=bool(args.path))
    finish(root, state, path, args)
    return state


def _add_init_args(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        "--worktree",
        action="append",
        type=Path,
        default=[],
        help="batch-owned worktree to integrate and retire (repeatable)",
    )
    parser.add_argument(
        "--host-worktree",
        action="append",
        type=Path,
        default=[],
        help="host-owned worktree to integrate and retain (repeatable)",
    )
    parser.add_argument(
        "--full",
        action="store_true",
        help="run validate --candidate --full (includes WSL guest suite on Windows)",
    )
    parser.add_argument(
        "--guest",
        action="store_true",
        help="on Windows, also run default validate --candidate inside WSL after host validation",
    )
    parser.add_argument(
        "--qualify",
        action="append",
        default=[],
        metavar="COMMAND",
        help="append a quoted tools/run.py command to validate --candidate (repeatable)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="behavioral-test worker processes passed to validate --candidate",
    )
    parser.add_argument(
        "--defer",
        action="append",
        default=[],
        help="acceptance check tracked outside the local batch",
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(suggest_on_error=True, description=__doc__)
    subs = parser.add_subparsers(dest="command", required=True)
    init = subs.add_parser(
        "init",
        suggest_on_error=True,
        help="record completed worker handoffs and batch ownership",
    )
    _add_init_args(init)
    joining = subs.add_parser(
        "integrate",
        suggest_on_error=True,
        help="merge recorded worker commits, stopping on conflicts",
    )
    finishing = subs.add_parser(
        "finish",
        suggest_on_error=True,
        help="repair, run candidate validation and retire",
    )
    completing = subs.add_parser(
        "complete",
        suggest_on_error=True,
        help="init, integrate and finish a batch in one command",
    )
    _add_init_args(completing)
    for sub in (finishing, completing):
        sub.add_argument("--path", action="append", default=[], help="individual file to stage and commit")
        sub.add_argument("--message", help="commit message for explicitly selected --path files")
    status = subs.add_parser("status", suggest_on_error=True, help="read only the local journal")
    for sub in (init, joining, finishing, completing, status):
        sub.add_argument("batch")
    args = parser.parse_args(argv)
    path: Path | None = None
    try:
        root = find_root().resolve()
        path = _location(root, args.batch) / "state.json"
        with _exclusive(root):
            if args.command == "init":
                state = initialize(root, args)
            elif args.command == "complete":
                state = complete(root, args, path)
                print("Local batch complete. Remote pushes and hosted CI remain user-owned.")
            else:
                state = _load(path, root)
                if args.command == "integrate":
                    integrate(root, state, path)
                elif args.command == "finish":
                    finish(root, state, path, args)
                    print("Local batch complete. Remote pushes and hosted CI remain user-owned.")
            print(json.dumps(state, indent=2))
            print(f"Journal: {path}")
    except (OSError, ValueError, subprocess.SubprocessError) as err:
        print(f"fanout failed: {err}", file=sys.stderr)
        if args.command == "complete" and path is not None and path.exists():
            runner = "python" if sys.platform == "win32" else "python3"
            print(
                f"Resume after resolving with: {runner} tools/run.py fanout finish {args.batch}",
                file=sys.stderr,
            )
        return 1
    return 0
