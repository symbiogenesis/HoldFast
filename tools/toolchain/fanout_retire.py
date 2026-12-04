# SPDX-License-Identifier: Apache-2.0
"""Retire explicitly handed-off lanes, retaining outputs before non-forced removal."""

import contextlib
import json
import os
import re
import subprocess
import sys
from collections.abc import Callable
from dataclasses import asdict, dataclass
from pathlib import Path, PurePosixPath
from typing import Never, cast

from toolchain import atomic, hashing, proofenv
from toolchain.cli import worktree


class RetirementError(ValueError):
    """A retirement cannot establish ownership, integration or safe retention."""


@dataclass(frozen=True)
class LaneRecord:
    """Immutable handoff identity; ownership is declared by the batch integrator."""

    path: str
    head: str
    branch: str | None
    owned: bool
    lane: str
    lane_root: str
    primary: str
    admin: str


def write_json(path: Path, value: object) -> None:
    """Replace a durable JSON receipt atomically, flushing and fsyncing its bytes."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with (
        atomic.atomic_path(path) as pending,
        pending.open("w", encoding="utf-8", newline="\n") as stream,
    ):
        json.dump(value, stream, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())


def validate_record(value: object) -> LaneRecord:
    """Reject malformed persisted input before interpreting it as a filesystem path."""
    keys = set(LaneRecord.__dataclass_fields__)
    if not isinstance(value, dict) or set(value) != keys:
        raise RetirementError("invalid lane record fields")
    data = cast("dict[str, object]", value)
    strings = keys - {"branch", "owned"}
    if any(not isinstance(data[key], str) or not data[key] for key in strings):
        raise RetirementError("invalid lane record strings")
    if type(data["owned"]) is not bool or not (
        data["branch"] is None or (isinstance(data["branch"], str) and data["branch"])
    ):
        raise RetirementError("invalid lane ownership or branch")
    if not re.fullmatch(r"[0-9a-f]{40,64}", str(data["head"])):
        raise RetirementError("invalid lane commit")
    lane = str(data["lane"])
    if lane in {".", ".."} or any(char in lane for char in "/\\\0"):
        raise RetirementError("invalid lane name")
    return LaneRecord(
        str(data["path"]),
        str(data["head"]),
        cast("str | None", data["branch"]),
        data["owned"],
        lane,
        str(data["lane_root"]),
        str(data["primary"]),
        str(data["admin"]),
    )


def _git(root: Path, *args: str, allowed: tuple[int, ...] = (0,)) -> bytes:
    try:
        return worktree._git(root, *args, allowed=allowed)
    except worktree.WorktreeError as exc:
        raise RetirementError(str(exc)) from exc


def _registered(root: Path) -> list[worktree.Worktree]:
    try:
        return worktree.registered(root)
    except worktree.WorktreeError as exc:
        raise RetirementError(str(exc)) from exc


def _plain(path: Path, safe_dirs: set[Path] | None = None) -> None:
    """Check each existing component without traversing a link or a mounted child."""
    if not path.is_absolute() or path.resolve() != path:
        raise RetirementError(f"path redirects or is not absolute: {path}")
    if path.is_symlink() or path.is_junction():
        raise RetirementError(f"path contains a link or junction: {path}")
    if safe_dirs is None:
        for part in path.parents:
            if part.is_symlink() or part.is_junction():
                raise RetirementError(f"path contains a link or junction: {part}")
        return
    unverified: list[Path] = []
    for part in path.parents:
        if part in safe_dirs:
            break
        if part.is_symlink() or part.is_junction():
            raise RetirementError(f"path contains a link or junction: {part}")
        unverified.append(part)
    safe_dirs.update(unverified)


def _lexists(path: Path) -> bool:
    try:
        path.lstat()
    except OSError:
        return False
    return True


def _contained(owner: Path, path: Path) -> None:
    _plain(owner)
    _plain(owner / worktree.DIRECTORY)
    _plain(path)
    if (
        path.parent != owner / worktree.DIRECTORY
        or path.is_mount()
        or (owner / worktree.DIRECTORY).is_mount()
    ):
        raise RetirementError(
            f"retirement requires a direct child of {owner / worktree.DIRECTORY}: {path}"
        )


def _clean(path: Path) -> None:
    if _git(path, "status", "--porcelain=v1", "--untracked-files=all", "--ignore-submodules=none"):
        raise RetirementError(f"worker is dirty, including untracked files: {path}")


def _unlistable(error: OSError) -> Never:
    raise RetirementError(
        f"directory cannot be listed: {error.filename} ({error.strerror or error})"
    ) from error


def _tree_safe(path: Path, *, checkout: bool = False) -> list[Path]:
    """Do not traverse links; retain relative internal links with their real targets.

    A directory that cannot be listed, whether for its permissions or for want of a
    descriptor, refuses naming it and the cause: what it holds, a nested repository or
    a producer's `*.lock`, is unknown, so passing over it would vouch for it.
    """
    found: list[Path] = []
    if not path.exists():
        return found
    _plain(path)
    for directory, dirs, files in os.walk(path, onerror=_unlistable, followlinks=False):
        current = Path(directory)
        for name in dirs[:]:
            child = current / name
            if checkout and name == ".git":
                raise RetirementError(f"nested repository must be retained separately: {child}")
            if child.is_junction() or child.is_mount():
                raise RetirementError(f"output directory redirects or is mounted: {child}")
            if child.is_symlink():
                if (
                    child.readlink().is_absolute()
                    or name.endswith(".lock")
                    or not child.resolve(strict=True).is_relative_to(path)
                ):
                    raise RetirementError(f"output directory redirects outside its tree: {child}")
                # Python venv lib64 -> lib is retained by the enclosing rename.
                # Its real target is traversed, and its locks held, independently below.
                dirs.remove(name)
                continue
            found.append(child)
        for name in files:
            child = current / name
            if checkout and name == ".git" and current != path:
                raise RetirementError(f"nested checkout must be retired separately: {child}")
            found.append(child)
    return found


def snapshot(
    root: Path,
    path: Path,
    owned: bool = True,
    *,
    _records: list[worktree.Worktree] | None = None,
) -> LaneRecord:
    """Freeze Git's identity for one explicitly selected, available worker checkout."""
    _plain(path)
    try:
        records = worktree.registered(root) if _records is None else _records
        owner = worktree._primary_from_records(records)
        record = next((item for item in records[1:] if Path(item.path) == path), None)
        if record is None or not bool(record.lane) or not bool(record.lane_root):
            raise RetirementError(f"not a dedicated registered checkout: {path}")
        _, admin = worktree._verify_details(
            root,
            path,
            record.head,
            branch=record.branch,
            exact=True,
            _records=records,
        )
        if owned:
            _contained(owner, path)
        return LaneRecord(
            str(path),
            record.head,
            record.branch,
            owned,
            record.lane,
            record.lane_root,
            str(owner),
            str(admin.resolve()),
        )
    except worktree.WorktreeError as exc:
        raise RetirementError(str(exc)) from exc


def _write(path: Path, value: dict[str, object]) -> None:
    _plain(path)
    write_json(path, value)


def _archive(root: Path, record: LaneRecord, archive_root: Path) -> tuple[Path, str]:
    _plain(root)
    _plain(archive_root)
    allowed = root / "out" / "fanout"
    if not archive_root.is_relative_to(allowed) or archive_root == allowed:
        raise RetirementError(f"retention destination must be beneath {allowed}")
    path = Path(record.path)
    if archive_root.is_relative_to(path):
        raise RetirementError("retention destination is inside the retiring worktree")
    digest = hashing.sha256_bytes(json.dumps(asdict(record), sort_keys=True).encode())[:16]
    destination = archive_root / f"{record.lane}-{digest}"
    _plain(destination)
    # Include the integration identity: equal batch labels in separate checkouts do
    # not share a native archive. Only the native helper examines native outputs.
    batch = hashing.sha256_bytes(str(archive_root).encode())[:20]
    return destination, batch


def _check_identity(
    root: Path,
    record: LaneRecord,
    revision: str,
    *,
    records: list[worktree.Worktree] | None = None,
) -> bool:
    """Return whether the original checkout remains; never repair changed identity."""
    try:
        if records is None:
            records = worktree.registered(root)
        if str(worktree._primary_from_records(records)) != record.primary:
            raise RetirementError("record belongs to another primary checkout")
        path = Path(record.path)
        _contained(Path(record.primary), path)
        if root.resolve() == path:
            raise RetirementError("the integration checkout cannot retire itself")
        _git(root, "merge-base", "--is-ancestor", record.head, revision)
        matches = [item for item in records if Path(item.path) == path]
        if not matches:
            if path.exists():
                raise RetirementError("removed worktree path has been recreated")
            return False
        current = matches[0]
        if current.locked or current.prunable:
            raise RetirementError("worktree is locked or unavailable")
        if (current.head, current.branch, current.lane, current.lane_root) != (
            record.head,
            record.branch,
            record.lane,
            record.lane_root,
        ):
            raise RetirementError("worker HEAD, branch or output lane changed after handoff")
        verified = snapshot(root, path, owned=True, _records=records)
        if verified != record:
            raise RetirementError("worker administrative identity changed after handoff")
        for item in records:
            child = Path(item.path)
            if child != path and child.is_relative_to(path):
                raise RetirementError(f"nested registered worktree must remain: {child}")
        _clean(path)
        _tree_safe(path, checkout=True)
    except worktree.WorktreeError as exc:
        raise RetirementError(str(exc)) from exc
    return True


def _branch_safe(
    root: Path,
    record: LaneRecord,
    revision: str,
    *,
    removing: bool,
    records: list[worktree.Worktree] | None = None,
) -> bool:
    if record.branch is None:
        return False
    ref = f"refs/heads/{record.branch}"
    current = _git(root, "rev-parse", "--verify", "--quiet", ref, allowed=(0, 1)).decode().strip()
    if not current:
        if removing:
            raise RetirementError("worker branch disappeared before removal")
        return False
    if current != record.head:
        raise RetirementError("worker branch changed after handoff")
    if current != revision:
        _git(root, "merge-base", "--is-ancestor", current, revision)
    for item in records if records is not None else _registered(root):
        if item.branch == record.branch and (not removing or item.path != record.path):
            raise RetirementError(f"worker branch is checked out at {item.path}")
    return True


def _retain_host(path: Path, destination: Path, retaining: Callable[[str], None]) -> None:
    """Move each ignored output Git lists beneath `destination`, ancestors first,
    passing each target to `retaining` before its move.

    Git lists a directory whose own `.gitignore` ignores `*`, as ruff's cache does,
    together with entries inside it, which travel with the directory: an entry beneath
    one this pass moved is passed over, and any other target that exists refuses.
    """
    ignored = _git(
        path,
        "ls-files",
        "--others",
        "--ignored",
        "--exclude-standard",
        "--directory",
        "-z",
    )
    entries: list[Path] = []
    for raw in ignored.split(b"\0"):
        if not raw:
            continue
        relative = Path(os.fsdecode(raw).rstrip("/"))
        if relative.is_absolute() or ".." in relative.parts:
            raise RetirementError("Git returned an escaping ignored output")
        entries.append(relative)
    moved: set[Path] = set()
    safe_dirs: set[Path] = set()
    for relative in sorted(entries, key=lambda entry: entry.parts):
        if not moved.isdisjoint(relative.parents):
            continue
        source, target = path / relative, destination / "checkout" / relative
        _plain(source.parent, safe_dirs)
        _plain(target, safe_dirs)
        if source.is_dir():
            _tree_safe(source)
        if target.exists() or target.is_symlink():
            raise RetirementError(f"retained output already exists; review before resuming: {target}")
        target.parent.mkdir(parents=True, exist_ok=True)
        retaining(str(target))
        source.rename(target)
        moved.add(relative)


def _guest(record: LaneRecord, batch: str, root: Path) -> dict[str, object]:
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
        raise RetirementError(f"native output retention could not launch WSL: {exc}") from exc
    if done.returncode:
        raise RetirementError(f"native output retention refused: {done.stderr.strip()}")
    result = json.loads(done.stdout)
    if not isinstance(result, dict):
        raise RetirementError("native output retention returned invalid evidence")
    return cast("dict[str, object]", result)


def _native_locks(source: Path) -> set[Path]:
    """Select the lane root, adjacent lock, and all `*.lock` entries beneath `source`."""
    if not _lexists(source):
        return set()
    lock_paths: set[Path] = {source}
    if source.is_dir():
        lock_paths.update(path for path in _tree_safe(source) if path.name.endswith(".lock"))
    adjacent = source.parent / f"{source.name}.lock"
    if _lexists(adjacent):
        lock_paths.add(adjacent)
    return lock_paths


def _names_now(path: Path) -> tuple[int, int] | None:
    """The file a selected lock path names now, or None once it is gone."""
    try:
        status = path.lstat()
    except FileNotFoundError, NotADirectoryError:
        return None
    return status.st_dev, status.st_ino


def retain_native(lane: str, lane_root: str, batch: str) -> dict[str, object]:
    """Run only on the native guest; retain `lane-<lane>` while holding live locks."""
    if sys.platform == "win32":
        raise RetirementError("native output retention must run through the guest")
    import fcntl

    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", lane) or lane in {".", ".."}:
        raise RetirementError("invalid native lane")
    if not re.fullmatch(r"[a-f0-9]{20}", batch):
        raise RetirementError("invalid native batch")
    source = Path(lane_root)
    if not PurePosixPath(lane_root).is_absolute() or source.name != f"lane-{lane}":
        raise RetirementError("native lane root does not match the handoff")
    _plain(source)
    kind = proofenv.filesystem(source)
    if not kind or kind in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS:
        raise RetirementError(
            f"retention requires a persistent native filesystem: {source} ({kind})"
        )
    destination = source.parent / "fanout-retained" / batch / lane
    _plain(destination)
    targets = [(source, destination / "lane")] if source.exists() else []
    for before, after in targets:
        _plain(before)
        if before.is_mount() or after.exists() or after.is_symlink():
            raise RetirementError(
                f"native output or retained destination needs review: {before}, {after}"
            )
    lock_paths = _native_locks(source)
    with contextlib.ExitStack() as stack:
        opened: dict[Path, tuple[int, int]] = {}
        held: set[tuple[int, int]] = set()
        for path in sorted(lock_paths):
            _plain(path)
            if path.is_symlink() or path.is_junction():
                raise RetirementError(f"lock redirects: {path}")
            if not path.is_file() and not path.is_dir():
                raise RetirementError(f"native output is not a regular file or directory: {path}")
            try:
                fd = os.open(path, os.O_RDONLY)
                stack.callback(os.close, fd)
                status = os.fstat(fd)
                opened[path] = status.st_dev, status.st_ino
                if opened[path] not in held:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    held.add(opened[path])
            except BlockingIOError as exc:
                raise RetirementError(f"native output lock is active: {path}") from exc
            except OSError as exc:
                raise RetirementError(
                    f"native output lock cannot be taken: {path} "
                    f"({exc.strerror or exc}; {len(lock_paths)} locks needed)"
                ) from exc
        again = _native_locks(source)
        changed = (lock_paths ^ again) | {
            path for path in lock_paths & again if _names_now(path) != opened[path]
        }
        if changed:
            raise RetirementError(
                "native output locks changed while retirement took them: "
                + ", ".join(str(path) for path in sorted(changed))
            )
        for before, after in targets:
            _plain(before)
            _plain(after)
            try:
                after.parent.mkdir(parents=True, exist_ok=True)
                before.rename(after)
            except OSError as exc:
                raise RetirementError(
                    f"native output cannot be moved: {before} -> {after} ({exc.strerror or exc})"
                ) from exc
    return {"archive": str(destination), "retained": [str(after) for _, after in targets]}


def retire(root: Path, record: LaneRecord, revision: str, archive_root: Path) -> dict[str, object]:
    """Retain outputs, remove one worktree, then prune only its unchanged merged branch.

    A durable receipt precedes removal. If interrupted after Git removes the checkout,
    a retry recognizes that receipt and still checks branch identity and ancestry.
    The receipt names each host output before it moves, and a retry keeps the native
    outputs an earlier pass moved, so a retirement interrupted while retaining still
    records each output once. Refusals preserve everything that has not already been
    safely archived.
    """
    validate_record(asdict(record))
    if not record.owned:
        return {"status": "retained-host-managed", "path": record.path, "branch": record.branch}
    revision = worktree._commit(root, revision)
    destination, batch = _archive(root, record, archive_root)
    receipt_path = destination / "retirement.json"
    receipt: dict[str, object] = {"record": asdict(record), "revision": revision, "phase": "prepared"}
    previous = receipt_path.exists()
    if previous:
        loaded = json.loads(receipt_path.read_text(encoding="utf-8"))
        if not isinstance(loaded, dict) or loaded.get("record") != asdict(record):
            raise RetirementError("retirement receipt belongs to another handoff")
        receipt = cast("dict[str, object]", loaded)
    records = _registered(root)
    present = _check_identity(root, record, revision, records=records)
    branch_exists = _branch_safe(root, record, revision, removing=present, records=records)
    if not present and (
        not previous or receipt.get("phase") not in {"removing", "removed", "complete"}
    ):
        raise RetirementError("missing worker has no durable removal receipt")
    destination.mkdir(parents=True, exist_ok=True)
    if present:
        _write(receipt_path, receipt)
        earlier = receipt.get("native")
        native = _guest(record, batch, root)
        if isinstance(earlier, dict) and earlier.get("retained"):
            kept = cast("list[str]", earlier["retained"])
            added = [
                target
                for target in cast("list[str]", native.get("retained", []))
                if target not in kept
            ]
            native = {**native, "retained": kept + added}
        receipt["native"] = native
        _write(receipt_path, receipt)
        retained = cast("list[str]", receipt.setdefault("retained", []))

        def retaining(target: str) -> None:
            if target not in retained:
                retained.append(target)
                _write(receipt_path, receipt)

        _retain_host(Path(record.path), destination, retaining)
        receipt["retained"] = [target for target in retained if _lexists(Path(target))]
        fresh = _registered(root)
        _check_identity(root, record, revision, records=fresh)
        _branch_safe(root, record, revision, removing=True, records=fresh)
        receipt["phase"] = "removing"
        _write(receipt_path, receipt)
        _git(root, "worktree", "remove", "--", record.path)
        receipt["phase"] = "removed"
        _write(receipt_path, receipt)
    if branch_exists:
        _branch_safe(root, record, revision, removing=False)
        _git(root, "branch", "-d", "--", cast("str", record.branch))
    receipt.update({"phase": "complete", "revision": revision})
    _write(receipt_path, receipt)
    return {
        "status": "retired",
        "path": record.path,
        "branch": record.branch,
        "archive": str(destination),
        "native": receipt.get("native"),
        "retained": receipt.get("retained", []),
        "revision": revision,
    }
