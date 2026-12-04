# SPDX-License-Identifier: Apache-2.0
"""Retirement checks ownership, ancestry, retention and interrupted removal in real Git."""

import json
import os
import sys
from collections.abc import Callable
from dataclasses import asdict, replace
from pathlib import Path
from unittest.mock import patch

from tests.fanout_fixture import sandbox_tree
from tests.harness import Case, ensure
from tests.test_worktree import _commit, _git
from toolchain import fanout_retire as retire
from toolchain.cli import worktree

INDEPENDENT_CASES = True

FILES = {".gitignore": "/.worktrees/\n/out/\n", "README.md": "fixture\n"}


def _worker(root: Path) -> tuple[Path, retire.LaneRecord, str, Path]:
    base = _commit(root)
    worktree.create(root, "worker", base)
    path = root / ".worktrees" / "worker"
    return (
        path,
        retire.snapshot(root, path),
        base,
        root / "out" / "fanout" / "batch" / "retained",
    )


def _refused(action: Callable[[], object], fragment: str = "") -> None:
    try:
        action()
    except retire.RetirementError as exc:
        ensure(fragment in str(exc), f"expected {fragment!r} in {exc!r}")
    else:
        raise AssertionError(f"must refuse {fragment}")


def _retains_outputs_and_repeats() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest", return_value={"retained": []}):
        path, record, _base, archive = _worker(root)
        (path / "README.md").write_text("integrated worker contribution\n", encoding="utf-8")
        _git(path, "add", "README.md")
        _commit(path, "worker contribution")
        record = retire.snapshot(root, path)
        _git(root, "merge", "--no-ff", "-m", "integrate worker", "work/worker")
        revision = _git(root, "rev-parse", "HEAD")
        output = path / "out" / "evidence.json"
        output.parent.mkdir()
        output.write_text("important evidence\n", encoding="utf-8")
        result = retire.retire(root, record, revision, archive)
        ensure(result["status"] == "retired" and not path.exists(), "clean lane is removed")
        retained = Path(str(result["archive"])) / "checkout" / "out" / "evidence.json"
        ensure(
            retained.read_text(encoding="utf-8") == "important evidence\n",
            "ignored evidence survives",
        )
        ensure(not _git(root, "branch", "--list", "work/worker"), "merged unchanged branch is removed")
        ensure(retire.retire(root, record, revision, archive) == result, "completed receipt resumes safely")


_RENAME = Path.rename


def _dies_moving_cache(source: Path, target: Path) -> Path:
    if source.name == ".ruff_cache":
        raise OSError("simulated process death between two retained outputs")
    return _RENAME(source, target)


def _retain_nested_cache(interrupted: bool) -> None:
    with (
        sandbox_tree({**FILES, "tools/keep.py": "# fixture\n"}) as root,
        patch.object(retire, "_guest", return_value={}),
    ):
        path, record, revision, archive = _worker(root)
        cache = path / "tools" / ".ruff_cache"
        (cache / "0.17.6").mkdir(parents=True)
        (cache / ".gitignore").write_text("*\n", encoding="utf-8")
        (cache / "CACHEDIR.TAG").write_text("Signature: fixture\n", encoding="utf-8")
        (cache / "0.17.6" / "entry").write_bytes(b"cached")
        (path / "out").mkdir()
        (path / "out" / "evidence.json").write_text("evidence\n", encoding="utf-8")
        listed = _git(
            path,
            "ls-files",
            "--others",
            "--ignored",
            "--exclude-standard",
            "--directory",
        ).splitlines()
        ensure(
            {"tools/.ruff_cache/", "tools/.ruff_cache/.gitignore"} <= set(listed),
            f"precondition: Git lists the directory and entries inside it, got {listed}",
        )
        if interrupted:
            with patch.object(Path, "rename", _dies_moving_cache):
                try:
                    retire.retire(root, record, revision, archive)
                except OSError:
                    pass
                else:
                    raise AssertionError("the interruption must occur")
            ensure(
                cache.is_dir() and not (path / "out").exists(),
                "precondition: one output moved before the interruption",
            )
            planted = (
                retire._archive(root, record, archive)[0]
                / "checkout"
                / "tools"
                / ".ruff_cache"
            )
            planted.mkdir(parents=True)
            _refused(
                lambda: retire.retire(root, record, revision, archive),
                "retained output already exists",
            )
            ensure(cache.is_dir(), "a target that existed before the pass leaves its output in place")
            planted.rmdir()
        result = retire.retire(root, record, revision, archive)
        saved = Path(str(result["archive"])) / "checkout"
        ensure(
            result["status"] == "retired"
            and not path.exists()
            and (saved / "tools" / ".ruff_cache" / "0.17.6" / "entry").read_bytes() == b"cached"
            and (saved / "tools" / ".ruff_cache" / ".gitignore").is_file()
            and (saved / "out" / "evidence.json").is_file(),
            f"the {'resumed' if interrupted else 'clean'} retention moves the directory with its entries",
        )
        recorded = [str(saved / "out"), str(saved / "tools" / ".ruff_cache")]
        receipt = json.loads(
            (Path(str(result["archive"])) / "retirement.json").read_text(encoding="utf-8")
        )
        ensure(
            result["retained"] == recorded and receipt["retained"] == recorded,
            f"retention records each moved output once, got {result['retained']} and {receipt['retained']}",
        )


def _nested_ignored_directory() -> None:
    for interrupted in (False, True):
        _retain_nested_cache(interrupted)


def _output_gone_before_resume() -> None:
    with (
        sandbox_tree({**FILES, "tools/keep.py": "# fixture\n"}) as root,
        patch.object(retire, "_guest", return_value={}),
    ):
        path, record, revision, archive = _worker(root)
        cache = path / "tools" / ".ruff_cache"
        cache.mkdir()
        (cache / ".gitignore").write_text("*\n", encoding="utf-8")
        receipt_path = retire._archive(root, record, archive)[0] / "retirement.json"
        with patch.object(Path, "rename", _dies_moving_cache):
            try:
                retire.retire(root, record, revision, archive)
            except OSError:
                pass
            else:
                raise AssertionError("the interruption must occur")
        target = str(receipt_path.parent / "checkout" / "tools" / ".ruff_cache")
        saved = json.loads(receipt_path.read_text(encoding="utf-8"))
        ensure(
            saved.get("retained") == [target] and cache.is_dir(),
            f"precondition: the output is named before its move, got {saved}",
        )
        (cache / ".gitignore").unlink()
        cache.rmdir()
        result = retire.retire(root, record, revision, archive)
        saved = json.loads(receipt_path.read_text(encoding="utf-8"))
        ensure(
            result["status"] == "retired" and result["retained"] == [] and saved["retained"] == [],
            f"an output gone before the resumed pass is not recorded, got {result['retained']}",
        )


def _native_receipt_survives_resume() -> None:
    moved_to = "/native/fanout-retained/b/worker"
    lane = f"{moved_to}/lane"
    first = {"archive": moved_to, "retained": [lane]}
    later = {"archive": moved_to, "retained": []}
    with (
        sandbox_tree(FILES) as root,
        patch.object(retire, "_guest", side_effect=[dict(first), dict(later)]) as native,
    ):
        path, record, revision, archive = _worker(root)
        receipt_path = retire._archive(root, record, archive)[0] / "retirement.json"
        with patch.object(retire, "_retain_host", side_effect=OSError("simulated process death")):
            try:
                retire.retire(root, record, revision, archive)
            except OSError:
                pass
            else:
                raise AssertionError("the interruption must occur")
        saved = json.loads(receipt_path.read_text(encoding="utf-8"))
        ensure(
            path.exists() and saved["native"] == first,
            f"precondition: the interrupted pass recorded its native outputs, got {saved}",
        )
        result = retire.retire(root, record, revision, archive)
        saved = json.loads(receipt_path.read_text(encoding="utf-8"))
        ensure(
            native.call_count == 2
            and result["status"] == "retired"
            and result["native"] == first
            and saved["native"] == first,
            f"the resumed receipt keeps the native outputs the first pass moved, got {result['native']}",
        )


def _dirty_and_unintegrated() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest") as native:
        path, record, revision, archive = _worker(root)
        (path / "untracked.txt").write_text("unfinished", encoding="utf-8")
        _refused(lambda: retire.retire(root, record, revision, archive), "dirty")
        (path / "untracked.txt").unlink()
        (path / "README.md").write_text("modified", encoding="utf-8")
        _refused(lambda: retire.retire(root, record, revision, archive), "dirty")
        _git(path, "add", "README.md")
        _commit(path)
        new_record = retire.snapshot(root, path)
        _refused(lambda: retire.retire(root, new_record, revision, archive))
        ensure(path.exists(), "unmerged work remains")
        native.assert_not_called()


def _changed_identity_and_locked() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest") as native:
        path, record, revision, archive = _worker(root)
        _git(root, "worktree", "lock", str(path))
        _refused(lambda: retire.retire(root, record, revision, archive), "locked")
        _git(root, "worktree", "unlock", str(path))
        _git(path, "branch", "-m", "changed-worker")
        _refused(lambda: retire.retire(root, record, revision, archive), "changed")
        native.assert_not_called()


def _host_owned_and_outside() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest") as native:
        path, record, revision, archive = _worker(root)
        result = retire.retire(root, replace(record, owned=False), revision, archive)
        ensure(
            result["status"] == "retained-host-managed" and path.exists(),
            "host lifecycle is retained",
        )
        _refused(
            lambda: retire.retire(root, record, revision, root / "unowned"),
            "retention destination",
        )
        outside = root / "native-managed"
        _git(root, "worktree", "add", "--detach", str(outside), revision)
        (root / ".gitignore").write_text(
            FILES[".gitignore"] + "/native-managed/\n",
            encoding="utf-8",
        )
        _refused(lambda: retire.snapshot(root, outside), "direct child")
        saved = retire.snapshot(root, outside, owned=False)
        ensure(not saved.owned, "host-owned handoff is accepted outside default root")
        native.assert_not_called()


def _nested_repository() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest") as native:
        path, record, revision, archive = _worker(root)
        nested = path / "out" / "other-repo"
        nested.mkdir(parents=True)
        _git(nested, "init", "-q")
        _refused(lambda: retire.retire(root, record, revision, archive), "nested repository")
        ensure(nested.exists(), "ignored nested repository remains")
        native.assert_not_called()


def _interrupted_after_git_remove() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest", return_value={}):
        path, record, revision, archive = _worker(root)
        original = retire._write

        def interrupted(destination: Path, receipt: dict[str, object]) -> None:
            if receipt["phase"] == "removed":
                raise OSError("simulated process death after worktree removal")
            original(destination, receipt)

        with patch.object(retire, "_write", side_effect=interrupted):
            try:
                retire.retire(root, record, revision, archive)
            except OSError:
                pass
            else:
                raise AssertionError("interruption must occur")
        ensure(
            not path.exists() and bool(_git(root, "branch", "--list", "work/worker")),
            "removal receipt precedes Git",
        )
        result = retire.retire(root, record, revision, archive)
        ensure(result["status"] == "retired", "resume can finish only the recorded branch")


def _branch_moved_after_removal() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest", return_value={}):
        path, record, revision, archive = _worker(root)
        original = retire._git

        def refused_branch(where: Path, *args: str, allowed: tuple[int, ...] = (0,)) -> bytes:
            if args[:2] == ("branch", "-d"):
                raise retire.RetirementError("simulated branch deletion refusal")
            return original(where, *args, allowed=allowed)

        with patch.object(retire, "_git", side_effect=refused_branch):
            _refused(lambda: retire.retire(root, record, revision, archive), "deletion refusal")
        ensure(not path.exists(), "non-forced branch refusal keeps the branch and receipt")
        changed = _commit(root)
        _git(root, "branch", "-f", "work/worker", changed)
        _refused(lambda: retire.retire(root, record, changed, archive), "branch changed")
        ensure(bool(_git(root, "branch", "--list", "work/worker")), "changed branch is retained")


def _missing_without_receipt() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest") as native:
        path, record, revision, archive = _worker(root)
        _git(root, "worktree", "remove", str(path))
        _refused(
            lambda: retire.retire(root, record, revision, archive),
            "no durable removal receipt",
        )
        ensure(
            bool(_git(root, "branch", "--list", "work/worker")),
            "unrecorded disappearance cannot prune",
        )
        native.assert_not_called()


def _symlink_escape() -> None:
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest") as native:
        path, record, revision, archive = _worker(root)
        outside = root / "external"
        outside.mkdir()
        (outside / "valuable.txt").write_text("preserve", encoding="utf-8")
        (path / "out").symlink_to(outside, target_is_directory=True)
        _refused(lambda: retire.retire(root, record, revision, archive))
        ensure((outside / "valuable.txt").exists(), "escaping link target is never touched")
        native.assert_not_called()


def _records() -> None:
    with sandbox_tree(FILES) as root:
        _, record, _, _ = _worker(root)
        ensure(retire.validate_record(asdict(record)) == record, "saved record validates")
        _refused(lambda: retire.validate_record({**asdict(record), "owned": "yes"}), "ownership")
        _refused(lambda: retire.validate_record({**asdict(record), "lane": "../escape"}), "lane name")
        _refused(lambda: retire.validate_record({**asdict(record), "head": "HEAD"}), "commit")


def _hold(fd: int) -> None:
    if sys.platform == "win32":
        raise AssertionError("flock is POSIX-only; the native lock cases run in the guest")
    import fcntl

    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)


def _native_outputs_and_lock() -> None:
    with (
        sandbox_tree(FILES) as root,
        patch.object(retire.proofenv, "filesystem", return_value="ext4"),
    ):
        lane = root / "build" / "lane-worker"
        lane.mkdir(parents=True)
        (lane / "result.bin").write_bytes(b"proof")
        lock = lane / "qualification.lock"
        lock.write_text("", encoding="utf-8")
        with lock.open() as handle:
            _hold(handle.fileno())
            _refused(lambda: retire.retain_native("worker", str(lane), "a" * 20), "lock is active")
        ensure((lane / "result.bin").exists(), "locked native lane is unchanged")
        result = retire.retain_native("worker", str(lane), "a" * 20)
        archive = Path(str(result["archive"]))
        ensure(
            not lane.exists() and (archive / "lane" / "result.bin").read_bytes() == b"proof",
            "native build retained",
        )
        ensure(
            retire.retain_native("worker", str(lane), "a" * 20)["retained"] == [],
            "native retry is idempotent",
        )


def _native_locks_taken_late() -> None:
    with (
        sandbox_tree(FILES) as root,
        patch.object(retire.proofenv, "filesystem", return_value="ext4"),
    ):
        lane = root / "build" / "lane-worker"
        lane.mkdir(parents=True)
        (lane / "result.bin").write_bytes(b"proof")
        late, walk = lane / "late.lock", retire._tree_safe
        held: list[int] = []

        def racing(path: Path, *, checkout: bool = False) -> list[Path]:
            found = walk(path, checkout=checkout)
            if path == lane and not held:
                late.write_text("", encoding="utf-8")
                held.append(os.open(late, os.O_RDONLY))
                _hold(held[-1])
            return found

        try:
            with patch.object(retire, "_tree_safe", side_effect=racing):
                _refused(
                    lambda: retire.retain_native("worker", str(lane), "6" * 20),
                    f"native output locks changed while retirement took them: {late}",
                )
        finally:
            for fd in held:
                os.close(fd)
        ensure((lane / "result.bin").exists(), "a lane whose late.lock was taken late stays in place")


def _native_hard_linked_locks() -> None:
    with (
        sandbox_tree(FILES) as root,
        patch.object(retire.proofenv, "filesystem", return_value="ext4"),
    ):
        lane = root / "build" / "lane-worker"
        cached = lane / "uv-cache" / "archive-v0" / "entry" / "shared.lock"
        installed = lane / "venv-linux" / "lib" / "shared.lock"
        for folder in (cached.parent, installed.parent):
            folder.mkdir(parents=True)
        cached.write_text("", encoding="utf-8")
        os.link(cached, installed)
        ensure(
            cached.stat().st_ino == installed.stat().st_ino,
            "precondition: the two links name one file",
        )
        for link in (cached, installed):
            with link.open() as handle:
                _hold(handle.fileno())
                _refused(
                    lambda: retire.retain_native("worker", str(lane), "7" * 20),
                    "native output lock is active",
                )
            ensure(
                cached.exists() and installed.exists(),
                f"a lock held through {link} keeps the lane in place",
            )
        result = retire.retain_native("worker", str(lane), "7" * 20)
        saved = Path(str(result["archive"])) / "lane"
        ensure(
            not lane.exists()
            and (saved / cached.relative_to(lane)).stat().st_ino
            == (saved / installed.relative_to(lane)).stat().st_ino,
            "the idle lane retires with both links to its lock",
        )


def _native_lock_replaced_late() -> None:
    with (
        sandbox_tree(FILES) as root,
        patch.object(retire.proofenv, "filesystem", return_value="ext4"),
    ):
        lane = root / "build" / "lane-worker"
        lane.mkdir(parents=True)
        (lane / "result.bin").write_bytes(b"proof")
        lock, walk = lane / "qualification.lock", retire._tree_safe
        lock.write_text("", encoding="utf-8")
        walks: list[Path] = []
        held: list[int] = []

        def racing(path: Path, *, checkout: bool = False) -> list[Path]:
            walks.append(path)
            if walks.count(lane) == 2:
                lock.unlink()
                lock.write_text("", encoding="utf-8")
                held.append(os.open(lock, os.O_RDONLY))
                _hold(held[-1])
            return walk(path, checkout=checkout)

        try:
            with patch.object(retire, "_tree_safe", side_effect=racing):
                _refused(
                    lambda: retire.retain_native("worker", str(lane), "9" * 20),
                    f"native output locks changed while retirement took them: {lock}",
                )
        finally:
            for fd in held:
                os.close(fd)
        ensure(len(held) == 1, "precondition: the lock was replaced as the selection was repeated")
        ensure((lane / "result.bin").exists(), "a lane whose lock was replaced late stays in place")


def _venv_links_and_target_locks() -> None:
    with (
        sandbox_tree(FILES) as root,
        patch.object(retire.proofenv, "filesystem", return_value="ext4"),
    ):
        lane = root / "build" / "lane-worker"
        library = lane / "venv-linux" / "lib"
        library.mkdir(parents=True)
        (library.parent / "lib64").symlink_to("lib", target_is_directory=True)
        lock = library / "active.lock"
        lock.write_text("", encoding="utf-8")
        with lock.open() as handle:
            _hold(handle.fileno())
            _refused(lambda: retire.retain_native("worker", str(lane), "c" * 20), "lock is active")
        result = retire.retain_native("worker", str(lane), "c" * 20)
        saved = Path(str(result["archive"])) / "lane" / "venv-linux"
        ensure(
            (saved / "lib64").is_symlink() and (saved / "lib64").resolve() == saved / "lib",
            "relative environment link and target survive together",
        )
    with sandbox_tree(FILES) as root, patch.object(retire, "_guest", return_value={}):
        path, record, revision, archive = _worker(root)
        library = path / "out" / "venv-linux" / "lib"
        library.mkdir(parents=True)
        (library.parent / "lib64").symlink_to("lib", target_is_directory=True)
        result = retire.retire(root, record, revision, archive)
        saved = Path(str(result["archive"])) / "checkout" / "out" / "venv-linux"
        ensure((saved / "lib64").resolve() == saved / "lib", "checkout environment link retained")


def _native_filesystem_policy() -> None:
    with sandbox_tree(FILES) as root:
        lane = root / "build" / "lane-worker"
        lane.mkdir(parents=True)
        _refused(lambda: retire.retain_native("../bad", str(lane), "a" * 20), "invalid native lane")
        _refused(lambda: retire.retain_native("worker", str(lane), "bad"), "invalid native batch")
        _refused(
            lambda: retire.retain_native("worker", str(root / "build" / "other"), "a" * 20),
            "does not match",
        )
        for fs in ("9p", "drvfs", "tmpfs", ""):
            with patch.object(retire.proofenv, "filesystem", return_value=fs):
                _refused(
                    lambda: retire.retain_native("worker", str(lane), "a" * 20),
                    "persistent native filesystem",
                )
        outside = root / "external"
        outside.mkdir()
        (lane / "escape").symlink_to(outside, target_is_directory=True)
        with patch.object(retire.proofenv, "filesystem", return_value="ext4"):
            _refused(lambda: retire.retain_native("worker", str(lane), "a" * 20), "redirects")


def cases() -> list[Case]:
    return [
        Case("retains-outputs-and-repeats", _retains_outputs_and_repeats),
        Case("nested-ignored-directory", _nested_ignored_directory),
        Case("dirty-and-unintegrated", _dirty_and_unintegrated),
        Case("changed-identity-and-locked", _changed_identity_and_locked),
        Case("host-owned-and-outside", _host_owned_and_outside),
        Case("nested-repository", _nested_repository),
        Case("output-gone-before-resume", _output_gone_before_resume),
        Case("native-receipt-survives-resume", _native_receipt_survives_resume),
        Case("interrupted-after-git-remove", _interrupted_after_git_remove),
        Case("branch-moved-after-removal", _branch_moved_after_removal),
        Case("missing-without-receipt", _missing_without_receipt),
        Case("records", _records),
        Case("symlink-escape", _symlink_escape, lane="guest"),
        Case("native-outputs-and-lock", _native_outputs_and_lock, lane="guest"),
        Case("native-locks-taken-late", _native_locks_taken_late, lane="guest"),
        Case("native-hard-linked-locks", _native_hard_linked_locks, lane="guest"),
        Case("native-lock-replaced-late", _native_lock_replaced_late, lane="guest"),
        Case("venv-links-and-target-locks", _venv_links_and_target_locks, lane="guest"),
        Case("native-filesystem-policy", _native_filesystem_policy, lane="guest"),
    ]
