# SPDX-License-Identifier: Apache-2.0
"""Batch integration preserves worker ancestry, validation gates, and explicit commit paths."""

import hashlib
import io
import json
import sys
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from tests.fanout_fixture import commit, finish_args, fixture, git, init, refuses
from tests.harness import Case, ensure
from toolchain.cli import fanout
from toolchain.fanout_api import manager, retire

INDEPENDENT_CASES = True


def _roundtrip_and_handoff() -> None:
    with fixture() as (root, lane):
        (lane / "worker.txt").write_text("landed\n", encoding="utf-8")
        git(lane, "add", "--", "worker.txt")
        head = commit(lane, "worker")
        state, path = init(root, lane)
        ensure(fanout.manager._load(path, root) == state, "journal round-trips")
        fanout.manager.integrate(root, state, path)
        git(root, "merge-base", "--is-ancestor", head, "HEAD")
        ensure(
            (root / "worker.txt").read_text(encoding="utf-8") == "landed\n",
            "worker changes reach integration",
        )
        ensure(
            git(root, "log", "-1", "--format=%s") == "Merge work/worker: worker",
            "the merge subject names the lane and its work",
        )
        revision = git(root, "rev-parse", "HEAD")
        fanout.manager.integrate(root, state, path)
        ensure(git(root, "rev-parse", "HEAD") == revision, "resume does not merge twice")
        commit(lane, "changed handoff")
        refuses(lambda: fanout.manager.integrate(root, state, path), "handoff changed")


def _conflict() -> None:
    with fixture() as (root, lane):
        (lane / "README.md").write_text("worker\n", encoding="utf-8")
        git(lane, "add", "--", "README.md")
        commit(lane, "worker edit")
        (root / "README.md").write_text("integrator\n", encoding="utf-8")
        git(root, "add", "--", "README.md")
        commit(root, "integrator edit")
        state, path = init(root, lane)
        refuses(lambda: fanout.manager.integrate(root, state, path), "")
        ensure(
            "UU README.md" in git(root, "status", "--porcelain"),
            "conflict left for integrator, never reset",
        )
        ensure(lane.exists() and "validated_revision" not in state, "conflict neither validates nor retires")


def _lock_again(root: Path) -> None:
    with manager._exclusive(root):
        raise AssertionError("second lock must be refused")


def _paths_and_journal() -> None:
    with fixture() as (root, lane):
        refuses(lambda: manager._location(root, "../escape"), "portable")
        state, path = init(root, lane)
        refuses(lambda: init(root, lane), "already exists")
        value = dict(state)
        value["root"] = str(lane)
        path.write_text(json.dumps(value), encoding="utf-8")
        refuses(lambda: fanout.manager._load(path, root), "different integration")
        for field, bad, fragment in (
            ("policy", "other", "different validation policy"),
            ("profile", "invalid", "validation profile"),
            ("status", "unknown", "batch status"),
            ("guest_validate", "yes", "guest validation"),
            ("jobs", 0, "job count"),
            ("qualify", ["unknown"], "repository tool command"),
            ("revision", "a" * 7, "invalid local revision"),
            ("validated_revision", "A" * 40, "invalid local validated_revision"),
            ("changed_paths", "README.md", "changed_paths"),
        ):
            corrupted = dict(state)
            corrupted[field] = bad
            path.write_text(json.dumps(corrupted), encoding="utf-8")
            refuses(lambda: fanout.manager._load(path, root), fragment)
        legacy = dict(state)
        legacy.pop("policy")
        path.write_text(json.dumps(legacy), encoding="utf-8")
        ensure(fanout.manager._load(path, root) == legacy, "HoldFast resumes earlier journals")
        manager._save(path, state)
        refuses(lambda: fanout.manager._prepare(root, ["../outside"], "bad"), "individual file")
        refuses(lambda: fanout.manager._prepare(root, ["tools"], "bad"), "regular file")
        refuses(lambda: fanout.manager._prepare(root, ["README.md"], None), "together")
        with manager._exclusive(root):
            refuses(lambda: _lock_again(root), "another fanout")


def _explicit_commit() -> None:
    with fixture() as (root, _lane):
        (root / "tools/run.py").write_text(
            "import sys\nraise SystemExit(0 if sys.argv[1:] == ['check', '--fix'] else 1)\n",
            encoding="utf-8",
        )
        (root / "deliverable.txt").write_text("new\n", encoding="utf-8")
        (root / "unrelated.txt").write_text("other session\n", encoding="utf-8")
        refuses(
            lambda: fanout.manager._prepare(root, ["deliverable.txt"], "deliver explicit file"),
            "uncommitted inputs",
        )
        ensure(git(root, "show", "HEAD:deliverable.txt") == "new", "explicit path committed")
        ensure(
            "?? unrelated.txt" in git(root, "status", "--porcelain"),
            "another session's work is not staged",
        )


def _explicit_binary_commit() -> None:
    with fixture() as (root, _lane):
        payload = b"\x1f\x8b\x08\x00\xff\xfe\x80\r\n"
        (root / "evidence.gz").write_bytes(payload)
        (root / "unrelated.txt").write_text("other session\n", encoding="utf-8")
        output = StringIO()
        with redirect_stdout(output):
            refuses(
                lambda: fanout.manager._prepare(root, ["evidence.gz"], "deliver binary file"),
                "uncommitted inputs",
            )
        preview = output.getvalue()
        ensure(
            f"new binary file: evidence.gz ({len(payload)} bytes; "
            f"SHA-256 {hashlib.sha256(payload).hexdigest()})" in preview,
            f"a binary deliverable needs a reviewable content identity: {preview}",
        )
        held = git(root, "rev-parse", "HEAD:evidence.gz")
        expected = git(root, "hash-object", "--", "evidence.gz")
        ensure(
            held == expected and (root / "evidence.gz").read_bytes() == payload,
            "explicit binary staging must preserve the exact deliverable bytes",
        )
        ensure(
            git(root, "diff-tree", "--no-commit-id", "--name-only", "-r", "HEAD") == "evidence.gz"
            and not git(root, "diff", "--cached", "--name-only")
            and "?? unrelated.txt" in git(root, "status", "--porcelain"),
            "binary handoff must commit only the explicitly selected file",
        )


def _validation_commands_and_init_refusals() -> None:
    with fixture() as (root, lane):
        default_state, _ = init(root, lane, jobs=4, qualify=["holdfast generated-tests"])
        with patch.object(sys, "platform", "win32"):
            cmds = fanout._validation_commands(root, default_state)
        ensure(
            len(cmds) == 1
            and cmds[0][1][2:]
            == [
                "validate",
                "--candidate",
                "--jobs",
                "4",
                "--qualify",
                "holdfast generated-tests",
            ],
            f"default profile builds single validate --candidate command, got {cmds}",
        )
        guest_state: fanout.Batch = {**default_state, "guest_validate": True}
        with patch.object(sys, "platform", "win32"):
            win_cmds = fanout._validation_commands(root, guest_state)
        ensure(
            len(win_cmds) == 2
            and win_cmds[1][0] == "guest candidate validation"
            and win_cmds[1][1]
            == ["wsl", "-u", "root", "-e", "python3", "-B", "tools/run.py", "validate", "--candidate", "--jobs", "4"],
            f"guest flag appends WSL validate --candidate on Windows, got {win_cmds}",
        )
        with patch.object(sys, "platform", "linux"):
            linux_cmds = fanout._validation_commands(root, guest_state)
        ensure(len(linux_cmds) == 1, "Linux does not duplicate candidate validation for --guest")
        full_state: fanout.Batch = {**default_state, "profile": "full", "guest_validate": False}
        full_cmds = fanout._validation_commands(root, full_state)
        ensure(
            len(full_cmds) == 1 and "--full" in full_cmds[0][1],
            f"full profile passes --full to validate --candidate, got {full_cmds}",
        )
        refuses(lambda: init(root, lane, batch="bad-combo", full=True, guest=True), "already includes guest")
        refuses(lambda: init(root, lane, batch="bad-jobs", jobs=0), "--jobs must be positive")
        refuses(lambda: init(root, lane, batch="bad-qualify", qualify=["unknown"]), "repository tool command")


def _validation_failure_and_retiring_resume() -> None:
    with fixture() as (root, lane):
        (lane / "tools/run.py").write_text(
            "import sys\n"
            "from pathlib import Path\n"
            "receipt = Path('out/repaired')\n"
            "if sys.argv[1:] == ['prepare', 'plan']:\n"
            "    receipt.touch()\n"
            "    raise SystemExit(0)\n"
            "if receipt.exists() and sys.argv[1:] == ['validate', '--candidate', '--jobs', '3']:\n"
            "    raise SystemExit(19)\n"
            "raise SystemExit(1)\n",
            encoding="utf-8",
        )
        git(lane, "add", "--", "tools/run.py")
        commit(lane, "worker ready")
        state, path = init(root, lane, jobs=3)
        refuses(lambda: fanout.manager.finish(root, state, path, finish_args()), "candidate validation exited 19")
        ensure(lane.exists(), "failed validation preserves worker worktree")
        ensure(bool(git(root, "branch", "--list", "work/worker")), "failed validation preserves branch")
        loaded = fanout.manager._load(path, root)
        ensure(loaded["status"] == "integrated" and "validated_revision" not in loaded, str(loaded))

        # Resume after validation passes, but simulate failure during retirement after validated_revision is saved.
        with (
            patch.object(fanout.manager, "validate") as validate_mock,
            patch.object(retire, "retire", side_effect=OSError("simulated retirement drop")),
        ):
            try:
                fanout.manager.finish(root, loaded, path, finish_args())
            except OSError:
                pass
            else:
                raise AssertionError("expected simulated retirement error")
            ensure(validate_mock.call_count == 1, "validation runs once on settled revision")
        retiring = fanout.manager._load(path, root)
        ensure(
            retiring["status"] == "retiring"
            and retiring.get("validated_revision") == retiring.get("revision")
            and retiring.get("changed_paths") == ["tools/run.py"],
            f"retiring state records validated_revision and changed_paths: {retiring}",
        )

        # An unchanged retirement resumes without another repair or validation.
        with (
            patch.object(fanout.manager, "_prepare") as prepare_mock,
            patch.object(fanout.manager, "validate") as validate_mock,
            patch.object(retire, "_guest", return_value={}),
        ):
            ensure(fanout.manager.finish(root, retiring, path, finish_args()) is True, "resume finishes retirement")
            prepare_mock.assert_not_called()
            validate_mock.assert_not_called()
        ensure(not lane.exists(), "resumed finish retires worker lane")
        completed = fanout.manager._load(path, root)
        ensure(completed["status"] == "complete", "batch transitions to complete")

        # Idempotent finish on complete batch succeeds at same revision, refuses after new commit.
        ensure(fanout.manager.finish(root, completed, path, finish_args()) is True, "idempotent repeat succeeds")
        commit(root, "later main commit")
        refuses(lambda: fanout.manager.finish(root, completed, path, finish_args()), "inputs changed")


def _dirty_handoff() -> None:
    with fixture() as (root, lane):
        state, path = init(root, lane)
        (lane / "uncommitted.txt").write_text("work in progress", encoding="utf-8")
        refuses(lambda: fanout.manager.integrate(root, state, path), "uncommitted inputs")
        ensure(state["status"] == "initialized", "dirty worker never enters integration")


def _complete_oneshot_and_status() -> None:
    with fixture() as (root, lane):
        (lane / "worker.txt").write_text("oneshot\n", encoding="utf-8")
        git(lane, "add", "--", "worker.txt")
        head = commit(lane, "worker oneshot")
        out = io.StringIO()
        with (
            patch.object(fanout.worktree, "find_root", return_value=root),
            patch.object(retire, "_guest", return_value={}),
            redirect_stdout(out),
        ):
            ensure(
                fanout.main(["complete", "oneshot", "--worktree", str(lane)]) == 0,
                "one-shot complete integrates, validates, and retires cleanly",
            )
        git(root, "merge-base", "--is-ancestor", head, "HEAD")
        ensure(
            not lane.exists() and not git(root, "branch", "--list", "work/worker"),
            "one-shot complete retires the worker checkout and branch",
        )
        ensure("Local batch complete" in out.getvalue(), out.getvalue())

        status_out = io.StringIO()
        with patch.object(fanout.worktree, "find_root", return_value=root), redirect_stdout(status_out):
            ensure(fanout.main(["status", "oneshot"]) == 0, "status reads completed journal")
        ensure('"status": "complete"' in status_out.getvalue(), status_out.getvalue())

    with fixture() as (root, _lane):
        (root / "deliverable.txt").write_text("integrator\n", encoding="utf-8")
        with (
            patch.object(fanout.worktree, "find_root", return_value=root),
            patch.object(retire, "_guest", return_value={}),
            redirect_stdout(io.StringIO()),
        ):
            ensure(
                fanout.main(
                    [
                        "complete",
                        "integrator-only",
                        "--path",
                        "deliverable.txt",
                        "--message",
                        "deliver explicit file",
                    ]
                )
                == 0,
                "integrator-only complete commits explicit paths and finishes",
            )
        ensure(
            git(root, "show", "HEAD:deliverable.txt") == "integrator"
            and not git(root, "status", "--porcelain"),
            "clean integrator-only complete commits deliverable and leaves clean tree",
        )

    with fixture() as (root, _lane):
        (root / "deliverable.txt").write_text("integrator\n", encoding="utf-8")
        (root / "unrelated.txt").write_text("other session\n", encoding="utf-8")
        err = io.StringIO()
        with (
            patch.object(fanout.worktree, "find_root", return_value=root),
            redirect_stdout(io.StringIO()),
            redirect_stderr(err),
        ):
            ensure(
                fanout.main(
                    [
                        "complete",
                        "integrator-dirty",
                        "--path",
                        "deliverable.txt",
                        "--message",
                        "deliver explicit file",
                    ]
                )
                == 1,
                "integrator-only complete refuses completion while unrelated files stay uncommitted",
            )
        ensure(
            git(root, "show", "HEAD:deliverable.txt") == "integrator"
            and "?? unrelated.txt" in git(root, "status", "--porcelain")
            and "uncommitted inputs" in err.getvalue()
            and "fanout finish integrator-dirty" in err.getvalue(),
            "explicit complete commits only named path, preserves unrelated files, and prints resume hint",
        )

    with fixture() as (root, lane):
        (root / "deliverable.txt").write_text("dirty\n", encoding="utf-8")
        err = io.StringIO()
        with patch.object(fanout.worktree, "find_root", return_value=root), redirect_stderr(err):
            ensure(
                fanout.main(
                    [
                        "complete",
                        "bad-combo",
                        "--worktree",
                        str(lane),
                        "--path",
                        "deliverable.txt",
                        "--message",
                        "bad",
                    ]
                )
                == 1,
                "complete refuses combining --path with worker lanes",
            )
        ensure("cannot be combined with worker lanes" in err.getvalue(), err.getvalue())
        ensure(
            not (root / "out/fanout/bad-combo/state.json").exists(),
            "refused complete writes no journal",
        )

    with fixture() as (root, lane):
        (lane / "README.md").write_text("worker\n", encoding="utf-8")
        git(lane, "add", "--", "README.md")
        commit(lane, "worker edit")
        (root / "README.md").write_text("integrator\n", encoding="utf-8")
        git(root, "add", "--", "README.md")
        commit(root, "integrator edit")
        err = io.StringIO()
        with patch.object(fanout.worktree, "find_root", return_value=root), redirect_stderr(err):
            ensure(
                fanout.main(["complete", "conflict-batch", "--worktree", str(lane)]) == 1,
                "conflict stops one-shot complete",
            )
        ensure(
            "UU README.md" in git(root, "status", "--porcelain")
            and "fanout finish conflict-batch" in err.getvalue()
            and (root / "out/fanout/conflict-batch/state.json").is_file()
            and lane.exists(),
            "conflict preserves merge state, journal, lane and prints finish resume hint",
        )
        (root / "README.md").write_text("resolved\n", encoding="utf-8")
        git(root, "add", "--", "README.md")
        commit(root, "resolve conflict")
        with (
            patch.object(fanout.worktree, "find_root", return_value=root),
            patch.object(retire, "_guest", return_value={}),
            redirect_stdout(io.StringIO()),
        ):
            ensure(
                fanout.main(["finish", "conflict-batch"]) == 0,
                "finish resumes after conflict resolution",
            )
        ensure(not lane.exists(), "resumed finish retires the lane")


def cases() -> list[Case]:
    return [
        Case("journal, merge ancestry and changed handoff", _roundtrip_and_handoff),
        Case("one-shot complete, status and conflict resume", _complete_oneshot_and_status),
        Case("conflict remains for integrator", _conflict),
        Case("paths, journal identity and exclusive mutation", _paths_and_journal),
        Case("only explicit paths enter commit", _explicit_commit),
        Case("new binary files retain bytes and explicit ownership", _explicit_binary_commit),
        Case("validation commands and initialization refusals", _validation_commands_and_init_refusals),
        Case("validation failure and retiring resume", _validation_failure_and_retiring_resume),
        Case("dirty handoff stops before integration", _dirty_handoff),
    ]
