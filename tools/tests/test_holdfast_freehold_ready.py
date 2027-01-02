# SPDX-License-Identifier: Apache-2.0
"""Refusal controls for the [FreeHold guest review](../toolchain/cli/freehold_ready.py)."""

import os
from pathlib import Path
from typing import BinaryIO, cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from toolchain.atomic import write_report
from toolchain.cli import freehold_ready as ready
from toolchain.hashing import file_sha256

type Report = dict[str, object]


def _coverage() -> None:
    manifest = ready._read(ready._MANIFEST)
    required = cast("dict[str, int]", manifest["minimum_cases"])
    filters = cast("list[str]", manifest["filters"])
    ensure(len(required) >= 72 and sum(required.values()) >= 499 and all(
        any(part in module for part in filters) for module in required
    ), "guest suite lost historical coverage")
    rows = [{"kind": "module", "name": name, "cases": count, "share": None, "skipped_slow": 0, "skipped_lane": 0}
            for name, count in required.items()]
    minima: Report = dict(required)
    selected = set(required)
    ensure(ready._coverage(rows, minima, selected) == required, "guest test counts changed")
    for change in ({"skipped_slow": 1}, {"skipped_lane": 1}, {"cached": True}, {"share": "1/2"},
                   {"name": rows[1]["name"]}, {"cases": True}, {"cases": 0}):
        with raises(ValueError):
            ready._coverage([{**rows[0], **change}, *rows[1:]], minima, selected)
    with raises(ValueError):
        ready._coverage(rows[1:], minima, selected)
    with raises(ValueError):
        ready._coverage(rows, minima, selected | {"new_module"})


def _comparison(root: Path, revision: str, parent: Report | None = None) -> Report:
    directory = root / ready._RETAINED / revision
    directory.mkdir(parents=True)
    comparison = directory / "comparison.json"
    write_report(comparison, {"producer_revision": revision, "replay_mode": "reused" if parent is not None else "full",
                              "reused_from": parent})
    path = directory / "manifest.json"
    write_report(path, {"files": {"comparison.json": {"sha256": file_sha256(comparison)}}})
    return {"revision": revision, "path": f"{revision}/manifest.json", "sha256": file_sha256(path)}


def _packet_base() -> None:
    with temporary_directory() as root:
        first = _comparison(root, "1" * 40)
        reused = _comparison(root, "2" * 40, first)
        chained = _comparison(root, "3" * 40, reused)

        def base(entry: Report) -> str:
            return ready._base(root, {"revision": entry["revision"], "replays": {"q25ba": entry}})

        ensure(base(first) == base(reused) == first["revision"], "lost full packet origin")
        for wrong in (chained, {**first, "revision": "2" * 40}, {**first, "sha256": "0" * 64},
                      {**first, "path": "../manifest.json"}):
            with raises(ValueError):
                base(wrong)
        (root / ready._RETAINED / ("1" * 40) / "comparison.json").write_bytes(b"{}")
        with raises(ValueError):
            base(reused)


def _q35() -> None:
    pin: Report = {"revision": "pin", "replays": {"q35": {"sha256": "prior"}}}
    inputs: Report = {"holdfast": "new", "freehold": "reader"}
    report: Report = {
        "holdfast": {"revision": "new", "previous_revision": "pin", "producer_contracts": dict.fromkeys(
            ("q25am", "q25an", "q25ao", "q25ap", "q25aq", "q25ar", "q25as", "q25at", "q25ba"))},
        "verifiedos_revision": "reader", "emitter_preflight": {"status": "pass"},
        "previous_handoff_manifest_sha256": "prior",
        "controls": {"changed_producer_clause": {"verdict": "refused"}, "stale_pin": {"verdict": "refused"}},
        "focused_tests": {"test_sail_emitter_qualification": {"cases": 9}, "test_sail_tag_outcomes": {"cases": 20}},
    }
    with temporary_directory() as root:
        for name, log in (("test_sail_emitter_qualification", "emitter-tests.log"),
                          ("test_sail_tag_outcomes", "tag-outcomes-tests.log")):
            (root / log).write_bytes(name.encode())
            ready._object(ready._object(report["focused_tests"])[name])["sha256"] = file_sha256(root / log)
        ready._check_q35(root, report, inputs, pin)
        for change in ({"holdfast": {"revision": "pin"}}, {"verifiedos_revision": "other"},
                       {"previous_handoff_manifest_sha256": "other"}, {"controls": {"stale_pin": {}}},
                       {"controls": {"stale_pin": {"verdict": "accepted"}, "changed_producer_clause": {"verdict": "refused"}}},
                       {"emitter_preflight": {"status": "fail"}},
                       {"focused_tests": {"test_sail_emitter_qualification": {"cases": 8}}}):
            with raises(ValueError):
                ready._check_q35(root, {**report, **change}, inputs, pin)
        (root / "emitter-tests.log").write_bytes(b"edited")
        with raises(ValueError):
            ready._check_q35(root, report, inputs, pin)


def _bundle() -> None:
    with temporary_directory() as root:
        evidence = root / "evidence"
        evidence.mkdir()
        cases = {key: {"elf_sha256": "a" * 64} for key in ready.packet_protected.ALL_CASES}
        history = evidence / "protected-history.json"
        write_report(history, {"producer_revision": "new", "directory": str(root),
                               "scope": ready.packet_protected.HISTORY_SCOPE, "cases": cases})
        replay = evidence / "replays.json"
        write_report(replay, {"prepared_history_sha256": file_sha256(history)})
        index: Report = {"schema": 1, "scope": "holdfast-freehold-replay-bundle", "git_revision": "new",
                         "base_revision": "base", "ccomp_sha256": ready.packet_clight._CCOMP,
                         "prepared_replays_sha256": file_sha256(replay), "sections": {"native": {}, "clight": {}},
                         "production_admission": False, "artifact_accepted": False, "full_machine_refinement_closed": False}
        write_report(evidence / "bundle.json", index)
        recheck = evidence / "protected-recheck.json"
        scope = ready.packet_protected._execution_scope(dict.fromkeys(cases, "a" * 64),
                                                        validation="retained-trace-replay", all_exits=True)
        verified = {"execution_scope": scope, "rocq_verified": True, "report_sha256": file_sha256(history),
                    "report": str(root / "report.json"), "deployed_claims_closed": False}
        write_report(recheck, verified)
        ensure(ready._bundle(root, "new", "base", index)["recheck_sha256"] == file_sha256(recheck),
               "history recheck digest missing")
        for change in ({"rocq_verified": 1}, {"report_sha256": "other"}, {"deployed_claims_closed": True},
                       {"execution_scope": {**scope, "cases": {k: {} for k in cases if k != "truncated"}}}):
            write_report(recheck, {**verified, **change})
            with raises(ValueError):
                ready._bundle(root, "new", "base", index)
        write_report(recheck, verified)
        with raises(ValueError):
            ready._bundle(root, "other", "base", index)
        history.write_bytes(b"{}")
        with raises(ValueError):
            ready._bundle(root, "new", "base", index)


def _reader_status() -> None:
    with (temporary_directory() as root, patch.object(ready.subprocess, "run") as git,
          patch.object(ready.packet_protected, "_tools") as tools):
        git.return_value.stdout = b"?? new-evidence\0"
        with raises(ValueError):
            ready._inputs(root, root, root / "compiler")
        command = git.call_args.args[0]
        ensure("--no-optional-locks" in command and "--ignore-submodules=none" in command
               and "--untracked-files=normal" in command and git.call_args.kwargs["check"]
               and git.call_args.kwargs["timeout"] > ready.corpus.GIT_TIMEOUT,
               "mounted FreeHold review omitted changes or used the short listing budget")
        tools.assert_not_called()


def _stage_q35(lane: Path) -> Path:
    original = lane / "q35"
    original.mkdir()
    staging = lane / "q35-staging"
    copies = staging / "holdfast-q35-abcdef0-20270102"
    copies.mkdir(parents=True)
    for name in ("report.json", "emitter-tests.log", "tag-outcomes-tests.log"):
        (original / name).write_bytes(b"{}")
        (copies / name).write_bytes(b"{}")
    write_report(staging / "staging.json", {"schema": "verifiedos-holdfast-pin-staging/1",
                                            "target_revision": "abcdef0", "previous_revision": "old",
                                            "bundles": {"q35": {"bundle_name": copies.name}}})
    return copies


def _staging_refusals() -> None:
    with temporary_directory() as temp:
        copies = _stage_q35(temp)
        with raises(ValueError):
            ready._clean_staging(temp, "abcdef0", "other")
        extra = copies / "unrelated"
        extra.touch()
        with raises(ValueError):
            ready._clean_staging(temp, "abcdef0", "old")
        extra.unlink()
        log = copies / "tag-outcomes-tests.log"
        log.write_bytes(b"changed")
        with raises(ValueError):
            ready._clean_staging(temp, "abcdef0", "old")
        ensure((copies / "report.json").is_file() and log.read_bytes() == b"changed",
               "removed staging files before checking the complete inventory")
        if os.name == "posix":
            copies.rename(temp / "outside")
            copies.symlink_to(temp / "q35", target_is_directory=True)
            with raises(ValueError):
                ready._clean_staging(temp, "abcdef0", "old")
            ensure((temp / "q35/report.json").is_file(), "followed a redirected staging directory")


def _review(outcome: str) -> None:
    with temporary_directory() as temp:
        reader = temp / "FreeHold"
        (reader / "tools").mkdir(parents=True)
        pin = reader / ready._PIN
        write_report(pin, {"revision": "old"})
        inputs = {"pin_sha256": file_sha256(pin), "holdfast": "abcdef0"}
        commands = []
        lane = temp.resolve() / "review"
        staging = lane / "q35-staging"

        def run(command: list[str], _cwd: Path, stdout: BinaryIO, _stderr: BinaryIO, _timeout: int) -> int:
            commands.append(command)
            if "status" in command:
                stdout.write(b'{"target_revision":"abcdef0","current_revision":"old","already_current":false}')
            elif "readiness" in command:
                stdout.write(b'{"revision":"old"}')
                return int(outcome in {"q35-failed", "baseline-failed"})
            elif "replay" in command:
                _stage_q35(lane)
                (lane / "source/.git").mkdir(parents=True)
                (lane / "build").mkdir()
                return int(outcome == "q35-failed")
            elif "tests" in command:
                write_report(lane / "checks/modules.json", {"example": 1})
            elif "prepare-freehold" in command:
                (lane / "evidence").mkdir()
                stdout.write(b"{}")
            return 0

        def bundle(*_args: object) -> Report:
            ensure((staging / "staging.json").is_file(), "cleaned staging before checking the bundle")
            if outcome == "bundle-failed":
                raise ValueError("invalid pilot")
            if outcome == "cleanup-failed":
                (staging / "unrelated").touch()
            return {"bundle_sha256": "digest"}

        with (patch.dict(os.environ), patch.object(ready.corpus, "find_root", return_value=temp / "HoldFast"),
              patch.object(ready.env, "resolve_ccomp", return_value=temp / "compiler"),
              patch.object(ready.env, "filesystem", return_value="ext4"), patch.object(ready, "_inputs", return_value=inputs),
              patch.object(ready, "_base", return_value="old"), patch.object(ready.proofenv, "toolchain_findings", return_value=[]),
              patch.object(ready.packet_clight_observer, "_switch", return_value=temp),
              patch.object(ready.validate, "_candidate_commit", return_value="abcdef0"),
              patch.object(ready, "_check_q35"), patch.object(ready, "_bundle", side_effect=bundle),
              patch.object(ready, "_execute", side_effect=run)):
            args = ["prepare", "--lane", str(lane), "--freehold", str(reader), "--simulator-build", str(temp)]
            ensure(ready.main(args) == int(outcome != "prepared"), f"wrong review verdict for {outcome}")
            ensure(ready.main(args) == 1, "overwrote retained review")
        state = ready._read(lane / "coordination.json")
        expected_commands = ["check", "status", "readiness", "replay"]
        if outcome != "q35-failed":
            expected_commands.extend(("tests", "prepare-freehold"))
        ensure([command[4] for command in commands] == expected_commands
               and "--acknowledge-license-change" not in commands[3] and "q35" in commands[3],
               "wrong check order or implicit approval")
        if outcome == "prepared":
            ensure(state["status"] == "prepared" and state["removed"] == ["q35-staging"] and not staging.exists(),
                   "successful review retained obsolete staging")
            ensure(all((lane / name).exists() for name in ("q35/report.json", "q35/emitter-tests.log",
                       "q35/tag-outcomes-tests.log", "source/.git", "build", "evidence", "checks/pilot.out")),
                   "cleanup removed review inputs")
        else:
            ensure((staging / "staging.json").is_file() and "removed" not in state, "cleaned failed review")
            expected = "baseline-failed" if outcome == "baseline-failed" else "failed"
            ensure(state["status"] == expected and state["baseline_passed"] is (outcome in {"bundle-failed", "cleanup-failed"})
                   and ("prepared" in state) == (outcome == "baseline-failed"), "baseline and producer failures confused")


def _failure_record() -> None:
    for outcome in ("q35-failed", "bundle-failed", "baseline-failed", "cleanup-failed"):
        _review(outcome)


def cases() -> list[Case]:
    return [
        Case("FreeHold requires every historical and newly selected guest module", _coverage),
        Case("FreeHold binds the full replay before a reused pin", _packet_base),
        Case("FreeHold checks the Q35 reader, candidate, controls and cases", _q35),
        Case("FreeHold retains all ten history rechecks for the combined bundle", _bundle),
        Case("FreeHold rejects a dirty reader before launching the compiler", _reader_status),
        Case("FreeHold guest failure preserves prior results and never publishes a pin", _failure_record),
        Case("FreeHold removes only duplicate Q35 staging after successful verification", lambda: _review("prepared")),
        Case("FreeHold refuses changed or redirected staging before cleanup", _staging_refusals),
    ]
