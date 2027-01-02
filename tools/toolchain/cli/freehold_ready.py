# SPDX-License-Identifier: Apache-2.0
"""Coordinate the guest side of a [FreeHold review](../../README.md#coordinating-a-holdfast-update-with-freehold)."""

import argparse
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from collections.abc import Generator
from contextlib import contextmanager, suppress
from pathlib import Path
from typing import BinaryIO, cast

from filelock import FileLock

from toolchain import (
    corpus,
    env,
    packet_bundle,
    packet_clight,
    packet_clight_observer,
    packet_protected,
    proofenv,
    timings,
)
from toolchain.atomic import publish_report
from toolchain.cli import validate
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import unique_object

type Report = dict[str, object]
_MANIFEST = Path(__file__).resolve().parents[2] / "freehold-tests.json"
_PIN = "tools/holdfast-pin.json"
_RETAINED = "docs/implementation/retained-evidence"


def _object(value: object) -> Report:
    if not isinstance(value, dict):
        raise TypeError("expected a JSON object")
    return cast("Report", value)


def _read(path: Path, digest: object = None) -> Report:
    raw = path.read_bytes()
    if digest is not None and sha256_bytes(raw) != digest:
        raise ValueError(f"changed evidence at {path}")
    return _object(json.loads(raw, object_pairs_hook=unique_object))


def _base(freehold: Path, pin: Report) -> str:
    """Follow at most one reuse edge, as required by the FreeHold packet reader."""
    revision = pin["revision"]
    entry = _object(_object(pin["replays"])["q25ba"])
    for _ in range(2):
        if not isinstance(revision, str) or not re.fullmatch("[0-9a-f]{40}", revision):
            raise ValueError("invalid packet revision")
        path = packet_bundle.subject(freehold / _RETAINED, str(entry["path"]))
        manifest = _read(path, str(entry["sha256"]))
        member = _object(_object(manifest["files"])["comparison.json"])
        comparison = _read(packet_bundle.subject(path.parent, "comparison.json"), str(member["sha256"]))
        if comparison.get("producer_revision") != revision:
            raise ValueError("wrong packet producer revision")
        if comparison.get("replay_mode") == "full":
            return revision
        if comparison.get("replay_mode") != "reused":
            raise ValueError("expected a full or reused packet replay")
        entry = _object(comparison["reused_from"])
        revision = entry["revision"]
    raise ValueError("chained packet reuse")


def _coverage(rows: object, required: Report, selected: set[str]) -> dict[str, int]:
    """Require a fresh, unsharded result for every module, including newly matched tests."""
    if not isinstance(rows, list) or not required or not required.keys() <= selected:
        raise ValueError("incomplete FreeHold test selection")
    counts: dict[str, int] = {}
    for item in rows:
        row = _object(item)
        name, count = row["name"], row["cases"]
        if (not isinstance(name, str) or name in counts or row.get("kind") != "module"
                or row.get("cached", False) is not False or row["share"] is not None
                or row["skipped_lane"] != 0 or row["skipped_slow"] != 0):
            raise ValueError(f"incomplete or duplicate FreeHold test module: {name}")
        minimum = required.get(name, 1)
        if type(minimum) is not int or minimum < 1 or type(count) is not int or count < minimum:
            raise ValueError(f"expected at least {minimum} cases for {name}, got {count}")
        counts[name] = count
    if counts.keys() != selected:
        raise ValueError("FreeHold test inventory differs from selection")
    return counts


def _tests(root: Path, jobs: int | None, output: Path) -> dict[str, int]:
    manifest = _read(_MANIFEST)
    filters = manifest["filters"]
    if not isinstance(filters, list) or not filters or not all(isinstance(f, str) and f.strip() for f in filters):
        raise ValueError("invalid FreeHold test filters")
    selected = {p.stem for p in (root / "tools/tests").glob("test_*.py") if any(f in p.stem for f in filters)}
    command = ["python3", "-B", "tools/run.py", "test", "--no-cache", "--require-toolchain", "--slow"]
    if jobs is not None:
        command.extend(("--jobs", str(jobs)))
    for part in filters:
        command.extend(("--only", part))
    subprocess.run(command, cwd=root, env={**os.environ, timings.TIMINGS_ENV: str(output)},
                   stdin=subprocess.DEVNULL, check=True, timeout=1800)
    counts = _coverage(json.loads(output.read_bytes(), object_pairs_hook=unique_object),
                       _object(manifest["minimum_cases"]), selected)
    print(f"Passed {sum(counts.values())} fresh guest cases in {len(counts)} modules without skips.", flush=True)
    return counts


def _inputs(root: Path, freehold: Path, compiler: Path) -> Report:
    # The separate FreeHold evidence tree can take over a minute to scan on
    # a Windows mount. Avoid rewriting its index from the guest.
    status = subprocess.run(
        [proofenv.git_executable(), "--no-optional-locks", "status", "--porcelain", "-z",
         "--untracked-files=normal", "--ignore-submodules=none"],
        cwd=freehold, env=corpus.git_environment(freehold), check=True, timeout=300,
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
    )
    if status.stdout:
        raise ValueError("use a clean FreeHold reader checkout")
    tools = packet_protected._tools(compiler)
    if tools["ccomp"]["sha256"] != packet_clight._CCOMP:
        raise ValueError("FreeHold review requires the reviewed Q39 compiler")
    env.typed_ccomp_flag()
    return {
        "holdfast": validate._candidate_commit(root), "freehold": corpus.git_revision(freehold),
        "pin_sha256": file_sha256(freehold / _PIN),
        "target_sha256": file_sha256(freehold / "tools/holdfast-target.json"), "tools": tools,
    }


def _check_q35(directory: Path, report: Report, source: Report, pin: Report) -> None:
    subject = _object(report["holdfast"])
    controls = _object(report["controls"])
    contracts = {"q25am", "q25an", "q25ao", "q25ap", "q25aq", "q25ar", "q25as", "q25at", "q25ba"}
    if (report["verifiedos_revision"] != source["freehold"] or subject["revision"] != source["holdfast"]
            or subject["previous_revision"] != pin["revision"]
            or report["previous_handoff_manifest_sha256"] != _object(_object(pin["replays"])["q35"])["sha256"]
            or not contracts <= _object(subject["producer_contracts"]).keys()
            or _object(report["emitter_preflight"])["status"] != "pass"
            or set(controls) != {"stale_pin", "changed_producer_clause"}
            or any(_object(row)["verdict"] != "refused" for row in controls.values())):
        raise ValueError("wrong Q35 reader, producer, predecessor or controls")
    tests = _object(report["focused_tests"])
    for name, minimum, log in (("test_sail_emitter_qualification", 9, "emitter-tests.log"),
                               ("test_sail_tag_outcomes", 20, "tag-outcomes-tests.log")):
        verdict = _object(tests[name])
        cases = verdict["cases"]
        if (type(cases) is not int or cases < minimum
                or verdict["sha256"] != file_sha256(packet_bundle.subject(directory, log))):
            raise ValueError(f"incomplete Q35 cases for {name}")


def _clean_staging(lane: Path, revision: str, previous: str) -> None:
    """Discard only the Q35 preflight copies, after comparing them with the retained originals."""
    manifest = packet_bundle.subject(lane, "q35-staging/staging.json")
    staging = manifest.parent
    record = _read(manifest)
    bundles = _object(record["bundles"])
    if (record["schema"] != "verifiedos-holdfast-pin-staging/1"
            or record["target_revision"] != revision or record["previous_revision"] != previous
            or bundles.keys() != {"q35"}):
        raise ValueError("unexpected FreeHold staging record")
    name = str(_object(bundles["q35"])["bundle_name"])
    if not re.fullmatch(rf"holdfast-q35-{re.escape(revision[:7])}-[0-9]{{8}}", name):
        raise ValueError("unexpected Q35 staging directory")
    copies = [packet_bundle.subject(staging, f"{name}/{member}")
              for member in ("report.json", "emitter-tests.log", "tag-outcomes-tests.log")]
    bundle = staging / name
    if (set(staging.iterdir()) != {manifest, bundle} or set(bundle.iterdir()) != set(copies)
            or any(file_sha256(copy) != file_sha256(packet_bundle.subject(lane, f"q35/{copy.name}"))
                   for copy in copies)):
        raise ValueError("unexpected or changed Q35 staging files")
    for copy in copies:
        copy.unlink()
    bundle.rmdir()
    manifest.unlink()
    staging.rmdir()


def _bundle(lane: Path, revision: str, base: str, printed: Report) -> Report:
    evidence = lane / "evidence"
    bundle = packet_bundle.subject(evidence, "bundle.json")
    digest = file_sha256(bundle)
    index = _read(bundle, digest)
    if (index != printed or index["scope"] != "holdfast-freehold-replay-bundle"
            or index["schema"] != 1 or index["git_revision"] != revision or index["base_revision"] != base
            or index["ccomp_sha256"] != packet_clight._CCOMP or index["production_admission"] is not False
            or index["artifact_accepted"] is not False or index["full_machine_refinement_closed"] is not False
            or set(_object(index["sections"])) != {"clight", "native"}):
        raise ValueError("incomplete combined FreeHold bundle")
    replay = _read(packet_bundle.subject(evidence, "replays.json"), str(index["prepared_replays_sha256"]))
    history_sha = str(replay["prepared_history_sha256"])
    history = _read(packet_bundle.subject(evidence, "protected-history.json"), history_sha)
    recheck = packet_bundle.subject(evidence, "protected-recheck.json")
    checked = _read(recheck)
    cases = set(packet_protected.ALL_CASES)
    records = _object(history["cases"])
    if len(cases) != 10 or records.keys() != cases:
        raise ValueError("incomplete protected history inventory")
    elfs = {name: str(_object(record)["elf_sha256"]) for name, record in records.items()}
    expected = packet_protected._execution_scope(elfs, validation="retained-trace-replay", all_exits=True)
    if (history["producer_revision"] != revision or history["scope"] != packet_protected.HISTORY_SCOPE
            or any(not re.fullmatch("[0-9a-f]{64}", digest) for digest in elfs.values())
            or checked["rocq_verified"] is not True or checked["deployed_claims_closed"] is not False
            or checked["report_sha256"] != history_sha or checked["execution_scope"] != expected
            or checked["report"] != str(Path(str(history["directory"])) / "report.json")):
        raise ValueError("incomplete protected history recheck")
    return {"bundle_sha256": digest, "history_sha256": history_sha, "recheck_sha256": file_sha256(recheck),
            "cases": sorted(cases)}


@contextmanager
def _record(journal: Path, state: Report) -> Generator[None]:
    publish_report(journal, state)
    try:
        yield
    except BaseException as error:
        state.update(status="failed", error=str(error))
        raise
    finally:
        publish_report(journal, state)


def _execute(command: list[str], cwd: Path, stdout: BinaryIO, stderr: BinaryIO, timeout: int) -> int:
    """Stop the entire guest step before releasing a failed lane."""
    with subprocess.Popen(command, cwd=cwd, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                          start_new_session=True) as process:
        try:
            return process.wait(timeout=timeout)
        except BaseException:
            if sys.platform == "win32":
                process.kill()
            else:
                with suppress(ProcessLookupError):
                    os.killpg(process.pid, signal.SIGKILL)
            raise


def _prepare(root: Path, args: argparse.Namespace) -> int:
    lane = cast("Path", args.lane)
    if (not lane.is_absolute() or lane != lane.resolve() or lane.suffix or any(c.isspace() for c in str(lane))
            or not (kind := env.filesystem(lane)) or kind in env.CROSS_OS_FILESYSTEMS | env.VOLATILE_FILESYSTEMS):
        raise ValueError("--lane needs a new absolute, persistent native directory without spaces or a suffix")
    freehold = args.freehold.resolve(strict=True)
    compiler = env.resolve_ccomp(args.ccomp)
    if compiler is None:
        raise ValueError("supply the reviewed Q39 compiler with --ccomp")
    simulator = args.simulator_build.resolve(strict=True)
    if lane.is_relative_to(root) or lane.is_relative_to(freehold):
        raise ValueError("keep the replay lane outside both checkouts")
    lane.mkdir(parents=True)
    checks = lane / "checks"
    checks.mkdir()
    journal = lane / "coordination.json"
    steps: list[Report] = []
    state: Report = {"schema": 1, "scope": "holdfast-freehold-guest-review", "lane": str(lane),
                     "steps": steps, "status": "running", "production_admission": False,
                     "license_change_acknowledged": args.acknowledge_license_change}
    print(f"Guest review record: {journal}", flush=True)

    def run(name: str, cwd: Path, *command: str, baseline: bool = False, timeout: int = 600) -> bool:
        print(f"Checking {name}", flush=True)
        out, log = checks / f"{name}.out", checks / f"{name}.log"
        argv = ["python3", "-B", "tools/run.py", *command]
        step: Report = {"name": name, "cwd": str(cwd), "command": argv}
        steps.append(step)
        publish_report(journal, state)
        start = time.monotonic()
        with out.open("xb") as stdout, log.open("xb") as stderr:
            code = _execute(argv, cwd, stdout, stderr, timeout)
        step.update(returncode=code, seconds=round(time.monotonic() - start, 3),
                    stdout_sha256=file_sha256(out), stderr_sha256=file_sha256(log))
        publish_report(journal, state)
        if code:
            message = f"{name} exited {code}, see {log} and {out}"
            if not baseline:
                raise ValueError(message)
            print(f"Existing pin failed: {message}", file=sys.stderr, flush=True)
        return code == 0

    with _record(journal, state):
        inputs = _inputs(root, freehold, compiler)
        revision = str(inputs["holdfast"])
        state["inputs"] = inputs
        pin = _read(freehold / _PIN, inputs["pin_sha256"])
        base = _base(freehold, pin)
        state.update(pin=pin["revision"], base=base)
        run("pin", freehold, "holdfast-pin", "check")
        target = ("--holdfast", str(root), "--revision", revision)
        run("impact", freehold, "holdfast-pin", "status", *target, "--json")
        impact = _read(checks / "impact.out")
        if impact["current_revision"] != pin["revision"] or impact["target_revision"] != revision:
            raise ValueError("FreeHold inspected a different pin or candidate")
        ready = run("readiness", freehold, "holdfast-pin", "readiness", "--json", baseline=True)
        state["baseline_passed"] = ready
        if ready and _read(checks / "readiness.out")["revision"] != pin["revision"]:
            raise ValueError("FreeHold readiness refers to another pin")
        if impact["already_current"]:
            if _inputs(root, freehold, compiler) != inputs:
                raise ValueError("review inputs changed during baseline inspection")
            state["status"] = "already-current" if ready else "baseline-failed"
            return int(not ready)

        with tempfile.TemporaryDirectory(dir=checks) as scratch:
            switch = packet_clight_observer._switch(Path(scratch))
        if missing := proofenv.toolchain_findings():
            raise ValueError(", ".join(missing))
        # FreeHold prepares the native standalone source and stages its pinned Menhir archive.
        flags = ("--acknowledge-license-change",) if args.acknowledge_license_change else ()
        run("q35", freehold, "holdfast-pin", "replay", *target, "--only", "q35", "--lane", str(lane),
            "--staging-dir", str(lane / "q35-staging"), "--compiler", str(compiler), "--simulator-build",
            str(simulator), *flags, timeout=1800)

        with FileLock(lane.with_suffix(".lock"), timeout=0):
            source = lane / "source"
            if not (source / ".git").is_dir() or validate._candidate_commit(source) != revision:
                raise ValueError("Q35 did not prepare the requested standalone candidate")
            q35 = lane / "q35/report.json"
            q35_sha = file_sha256(q35)
            _check_q35(q35.parent, _read(q35, q35_sha), inputs, pin)
            state["q35_sha256"] = q35_sha
            os.environ.update(VOS_BUILD_ROOT=str(lane / "build"), VOS_LANE="", HOLDFAST_Q39_SWITCH=str(switch),
                              HOLDFAST_CCOMP=str(compiler))
            os.environ.pop("VOS_ROOT", None)
            repos = root.parent.parent.parent if root.parent.name == ".worktrees" else root.parent
            for variable, repo in (("CHERIASM_REPO", "CheriAsm"), ("GITFANOUT_REPO", "GitFanout")):
                if (repos / repo).is_dir():
                    os.environ.setdefault(variable, str(repos / repo))
            jobs = ("--jobs", str(args.jobs)) if args.jobs else ()
            run("guest", source, "freehold-ready", "tests", "--output", str(checks / "modules.json"), *jobs,
                timeout=1900)
            counts = _read(checks / "modules.json")
            state["tests"] = counts
            run("pilot", source, "holdfast-parser", "prepare-freehold", "--with-replays", "--with-clight",
                "--with-native", "--base", base, "--output", str(lane / "evidence"), "--ccomp", str(compiler),
                timeout=7200)
            if (validate._candidate_commit(source) != revision or _inputs(root, freehold, compiler) != inputs
                    or _read(checks / "modules.json") != counts):
                raise ValueError("review inputs changed during preparation")
            _check_q35(q35.parent, _read(q35, q35_sha), inputs, pin)
            for step in steps:
                if (file_sha256(checks / f"{step['name']}.out") != step["stdout_sha256"]
                        or file_sha256(checks / f"{step['name']}.log") != step["stderr_sha256"]):
                    raise ValueError(f"changed review logs for {step['name']}")
            prepared = _bundle(lane, revision, base, _read(checks / "pilot.out"))
            if ready:
                _clean_staging(lane, revision, str(pin["revision"]))
                state["removed"] = ["q35-staging"]
            state.update(prepared=prepared, status="prepared" if ready else "baseline-failed")
            print(json.dumps(prepared, sort_keys=True))
            return int(not ready)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, suggest_on_error=True)
    sub = parser.add_subparsers(dest="action", required=True)
    tests = sub.add_parser("tests", help="run the fresh focused guest suite and enforce its coverage")
    tests.add_argument("--output", type=Path, help="new JSON file for the module counts")
    prepare = sub.add_parser("prepare", help="prepare the combined development review without publishing a pin")
    prepare.add_argument("--lane", type=Path, required=True, help="new persistent native directory")
    prepare.add_argument("--freehold", type=Path, required=True, help="clean FreeHold reader checkout")
    prepare.add_argument("--ccomp", type=Path, help="qualified Q39 compiler")
    prepare.add_argument("--simulator-build", type=Path, default=proofenv.build_root() / "q25b-simulator-1125/build")
    prepare.add_argument("--acknowledge-license-change", action="store_true",
                         help="pass FreeHold's acknowledgement only after reviewing licensing and Menhir changes")
    for command in (tests, prepare):
        command.add_argument("--jobs", type=int, help="guest behavioral test workers")
    args = parser.parse_args(argv)
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs must be positive")
    root = corpus.find_root()
    try:
        if args.action == "tests":
            with tempfile.TemporaryDirectory() as tmp:
                counts = _tests(root, args.jobs, Path(tmp) / "timings.json")
            if args.output is not None:
                with args.output.open("x", encoding="utf-8", newline="\n") as stream:
                    json.dump(counts, stream, sort_keys=True, indent=2)
                    stream.write("\n")
            return 0
        for variable in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR", "VOS_GIT_DIR"):
            os.environ.pop(variable, None)
        os.environ.update(HOLDFAST_TARGET=str(args.freehold.resolve() / "tools/holdfast-target.json"),
                          VOS_MODEL=str(args.freehold.resolve() / "model"),
                          VOS_BUILD_DIR=str(args.simulator_build.resolve()))
        return _prepare(root, args)
    except (OSError, RuntimeError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        print(f"FAIL freehold-ready: {error}", file=sys.stderr)
        return 1
