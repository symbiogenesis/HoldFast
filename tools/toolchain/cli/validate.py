# SPDX-License-Identifier: Apache-2.0
"""Run an explicit local validation profile with sequential, logged verdicts."""

import argparse
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

from toolchain import corpus, env, hashing, playground_browser, proofenv
from toolchain.atomic import publish_report
from toolchain.commands import BY_NAME

_MAX_DEFAULT_JOBS = 8 if sys.platform == "win32" else 12
DEFAULT_JOBS = min(_MAX_DEFAULT_JOBS, max(1, os.process_cpu_count() or 8))
TAIL_BYTES = 16_384


@dataclass(frozen=True)
class ValidationStep:
    name: str
    command: tuple[str, ...]
    timeout_seconds: int


def require_toolchains() -> int:
    """Check the tools and external inputs needed by the full native profile."""
    missing = proofenv.toolchain_findings() + env.target_findings()
    mode = os.environ.get("HOLDFAST_PLAYGROUND_RUNTIME", "auto")
    node = shutil.which("node")
    if mode == "auto":
        if node is None and playground_browser.installed_browser() is None:
            missing.append("Node.js (node) or Chromium in the guest for Playground tests")
    elif mode in {"node", "browser", "both"}:
        if mode in {"node", "both"} and node is None:
            missing.append("Node.js (node) on guest PATH for Playground tests")
        if mode in {"browser", "both"} and playground_browser.installed_browser() is None:
            missing.append("Chromium in the guest for Playground tests")
    else:
        missing.append("HOLDFAST_PLAYGROUND_RUNTIME must be auto, node, browser or both")
    if missing:
        print("FAIL full validation: missing native prerequisites")
        for item in missing:
            print(f"  - {item}")
        print("See tools/README.md for native tooling setup.")
        return 1
    print("Native parser, proof, simulator and Playground prerequisites are available.")
    return 0


def plan(platform: str, jobs: int | None, *, full: bool = False, static: bool = False,
         no_cache: bool = False) -> tuple[ValidationStep, ...]:
    """Select complete command invocations without duplicating native qualification."""
    if platform not in {"win32", "linux"} or (jobs is not None and jobs < 1) or (full and static):
        raise ValueError("validation requires Windows/Linux, positive jobs and one profile")
    local = (sys.executable, "tools/run.py")
    guest = ("wsl", "-u", "root", "-e", "python3", "-B", "tools/run.py") if platform == "win32" else local
    if static:
        return (ValidationStep("gate", (*local, "gate", "--portable"), 900),)
    # Let the Windows runner choose its own limit from the checkout probe.
    local_jobs = () if platform == "win32" and jobs is None else ("--jobs", str(jobs or DEFAULT_JOBS))
    if not full:
        cache_flags = ("--no-cache",) if no_cache else ()
        return (ValidationStep("gate", (*local, "gate"), 900),
                ValidationStep("tests", (*local, "test", *cache_flags, *local_jobs), 1800))
    probe = ("import sys; sys.path.insert(0, 'tools'); "
             "from toolchain.cli.validate import require_toolchains; "
             "raise SystemExit(require_toolchains())")
    preflight = (("wsl", "-u", "root", "-e", "python3", "-B", "-c", probe)
                 if platform == "win32" else (sys.executable, "-c", probe))
    tests = (*local, "test", "--slow", "--no-cache", *local_jobs)
    if platform == "linux":
        tests = (*tests, "--require-toolchain")
    steps = [ValidationStep("native-prerequisites", preflight, 90),
             ValidationStep("gate", (*local, "gate"), 900),
             ValidationStep("tests-with-slow-cases", tests, 1800),
             ValidationStep("isolated-generated-tests", (*local, "holdfast", "generated-tests"), 240)]
    if platform == "win32":
        steps.append(ValidationStep("guest-tests-with-slow-cases", (
            *guest, "test", "--slow", "--no-cache", "--require-toolchain", "--jobs", str(jobs or DEFAULT_JOBS)), 1800))
    steps.extend((ValidationStep("fresh-checked-parser-support", (*guest, "holdfast-parser", "support"), 3600),
                  ValidationStep("syntax-campaigns-and-migration", (*guest, "holdfast-parser", "syntax-campaigns"), 1800),
                  ValidationStep("elaboration-kernel-replay", (*guest, "holdfast-parser", "elaborate-qualify"), 1800)))
    return tuple(steps)


def _tail(path: Path) -> str:
    with path.open("rb") as stream:
        stream.seek(0, 2)
        stream.seek(max(0, stream.tell() - TAIL_BYTES))
        return stream.read(TAIL_BYTES).decode("utf-8", errors="replace")


def _candidate_commit(root: Path) -> str:
    revision = corpus.git_revision(root)
    if (
        corpus._git(root, "--no-replace-objects", "diff-index", "--cached", "--ignore-submodules=none",
                    "--name-only", "-z", revision)
        or corpus._git(root, "ls-files", "--others", "--exclude-standard", "-z")
    ):
        raise ValueError("commit or remove outstanding worktree changes before validating a landing candidate")
    corpus.committed_source_closure(root, revision)
    if corpus.git_revision(root) != revision:
        raise ValueError("the landing candidate changed while reading its sources")
    return revision


def _qualification(command: str) -> ValidationStep:
    args = shlex.split(command)
    if not args or args[0] not in BY_NAME or args[0] == "validate":
        raise ValueError("--qualify needs a repository tool command, such as 'holdfast-parser first-slice'")
    return ValidationStep(f"qualify-{args[0]}", (sys.executable, "tools/run.py", *args), 3600)


def run(root: Path, steps: tuple[ValidationStep, ...], profile: str, *, candidate: bool = False,
        no_cache: bool = False) -> int:
    """Run every required step or stop at the first failure, retaining its complete log."""
    if not steps:
        raise ValueError("validation requires at least one step")
    revision = _candidate_commit(root) if candidate else None
    log_root = root
    if candidate:
        primary = corpus._git(root, "worktree", "list", "--porcelain", "-z")[0]
        log_root = Path(primary.removeprefix("worktree "))
        if not primary.startswith("worktree ") or not log_root.is_absolute() or not log_root.is_dir():
            raise ValueError("could not locate the primary checkout for the candidate logs")
    logs = log_root / "out" / "validation"
    logs.mkdir(parents=True, exist_ok=True)
    digest_cache = (
        hashing.persistent_cache_path(log_root)
        if hashing.DIGEST_CACHE_ENV not in os.environ
        else None
    )
    step_env: dict[str, str] | None = None
    if digest_cache is not None or no_cache:
        step_env = dict(os.environ)
        if digest_cache is not None:
            step_env[hashing.DIGEST_CACHE_ENV] = str(digest_cache)
        if no_cache:
            step_env["HOLDFAST_NO_CACHE"] = "1"
            if sys.platform == "win32":
                existing = [entry for entry in step_env.get("WSLENV", "").split(":") if entry]
                if not any(entry.split("/", 1)[0] == "HOLDFAST_NO_CACHE" for entry in existing):
                    existing.append("HOLDFAST_NO_CACHE")
                step_env["WSLENV"] = ":".join(existing)
    if candidate:
        hashing.flush_persistent_cache()
    prefix = f"{revision[:12]}-{sys.platform}-{profile}" if revision is not None else profile
    directory = Path(tempfile.mkdtemp(prefix=f"{prefix}-", dir=logs))
    print(f"Validation logs: {directory}", flush=True)
    completed_steps = []
    for index, step in enumerate(steps, 1):
        log_path = directory / f"{index:02}-{step.name}.log"
        print(f"[{index}/{len(steps)}] {step.name}", flush=True)
        error: str | None = None
        start_time = time.monotonic()
        with log_path.open("wb") as stream:
            try:
                result = (
                    subprocess.run(step.command, cwd=root, stdin=subprocess.DEVNULL,
                                   stdout=stream, stderr=subprocess.STDOUT,
                                   timeout=step.timeout_seconds, check=False)
                    if step_env is None
                    else subprocess.run(step.command, cwd=root, env=step_env,
                                        stdin=subprocess.DEVNULL, stdout=stream,
                                        stderr=subprocess.STDOUT, timeout=step.timeout_seconds, check=False)
                )
            except subprocess.TimeoutExpired:
                error = f"exceeded {step.timeout_seconds} seconds"
            except OSError as failure:
                error = f"could not start: {failure}"
            else:
                if result.returncode != 0:
                    error = f"exited {result.returncode}"
        if error is not None:
            print(f"FAIL {step.name}: {error}; log: {log_path}", flush=True)
            print(_tail(log_path), flush=True)
            return 1
        elapsed_seconds = round(time.monotonic() - start_time, 3)
        completed_steps.append({"command": step.command, "log": log_path.name, "elapsed_seconds": elapsed_seconds})
        print(f"ok {step.name} ({elapsed_seconds:g}s): {log_path}", flush=True)
    if revision is not None:
        if _candidate_commit(root) != revision:
            raise ValueError("the landing candidate changed during validation")
        publish_report(directory / "candidate.json", {
            "commit": revision, "platform": sys.platform, "profile": profile, "steps": completed_steps,
        })
        print(f"Validated commit {revision}", flush=True)
        if root.resolve() != log_root.resolve():
            print(f"For manual promotion, run git merge --ff-only {revision} on local main.", flush=True)
    print(f"All {len(steps)} steps passed for the {profile} profile; logs: {directory}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(suggest_on_error=True, description=__doc__)
    profile = parser.add_mutually_exclusive_group()
    profile.add_argument("--static", action="store_true", help="run the portable repository, Markdown, and Python checks")
    profile.add_argument("--full", action="store_true", help="also run slow/native cases and fresh parser/kernel qualification")
    parser.add_argument("--candidate", action="store_true",
                        help="validate a clean committed landing candidate and retain its logs in the primary checkout")
    parser.add_argument("--qualify", action="append", default=[], metavar="COMMAND",
                        help="append a quoted tools/run.py command for the guarantee being changed (repeatable)")
    parser.add_argument("--no-cache", action="store_true",
                        help="run behavioral tests fresh without reusing cached passing verdicts")
    parser.add_argument("--jobs", type=int,
                        help="override the automatic behavioral-test worker count; steps run sequentially")
    args = parser.parse_args(argv)
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.static and args.candidate:
        parser.error("--candidate requires the gate and behavioral suite")
    name = "full" if args.full else "static" if args.static else "default"
    try:
        steps = plan(sys.platform, args.jobs, full=args.full, static=args.static, no_cache=args.no_cache)
        return run(corpus.find_root(), steps + tuple(map(_qualification, args.qualify)), name,
                   candidate=args.candidate, no_cache=args.no_cache)
    except (OSError, RuntimeError, ValueError) as error:
        print(f"FAIL validate: {error}", file=sys.stderr)
        return 1
