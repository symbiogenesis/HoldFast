# SPDX-License-Identifier: Apache-2.0
"""Validation profiles require every selected step and retain failure evidence."""

import subprocess
import sys
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from typing import BinaryIO, cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import env, proofenv
from toolchain.cli import validate


def _profiles() -> None:
    for platform in ("win32", "linux"):
        ordinary = validate.plan(platform, 3)
        ensure([step.name for step in ordinary] == ["gate", "tests"], "default profile omitted required checks")
        ensure(ordinary[1].command[-2:] == ("--jobs", "3") and "--no-cache" not in ordinary[1].command,
               "worker override was dropped or caching disabled by default")
        uncached = validate.plan(platform, 3, no_cache=True)
        ensure("--no-cache" in uncached[1].command and uncached[1].command[-2:] == ("--jobs", "3"),
               "no_cache flag was not forwarded to default test step")
        static = validate.plan(platform, 4, static=True)
        ensure(len(static) == 1 and static[0].command == (sys.executable, "tools/run.py", "gate", "--portable"),
               "static validation must run the portable static gate on both platforms")
        full = validate.plan(platform, 4, full=True)
        ensure(full[0].name == "native-prerequisites", "full profile does work before checking toolchains")
        tests = [step for step in full if "test" in step.name and "generated" not in step.name]
        ensure(len(tests) == (2 if platform == "win32" else 1), "full profile repeated or omitted a platform suite")
        ensure(all("--slow" in step.command and "--no-cache" in step.command for step in tests),
               "full profile skipped slow cases or allowed cached test verdicts")
        ensure("--require-toolchain" in tests[-1].command, "native full tests can silently skip toolchain cases")
        ensure([step.command[-1] for step in full[-3:]] == ["support", "syntax-campaigns", "elaborate-qualify"],
               "full profile omitted fresh qualification or duplicated parser/migration qualification")
        ensure(sum("generated-tests" in step.command for step in full) == 1,
               "full profile must run exactly one isolated generated campaign")
        ensure(all(step.timeout_seconds > 0 for step in full), "a validation step has no finite timeout")
        if platform == "win32":
            automatic = validate.plan(platform, None, full=True)
            ensure("--jobs" not in validate.plan(platform, None)[1].command
                   and "--jobs" not in automatic[2].command,
                   "default host validation must let the Windows runner adapt its worker count")
            ensure(automatic[4].command[-2:] == ("--jobs", str(validate.DEFAULT_JOBS))
                   and all(step.command[-2:] == ("--jobs", "4") for step in tests),
                   "host scheduling changed the guest budget or ignored explicit jobs")
            ensure(full[0].command[:6] == ("wsl", "-u", "root", "-e", "python3", "-B")
                   and all(step.command[:6] == ("wsl", "-u", "root", "-e", "python3", "-B") for step in full[-3:]),
                   "Windows native qualification did not use the existing local WSL lane")


def _prerequisites() -> None:
    switches = set(proofenv.SWITCH_TOOLS)
    tools = {"opam", "make", "cc", "readelf"}
    for missing in (switches, tools, {proofenv.MENHIR_SWITCH, "cc", "profile", "Stdlib"}, set()):
        output = StringIO()
        with (
            patch.dict(validate.os.environ, {"HOLDFAST_PLAYGROUND_RUNTIME": "auto"}),
            patch.object(proofenv, "switch_bin",
                         side_effect=lambda switch, missing=missing: None if switch in missing else Path(switch)),
            patch.object(proofenv.Path, "is_file", return_value="Stdlib" not in missing),
            patch.object(validate.shutil, "which", side_effect=lambda tool, missing=missing: None if tool in missing else tool),
            patch.object(env, "target_findings", return_value=["simulator profile"] if "profile" in missing else []),
            redirect_stdout(output),
        ):
            code = validate.require_toolchains()
        ensure(code == bool(missing), "full prerequisite admitted missing tools or inputs")
        for subject in missing:
            ensure(subject in output.getvalue(), f"prerequisite failure hid {subject}")


def _playground_prerequisites() -> None:
    for mode, node, browser, failure in (
        ("auto", True, False, ""),
        ("auto", False, True, ""),
        ("auto", False, False, "Node.js (node) or Chromium"),
        ("node", False, True, "Node.js"),
        ("browser", True, False, "Chromium"),
        ("both", True, False, "Chromium"),
        ("both", False, True, "Node.js"),
        ("both", True, True, ""),
        ("unknown", True, True, "HOLDFAST_PLAYGROUND_RUNTIME"),
    ):
        output = StringIO()
        with (
            patch.dict(validate.os.environ, {"HOLDFAST_PLAYGROUND_RUNTIME": mode}),
            patch.object(proofenv, "toolchain_findings", return_value=[]),
            patch.object(env, "target_findings", return_value=[]),
            patch.object(validate.shutil, "which", return_value="node" if node else None),
            patch.object(validate.playground_browser, "installed_browser", return_value=Path("chrome") if browser else None),
            redirect_stdout(output),
        ):
            code = validate.require_toolchains()
        ensure(code == int(bool(failure)) and failure in output.getvalue(),
               f"incorrect Playground preflight for {mode}, node={node}, browser={browser}: {output.getvalue()}")


def _guest_preflight_imports() -> None:
    probe = ("import sys; sys.path.insert(0, 'tools'); "
             "from tests.test_validate import _playground_prerequisites; _playground_prerequisites()")
    subprocess.run([sys.executable, "-I", "-S", "-B", "-c", probe], check=True, timeout=30,
                   cwd=Path(__file__).resolve().parents[2], stdin=subprocess.DEVNULL)


def _step_execution() -> None:
    steps = (validate.ValidationStep("first", ("fixture", "one"), 10), validate.ValidationStep("second", ("fixture", "two"), 20))
    with tempfile.TemporaryDirectory(prefix="holdfast-validation-") as temporary:
        root = Path(temporary)
        commands: list[tuple[str, ...]] = []

        def complete(command: tuple[str, ...], **kwargs: object) -> subprocess.CompletedProcess[bytes]:
            commands.append(command)
            cast("BinaryIO", kwargs["stdout"]).write(b"independent step evidence\n")
            ensure(kwargs["cwd"] == root and kwargs["stdin"] == subprocess.DEVNULL,
                   "validation step changed checkout or inherited interactive input")
            ensure(kwargs["stderr"] == subprocess.STDOUT and kwargs["timeout"] in {10, 20},
                   "validation step dropped its combined log or timeout")
            return subprocess.CompletedProcess(command, 0)

        with patch.object(validate.subprocess, "run", side_effect=complete), redirect_stdout(StringIO()):
            ensure(validate.run(root, steps, "fixture") == 0, "successful selected steps failed")
        logs = sorted((root / "out" / "validation").glob("*/*.log"))
        ensure(commands == [step.command for step in steps] and len(logs) == 2,
               "validation did not execute/log every selected step exactly once")
        ensure(all(path.read_bytes() == b"independent step evidence\n" for path in logs),
               "validation lost step evidence")


def _fail_fast() -> None:
    steps = (validate.ValidationStep("first", ("fixture",), 10), validate.ValidationStep("must-not-run", ("later",), 10))
    failures: tuple[object, ...] = (subprocess.CompletedProcess(("fixture",), 7),
                                  subprocess.TimeoutExpired("fixture", 10), OSError("unavailable tool"))
    for failure in failures:
        with tempfile.TemporaryDirectory(prefix="holdfast-validation-failure-") as temporary:
            output = StringIO()
            with patch.object(validate.subprocess, "run", side_effect=[failure]) as run, redirect_stdout(output):
                ensure(validate.run(Path(temporary), steps, "fixture") == 1, "failed validation returned success")
            ensure(run.call_count == 1 and "All " not in output.getvalue(), "failed validation ran later work or claimed completion")
            ensure("FAIL first:" in output.getvalue() and ".log" in output.getvalue(),
                   "failed validation omitted the failing step or log path")
    with raises(ValueError, msg="empty validation plan returned success"):
        validate.run(Path(), (), "empty")


def _bounded_log_tail() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-validation-tail-") as temporary:
        path = Path(temporary) / "step.log"
        path.write_bytes(b"discarded prefix" + b"x" * validate.TAIL_BYTES + b"\nlast finding\n")
        tail = validate._tail(path)
        ensure("discarded prefix" not in tail and tail.endswith("last finding\n")
               and len(tail.encode()) == validate.TAIL_BYTES, "failure log tail was incomplete or unbounded")


def _cli_selection_and_errors() -> None:
    with patch.object(validate.corpus, "find_root", return_value=Path("fixture")), \
            patch.object(validate, "run", return_value=1) as run:
        ensure(validate.main(["--full", "--jobs", "2"]) == 1, "CLI lost failed-profile exit status")
        ensure(run.call_args.args[2] == "full" and "2" in run.call_args.args[1][2].command,
               "CLI lost the full profile or job override")
    with patch.object(validate.corpus, "find_root", return_value=Path("fixture")), \
            patch.object(validate, "run", return_value=0) as run:
        ensure(validate.main(["--candidate", "--no-cache",
                              "--qualify", 'holdfast-parser first-slice --ccomp "/a path/ccomp"',
                              "--qualify", "holdfast generated-tests"]) == 0, "candidate qualification failed")
        steps = run.call_args.args[1]
        ensure(run.call_args.kwargs["candidate"] and [s.name for s in steps[:2]] == ["gate", "tests"]
               and "--no-cache" in steps[1].command
               and steps[2].command[-4:] == ("holdfast-parser", "first-slice", "--ccomp", "/a path/ccomp")
               and steps[3].command[-2:] == ("holdfast", "generated-tests"), "candidate dropped a requested check")
    for command in ("", "unknown", "validate --full", '"unclosed'):
        with raises(ValueError, msg="invalid qualification accepted"):
            validate._qualification(command)
    for args in (["--jobs", "0"], ["--jobs", "-1"], ["--full", "--static"], ["--candidate", "--static"], ["--unknown"]):
        with redirect_stderr(StringIO()):
            with raises(SystemExit, msg="invalid validation arguments were accepted") as raised:
                validate.main(args)
            ensure(raised.exception.code == 2, "invalid validation arguments returned the wrong status")


def cases() -> list[Case]:
    return [Case("validation-profiles-preserve-required-platform-coverage", _profiles),
            Case("full-validation-requires-native-tools-and-simulator-inputs", _prerequisites),
            Case("guest-playground-preflight-needs-only-standard-library", _guest_preflight_imports),
            Case("validation-executes-required-steps-and-retains-logs", _step_execution),
            Case("validation-fails-fast-on-exit-timeout-and-launch-failure", _fail_fast),
            Case("validation-failure-tail-is-bounded", _bounded_log_tail),
            Case("validation-cli-profile-propagation-and-argument-refusals", _cli_selection_and_errors)]
