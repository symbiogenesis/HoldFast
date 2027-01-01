# SPDX-License-Identifier: Apache-2.0
"""The first setup check must work before the [native tools](../README.md#native-tooling) do."""

import io
import os
import subprocess
import sys
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, temporary_directory
from toolchain import commands, proofenv, pyversion, toolenv
from toolchain.cli import doctor

INDEPENDENT_CASES = True


def _before_sync() -> None:
    ensure(commands.BY_NAME["doctor"].environment == "stdlib", "doctor depends on a provisioned environment")
    result = subprocess.run([sys.executable, "-I", "-S", "-B", "tools/run.py", "doctor", "--help"],
                            cwd=TOOLS.parent, capture_output=True, text=True, check=False, timeout=30)
    ensure(result.returncode == 0 and "without installing" in result.stdout,
           f"doctor unavailable before site packages: {result.stderr}")
    with (patch.object(doctor.shutil, "which", return_value=None),
          patch.object(doctor.sys, "platform", "linux"),
          patch.object(os, "geteuid", return_value=1000, create=True),
          patch.object(doctor, "_cache", return_value=[]),
          patch.object(proofenv, "switch_bin", return_value=None),
          patch.object(doctor.subprocess, "run") as run,
          redirect_stdout(io.StringIO()) as output):
        code = doctor.main([])
    text = output.getvalue()
    ensure(code == 1 and not run.called and all(item in text for item in (
        f"Install uv {pyversion.supported_uv(TOOLS.parent)}", "Install Git", "opam on PATH",
        proofenv.MENHIR_SWITCH, proofenv.ROCQ_SWITCH, "tools/README.md#native-tooling")),
        f"missing dependencies did not yield actionable instructions: {text}")


def _build_paths() -> None:
    with (patch.dict(os.environ, {"VOS_BUILD_ROOT": ""}),
          patch.object(sys, "platform", "linux"),
          patch.object(os, "geteuid", return_value=1000, create=True) as uid):
        home = Path.home() / ".cache" / "holdfast"
        ensure(proofenv.lane_root("starter") == home / "lane-starter", "non-root build escaped the user's cache")
        uid.return_value = 0
        ensure(proofenv.lane_root("") == Path("/root/build"), "changed the root user's cache")
        os.environ["VOS_BUILD_ROOT"] = str(home / "elsewhere")
        ensure(proofenv.build_root() == home / "elsewhere", "ignored an explicit build directory")
        uid.return_value = 1000
        ensure(proofenv.build_root() == home / "elsewhere", "ignored an ordinary user's build directory")
    with patch.object(sys, "platform", "win32"), patch.dict(os.environ, {"VOS_BUILD_ROOT": ""}):
        ensure(proofenv.lane_root("starter").as_posix() == "/root/build/lane-starter",
               "Windows worktrees no longer match the WSL dispatch account")
        os.environ["VOS_BUILD_ROOT"] = "/opt/build"
        ensure(proofenv.lane_root("starter").as_posix() == "/opt/build/lane-starter",
               "ignored the explicit guest build directory on Windows")


def _native_storage() -> None:
    with temporary_directory(prefix="holdfast-setup-") as directory:
        target = directory / "missing" / "build"
        with patch.object(proofenv, "filesystem", return_value="ext4"):
            ensure(not doctor._cache(target) and not target.exists(), "checking a new cache wrote to disk or failed")
            opam = directory / "switches"
            with (patch.dict(os.environ, {"VOS_BUILD_ROOT": str(target), "OPAMROOT": str(opam)}),
                  redirect_stdout(io.StringIO()) as output):
                missing = doctor._native()
            ensure(str(target) in output.getvalue() and str(opam) in output.getvalue()
                   and str(opam / proofenv.ROCQ_SWITCH) in " ".join(missing),
                   "doctor checked different paths from the selected build and opam roots")
            with patch.object(os, "access", return_value=False):
                ensure("VOS_BUILD_ROOT" in str(doctor._cache(target)), "unwritable cache accepted")
            target.parent.write_bytes(b"file")
            ensure("VOS_BUILD_ROOT" in str(doctor._cache(target)), "file on the build path accepted")
        for kind in ("tmpfs", "9p", ""):
            with patch.object(proofenv, "filesystem", return_value=kind):
                ensure("persistent native storage" in str(doctor._cache(directory)), f"accepted {kind!r}")


def _uv_and_guest() -> None:
    with (patch.object(doctor.shutil, "which", return_value="uv"),
          patch.object(doctor.subprocess, "run") as run):
        run.return_value.stdout = "uv 1.0.1 (build info)"
        ensure(bool(doctor._uv("1.0.0")) and not doctor._uv("1.0.1"), "uv version check ignored the patch release")
        run.side_effect = subprocess.TimeoutExpired("uv", 10)
        ensure(bool(doctor._uv("1.0.1")), "uv timeout accepted")
    with patch.object(doctor.subprocess, "run") as run:
        run.return_value.returncode = 1
        ensure("wsl -u root" in str(doctor._wsl(TOOLS.parent)), "failed WSL check lost account guidance")
        ensure(run.call_args.args[0] == [*commands.WSL_RUNNER, "doctor"] and
               toolenv.wsl_python_command("probe")[:len(commands.WSL_PYTHON)] == list(commands.WSL_PYTHON),
               "doctor and parser bootstrap ran under different WSL settings")
        run.side_effect = FileNotFoundError("wsl")
        ensure("wsl --status" in str(doctor._wsl(TOOLS.parent)), "missing WSL yielded no recovery")


def cases() -> list[Case]:
    return [Case("doctor before sync", _before_sync),
            Case("root and non-root build paths", _build_paths),
            Case("writable persistent native storage", _native_storage),
            Case("uv release and WSL dispatch", _uv_and_guest)]
