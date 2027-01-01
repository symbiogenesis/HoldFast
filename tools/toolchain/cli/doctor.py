# SPDX-License-Identifier: Apache-2.0
"""Check [native setup](../../README.md#native-tooling) before dependency sync or a parser build."""

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

from toolchain import proofenv, pyversion
from toolchain.commands import WSL_RUNNER


def _uv(required: str) -> list[str]:
    executable = shutil.which("uv")
    if executable is None:
        return [f"Install uv {required} and add it to PATH."]
    try:
        result = subprocess.run([executable, "--version"], stdin=subprocess.DEVNULL, capture_output=True,
                                encoding="utf-8", errors="replace", check=True, timeout=10)
    except (OSError, subprocess.SubprocessError) as error:
        return [f"Cannot run {executable} --version ({error}). Check your uv {required} installation."]
    if result.stdout.split()[:2] != ["uv", required]:
        return [f"Expected uv {required}, found {result.stdout.strip()!r} at {executable}. Check PATH."]
    print(f"uv {required} at {executable}")
    return []


def _cache(path: Path) -> list[str]:
    """Check the nearest existing ancestor without creating the cache."""
    try:
        resolved = path.resolve()
        kind = proofenv.filesystem(resolved)
        if not kind or kind in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS:
            return [f"{path} needs persistent native storage. Set VOS_BUILD_ROOT on a local Linux filesystem."]
        parent = next((candidate for candidate in (resolved, *resolved.parents) if candidate.exists()), resolved)
        if not parent.is_dir() or not os.access(parent, os.W_OK | os.X_OK):
            return [f"Cannot write under {parent}. Set VOS_BUILD_ROOT to a writable Linux directory."]
    except OSError as error:
        return [f"Cannot inspect {path} ({error}). Check VOS_BUILD_ROOT."]
    return []


def _native() -> list[str]:
    build = proofenv.build_root()
    print(f"Build directory {build}")
    print(f"opam root {proofenv.opam_root()}")
    for switch in proofenv.SWITCH_TOOLS:
        print(f"  {switch}")
    missing = proofenv.toolchain_findings()
    if shutil.which("pkg-config") is None:
        missing.append("pkg-config on PATH")
    return [*_cache(build), *(f"Missing {item}." for item in missing)]


def _wsl(root: Path) -> list[str]:
    print("Checking the default WSL distribution as root.", flush=True)
    try:
        result = subprocess.run([*WSL_RUNNER, "doctor"], cwd=root, stdin=subprocess.DEVNULL,
                                check=False, timeout=45)
    except (OSError, subprocess.SubprocessError) as error:
        return [f"Cannot start the WSL check ({error}). Check the default distribution with 'wsl --status'."]
    if result.returncode:
        return ["Check Python, uv and the opam switches under 'wsl -u root', or run all commands "
                "inside WSL as the user who installed them."]
    return []


def main(argv: list[str] | None = None) -> int:
    argparse.ArgumentParser(prog="run.py doctor", description="Check the local parser and proof tools "
                            "without installing packages or building the parser.").parse_args(argv)
    root = Path(__file__).resolve().parents[3]
    print(f"{sys.platform} Python {pyversion.supported_version(root)} at {sys.executable}")
    findings = _uv(pyversion.supported_uv(root))
    if shutil.which("git") is None:
        findings.append("Install Git and add it to PATH.")
    if sys.platform == "win32":
        findings.extend(_wsl(root))
    elif sys.platform == "linux":
        print(f"Linux user ID {os.geteuid()} (home {Path.home()})")
        findings.extend(_native())
    else:
        findings.append("Use Linux or Windows with WSL for the native tools.")
    if findings:
        for item in findings:
            print(f"  - {item}")
        print("See tools/README.md#native-tooling for installation steps.")
        return 1
    if sys.platform == "linux":
        print("Native prerequisites found. Run holdfast-parser support to build and check the parser.")
    return 0
