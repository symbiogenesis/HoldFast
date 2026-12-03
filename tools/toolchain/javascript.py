# SPDX-License-Identifier: Apache-2.0
"""Lint tracked JavaScript with the pinned standalone Oxlint executable."""

import io
import platform
import stat
import subprocess
import sys
import tarfile
import zipfile
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from filelock import FileLock

from toolchain.atomic import atomic_path
from toolchain.dependency_audit import get_bytes
from toolchain.hashing import file_sha256, sha256_bytes

VERSION = "1.95.0"
_DOWNLOAD = f"https://github.com/oxc-project/oxc/releases/download/oxlint_v{VERSION}"


@dataclass(frozen=True)
class _Artifact:
    target: str
    archive_digest: str
    executable_digest: str


_ARTIFACTS = {
    ("linux", "aarch64"): _Artifact(
        "aarch64-unknown-linux-gnu",
        "8cb1fa1ac7ab4a6caae3003ffa1d6b2cf1b939fda977dddc971234ee6fccb8c7",
        "868aa95dd5598d6de0a5cc35d17dce811b8b10f93e9e1e435462e000058cd2bb",
    ),
    ("linux", "x86_64"): _Artifact(
        "x86_64-unknown-linux-gnu",
        "180d51ffd469995f394ba379a4b6f73c55ddb98443df442e3e456951d874a5f1",
        "e16796fdd25f5ee087388ed5d5b33a8667297fa4d23e123520e3718a75e81460",
    ),
    ("win32", "aarch64"): _Artifact(
        "aarch64-pc-windows-msvc",
        "ce39668453df1999d126fcca999b4573601677a24eb25eed5f58d97bbfaa8d0f",
        "025484782366c64e04150f489d426573780e350453757efed50b40d121cbe3d9",
    ),
    ("win32", "x86_64"): _Artifact(
        "x86_64-pc-windows-msvc",
        "8a0e8384ee8ff23892ff878dead150c8632fb447ca905e95aed2c5e6684ab921",
        "824eaad3ac692ab2f2570cd8b5fe5e35953ca1db937dcfb885f545285a5d28ba",
    ),
}


def _extract(raw: bytes, name: str, *, windows: bool) -> bytes:
    if windows:
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            return archive.read(name)
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        member = archive.getmember(name)
        if member.isfile() and (stream := archive.extractfile(member)) is not None:
            with stream:
                return stream.read()
    raise ValueError(f"Oxlint archive is missing executable member {name}")


def executable(root: Path) -> Path:
    """Use the reviewed binary, authenticating the release archive on first use."""
    machine = platform.machine().lower()
    machine = {"arm64": "aarch64", "amd64": "x86_64"}.get(machine, machine)
    artifact = _ARTIFACTS.get((sys.platform, machine))
    if artifact is None:
        raise ValueError(f"Oxlint {VERSION} has no pinned binary for {sys.platform}/{machine}")
    windows = sys.platform == "win32"
    stem = f"oxlint-{artifact.target}"
    name = stem + (".exe" if windows else "")
    filename = stem + (".zip" if windows else ".tar.gz")
    directory = root / "out" / "oxlint" / VERSION
    directory.mkdir(parents=True, exist_ok=True)
    target = directory / name
    with FileLock(directory / f"{stem}.lock", timeout=60):
        if target.is_file() and file_sha256(target) == artifact.executable_digest:
            return target
        cached = directory / filename
        raw = cached.read_bytes() if cached.is_file() else b""
        if sha256_bytes(raw) != artifact.archive_digest:
            raw = get_bytes(f"{_DOWNLOAD}/{filename}", limit=8_000_000)
        if sha256_bytes(raw) != artifact.archive_digest:
            raise ValueError(f"Oxlint archive SHA-256 mismatch for {filename}")
        binary = _extract(raw, name, windows=windows)
        if sha256_bytes(binary) != artifact.executable_digest:
            raise ValueError(f"Oxlint executable SHA-256 mismatch for {name}")
        with atomic_path(target) as pending:
            pending.write_bytes(binary)
            if not windows:
                pending.chmod(pending.stat().st_mode | stat.S_IXUSR)
        return target


def lint_findings(root: Path, paths: Sequence[str]) -> list[str]:
    """Return blocking Oxlint findings for the explicit Git-index paths."""
    if not paths:
        return []
    try:
        command = [str(executable(root)), "--config", str(root / ".oxlintrc.json"),
                   "--disable-nested-config", "--no-ignore", "--deny-warnings", "--format", "unix"]
        # With the scoped rule off, every inline disable directive is unused.
        directives = ("--allow", "no-undef", "--report-unused-disable-directives-severity", "error")

        def run_pass(flags: tuple[str, ...]) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                [*command, *flags, "--", *paths], cwd=root, stdin=subprocess.DEVNULL,
                capture_output=True, encoding="utf-8", errors="replace", timeout=60, check=False,
            )

        with ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(run_pass, ((), directives)))
        for result in results:
            if result.returncode:
                return (result.stdout + result.stderr).strip().splitlines() or [
                    f"Oxlint {VERSION} exited {result.returncode} without diagnostics"
                ]
    except (OSError, ValueError, KeyError, tarfile.TarError, zipfile.BadZipFile, subprocess.SubprocessError) as err:
        return [f"Oxlint {VERSION} could not run: {err}"]
    return []
