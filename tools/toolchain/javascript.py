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

VERSION = "1.100.0"
_DOWNLOAD = f"https://github.com/oxc-project/oxc/releases/download/oxlint_v{VERSION}"


@dataclass(frozen=True)
class _Artifact:
    target: str
    archive_digest: str
    executable_digest: str


_ARTIFACTS = {
    ("linux", "aarch64"): _Artifact(
        "aarch64-unknown-linux-gnu",
        "497cb2c5703e1ddd97c736509361982c90600570672f85ad67e2981f0ca62ea7",
        "5e950b461e001ce4baf4c552b7324af0ec451a9c786ef4487a16e6f26fd634f5",
    ),
    ("linux", "x86_64"): _Artifact(
        "x86_64-unknown-linux-gnu",
        "accb79054af9ada953d475453ec1dc465cce36e07e8c7e2c2e32017fe20e87d0",
        "99d8f46127832e57ba9af88d50e03ca4d03a1511a211239d13e0cf64abb3e917",
    ),
    ("win32", "aarch64"): _Artifact(
        "aarch64-pc-windows-msvc",
        "f9ad792729dfd5e766a99abb5d31394a38debbcd41fe1f2ee808415126c61666",
        "63c9da9547ed266928d04843dbc1f82730802ea92d326908ae96a20574e30f3c",
    ),
    ("win32", "x86_64"): _Artifact(
        "x86_64-pc-windows-msvc",
        "0b79fe55dea486822cc6bf5abd77425720e0ec76638101cccec7ddf0ef1cc247",
        "d4ad216fa0cc4347788a02a2a42e4932aa69b221984899f6b697d89519997b8d",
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
