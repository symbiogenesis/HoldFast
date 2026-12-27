# SPDX-License-Identifier: Apache-2.0
"""Identify the ELF loader and libraries used by the development parser and packet replay."""

import os
import re
import struct
import subprocess
import sys
from pathlib import Path

from toolchain.hashing import file_sha256
from toolchain.jsonutil import json_digest

MAX_OUTPUT = 256 * 1024


def run(command: list[str], *, environment: dict[str, str] | None = None,
        directory: Path | None = None) -> bytes:
    try:
        result = subprocess.run(command, env=environment, cwd=directory, stdin=subprocess.DEVNULL, capture_output=True,
                                timeout=30, check=False)
    except subprocess.TimeoutExpired as error:
        raise ValueError(f"native runtime lookup timed out for {Path(command[0]).name}") from error
    if result.returncode or len(result.stdout) > MAX_OUTPUT or len(result.stderr) > MAX_OUTPUT:
        raise ValueError(f"native runtime lookup failed for {Path(command[0]).name}")
    return result.stdout


def read_elf_loader_info(path: Path) -> tuple[bool, Path | None]:
    """Read the dynamic and interpreter program headers of a supported ELF64 image."""
    with path.open("rb") as stream:
        header = stream.read(64)
        if len(header) != 64 or header[:7] != b"\x7fELF\x02\x01\x01":
            raise ValueError(f"unexpected native runtime executable format: {path}")
        offset, = struct.unpack_from("<Q", header, 32)
        size, count = struct.unpack_from("<HH", header, 54)
        if size != 56 or not 1 <= count <= 1024:
            raise ValueError("unsupported ELF program header table")
        dynamic = False
        loader = None
        for index in range(count):
            stream.seek(offset + index * size)
            row = stream.read(size)
            if len(row) != size:
                raise ValueError("truncated ELF program headers")
            kind, = struct.unpack_from("<I", row)
            if kind == 2:  # PT_DYNAMIC
                dynamic = True
            if kind == 3:  # PT_INTERP
                position, = struct.unpack_from("<Q", row, 8)
                length, = struct.unpack_from("<Q", row, 32)
                if not 2 <= length <= 4096 or loader is not None:
                    raise ValueError("invalid ELF interpreter size or count")
                stream.seek(position)
                name = stream.read(length)
                if len(name) != length or not name.startswith(b"/") or not name.endswith(b"\0") or b"\0" in name[:-1]:
                    raise ValueError("unresolved ELF interpreter")
                loader = Path(os.fsdecode(name[:-1]))
    return dynamic, loader


def _parse_loader_dependencies(output: bytes) -> list[Path]:
    if output.strip() == b"statically linked":
        return []
    paths: list[Path] = []
    for line in output.decode().splitlines():
        match = re.fullmatch(r"\s*(?:(\S+) => )?(.+) \(0x[0-9a-fA-F]+\)", line)
        if not match:
            raise ValueError("unresolved native runtime dependency")
        name = match[2]
        if name in {"linux-vdso.so.1", "linux-gate.so.1"} and match[1] is None:
            continue
        path = Path(name)
        if not path.is_absolute():
            raise ValueError("relative native runtime dependency")
        paths.append(path)
    if not paths:
        raise ValueError("empty native library resolution")
    return paths


def _check_environment(environment: dict[str, str]) -> None:
    preload = Path("/etc/ld.so.preload")
    if (environment.get("LD_PRELOAD", "") or environment.get("LD_AUDIT", "")
            or (preload.exists() and preload.read_bytes().strip())):
        raise ValueError("native runtime loader injection is outside the selected profile")


def _dependencies(path: Path, loader: Path, environment: dict[str, str], directory: Path | None) -> list[Path]:
    lookup = run([str(loader), "--list", str(path)], environment={**environment, "LC_ALL": "C"}, directory=directory)
    return _parse_loader_dependencies(lookup)


def resolve_native_dependencies(roots: set[Path], loader: Path, environment: dict[str, str],
                                files: dict[str, Path], *, directory: Path | None = None) -> dict[str, list[str]]:
    _check_environment(environment)
    resolutions: dict[str, list[str]] = {}
    for path in sorted(roots):
        files[str(path)] = path
        dynamic, interpreter = read_elf_loader_info(path)
        if dynamic:
            selected = interpreter or loader
            files[str(selected)] = selected
            dependencies = _dependencies(path, selected, environment, directory)
            files.update({str(item): item for item in dependencies})
            resolutions[str(path)] = [str(item) for item in dependencies]
    return resolutions


def parser_digest(executable: Path) -> str:
    """Bind the native loader and its selected libraries independently of the parser build directory."""
    dynamic, loader = read_elf_loader_info(executable)
    if not dynamic or loader is None:
        raise ValueError("native parser has no dynamic loader")
    _, host_loader = read_elf_loader_info(Path(sys.executable))
    if host_loader is None or not host_loader.samefile(loader):
        raise ValueError("native parser does not use the host loader")
    environment = dict(os.environ)
    _check_environment(environment)
    libraries = _dependencies(executable, loader, environment, executable.parent)
    return json_digest([(str(path), file_sha256(path)) for path in (loader, *libraries)])
