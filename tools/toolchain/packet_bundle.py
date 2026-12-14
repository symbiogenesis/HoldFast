# SPDX-License-Identifier: Apache-2.0
"""Transport retained packet reports and artifacts without changing their producer bytes."""

import json
import os
import re
import stat
import tempfile
from collections.abc import Generator, Mapping
from contextlib import contextmanager
from pathlib import Path
from typing import cast

from toolchain.hashing import DigestLimitError, digest_stream, read_bounded, sha256_bytes
from toolchain.jsonutil import unique_object


def _plain(path: Path, *, directory: bool = False) -> None:
    mode = path.lstat().st_mode
    if path.is_junction() or not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
        raise ValueError(f"expected an unaliased packet bundle {'directory' if directory else 'file'}: {path}")


def subject(directory: Path, name: str) -> Path:
    """Resolve a fixed or inventoried relative subject beneath the selected bundle."""
    relative = Path(name)
    if (not name or relative.anchor or relative.as_posix() != name
            or any(part in {".", ".."} or "\\" in part or ":" in part for part in relative.parts)
            or not relative.parts):
        raise ValueError(f"invalid relative packet bundle subject: {name}")
    path = directory
    _plain(directory, directory=True)
    for part in relative.parts[:-1]:
        path /= part
        _plain(path, directory=True)
    path /= relative.name
    _plain(path)
    return path


def read_report(path: Path, limit: int, expected: str) -> tuple[bytes, dict[str, object]]:
    with path.open("rb") as stream:
        raw = read_bounded(stream, limit)
    if len(raw) > limit or sha256_bytes(raw) != expected:
        raise ValueError("packet report changed after verification")
    report = json.loads(raw, object_pairs_hook=unique_object)
    if not isinstance(report, dict):
        raise TypeError("packet report must be an object")
    return raw, cast("dict[str, object]", report)


@contextmanager
def destination(path: Path) -> Generator[Path]:
    """Only publish a new, complete directory. A concurrent publisher keeps its result."""
    if os.path.lexists(path):
        raise ValueError("packet bundle destination already exists")
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".packet-bundle-", dir=path.parent) as work:
        pending = Path(work) / "bundle"
        pending.mkdir()
        yield pending
        if os.path.lexists(path):
            raise ValueError("packet bundle destination already exists")
        pending.rename(path)


def producer_path(value: object, *, prefix: str = "") -> Path:
    if not isinstance(value, str):
        raise TypeError("packet receipt producer path is missing")
    path = Path(value)
    if (not path.is_absolute() or ".." in path.parts or str(path) != value
            or (prefix and not re.fullmatch(re.escape(prefix) + r"[a-z0-9_]+", path.name))):
        raise ValueError("invalid packet receipt producer path")
    return path


def relocate(report: dict[str, object], outputs: Path, source: Path, example: str) -> dict[str, object]:
    """Translate retained output locators for the checker. Transcripts and receipt bytes stay original."""
    origin = producer_path(report.get("directory"), prefix="slice-")
    source_origin = producer_path(report.get("source"))
    if source_origin.parts[-len(Path(example).parts):] != Path(example).parts:
        raise ValueError("first-slice receipt source names another subject")
    old, new = str(origin), str(outputs)

    def rewrite_name(name: str) -> str:
        if name == old or name.startswith(old + os.sep):
            return str(outputs / producer_path(name).relative_to(origin))
        if old != new and (name == new or name.startswith(new + os.sep)):
            raise ValueError("packet receipt mixes producer and consumer output paths")
        return name

    def rewrite(value: object) -> object:
        if isinstance(value, str):
            return rewrite_name(value)
        if isinstance(value, list):
            return [rewrite(item) for item in value]
        if isinstance(value, dict):
            return {rewrite_name(key): rewrite(item) for key, item in value.items()}
        return value

    translated = report.copy()
    for field in ("directory", "artifacts_sha256", "gallina", "lowered_c", "steps", "compiler_trace",
                  "purecap_cheri_runs", "scalar_cold_branch", "compcert_sail"):
        if field in report:
            translated[field] = rewrite(report[field])
    translated["source"] = str(source)
    return translated


def match_execution(recorded: object, local: dict[str, object]) -> bool:
    """Compare complete execution identities, resolving each role through the local configuration."""
    if not isinstance(recorded, dict) or not isinstance(files := recorded.get("files"), dict):
        return False
    local_files = cast("dict[str, dict[str, str]]", local["files"])
    if files.keys() != local_files.keys():
        return False
    translated = {}
    for role, entry in files.items():
        if not isinstance(entry, dict):
            return False
        producer_path(entry.get("path"))
        translated[role] = {**entry, "path": local_files[role]["path"]}
    return {**recorded, "files": translated} == local


def copy_files(directory: Path, retained: Mapping[str, object], output: Path, *,
               max_entries: int, max_bytes: int) -> None:
    if not 0 < len(retained) <= max_entries:
        raise ValueError("packet bundle inventory exceeds its entry bound or is empty")
    size = 0
    for name, expected in retained.items():
        source = subject(directory, name)
        target = output / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with source.open("rb") as stream, target.open("xb") as destination_file:
            try:
                digest, length = digest_stream(
                    stream, chunk_size=65_536, limit=max_bytes - size, on_chunk=destination_file.write,
                )
            except DigestLimitError as error:
                raise ValueError("packet bundle exceeds its byte bound") from error
        size += length
        if digest != expected:
            raise ValueError(f"packet bundle subject differs from its bound digest: {name}")
