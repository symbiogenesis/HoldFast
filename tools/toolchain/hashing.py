# SPDX-License-Identifier: Apache-2.0
"""Content identities for in-memory bytes and files on disk."""

import atexit
import hashlib
import os
import stat
import threading
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Protocol

RACILY_CLEAN_NS = 2_000_000_000
_MAX_CACHE_ENTRIES = 65536
_CACHE_LOCK = threading.Lock()
_FILE_DIGEST_CACHE: dict[tuple[str, int, int, int, int, int], str] = {}
_EXECUTOR_LOCK = threading.Lock()
_HASH_EXECUTOR: list[ThreadPoolExecutor] = []


def _hash_executor() -> ThreadPoolExecutor:
    if not _HASH_EXECUTOR:
        with _EXECUTOR_LOCK:
            if not _HASH_EXECUTOR:
                workers = min(16, max(4, (os.cpu_count() or 4) * 2))
                executor = ThreadPoolExecutor(max_workers=workers, thread_name_prefix="holdfast-hash")
                atexit.register(executor.shutdown, wait=True)
                _HASH_EXECUTOR.append(executor)
    return _HASH_EXECUTOR[0]


class _ReadableBytes(Protocol):
    def read(self, size: int = ..., /) -> bytes: ...


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_bounded(stream: _ReadableBytes, limit: int, *, chunk_size: int = 65_536) -> bytes:
    """Read at most limit + 1 bytes in bounded chunks."""
    chunks: list[bytes] = []
    total = 0
    while total <= limit:
        chunk = stream.read(min(chunk_size, limit - total + 1))
        if not chunk:
            break
        chunks.append(chunk)
        total += len(chunk)
    return b"".join(chunks)


def is_racily_clean(info: os.stat_result, now_ns: int) -> bool:
    """Require a regular file with timestamps strictly older than the racy window."""
    latest = max(info.st_mtime_ns, info.st_ctime_ns)
    return stat.S_ISREG(info.st_mode) and now_ns - latest >= RACILY_CLEAN_NS


def _cache_key(path: Path, info: os.stat_result) -> tuple[str, int, int, int, int, int]:
    return (str(path), info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)


def cached_file_digest(path: Path) -> tuple[str, int] | None:
    """Return ``(digest, size)`` if ``path`` is a racily-clean cache hit, else ``None``."""
    info = path.stat()
    if not is_racily_clean(info, time.time_ns()):
        return None
    key = _cache_key(path, info)
    with _CACHE_LOCK:
        digest = _FILE_DIGEST_CACHE.get(key)
    return None if digest is None else (digest, info.st_size)


def store_file_digest(path: Path, info: os.stat_result, digest: str) -> None:
    """Record ``digest`` when ``info`` represents an uncorrupted racily-clean regular file."""
    if not is_racily_clean(info, time.time_ns()):
        return
    key = _cache_key(path, info)
    with _CACHE_LOCK:
        if len(_FILE_DIGEST_CACHE) >= _MAX_CACHE_ENTRIES:
            _FILE_DIGEST_CACHE.clear()
        _FILE_DIGEST_CACHE[key] = digest


def file_sha256(path: Path) -> str:
    before = path.stat()
    if is_racily_clean(before, time.time_ns()):
        key = _cache_key(path, before)
        with _CACHE_LOCK:
            cached = _FILE_DIGEST_CACHE.get(key)
        if cached is not None:
            return cached
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    after = path.stat()
    if os.path.samestat(before, after) and (before.st_size, before.st_mtime_ns, before.st_ctime_ns) == (
            after.st_size, after.st_mtime_ns, after.st_ctime_ns):
        store_file_digest(path, after, digest)
    return digest


def file_sha256_many(paths: Sequence[Path]) -> dict[Path, str]:
    """Compute SHA-256 digests for ``paths`` in parallel, preserving ``OSError`` propagation."""
    unique_paths = list(dict.fromkeys(paths))
    if not unique_paths:
        return {}
    if len(unique_paths) == 1:
        path = unique_paths[0]
        return {path: file_sha256(path)}
    digests = list(_hash_executor().map(file_sha256, unique_paths))
    return dict(zip(unique_paths, digests, strict=True))


def installed_library_hashes(roots: set[Path], label: str) -> dict[str, str]:
    """Inventory resolved library roots, retaining file aliases and refusing directory aliases."""
    files: dict[str, str] = {}
    for root in sorted(path for path in roots if not any(parent in roots for parent in path.parents)):
        if not root.is_dir():
            raise ValueError(f"{label} root is missing")
        paths: list[Path] = []
        pending = [root]
        while pending:
            with os.scandir(pending.pop()) as entries:
                for entry in entries:
                    if entry.is_dir():
                        if entry.is_symlink():
                            raise ValueError(f"{label} has a directory alias")
                        pending.append(Path(entry.path))
                    elif entry.is_file():
                        paths.append(Path(entry.path))
        for path in sorted(paths):
            files[str(path)] = file_sha256(path)
    return files


def _scan_python_sources(directory: Path) -> list[Path]:
    collected: list[Path] = []
    pending = [directory]
    while pending:
        current = pending.pop()
        with os.scandir(current) as entries:
            for entry in entries:
                if entry.is_dir(follow_symlinks=False):
                    pending.append(Path(entry.path))
                elif entry.name.endswith(".py") and entry.is_file():
                    collected.append(Path(entry.path))
    collected.sort()
    return collected


def toolchain_source_hashes(
    base_dir: Path,
    toolchain_dir: Path,
    *,
    required_files: Sequence[Path] = (),
    optional_files: Sequence[Path] = (),
    resolve_paths: bool = False,
) -> dict[str, str]:
    """Hash local Python compiler sources, parser assets, and specified dependency files."""
    resolved_base = base_dir.resolve() if resolve_paths else base_dir
    paths: list[Path] = _scan_python_sources(toolchain_dir) if toolchain_dir.is_dir() else []
    parser_dir = toolchain_dir / "parser"
    if parser_dir.is_dir():
        with os.scandir(parser_dir) as entries:
            parser_files = sorted(Path(entry.path) for entry in entries if entry.is_file())
        paths.extend(parser_files)
    paths.extend(path for path in optional_files if path.is_file())
    paths.extend(required_files)
    digests = file_sha256_many(paths)
    if resolve_paths:
        return {path.resolve().relative_to(resolved_base).as_posix(): digest for path, digest in digests.items()}
    return {path.relative_to(base_dir).as_posix(): digest for path, digest in digests.items()}
