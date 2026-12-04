# SPDX-License-Identifier: Apache-2.0
"""Content identities for in-memory bytes and files on disk."""

import atexit
import ctypes
import errno
import hashlib
import os
import stat
import sys
import threading
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Protocol

RACILY_CLEAN_NS = 2_000_000_000
TEST_WORKERS_ENV = "HOLDFAST_TEST_WORKERS"
_MAX_CACHE_ENTRIES = 65536
_CACHE_LOCK = threading.Lock()
_FILE_DIGEST_CACHE: dict[tuple[str, int, int, int, int, int], str] = {}
_GIT_SHA256_CACHE: dict[tuple[str, str, int, int, int, int, int], tuple[str, str]] = {}
_EXECUTOR_LOCK = threading.Lock()
_HASH_EXECUTOR: list[ThreadPoolExecutor] = []


def inner_worker_budget(cap: int) -> int:
    """Keep inner heavy worker pools serial inside multi-worker test runs so ``--jobs N`` bounds concurrency."""
    cpus = os.process_cpu_count() or 1
    raw = os.environ.get(TEST_WORKERS_ENV, "")
    outer = int(raw) if raw.isdigit() and int(raw) > 0 else 1
    if outer > 1:
        return 1
    return max(1, min(cap, cpus))


def _hash_executor() -> ThreadPoolExecutor:
    if not _HASH_EXECUTOR:
        with _EXECUTOR_LOCK:
            if not _HASH_EXECUTOR:
                raw_outer = os.environ.get(TEST_WORKERS_ENV, "")
                outer = int(raw_outer) if raw_outer.isdigit() and int(raw_outer) > 0 else 1
                if outer > 1:
                    workers = 4
                else:
                    workers = min(16, max(8, os.process_cpu_count() or 8)) if sys.platform == "win32" else 8
                executor = ThreadPoolExecutor(max_workers=workers, thread_name_prefix="holdfast-hash")
                atexit.register(executor.shutdown, wait=True)
                _HASH_EXECUTOR.append(executor)
    return _HASH_EXECUTOR[0]


class _ReadableBytes(Protocol):
    def read(self, size: int = -1, /) -> bytes: ...


_CNG_LOCK = threading.Lock()
_CNG_CACHE: list[tuple[ctypes.CDLL, ctypes.c_void_p, bool] | None] = []


def _cng() -> tuple[ctypes.CDLL, ctypes.c_void_p, bool] | None:
    """Lazily initialize Windows CNG SHA-256 provider (`bcrypt.dll`), thread-safely."""
    if sys.platform != "win32":
        return None
    if _CNG_CACHE:
        return _CNG_CACHE[0]
    with _CNG_LOCK:
        if _CNG_CACHE:
            return _CNG_CACHE[0]
        result: tuple[ctypes.CDLL, ctypes.c_void_p, bool] | None = None
        try:
            bcrypt = ctypes.WinDLL("bcrypt")
            ntstatus, handle, wchar_p, ulong, void_p = (
                ctypes.c_long,
                ctypes.c_void_p,
                ctypes.c_wchar_p,
                ctypes.c_ulong,
                ctypes.c_void_p,
            )
            bcrypt.BCryptOpenAlgorithmProvider.argtypes = [void_p, wchar_p, wchar_p, ulong]
            bcrypt.BCryptOpenAlgorithmProvider.restype = ntstatus
            bcrypt.BCryptCloseAlgorithmProvider.argtypes = [handle, ulong]
            bcrypt.BCryptCloseAlgorithmProvider.restype = ntstatus
            bcrypt.BCryptCreateHash.argtypes = [handle, void_p, void_p, ulong, void_p, ulong, ulong]
            bcrypt.BCryptCreateHash.restype = ntstatus
            bcrypt.BCryptHashData.argtypes = [handle, void_p, ulong, ulong]
            bcrypt.BCryptHashData.restype = ntstatus
            bcrypt.BCryptFinishHash.argtypes = [handle, void_p, ulong, ulong]
            bcrypt.BCryptFinishHash.restype = ntstatus
            bcrypt.BCryptDestroyHash.argtypes = [handle]
            bcrypt.BCryptDestroyHash.restype = ntstatus
            has_oneshot = hasattr(bcrypt, "BCryptHash")
            if has_oneshot:
                bcrypt.BCryptHash.argtypes = [handle, void_p, ulong, void_p, ulong, void_p, ulong]
                bcrypt.BCryptHash.restype = ntstatus
            alg = handle()
            if bcrypt.BCryptOpenAlgorithmProvider(ctypes.byref(alg), "SHA256", None, 0) == 0:
                atexit.register(bcrypt.BCryptCloseAlgorithmProvider, alg, 0)
                result = (bcrypt, alg, has_oneshot)
        except (OSError, AttributeError):
            result = None
        _CNG_CACHE.append(result)
        return result


def sha256_bytes(data: bytes | bytearray | memoryview) -> str:
    """Return the SHA-256 hex digest of ``data``."""
    raw = data if isinstance(data, bytes) else bytes(data)
    cng = _cng()
    if cng is not None and len(raw) <= 0xFFFFFFFF:
        bcrypt, alg, has_oneshot = cng
        out = (ctypes.c_ubyte * 32)()
        if has_oneshot:
            if bcrypt.BCryptHash(alg, None, 0, raw, len(raw), out, 32) == 0:
                return bytes(out).hex()
        else:
            hobj = ctypes.c_void_p()
            if bcrypt.BCryptCreateHash(alg, ctypes.byref(hobj), None, 0, None, 0, 0) == 0:
                try:
                    if (
                        bcrypt.BCryptHashData(hobj, raw, len(raw), 0) == 0
                        and bcrypt.BCryptFinishHash(hobj, out, 32, 0) == 0
                    ):
                        return bytes(out).hex()
                finally:
                    bcrypt.BCryptDestroyHash(hobj)
    return hashlib.sha256(raw).hexdigest()


def digest_stream(stream: _ReadableBytes, *, chunk_size: int = 1024 * 1024) -> tuple[str, int]:
    """Return ``(sha256_hex, byte_count)`` by reading ``stream`` sequentially to EOF."""
    first = stream.read(chunk_size)
    if len(first) < chunk_size:
        return sha256_bytes(first), len(first)
    second = stream.read(chunk_size)
    if not second:
        return sha256_bytes(first), len(first)
    total = len(first) + len(second)
    cng = _cng()
    if cng is not None:
        bcrypt, alg, _ = cng
        hobj = ctypes.c_void_p()
        if bcrypt.BCryptCreateHash(alg, ctypes.byref(hobj), None, 0, None, 0, 0) == 0:
            out = (ctypes.c_ubyte * 32)()
            try:
                if (
                    bcrypt.BCryptHashData(hobj, first, len(first), 0) == 0
                    and bcrypt.BCryptHashData(hobj, second, len(second), 0) == 0
                ):
                    ok = True
                    while chunk := stream.read(chunk_size):
                        total += len(chunk)
                        if bcrypt.BCryptHashData(hobj, chunk, len(chunk), 0) != 0:
                            ok = False
                            break
                    if ok and bcrypt.BCryptFinishHash(hobj, out, 32, 0) == 0:
                        return bytes(out).hex(), total
            finally:
                bcrypt.BCryptDestroyHash(hobj)
            raise OSError("Windows CNG SHA-256 stream hashing failed")
    hasher = hashlib.sha256()
    hasher.update(first)
    hasher.update(second)
    while chunk := stream.read(chunk_size):
        total += len(chunk)
        hasher.update(chunk)
    return hasher.hexdigest(), total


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
        digest = digest_stream(stream)[0]
    after = path.stat()
    if os.path.samestat(before, after) and (before.st_size, before.st_mtime_ns, before.st_ctime_ns) == (
            after.st_size, after.st_mtime_ns, after.st_ctime_ns):
        store_file_digest(path, after, digest)
    return digest


def file_git_and_sha256(path: Path, git_algorithm: str) -> tuple[str, str]:
    """Compute ``(git_object_digest, sha256_digest)`` for a non-symlink regular file."""
    before = os.lstat(path)
    if not stat.S_ISREG(before.st_mode):
        raise OSError(errno.EINVAL, "not a regular file", str(path))
    if is_racily_clean(before, time.time_ns()):
        gkey = (git_algorithm, *_cache_key(path, before))
        with _CACHE_LOCK:
            cached = _GIT_SHA256_CACHE.get(gkey)
        if cached is not None:
            return cached
    git_hash = hashlib.new(git_algorithm, usedforsecurity=False)
    with path.open("rb") as stream:
        fd_stat = os.fstat(stream.fileno())
        if not os.path.samestat(before, fd_stat):
            raise OSError(errno.EINVAL, "file replaced during open", str(path))
        git_hash.update(f"blob {fd_stat.st_size}\0".encode("ascii"))
        first = stream.read(1024 * 1024)
        if len(first) < 1024 * 1024:
            git_hash.update(first)
            source_digest = sha256_bytes(first)
        else:
            git_hash.update(first)
            source_hash = hashlib.sha256()
            source_hash.update(first)
            while chunk := stream.read(1024 * 1024):
                git_hash.update(chunk)
                source_hash.update(chunk)
            source_digest = source_hash.hexdigest()
    git_digest = git_hash.hexdigest()
    after = os.lstat(path)
    now_ns = time.time_ns()
    if (
        stat.S_ISREG(after.st_mode)
        and os.path.samestat(before, after)
        and (before.st_size, before.st_mtime_ns, before.st_ctime_ns)
        == (after.st_size, after.st_mtime_ns, after.st_ctime_ns)
        and is_racily_clean(after, now_ns)
    ):
        gkey = (git_algorithm, *_cache_key(path, after))
        with _CACHE_LOCK:
            if len(_GIT_SHA256_CACHE) >= _MAX_CACHE_ENTRIES:
                _GIT_SHA256_CACHE.clear()
            _GIT_SHA256_CACHE[gkey] = (git_digest, source_digest)
        store_file_digest(path, after, source_digest)
    return git_digest, source_digest


def file_git_and_sha256_many(paths: Sequence[Path], git_algorithm: str) -> dict[Path, tuple[str, str]]:
    """Compute ``(git_object_digest, sha256_digest)`` pairs for ``paths`` in parallel."""
    unique_paths = list(dict.fromkeys(paths))
    if not unique_paths:
        return {}
    if len(unique_paths) == 1:
        return {unique_paths[0]: file_git_and_sha256(unique_paths[0], git_algorithm)}
    results = list(_hash_executor().map(lambda path: file_git_and_sha256(path, git_algorithm), unique_paths))
    return dict(zip(unique_paths, results, strict=True))


def file_sha256_many(paths: Sequence[Path]) -> dict[Path, str]:
    """Compute SHA-256 digests for ``paths`` in parallel, preserving ``OSError`` propagation."""
    unique_paths = list(dict.fromkeys(paths))
    if not unique_paths:
        return {}
    if len(unique_paths) == 1:
        return {unique_paths[0]: file_sha256(unique_paths[0])}
    digests = list(_hash_executor().map(file_sha256, unique_paths))
    return dict(zip(unique_paths, digests, strict=True))


def installed_library_hashes(roots: set[Path], label: str) -> dict[str, str]:
    """Inventory resolved library roots, retaining file aliases and refusing directory aliases."""
    paths: list[Path] = []
    for root in sorted(path for path in roots if not any(parent in roots for parent in path.parents)):
        if not root.is_dir():
            raise ValueError(f"{label} root is missing")
        # Recheck the paths after enumeration in case a listed directory or file became an alias.
        for path in sorted(root.rglob("*")):
            if path.is_symlink() and path.is_dir():
                raise ValueError(f"{label} has a directory alias")
            if path.is_file():
                paths.append(path)
    return {str(path): file_sha256(path) for path in paths}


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
    base_prefix = f"{base_dir}{os.sep}"
    prefix_len = len(base_prefix)
    is_posix = os.sep == "/"
    out: dict[str, str] = {}
    for path, digest in digests.items():
        raw = str(path)
        if raw.startswith(base_prefix):
            rel = raw[prefix_len:] if is_posix else raw[prefix_len:].replace("\\", "/")
        else:
            rel = path.relative_to(base_dir).as_posix()
        out[rel] = digest
    return out
