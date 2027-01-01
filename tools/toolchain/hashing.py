# SPDX-License-Identifier: Apache-2.0
"""Content identities for in-memory bytes and files on disk."""

import atexit
import ctypes
import errno
import hashlib
import io
import json
import os
import re
import stat
import sys
import tempfile
import threading
import time
from collections.abc import Callable, Generator, Iterable, Sequence
from concurrent.futures import Future, ThreadPoolExecutor, wait
from contextlib import contextmanager
from itertools import batched
from pathlib import Path
from typing import Literal, Protocol, cast

RACILY_CLEAN_NS = 2_000_000_000
TEST_WORKERS_ENV = "HOLDFAST_TEST_WORKERS"
DIGEST_CACHE_ENV = "HOLDFAST_DIGEST_CACHE"
_SMALL_FILE_BYTES = 64 * 1024
_PROBE_BATCH_SIZE = 256
_MAX_CACHE_ENTRIES = 65536
_SHA256 = re.compile(r"[0-9a-f]{64}")
_GIT_OID = {"sha1": re.compile(r"[0-9a-f]{40}"), "sha256": _SHA256}
_PERSISTENT_FORMAT = "holdfast-digest-cache-v1"
_MAX_PERSISTENT_ENTRIES = 16_384
_MAX_PERSISTENT_BYTES = 16 * 1024 * 1024
type _FileKey = tuple[str, int, int, int, int, int]
type _GitKey = tuple[str, str, int, int, int, int, int]
_CACHE_LOCK = threading.Lock()
_FILE_DIGEST_CACHE: dict[_FileKey, str] = {}
_GIT_SHA256_CACHE: dict[_GitKey, tuple[str, str]] = {}
_NEW_FILE_ENTRIES: dict[_FileKey, str] = {}
_NEW_GIT_ENTRIES: dict[_GitKey, tuple[str, str]] = {}
_PERSISTENT_STATE: dict[str, object] = {"loaded": False, "env": None}
_READ_OBSERVER_SLOT: list[Callable[[Path], None] | None] = [None]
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


type _Algorithm = Literal["sha1", "sha256"]
type _Provider = tuple[ctypes.CDLL, ctypes.c_void_p, bool]
_CNG_LOCK = threading.Lock()
_CNG_CACHE: dict[_Algorithm, _Provider | None] = {}


def _cng(algorithm: _Algorithm) -> _Provider | None:
    """Open a shared Windows CNG provider once per algorithm."""
    if sys.platform != "win32":
        return None
    if algorithm in _CNG_CACHE:
        return _CNG_CACHE[algorithm]
    with _CNG_LOCK:
        if algorithm in _CNG_CACHE:
            return _CNG_CACHE[algorithm]
        result: _Provider | None = None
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
            if bcrypt.BCryptOpenAlgorithmProvider(ctypes.byref(alg), algorithm.upper(), None, 0) == 0:
                atexit.register(bcrypt.BCryptCloseAlgorithmProvider, alg, 0)
                result = (bcrypt, alg, has_oneshot)
        except (OSError, AttributeError):
            result = None
        _CNG_CACHE[algorithm] = result
        return result


class _Hasher(Protocol):
    def update(self, data: bytes, /) -> None: ...
    def hexdigest(self) -> str: ...


def _portable_hash(algorithm: _Algorithm, data: bytes = b"") -> _Hasher:
    if algorithm == "sha1":
        return hashlib.sha1(data, usedforsecurity=False)
    return hashlib.sha256(data)


class _CngHash:
    def __init__(self, bcrypt: ctypes.CDLL, handle: ctypes.c_void_p, size: int) -> None:
        self.bcrypt = bcrypt
        self.handle = handle
        self.size = size

    def update(self, data: bytes, /) -> None:
        if len(data) > 0xFFFFFFFF or self.bcrypt.BCryptHashData(self.handle, data, len(data), 0) != 0:
            raise OSError("Windows CNG hash update failed")

    def hexdigest(self) -> str:
        out = (ctypes.c_ubyte * self.size)()
        if self.bcrypt.BCryptFinishHash(self.handle, out, self.size, 0) != 0:
            raise OSError("Windows CNG hash finalization failed")
        return bytes(out).hex()


@contextmanager
def _stream_hasher(algorithm: _Algorithm) -> Generator[_Hasher]:
    """Fall back before the first update. A partially consumed stream cannot be replayed."""
    provider = _cng(algorithm)
    if provider is not None:
        bcrypt, alg, _ = provider
        handle = ctypes.c_void_p()
        if bcrypt.BCryptCreateHash(alg, ctypes.byref(handle), None, 0, None, 0, 0) == 0:
            try:
                yield _CngHash(bcrypt, handle, 32 if algorithm == "sha256" else 20)
            finally:
                bcrypt.BCryptDestroyHash(handle)
            return
    yield _portable_hash(algorithm)


def sha256_bytes(data: bytes | bytearray | memoryview) -> str:
    """Return the SHA-256 hex digest of a byte snapshot."""
    raw = data if isinstance(data, bytes) else bytes(data)
    if sys.platform != "win32":
        return hashlib.sha256(raw).hexdigest()
    return _digest_bytes(raw, "sha256")


def _digest_bytes(raw: bytes, algorithm: _Algorithm) -> str:
    provider = _cng(algorithm)
    if provider is not None and len(raw) <= 0xFFFFFFFF:
        bcrypt, alg, has_oneshot = provider
        if has_oneshot:
            size = 32 if algorithm == "sha256" else 20
            out = (ctypes.c_ubyte * size)()
            if bcrypt.BCryptHash(alg, None, 0, raw, len(raw), out, size) == 0:
                return bytes(out).hex()
        else:
            with _stream_hasher(algorithm) as hasher:
                hasher.update(raw)
                return hasher.hexdigest()
    return _portable_hash(algorithm, raw).hexdigest()


class DigestLimitError(ValueError):
    """The stream contains more bytes than the allowed digest input."""


def digest_stream(
    stream: io.Reader[bytes], *, chunk_size: int = 1024 * 1024, limit: int | None = None,
    on_chunk: Callable[[bytes], object] | None = None,
) -> tuple[str, int]:
    """Hash to EOF, optionally passing each accepted chunk to a second consumer.

    Read at most one byte beyond the limit. A short read alone does not imply EOF.
    """
    if chunk_size <= 0 or (limit is not None and limit < 0):
        raise ValueError("expected a positive chunk size and a nonnegative byte limit")
    total = 0

    def read(size: int) -> bytes:
        nonlocal total
        data = stream.read(size if limit is None else min(size, limit - total + 1))
        total += len(data)
        if limit is not None and total > limit:
            raise DigestLimitError("stream exceeds byte limit")
        if data and on_chunk is not None:
            on_chunk(data)
        return data

    first = read(chunk_size)
    if not first or not (second := read(1 if len(first) < chunk_size else chunk_size)):
        return sha256_bytes(first), total
    with _stream_hasher("sha256") as hasher:
        hasher.update(first)
        hasher.update(second)
        del first, second
        while chunk := read(chunk_size):
            hasher.update(chunk)
        return hasher.hexdigest(), total


def read_bounded(stream: io.Reader[bytes], limit: int, *, chunk_size: int = 65_536) -> bytes:
    """Read at most limit + 1 bytes in bounded chunks."""
    if chunk_size <= 0 or limit < 0:
        raise ValueError("expected a positive chunk size and a nonnegative byte limit")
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


def set_read_observer(observer: Callable[[Path], None] | None) -> Callable[[Path], None] | None:
    """Install a process-local callback notified before file digest reads and return the previous one."""
    previous = _READ_OBSERVER_SLOT[0]
    _READ_OBSERVER_SLOT[0] = observer
    return previous


def notify_path_read(path: Path) -> None:
    """Notify the active read observer, if any, that ``path`` was consulted."""
    observer = _READ_OBSERVER_SLOT[0]
    if observer is not None:
        observer(path)


def _disabled_env_value(raw: str) -> bool:
    stripped = raw.strip()
    return not stripped or stripped.lower() in {"0", "off", "false", "no"}


def persistent_cache_path(primary_root: Path | None = None) -> Path | None:
    """Return the persistent racily-clean digest cache file path, or ``None`` if disabled."""
    env_value = os.environ.get(DIGEST_CACHE_ENV)
    if env_value is not None:
        return None if _disabled_env_value(env_value) else Path(env_value.strip())
    if sys.platform == "linux":
        from toolchain import proofenv

        base = proofenv.build_root() / "file-digest-cache"
        kind = proofenv.filesystem(base)
        if kind and kind not in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS:
            return base / "digests-v1.json"
    if primary_root is not None:
        return primary_root / "out" / "file-digest-cache" / "digests-v1.json"
    repo_root = Path(__file__).resolve().parents[2]
    if (repo_root / "tools").is_dir():
        return repo_root / "out" / "file-digest-cache" / "digests-v1.json"
    return None


def _parse_file_key(raw: object) -> _FileKey | None:
    if not isinstance(raw, list) or len(raw) != 6:
        return None
    path_raw, dev, ino, size, mtime_ns, ctime_ns = raw
    if not isinstance(path_raw, str):
        return None
    if not all(type(item) is int for item in (dev, ino, size, mtime_ns, ctime_ns)):
        return None
    return (path_raw, cast("int", dev), cast("int", ino), cast("int", size), cast("int", mtime_ns), cast("int", ctime_ns))


def _parse_git_key(raw: object) -> _GitKey | None:
    if not isinstance(raw, list) or len(raw) != 7:
        return None
    algo, path_raw, dev, ino, size, mtime_ns, ctime_ns = raw
    if not isinstance(algo, str) or algo not in _GIT_OID or not isinstance(path_raw, str):
        return None
    if not all(type(item) is int for item in (dev, ino, size, mtime_ns, ctime_ns)):
        return None
    return (
        algo,
        path_raw,
        cast("int", dev),
        cast("int", ino),
        cast("int", size),
        cast("int", mtime_ns),
        cast("int", ctime_ns),
    )


def _read_persistent_tables(path: Path) -> tuple[dict[_FileKey, str], dict[_GitKey, tuple[str, str]]]:
    files: dict[_FileKey, str] = {}
    git_entries: dict[_GitKey, tuple[str, str]] = {}
    if not path.is_file():
        return files, git_entries
    try:
        with path.open("rb") as stream:
            raw_bytes = read_bounded(stream, _MAX_PERSISTENT_BYTES)
        if len(raw_bytes) > _MAX_PERSISTENT_BYTES:
            return files, git_entries
        payload: object = json.loads(raw_bytes.decode("utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, RecursionError):
        return files, git_entries
    if not isinstance(payload, dict) or payload.get("format") != _PERSISTENT_FORMAT:
        return files, git_entries
    raw_files = payload.get("files")
    if isinstance(raw_files, list):
        for entry in raw_files:
            if not isinstance(entry, list) or len(entry) != 2:
                continue
            fkey = _parse_file_key(entry[0])
            digest = entry[1]
            if fkey is not None and isinstance(digest, str) and _SHA256.fullmatch(digest):
                files[fkey] = digest
    raw_git = payload.get("git")
    if isinstance(raw_git, list):
        for entry in raw_git:
            if not isinstance(entry, list) or len(entry) != 2:
                continue
            gkey = _parse_git_key(entry[0])
            val = entry[1]
            if (
                gkey is not None
                and isinstance(val, list)
                and len(val) == 2
                and isinstance(val[0], str)
                and isinstance(val[1], str)
                and _GIT_OID[gkey[0]].fullmatch(val[0])
                and _SHA256.fullmatch(val[1])
            ):
                git_entries[gkey] = (val[0], val[1])
    return files, git_entries


def _ensure_persistent_loaded_locked() -> None:
    env_value = os.environ.get(DIGEST_CACHE_ENV)
    if _PERSISTENT_STATE["loaded"] and env_value == _PERSISTENT_STATE["env"]:
        return
    _PERSISTENT_STATE["env"] = env_value
    _PERSISTENT_STATE["loaded"] = True
    target = persistent_cache_path()
    if target is None or not target.is_file():
        return
    disk_files, disk_git = _read_persistent_tables(target)
    for fkey, digest in disk_files.items():
        if len(_FILE_DIGEST_CACHE) >= _MAX_CACHE_ENTRIES:
            break
        _FILE_DIGEST_CACHE.setdefault(fkey, digest)
    for gkey, pair in disk_git.items():
        if len(_GIT_SHA256_CACHE) >= _MAX_CACHE_ENTRIES:
            break
        _GIT_SHA256_CACHE.setdefault(gkey, pair)


def flush_persistent_cache() -> None:
    """Persist newly recorded racily-clean file digests to native storage."""
    with _CACHE_LOCK:
        if not _NEW_FILE_ENTRIES and not _NEW_GIT_ENTRIES:
            return
        target = persistent_cache_path()
        new_files = dict(_NEW_FILE_ENTRIES)
        new_git = dict(_NEW_GIT_ENTRIES)
        _NEW_FILE_ENTRIES.clear()
        _NEW_GIT_ENTRIES.clear()
    if target is None:
        return
    try:
        from filelock import FileLock, Timeout
    except ImportError:
        return
    try:
        target.parent.mkdir(parents=True, exist_ok=True)
        with FileLock(target.with_suffix(".lock"), timeout=1.0):
            disk_files, disk_git = _read_persistent_tables(target)
            for fkey, digest in new_files.items():
                disk_files.pop(fkey, None)
                disk_files[fkey] = digest
            for gkey, pair in new_git.items():
                disk_git.pop(gkey, None)
                disk_git[gkey] = pair
            if len(disk_files) > _MAX_PERSISTENT_ENTRIES:
                kept_f = list(disk_files.items())[-_MAX_PERSISTENT_ENTRIES:]
                disk_files = dict(kept_f)
            if len(disk_git) > _MAX_PERSISTENT_ENTRIES:
                kept_g = list(disk_git.items())[-_MAX_PERSISTENT_ENTRIES:]
                disk_git = dict(kept_g)
            serialized = json.dumps(
                {
                    "format": _PERSISTENT_FORMAT,
                    "files": [[list(k), v] for k, v in disk_files.items()],
                    "git": [[list(k), [v[0], v[1]]] for k, v in disk_git.items()],
                },
                separators=(",", ":"),
            ).encode("utf-8")
            if len(serialized) > _MAX_PERSISTENT_BYTES:
                return
            with tempfile.NamedTemporaryFile(
                dir=target.parent,
                prefix=f".{target.name}.",
                delete=False,
            ) as pending:
                tmp_path = Path(pending.name)
                pending.write(serialized)
            try:
                tmp_path.replace(target)
            except BaseException:
                tmp_path.unlink(missing_ok=True)
                raise
    except (OSError, Timeout, ValueError):
        return


atexit.register(flush_persistent_cache)


def _cache_key(path: Path, info: os.stat_result) -> _FileKey:
    return (str(path), info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)


def cached_file_digest(path: Path) -> tuple[str, int] | None:
    """Return ``(digest, size)`` if ``path`` is a racily-clean cache hit, else ``None``."""
    notify_path_read(path)
    info = path.stat()
    if not is_racily_clean(info, time.time_ns()):
        return None
    key = _cache_key(path, info)
    with _CACHE_LOCK:
        _ensure_persistent_loaded_locked()
        digest = _FILE_DIGEST_CACHE.get(key)
    return None if digest is None else (digest, info.st_size)


def store_file_digest(path: Path, info: os.stat_result, digest: str) -> None:
    """Record ``digest`` when ``info`` represents an uncorrupted racily-clean regular file."""
    if not is_racily_clean(info, time.time_ns()):
        return
    key = _cache_key(path, info)
    with _CACHE_LOCK:
        _ensure_persistent_loaded_locked()
        if len(_FILE_DIGEST_CACHE) >= _MAX_CACHE_ENTRIES:
            _FILE_DIGEST_CACHE.clear()
        _FILE_DIGEST_CACHE[key] = digest
        if len(_NEW_FILE_ENTRIES) >= _MAX_PERSISTENT_ENTRIES:
            _NEW_FILE_ENTRIES.clear()
        _NEW_FILE_ENTRIES[key] = digest


def _small_file(stream: io.Reader[bytes], size: int, path: Path) -> bytes:
    """Check the expected size in one bounded read from a buffered regular file."""
    data = stream.read(_SMALL_FILE_BYTES + 1)
    if len(data) != size:
        raise OSError(errno.EINVAL, "file size changed while hashing", str(path))
    return data


def file_sha256(path: Path) -> str:
    notify_path_read(path)
    before = path.stat()
    if is_racily_clean(before, time.time_ns()):
        key = _cache_key(path, before)
        with _CACHE_LOCK:
            _ensure_persistent_loaded_locked()
            cached = _FILE_DIGEST_CACHE.get(key)
        if cached is not None:
            return cached
    with path.open("rb") as stream:
        if stat.S_ISREG(before.st_mode) and 0 < before.st_size <= _SMALL_FILE_BYTES:
            digest = sha256_bytes(_small_file(stream, before.st_size, path))
        else:
            digest = digest_stream(stream)[0]
    after = path.stat()
    if os.path.samestat(before, after) and (before.st_size, before.st_mtime_ns, before.st_ctime_ns) == (
            after.st_size, after.st_mtime_ns, after.st_ctime_ns):
        store_file_digest(path, after, digest)
    return digest


def file_git_and_sha256(path: Path, git_algorithm: str) -> tuple[str, str]:
    """Compute ``(git_object_digest, sha256_digest)`` for a non-symlink regular file."""
    if git_algorithm not in ("sha1", "sha256"):
        raise ValueError("unsupported Git object format")
    notify_path_read(path)
    before = os.lstat(path)
    if not stat.S_ISREG(before.st_mode):
        raise OSError(errno.EINVAL, "not a regular file", str(path))
    if is_racily_clean(before, time.time_ns()):
        gkey = (git_algorithm, *_cache_key(path, before))
        with _CACHE_LOCK:
            _ensure_persistent_loaded_locked()
            cached = _GIT_SHA256_CACHE.get(gkey)
        if cached is not None:
            return cached
    with path.open("rb") as stream:
        fd_stat = os.fstat(stream.fileno())
        if not os.path.samestat(before, fd_stat):
            raise OSError(errno.EINVAL, "file replaced during open", str(path))
        header = f"blob {fd_stat.st_size}\0".encode("ascii")
        if fd_stat.st_size <= _SMALL_FILE_BYTES:
            data = _small_file(stream, fd_stat.st_size, path)
            if sys.platform == "win32":
                git_digest = _digest_bytes(header + data, git_algorithm)
            else:
                git_hash = _portable_hash(git_algorithm, header)
                git_hash.update(data)
                git_digest = git_hash.hexdigest()
            source_digest = sha256_bytes(data)
        else:
            with _stream_hasher(git_algorithm) as git_hash:
                git_hash.update(header)
                source_digest, size = digest_stream(stream, on_chunk=git_hash.update)
                if size != fd_stat.st_size:
                    raise OSError(errno.EINVAL, "file size changed while hashing", str(path))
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
            _ensure_persistent_loaded_locked()
            if len(_GIT_SHA256_CACHE) >= _MAX_CACHE_ENTRIES:
                _GIT_SHA256_CACHE.clear()
            _GIT_SHA256_CACHE[gkey] = (git_digest, source_digest)
            if len(_NEW_GIT_ENTRIES) >= _MAX_PERSISTENT_ENTRIES:
                _NEW_GIT_ENTRIES.clear()
            _NEW_GIT_ENTRIES[gkey] = (git_digest, source_digest)
        store_file_digest(path, after, source_digest)
    return git_digest, source_digest


def probe_many[K, V](keys: Iterable[K], probe: Callable[[K], V]) -> dict[K, V]:
    """Run independent file probes once per key, preserving input and failure order."""
    unique = dict.fromkeys(keys)
    if len(unique) < 2:
        return {key: probe(key) for key in unique}
    pool = _hash_executor()
    results: dict[K, V] = {}
    for group in batched(unique, _PROBE_BATCH_SIZE, strict=False):
        reads: dict[K, Future[V]] = {}
        try:
            for key in group:
                reads[key] = pool.submit(probe, key)
            results.update((key, read.result()) for key, read in reads.items())
        except BaseException:
            # Callers may remove temporary inputs as soon as they receive the failure.
            wait([read for read in reads.values() if not read.cancel()])
            raise
    return results


def file_git_and_sha256_many(paths: Sequence[Path], git_algorithm: str) -> dict[Path, tuple[str, str]]:
    """Compute Git object and SHA-256 digests together for each path."""
    return probe_many(paths, lambda path: file_git_and_sha256(path, git_algorithm))


def file_sha256_many(paths: Sequence[Path]) -> dict[Path, str]:
    """Compute SHA-256 digests in parallel, preserving OSError propagation."""
    return probe_many(paths, file_sha256)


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
    # On native proof storage a fresh stat and a cache lookup usually cost
    # less than dispatching one task per installed file.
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
