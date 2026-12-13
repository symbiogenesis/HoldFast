# SPDX-License-Identifier: Apache-2.0
"""Bounded Python installation file identities for compiler measurements."""

import hashlib
import json
import os
import stat
import sys
import sysconfig
from collections.abc import Iterator
from concurrent.futures import Future, wait
from pathlib import Path

from toolchain.hashing import _hash_executor, cached_file_digest, store_file_digest

MAX_FILES = 20_000
MAX_BYTES = 512 * 1024 * 1024
_SUFFIXES = frozenset({".py", ".pyc", ".pyd", ".dll", ".so", ".zip"})


def _tree_files(root: Path, *, skip_packages: bool) -> Iterator[Path]:
    """Use each directory listing's file types without following directory aliases."""
    pending = [root]
    while pending:
        children: list[Path] = []
        for path in sorted(pending.pop().iterdir(), key=lambda item: item.name):
            if path.info.is_dir(follow_symlinks=False) and not path.is_junction():
                if not skip_packages or path.name not in {"site-packages", "dist-packages"}:
                    children.append(path)
            else:
                # An ordinary file in the listing may have been replaced by a directory alias.
                if path.is_symlink() and path.is_dir():
                    message = ("Python runtime inventory cannot traverse directory aliases" if skip_packages
                               else "package tree contains a directory alias")
                    raise ValueError(message)
                yield path
        pending.extend(reversed(children))


def configured_shared_library() -> Path | None:
    """Locate the configured Python interpreter library on shared builds."""
    library = sysconfig.get_config_var("INSTSONAME") if sys.platform == "linux" else None
    library = library or sysconfig.get_config_var("LDLIBRARY")
    libdir = sys.base_prefix if sys.platform == "win32" else sysconfig.get_config_var("LIBDIR")
    if isinstance(library, str) and (library.endswith((".dll", ".so")) or ".so." in library):
        if isinstance(libdir, str) and (path := Path(libdir) / library).is_file():
            return path
        raise ValueError("Python shared library is unavailable")
    if sysconfig.get_config_var("Py_ENABLE_SHARED") or sys.platform == "win32":
        raise ValueError("Python shared library configuration is unavailable")
    return None


def installation_files() -> dict[str, Path]:
    """Inventory stdlib, bytecode (imports may execute it), extensions, archives and Python
    shared libraries. Third-party packages and OS libraries are out of scope.
    """
    standard = Path(sysconfig.get_path("stdlib"))
    if not standard.is_dir():
        raise ValueError("Python standard library is unavailable")
    roots = {"stdlib": standard}
    extension = sysconfig.get_config_var("DESTSHARED")
    if isinstance(extension, str) and extension:
        roots["extensions"] = Path(extension)
    if sys.platform == "win32":
        roots["extensions"] = Path(sys.base_prefix) / "DLLs"
    files: dict[str, Path] = {}

    def retain(label: str, path: Path) -> None:
        if len(files) >= MAX_FILES:
            raise ValueError("Python runtime inventory exceeds file limit")
        files[label] = path

    for label, root in roots.items():
        if not root.is_dir():
            raise ValueError("Python extension directory is unavailable")
        root_parts = len(root.parts)
        for path in _tree_files(root, skip_packages=True):
            if path.suffix in _SUFFIXES:
                relative = "/".join(path.parts[root_parts:])
                retain(f"{label}/{relative}", path)
    base = Path(sys.base_prefix)
    for directory in (base, base / "lib"):
        if directory.is_dir():
            for path in sorted(directory.iterdir()):
                if path.suffix in {".dll", ".so", ".zip"} and path.is_file():
                    retain(f"installation/{path.relative_to(base).as_posix()}", path)
    if library := configured_shared_library():
        retain("python-shared-library", library)
    if not files:
        raise ValueError("Python runtime inventory is empty")
    return files


def _hash_runtime_file(path: Path) -> tuple[str, int]:
    if (hit := cached_file_digest(path)) is not None:
        return hit
    digest = hashlib.sha256()
    if not stat.S_ISREG(path.stat().st_mode):
        raise ValueError("runtime inventory contains a nonregular file")
    limit = MAX_BYTES
    file_size = 0
    with path.open("rb") as stream:
        before = os.fstat(stream.fileno())
        if not stat.S_ISREG(before.st_mode):
            raise ValueError("runtime inventory contains a nonregular file")
        while raw := stream.read(min(1024 * 1024, limit - file_size + 1)):
            file_size += len(raw)
            if file_size > limit:
                raise ValueError("Python runtime inventory exceeds byte limit")
            digest.update(raw)
        after = path.stat()
        if not os.path.samestat(before, after) or (before.st_size, before.st_mtime_ns) != (
                after.st_size, after.st_mtime_ns):
            raise ValueError("runtime file changed during observation")
    hex_digest = digest.hexdigest()
    store_file_digest(path, after, hex_digest)
    return hex_digest, file_size


def file_identity(files: dict[str, Path]) -> str:
    """Hash the declared inventory; missing, unreadable and oversized files refuse."""
    if not 0 < len(files) <= MAX_FILES:
        raise ValueError("runtime inventory exceeds file limit or is empty")
    sorted_items = sorted(files.items())
    unique_paths = list(dict.fromkeys(path for _, path in sorted_items))
    if len(unique_paths) == 1:
        results = [_hash_runtime_file(unique_paths[0])]
    else:
        executor = _hash_executor()
        reads: list[Future[tuple[str, int]]] = []
        try:
            for path in unique_paths:
                reads.append(executor.submit(_hash_runtime_file, path))
            results = [read.result() for read in reads]
        except BaseException:
            # Callers can remove the files as soon as we report a refusal.
            wait([read for read in reads if not read.cancel()])
            raise
    digests: dict[Path, str] = {}
    size = 0
    for path, (hex_digest, file_size) in zip(unique_paths, results, strict=True):
        size += file_size
        if size > MAX_BYTES:
            raise ValueError("Python runtime inventory exceeds byte limit")
        digests[path] = hex_digest
    inventory = {label: digests[path] for label, path in sorted_items}
    return hashlib.sha256(json.dumps(inventory, sort_keys=True, separators=(",", ":"),
                                     ensure_ascii=True).encode("ascii")).hexdigest()


def _linux_images(process: Path) -> dict[str, Path]:
    """Resolve the actual mapped files, including the loader and OCaml interpreter."""
    images: dict[str, Path] = {}
    with (process / "maps").open("rb") as stream:
        maps = stream.read(1024 * 1024 + 1)
    if len(maps) > 1024 * 1024:
        raise ValueError("process mappings exceed observation limit")
    for line in maps.splitlines():
        fields = line.split(None, 5)
        if len(fields) < 5:
            raise ValueError("malformed process memory map")
        if fields[4] == b"0":
            if b"x" in fields[1] and fields[-1] not in {b"[vdso]", b"[vsyscall]"}:
                raise ValueError("process executes an unbound anonymous mapping")
            continue
        if len(fields) != 6 or not fields[5].startswith(b"/") or fields[5].endswith(b" (deleted)"):
            raise ValueError("unavailable mapped runtime file")
        path = Path(os.fsdecode(fields[5]))
        info = path.stat()
        major, minor = fields[3].split(b":")
        if sys.platform == "linux" and (
                (os.major(info.st_dev), os.minor(info.st_dev), info.st_ino)
                != (int(major, 16), int(minor, 16), int(fields[4]))):
            raise ValueError("mapped runtime file was replaced")
        images[str(path)] = path
    if not images:
        raise ValueError("process has no observable file-backed images")
    return images


def _windows_images(pid: int) -> dict[str, Path]:
    if sys.platform != "win32":
        raise ValueError("Windows module observation requires Windows")
    import ctypes
    from ctypes import wintypes

    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    open_process = kernel.OpenProcess
    open_process.argtypes = (wintypes.DWORD, wintypes.BOOL, wintypes.DWORD)
    open_process.restype = wintypes.HANDLE
    close = kernel.CloseHandle
    close.argtypes = (wintypes.HANDLE,)
    enumerate_modules = kernel.K32EnumProcessModulesEx
    enumerate_modules.argtypes = (wintypes.HANDLE, ctypes.POINTER(wintypes.HMODULE),
                                  wintypes.DWORD, ctypes.POINTER(wintypes.DWORD), wintypes.DWORD)
    filename = kernel.K32GetModuleFileNameExW
    filename.argtypes = (wintypes.HANDLE, wintypes.HMODULE, wintypes.LPWSTR, wintypes.DWORD)
    modules = (wintypes.HMODULE * 1024)()
    needed = wintypes.DWORD()
    handle = open_process(0x0410, False, pid)  # PROCESS_QUERY_INFORMATION | PROCESS_VM_READ
    if not handle:
        raise ctypes.WinError(ctypes.get_last_error())
    try:
        if not enumerate_modules(handle, modules, ctypes.sizeof(modules), ctypes.byref(needed), 3):
            raise ctypes.WinError(ctypes.get_last_error())
        if not 0 < needed.value <= ctypes.sizeof(modules) or needed.value % ctypes.sizeof(wintypes.HMODULE):
            raise ValueError("process module inventory exceeds bound or is empty")
        images: dict[str, Path] = {}
        for module in modules[:needed.value // ctypes.sizeof(wintypes.HMODULE)]:
            name = ctypes.create_unicode_buffer(32768)
            length = filename(handle, module, name, len(name))
            if not 0 < length < len(name):
                raise ValueError("process module path could not be observed")
            path = Path(name.value)
            if not path.is_absolute():
                raise ValueError("process module path is relative")
            images[str(path)] = path
        return images
    finally:
        close(handle)


def process_images(pid: int) -> dict[str, Path]:
    if sys.platform == "win32":
        return _windows_images(pid)
    if sys.platform == "linux":
        return _linux_images(Path(f"/proc/{pid}"))
    raise ValueError("unsupported process observation platform")


def execution_files() -> dict[str, Path]:
    """Bind the active package trees, module source/caches, and native process images."""
    files = {f"image/{name}": path for name, path in process_images(os.getpid()).items()}
    for index, entry in enumerate(sys.path):
        path = Path(entry)
        if path.is_file():
            files[f"import-archive/{index}/{path}"] = path
        elif path.name in {"site-packages", "dist-packages"} and path.is_dir():
            for package_file in _tree_files(path, skip_packages=False):
                files[f"package/{index}/{package_file}"] = package_file
                if len(files) > MAX_FILES:
                    raise ValueError("runtime inventory exceeds file limit")
    for name, module in sys.modules.copy().items():
        source = getattr(module, "__file__", None)
        if isinstance(source, str) and not source.startswith("<"):
            path = Path(source).absolute()
            files[f"module/{name}/{path}"] = path
            cached = getattr(module, "__cached__", None)
            if isinstance(cached, str) and Path(cached).is_file():
                files[f"bytecode/{name}"] = Path(cached)
    return files


def identity() -> str:
    return file_identity({**installation_files(), **execution_files()})
