# SPDX-License-Identifier: Apache-2.0
"""Sound, content-addressed per-module behavioral test verdict cache."""

import ast
import builtins
import contextlib
import importlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import threading
from collections.abc import Generator, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, cast

from toolchain import corpus, hashing, proofenv, rocq_cache, trace_runtime
from toolchain.atomic import publish_report
from toolchain.hashing import file_sha256, file_sha256_many, read_bounded, sha256_bytes
from toolchain.jsonutil import exceeds_nesting, json_digest, unique_object

if TYPE_CHECKING:
    from types import ModuleType

_FORMAT = "holdfast-test-verdict-cache-v1"
_SCHEMA = 1
_MAX_ENTRIES_PER_MODULE = 4
_MAX_CACHE_FILE_BYTES = 512 * 1024
_BASE_SHARED_FILES: tuple[str, ...] = (
    "tools/run.py",
    "tools/pyproject.toml",
    "tools/uv.lock",
    "tools/tests/__init__.py",
    "tools/tests/harness.py",
)
_RELEVANT_ENV_PREFIXES: tuple[str, ...] = (
    "PYTHON",
    "VOS_",
    "HOLDFAST_",
    "OPAM",
    "COQ",
    "ROCQ",
    "OCAML",
    "RUST",
    "CARGO",
    "NODE",
)
_RELEVANT_ENV_EXACT: frozenset[str] = frozenset({"CC", "CXX", "CFLAGS", "LDFLAGS"})
_IGNORED_ENV_VARS: frozenset[str] = frozenset({
    hashing.TEST_WORKERS_ENV,
    hashing.DIGEST_CACHE_ENV,
    "PYTHONPYCACHEPREFIX",
    "_VOS_TOOL_ENV",
    "UV_PROJECT_ENVIRONMENT",
})
_PROBE_TOOLS: tuple[str, ...] = (
    "node",
    "ccomp",
    "rustc",
    "cargo",
    "cc",
    "gcc",
    "clang",
    "git",
    "opam",
    "rocq",
    "rocqchk",
    "readelf",
    "objdump",
    "cvc5",
    "z3",
)
_Q39_CCOMP_CANDIDATE = "/root/build/lane-q39-replan-20261203/qual-v2-1/qualified/compiler/ccomp"
_ROCQ_TOOLS = frozenset({"rocq", "rocqc", "coqc", "rocqchk", "coqchk", "coqtop", "rocqtop"})
_ROCQ_INFO_FLAGS = frozenset({"--print-version", "--version", "-v", "--config", "--where"})
_PARSER_TOOLS = frozenset({
    "holdfast-parser",
    "holdfast_parser",
    "holdfast-checked-parser",
    "holdfast_checked_parser",
    "ocamlrun",
    "ocamlc",
    "ocamlc.opt",
    "ocamlopt",
    "ocamlopt.opt",
    "ocamllex",
    "ocamllex.opt",
    "ocamldep",
    "ocamldep.opt",
    "ocamlobjinfo",
    "ocamlobjinfo.opt",
    "dune",
    "menhir",
})
_C_TOOLS = frozenset({"cc", "gcc", "clang", "ccomp", "as", "ld", "objdump", "readelf"})
_SMT_TOOLS = frozenset({"cvc5", "z3", "carcara", "ethos"})
_LINTER_TOOLS = frozenset({"ty", "ruff", "rumdl", "oxlint"})
_PYTHON_SINGLE_FLAGS = frozenset({"-B", "-I", "-E", "-s", "-S", "-O", "-OO", "-u", "-q", "-P", "-v"})
_GIT_READONLY_SUBCOMMANDS = frozenset({
    "log",
    "rev-parse",
    "ls-tree",
    "diff-index",
    "worktree",
    "status",
    "ls-files",
})
_DOCS_WEB_SUFFIXES = frozenset({".js", ".mjs", ".html", ".css", ".json"})
_LOOPBACK_HOSTS = frozenset({"127.0.0.1", "::1", "localhost", ""})
_DEVNULL_NAMES = frozenset({"/dev/null", "/dev/urandom", "/dev/zero", "nul"})
_MISSING_SENTINEL = "MISSING"


@dataclass(frozen=True, slots=True)
class ContextSnapshot:
    """Shared host, runtime, environment, and index identity for verdict cache keys."""

    root: Path
    context_key: str
    tracked_files: frozenset[str]
    git_index_digest: str
    git_head: str | None
    lanes: tuple[str, ...]
    slow: bool
    require_toolchain: bool


@dataclass(frozen=True, slots=True)
class ModuleProvenance:
    """Normalized read/import/tool dependencies observed while executing a test module."""

    runtime_imports: frozenset[str]
    repo_files: frozenset[str]
    repo_dirs: frozenset[str]
    external_files: frozenset[str]
    tool_executables: frozenset[str]
    uses_rocq_lib: bool
    uses_parser_sources: bool
    uses_parser_checked: bool
    uses_docs_web: bool
    uses_editor_assets: bool
    uses_rustc: bool
    uses_git_index: bool
    uses_repo_git_head: bool
    uncacheable_reasons: tuple[str, ...]
    uses_rocq_sources: bool = False


@dataclass(frozen=True, slots=True)
class CachedVerdict:
    """Verified passing verdict for one cached test module."""

    module: str
    cases: int
    skipped_slow: int
    skipped_lane: int
    worker_seconds: float
    entry_digest: str


@dataclass(slots=True)
class ProvenanceHolder:
    """Mutable container populated when ``record_module_provenance`` exits."""

    provenance: ModuleProvenance | None = None


@dataclass(slots=True)
class _ActiveRecorder:
    lock: threading.Lock = field(default_factory=threading.Lock)
    raw_opens: set[tuple[str, bool]] = field(default_factory=set)
    raw_dirs: set[str] = field(default_factory=set)
    raw_hashing_reads: set[str] = field(default_factory=set)
    raw_subprocesses: list[tuple[str | None, tuple[str, ...] | str | None, str | None]] = field(
        default_factory=list,
    )
    runtime_imports: set[str] = field(default_factory=set)
    uncacheable: set[str] = field(default_factory=set)

    def mark_uncacheable(self, reason: str) -> None:
        with self.lock:
            self.uncacheable.add(reason)


@dataclass(slots=True)
class _HookState:
    installed: bool = False
    active: _ActiveRecorder | None = None


_HOOK_LOCK = threading.Lock()
_HOOK_STATE = _HookState()
_ORIG_BUILTIN_IMPORT = builtins.__import__
_ORIG_IMPORT_MODULE = importlib.import_module


def merge_provenance(parts: Sequence[ModuleProvenance]) -> ModuleProvenance:
    """Combine provenance from fanned-out slices of one test module."""
    runtime_imports: set[str] = set()
    repo_files: set[str] = set()
    repo_dirs: set[str] = set()
    external_files: set[str] = set()
    tool_executables: set[str] = set()
    uncacheable: set[str] = set()
    uses_rocq_lib = False
    uses_rocq_sources = False
    uses_parser_sources = False
    uses_parser_checked = False
    uses_docs_web = False
    uses_editor_assets = False
    uses_rustc = False
    uses_git_index = False
    uses_repo_git_head = False
    for part in parts:
        runtime_imports.update(part.runtime_imports)
        repo_files.update(part.repo_files)
        repo_dirs.update(part.repo_dirs)
        external_files.update(part.external_files)
        tool_executables.update(part.tool_executables)
        uncacheable.update(part.uncacheable_reasons)
        uses_rocq_lib = uses_rocq_lib or part.uses_rocq_lib
        uses_rocq_sources = uses_rocq_sources or part.uses_rocq_sources
        uses_parser_sources = uses_parser_sources or part.uses_parser_sources
        uses_parser_checked = uses_parser_checked or part.uses_parser_checked
        uses_docs_web = uses_docs_web or part.uses_docs_web
        uses_editor_assets = uses_editor_assets or part.uses_editor_assets
        uses_rustc = uses_rustc or part.uses_rustc
        uses_git_index = uses_git_index or part.uses_git_index
        uses_repo_git_head = uses_repo_git_head or part.uses_repo_git_head
    return ModuleProvenance(
        runtime_imports=frozenset(runtime_imports),
        repo_files=frozenset(repo_files),
        repo_dirs=frozenset(repo_dirs),
        external_files=frozenset(external_files),
        tool_executables=frozenset(tool_executables),
        uses_rocq_lib=uses_rocq_lib,
        uses_parser_sources=uses_parser_sources,
        uses_parser_checked=uses_parser_checked,
        uses_docs_web=uses_docs_web,
        uses_editor_assets=uses_editor_assets,
        uses_rustc=uses_rustc,
        uses_git_index=uses_git_index,
        uses_repo_git_head=uses_repo_git_head,
        uncacheable_reasons=tuple(sorted(uncacheable)),
        uses_rocq_sources=uses_rocq_sources,
    )


def cache_root(repo_root: Path) -> Path | None:
    """Return the persistent native or primary-checkout directory for verdict cache entries."""
    if sys.platform == "linux":
        base = proofenv.build_root() / "test-verdict-cache"
        kind = proofenv.filesystem(base)
        if kind and kind not in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS:
            return base
    try:
        rows = corpus._git(repo_root, "worktree", "list", "--porcelain", "-z")
    except (OSError, RuntimeError, ValueError):
        rows = []
    if rows and rows[0].startswith("worktree "):
        primary = Path(rows[0].removeprefix("worktree "))
        if primary.is_absolute() and primary.is_dir():
            return primary / "out" / "test-verdict-cache"
    return repo_root / "out" / "test-verdict-cache"


def _scan_py_files(directory: Path) -> list[str]:
    if not directory.is_dir():
        return []
    found: list[str] = []
    pending = [directory]
    while pending:
        with os.scandir(pending.pop()) as entries:
            for entry in entries:
                if entry.is_dir(follow_symlinks=False):
                    pending.append(Path(entry.path))
                elif entry.name.endswith(".py"):
                    found.append(entry.path)
    return found


def _has_untracked_python(root: Path, indexed: frozenset[str]) -> bool:
    prefix_len = len(f"{root}{os.sep}")
    is_posix = os.sep == "/"
    for directory in (root / "tools" / "toolchain", root / "tools" / "tests"):
        for raw_path in _scan_py_files(directory):
            rel = raw_path[prefix_len:]
            if not is_posix:
                rel = rel.replace("\\", "/")
            if rel not in indexed:
                return True
    return False


def _probe_tool_locations() -> dict[str, str | None]:
    probed = {name: shutil.which(name) for name in _PROBE_TOOLS}
    if sys.platform == "linux":
        q39 = Path(_Q39_CCOMP_CANDIDATE)
        probed["q39_ccomp_present"] = "1" if q39.is_file() else "0"
    return probed


def _relevant_env() -> dict[str, str]:
    selected: dict[str, str] = {}
    for key, value in os.environ.items():
        if key in _IGNORED_ENV_VARS:
            continue
        if key in _RELEVANT_ENV_EXACT or key.startswith(_RELEVANT_ENV_PREFIXES):
            selected[key] = value
    return selected


def capture_context(
    root: Path,
    lanes: frozenset[str],
    *,
    slow: bool,
    require_toolchain: bool,
) -> ContextSnapshot | None:
    """Capture a sound context key for the current checkout, runtime, and environment."""
    try:
        if bool(os.environ.get("PYTHONPATH")):
            return None
        resolved_root = root.resolve()
        if Path.cwd().resolve() != resolved_root:
            return None
        index = corpus.read_index(resolved_root)
        if _has_untracked_python(resolved_root, index.indexed):
            return None
        for rel in _BASE_SHARED_FILES:
            candidate = resolved_root / rel
            if rel not in index.indexed or not candidate.is_file() or candidate.is_symlink():
                return None
        untracked = sorted(corpus._git(resolved_root, "ls-files", "--others", "--exclude-standard", "-z"))
        try:
            git_head: str | None = corpus.git_revision(resolved_root)
        except (OSError, RuntimeError, ValueError):
            git_head = None
        git_index_digest = json_digest({
            "files": list(index.files),
            "gitlinks": index.gitlinks,
            "indexed": sorted(index.indexed),
        })
        runtime_files = trace_runtime.installation_files()
        runtime_files["python-executable"] = Path(sys.executable)
        base_digests = file_sha256_many([resolved_root / rel for rel in _BASE_SHARED_FILES])
        runtime_identity = json_digest({
            "version": sys.version,
            "flags": repr(sys.flags),
            "machine": platform.machine(),
            "files": trace_runtime.file_identity(runtime_files),
            "base": {rel: base_digests[resolved_root / rel] for rel in _BASE_SHARED_FILES},
        })
        sorted_lanes = tuple(sorted(lanes))
        context_key = json_digest({
            "schema": _SCHEMA,
            "platform": sys.platform,
            "lane": "host" if sys.platform == "win32" else "guest",
            "lanes": list(sorted_lanes),
            "slow": slow,
            "require_toolchain": require_toolchain,
            "runtime": runtime_identity,
            "env": _relevant_env(),
            "tools": _probe_tool_locations(),
            "tracked_manifest": json_digest(list(index.files)),
            "untracked": json_digest(untracked),
        })
        return ContextSnapshot(
            root=resolved_root,
            context_key=context_key,
            tracked_files=frozenset(index.files),
            git_index_digest=git_index_digest,
            git_head=git_head,
            lanes=sorted_lanes,
            slow=slow,
            require_toolchain=require_toolchain,
        )
    except (OSError, RuntimeError, ValueError):
        return None


def _is_loopback_addr(addr: object) -> bool:
    if isinstance(addr, str | bytes):
        return True
    if isinstance(addr, tuple) and addr:
        host = addr[0]
        return isinstance(host, str) and host in _LOOPBACK_HOSTS
    return False


def _audit_hook(event: str, args: tuple[object, ...]) -> None:
    rec = _HOOK_STATE.active
    if rec is None:
        return
    try:
        if event == "open":
            path_obj, mode_obj, flags_obj = args[0], args[1], args[2]
            if isinstance(path_obj, str | bytes | os.PathLike):
                decoded = os.fsdecode(path_obj)
                mode = mode_obj if isinstance(mode_obj, str) else ""
                flags = flags_obj if type(flags_obj) is int else 0
                is_write = _is_write_open(mode, flags)
                with rec.lock:
                    rec.raw_opens.add((decoded, is_write))
        elif event in {"os.scandir", "os.listdir"}:
            path_obj = args[0] if args else None
            if path_obj is None:
                decoded = "."
            elif isinstance(path_obj, str | bytes | os.PathLike):
                decoded = os.fsdecode(path_obj)
            else:
                return
            with rec.lock:
                rec.raw_dirs.add(decoded)
        elif event == "subprocess.Popen":
            exe_obj, argv_obj, cwd_obj = args[0], args[1], args[2]
            exe = os.fsdecode(exe_obj) if isinstance(exe_obj, str | bytes | os.PathLike) else None
            if isinstance(argv_obj, str):
                argv_norm: tuple[str, ...] | str | None = argv_obj
            elif isinstance(argv_obj, bytes):
                argv_norm = os.fsdecode(argv_obj)
            elif isinstance(argv_obj, Sequence):
                argv_norm = tuple(
                    os.fsdecode(item) if isinstance(item, str | bytes | os.PathLike) else str(item)
                    for item in argv_obj
                )
            else:
                argv_norm = None
            cwd = os.fsdecode(cwd_obj) if isinstance(cwd_obj, str | bytes | os.PathLike) else None
            with rec.lock:
                rec.raw_subprocesses.append((exe, argv_norm, cwd))
        elif event in {"os.system", "os.spawn", "os.exec", "os.posix_spawn"}:
            rec.mark_uncacheable(f"process:{event}")
        elif event in {"socket.connect", "socket.sendto"}:
            addr = args[1] if len(args) > 1 else None
            if not _is_loopback_addr(addr):
                rec.mark_uncacheable(f"network:{event}")
    except Exception:
        # Audit hook must never disrupt test execution; fail closed instead.
        rec.mark_uncacheable("audit-hook-error")


def _record_module_name(rec: _ActiveRecorder, name: str) -> None:
    if name == "toolchain" or name.startswith(("toolchain.", "tests.")):
        with rec.lock:
            rec.runtime_imports.add(name)


def _wrapped_builtin_import(
    name: str,
    globals_dict: Mapping[str, object] | None = None,
    locals_dict: Mapping[str, object] | None = None,
    fromlist: Sequence[str] = (),
    level: int = 0,
) -> ModuleType:
    module = _ORIG_BUILTIN_IMPORT(name, globals_dict, locals_dict, fromlist, level)
    rec = _HOOK_STATE.active
    if rec is not None and (
        name == "toolchain" or name.startswith(("toolchain.", "tests.")) or level > 0
    ):
        mod_name = getattr(module, "__name__", None)
        if isinstance(mod_name, str):
            _record_module_name(rec, mod_name)
        if not name.startswith(("toolchain", "tests")) and level == 0:
            return module
        if name in sys.modules:
            _record_module_name(rec, name)
        if fromlist:
            for attr in fromlist:
                if attr != "*":
                    candidate = getattr(module, attr, None)
                    sub_name = getattr(candidate, "__name__", None)
                    if isinstance(sub_name, str):
                        _record_module_name(rec, sub_name)
                    if isinstance(mod_name, str):
                        dotted = f"{mod_name}.{attr}"
                        if dotted in sys.modules:
                            _record_module_name(rec, dotted)
    return module


def _wrapped_import_module(name: str, package: str | None = None) -> ModuleType:
    module = _ORIG_IMPORT_MODULE(name, package)
    rec = _HOOK_STATE.active
    if rec is not None:
        mod_name = getattr(module, "__name__", None)
        if isinstance(mod_name, str):
            _record_module_name(rec, mod_name)
    return module


def _ensure_hooks_installed() -> None:
    if _HOOK_STATE.installed:
        return
    with _HOOK_LOCK:
        if bool(getattr(_HOOK_STATE, "installed", False)):
            return
        sys.addaudithook(_audit_hook)
        builtins.__dict__["__import__"] = _wrapped_builtin_import
        importlib.__dict__["import_module"] = _wrapped_import_module
        _HOOK_STATE.installed = True


def _clear_parser_cli_lazy_attrs() -> None:
    mod = sys.modules.get("toolchain.cli.holdfast_parser")
    if mod is None:
        return
    lazy_map = getattr(mod, "_LAZY_MODULES", None)
    if isinstance(lazy_map, Mapping):
        for attr in lazy_map:
            mod.__dict__.pop(attr, None)


def _split_windows_cmdline(cmdline: str) -> list[str]:
    """Split a Windows ``list2cmdline`` command string into argument tokens."""
    args: list[str] = []
    current: list[str] = []
    in_quotes = False
    i = 0
    n = len(cmdline)
    while i < n:
        ch = cmdline[i]
        if ch in " \t" and not in_quotes:
            if current:
                args.append("".join(current))
                current.clear()
            i += 1
            continue
        if ch == "\\":
            slashes = 0
            while i < n and cmdline[i] == "\\":
                slashes += 1
                i += 1
            if i < n and cmdline[i] == '"':
                current.append("\\" * (slashes // 2))
                if slashes % 2 == 1:
                    current.append('"')
                else:
                    in_quotes = not in_quotes
                i += 1
            else:
                current.append("\\" * slashes)
            continue
        if ch == '"':
            if in_quotes and i + 1 < n and cmdline[i + 1] == '"':
                current.append('"')
                i += 2
            else:
                in_quotes = not in_quotes
                i += 1
            continue
        current.append(ch)
        i += 1
    if current or in_quotes:
        args.append("".join(current))
    return args


def _temp_prefixes() -> tuple[Path, ...]:
    candidates: list[Path] = []

    def add_path(raw: Path | str | None) -> None:
        if raw is None or raw == "":
            return
        p = Path(raw)
        candidates.append(p)
        with contextlib.suppress(OSError, RuntimeError):
            candidates.append(p.resolve())

    add_path(tempfile.gettempdir())
    add_path(os.environ.get("TEMP"))
    add_path(os.environ.get("TMP"))
    if sys.platform != "win32":
        for posix_dir in ("/tmp", "/var/tmp"):  # noqa: S108
            add_path(posix_dir)
    out: list[Path] = []
    seen: set[Path] = set()
    for path in candidates:
        if path not in seen:
            seen.add(path)
            out.append(path)
    return tuple(out)


def _ignored_external_prefixes(repo_root: Path) -> tuple[Path, ...]:
    candidates: list[Path] = list(_temp_prefixes())

    def add_path(raw: Path | str | None) -> None:
        if raw is None or raw == "":
            return
        p = Path(raw)
        candidates.append(p)
        with contextlib.suppress(OSError, RuntimeError):
            candidates.append(p.resolve())

    add_path(sys.prefix)
    add_path(sys.base_prefix)
    add_path(sys.pycache_prefix)
    add_path(repo_root / "out" / "file-digest-cache")
    add_path(repo_root / "out" / "test-baselines")
    add_path(repo_root / "out" / "test-verdict-cache")
    if (digest_cache := hashing.persistent_cache_path()) is not None:
        add_path(digest_cache)
        add_path(digest_cache.parent)
    if sys.platform == "win32":
        add_path(os.environ.get("SYSTEMROOT"))
        add_path(os.environ.get("PROGRAMDATA"))
    else:
        for posix_dir in ("/proc", "/dev", "/etc", "/usr", "/lib", "/lib64", "/sys"):
            add_path(posix_dir)
        add_path(proofenv.opam_root())
        build = proofenv.build_root()
        for sub in (
            "rocq-support-cache",
            "holdfast-parser-cache",
            "holdfast-parser-checked-runtime",
            "ccomp-cache",
            "file-digest-cache",
            "test-verdict-cache",
            "pycache",
            "venv-linux",
            "venvs",
        ):
            add_path(build / sub)
    out: list[Path] = []
    seen: set[Path] = set()
    for path in candidates:
        if path not in seen:
            seen.add(path)
            out.append(path)
    return tuple(out)


def _resolve_candidate(raw: str, base_cwd: Path) -> Path | None:
    if not raw or "\x00" in raw:
        return None
    if raw.lower() in _DEVNULL_NAMES:
        return None
    try:
        path = Path(raw)
        if not path.is_absolute():
            path = base_cwd / path
        return path.resolve()
    except (OSError, ValueError):
        return None


def _is_under_any(path: Path, prefixes: tuple[Path, ...]) -> bool:
    return any(path == prefix or path.is_relative_to(prefix) for prefix in prefixes)


def _is_pycache_path(rel_posix: str) -> bool:
    parts = rel_posix.split("/")
    return "__pycache__" in parts or rel_posix.endswith(".pyc")


def _classify_repo_read(
    rel_posix: str,
    resolved: Path,
    repo_files: set[str],
    external_files: set[str],
    uncacheable: set[str],
    *,
    uses_repo_git_head_ref: list[bool],
) -> None:
    if _is_pycache_path(rel_posix):
        return
    if rel_posix == ".git" or rel_posix.startswith(".git/"):
        uses_repo_git_head_ref[0] = True
        return
    if rel_posix.startswith(("out/monaco/", "out/oxlint/")):
        if resolved.is_file():
            external_files.add(str(resolved))
        return
    if rel_posix.startswith("out/"):
        if rel_posix.startswith((
            "out/venv-",
            "out/file-digest-cache/",
            "out/test-baselines/",
            "out/test-verdict-cache/",
            "out/rumdl-win32/",
        )):
            return
        uncacheable.add(f"reads-out:{rel_posix}")
        return
    repo_files.add(rel_posix)


def _is_write_open(mode: str, flags: int) -> bool:
    if any(ch in mode for ch in ("w", "a", "x", "+")):
        return True
    write_flags = os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND
    return bool(flags & write_flags)


def _resolve_executable(exe: str | None, argv: Sequence[str], cwd: Path) -> Path | None:
    candidate = exe or (argv[0] if argv else "")
    if not candidate:
        return None
    cand_path = Path(candidate)
    if cand_path.is_absolute() or os.sep in candidate or "/" in candidate:
        resolved = _resolve_candidate(candidate, cwd)
        return resolved if resolved is not None and resolved.is_file() else None
    found = shutil.which(candidate)
    if found is None:
        return None
    return _resolve_candidate(found, cwd)


def _tool_basename(exe_path: Path) -> str:
    name = exe_path.name.lower()
    return name.removesuffix(".exe") if sys.platform == "win32" else name


def _extract_c_paths(argv: Sequence[str], cwd: Path) -> list[Path]:
    paths: list[Path] = []
    expect_next = False
    for tok in argv[1:]:
        if expect_next:
            expect_next = False
            if (p := _resolve_candidate(tok, cwd)) is not None:
                paths.append(p)
            continue
        if tok in {"-I", "-isystem", "-o", "-include"}:
            expect_next = True
            continue
        if tok.startswith(("-I", "-isystem")):
            val = tok[2:] if tok.startswith("-I") else tok[8:]
            if val and (p := _resolve_candidate(val, cwd)) is not None:
                paths.append(p)
            continue
        if tok.startswith("-"):
            continue
        if (p := _resolve_candidate(tok, cwd)) is not None:
            paths.append(p)
    return paths


def _bind_repo_dir_files(
    dir_path: Path,
    repo_root: Path,
    repo_files: set[str],
    repo_dirs: set[str],
) -> None:
    rel = dir_path.relative_to(repo_root).as_posix()
    rel_dir = "." if rel == "." else rel
    if rel_dir.startswith((".git", "out")):
        return
    repo_dirs.add(rel_dir)
    if dir_path.is_dir():
        for entry in dir_path.iterdir():
            if entry.is_file() and not _is_pycache_path(entry.relative_to(repo_root).as_posix()):
                repo_files.add(entry.relative_to(repo_root).as_posix())


def _parse_git_invocation(argv: Sequence[str], cwd: Path) -> tuple[list[Path], str | None, tuple[str, ...]]:
    """Return ``(targeted_paths, subcommand, subcommand_args)`` for a git subprocess."""
    explicit_targets: list[Path] = []
    uses_cwd = True
    idx = 1
    while idx < len(argv):
        tok = argv[idx]
        if tok == "--no-replace-objects":
            idx += 1
        elif tok == "-C" and idx + 1 < len(argv):
            uses_cwd = False
            if (p := _resolve_candidate(argv[idx + 1], cwd)) is not None:
                explicit_targets.append(p)
            idx += 2
        elif tok.startswith("-C") and len(tok) > 2:
            uses_cwd = False
            if (p := _resolve_candidate(tok[2:], cwd)) is not None:
                explicit_targets.append(p)
            idx += 1
        elif tok in {"-c", "--git-dir", "--work-tree"} and idx + 1 < len(argv):
            if tok in {"--git-dir", "--work-tree"}:
                uses_cwd = False
                if (p := _resolve_candidate(argv[idx + 1], cwd)) is not None:
                    explicit_targets.append(p)
            idx += 2
        elif tok.startswith(("--git-dir=", "--work-tree=")):
            uses_cwd = False
            _, _, val = tok.partition("=")
            if (p := _resolve_candidate(val, cwd)) is not None:
                explicit_targets.append(p)
            idx += 1
        elif tok.startswith("-"):
            idx += 1
        else:
            targets = [cwd, *explicit_targets] if uses_cwd else explicit_targets
            return targets, tok, tuple(argv[idx + 1 :])
    targets = [cwd, *explicit_targets] if uses_cwd else explicit_targets
    return targets, None, ()


def _is_ignored_in_repo_path(rel_posix: str, resolved: Path, digest_cache: Path | None) -> bool:
    if _is_pycache_path(rel_posix):
        return True
    if digest_cache is not None and (resolved == digest_cache or resolved.is_relative_to(digest_cache.parent)):
        return True
    return rel_posix.startswith((
        "out/venv-",
        "out/file-digest-cache/",
        "out/test-baselines/",
        "out/test-verdict-cache/",
        "out/rumdl-win32/",
    ))


def _first_python_script_arg(args: Sequence[str]) -> str | None:
    for tok in args:
        if tok in _PYTHON_SINGLE_FLAGS:
            continue
        if tok in {"-m", "-"} or tok.startswith("-"):
            return None
        return tok
    return None


def _classify_subprocess(
    exe: str | None,
    argv_raw: tuple[str, ...] | str | None,
    cwd_raw: str | None,
    *,
    repo_root: Path,
    start_cwd: Path,
    temp_prefixes: tuple[Path, ...],
    runtime_imports: set[str],
    repo_files: set[str],
    repo_dirs: set[str],
    tool_executables: set[str],
    uncacheable: set[str],
    flags: dict[str, bool],
) -> None:
    if isinstance(argv_raw, str):
        argv: tuple[str, ...] = tuple(_split_windows_cmdline(argv_raw))
    elif argv_raw is None:
        argv = ()
    else:
        argv = argv_raw
    cwd = (_resolve_candidate(cwd_raw, start_cwd) if cwd_raw is not None else start_cwd) or start_cwd

    def in_repo(path: Path) -> bool:
        return path == repo_root or path.is_relative_to(repo_root)

    exe_path = _resolve_executable(exe, argv, cwd)
    raw_exe = exe or (argv[0] if argv else "")
    resolved_raw = _resolve_candidate(raw_exe, cwd) if raw_exe else None
    is_temp_exe = (
        (exe_path is not None and _is_under_any(exe_path, temp_prefixes))
        or (exe_path is None and resolved_raw is not None and _is_under_any(resolved_raw, temp_prefixes))
    )
    if is_temp_exe:
        if in_repo(cwd):
            uncacheable.add("temp-exe-in-repo")
            return
        for tok in argv[1:]:
            if tok.startswith("-"):
                continue
            cand = _resolve_candidate(tok, cwd)
            if cand is not None and in_repo(cand):
                if cand.is_file():
                    repo_files.add(cand.relative_to(repo_root).as_posix())
                else:
                    uncacheable.add(f"temp-exe-dir:{cand.relative_to(repo_root).as_posix()}")
        return
    if exe_path is None:
        uncacheable.add(f"unresolved-subprocess:{raw_exe or '?'}")
        return
    base = _tool_basename(exe_path)

    if base == "git":
        targets, subcmd, subargs = _parse_git_invocation(argv, cwd)
        touches_repo = any(in_repo(t) for t in targets)
        if not touches_repo:
            for tok in subargs:
                cand = _resolve_candidate(tok, cwd)
                if cand is not None and in_repo(cand):
                    touches_repo = True
                    break
        tool_executables.add(str(exe_path))
        if not touches_repo:
            return
        if subcmd == "ls-files" and "--stage" in subargs:
            flags["uses_git_index"] = True
            return
        if subcmd in _GIT_READONLY_SUBCOMMANDS:
            flags["uses_repo_git_head"] = True
            return
        uncacheable.add(f"git:{subcmd or 'unknown'}")
        return

    if base in _ROCQ_TOOLS:
        tool_executables.add(str(exe_path))
        flags["uses_rocq_lib"] = True
        if argv[1:] and all(tok in _ROCQ_INFO_FLAGS for tok in argv[1:]):
            return
        for check_path in [cwd, *(_resolve_candidate(a, cwd) for a in argv[1:] if not a.startswith("-"))]:
            if check_path is None or not in_repo(check_path):
                continue
            if check_path.is_file():
                repo_files.add(check_path.relative_to(repo_root).as_posix())
            elif check_path == repo_root / "tools" / "rocq":
                _bind_repo_dir_files(check_path, repo_root, repo_files, repo_dirs)
            else:
                uncacheable.add(f"rocq-dir:{check_path.relative_to(repo_root).as_posix()}")
        return

    if base in _PARSER_TOOLS:
        tool_executables.add(str(exe_path))
        flags["uses_parser_sources"] = True
        for tok in argv[1:]:
            if tok.startswith("-"):
                continue
            cand = _resolve_candidate(tok, cwd)
            if cand is not None and in_repo(cand):
                if cand.is_file():
                    repo_files.add(cand.relative_to(repo_root).as_posix())
                else:
                    uncacheable.add(f"parser-dir:{cand.relative_to(repo_root).as_posix()}")
        return

    if base in _C_TOOLS or base.startswith(("riscv64-", "aarch64-")):
        tool_executables.add(str(exe_path))
        if in_repo(cwd):
            _bind_repo_dir_files(cwd, repo_root, repo_files, repo_dirs)
        for cand in _extract_c_paths(argv, cwd):
            if not in_repo(cand):
                continue
            if cand.is_file():
                repo_files.add(cand.relative_to(repo_root).as_posix())
                if cand.suffix in {".c", ".h"}:
                    for sibling in cand.parent.iterdir():
                        if sibling.is_file() and sibling.suffix in {".c", ".h"}:
                            repo_files.add(sibling.relative_to(repo_root).as_posix())
            elif cand.is_dir():
                _bind_repo_dir_files(cand, repo_root, repo_files, repo_dirs)
        return

    if base in _SMT_TOOLS:
        tool_executables.add(str(exe_path))
        for tok in argv[1:]:
            if tok.startswith("-"):
                continue
            cand = _resolve_candidate(tok, cwd)
            if cand is not None and in_repo(cand):
                if cand.is_file():
                    repo_files.add(cand.relative_to(repo_root).as_posix())
                else:
                    uncacheable.add(f"smt-dir:{cand.relative_to(repo_root).as_posix()}")
        return

    if base == "node":
        tool_executables.add(str(exe_path))
        for check_path in [cwd, *(_resolve_candidate(a, cwd) for a in argv[1:] if not a.startswith("-"))]:
            if check_path is None or not in_repo(check_path):
                continue
            rel = check_path.relative_to(repo_root).as_posix()
            if rel == "docs" or rel.startswith("docs/"):
                flags["uses_docs_web"] = True
            elif rel == "tools/editor" or rel.startswith("tools/editor/"):
                flags["uses_editor_assets"] = True
            elif rel.startswith("out/monaco/"):
                continue
            elif check_path.is_file():
                repo_files.add(rel)
            else:
                uncacheable.add(f"node-dir:{rel}")
        return

    if base in {"rustc", "cargo"}:
        tool_executables.add(str(exe_path))
        flags["uses_rustc"] = True
        if in_repo(cwd):
            uncacheable.add("rust-in-repo")
            return
        for tok in argv[1:]:
            if tok.startswith("-"):
                continue
            cand = _resolve_candidate(tok, cwd)
            if cand is not None and in_repo(cand):
                if cand.is_file():
                    repo_files.add(cand.relative_to(repo_root).as_posix())
                else:
                    uncacheable.add(f"rust-dir:{cand.relative_to(repo_root).as_posix()}")
        return

    if base in _LINTER_TOOLS or base.startswith("oxlint-"):
        tool_executables.add(str(exe_path))
        if in_repo(cwd):
            uncacheable.add(f"linter-in-repo:{base}")
            return
        for tok in argv[1:]:
            if tok.startswith("-"):
                continue
            cand = _resolve_candidate(tok, cwd)
            if cand is not None and in_repo(cand):
                if cand.is_file():
                    repo_files.add(cand.relative_to(repo_root).as_posix())
                else:
                    uncacheable.add(f"linter-dir:{cand.relative_to(repo_root).as_posix()}")
        return

    current_py = _tool_basename(Path(sys.executable))
    if base in {"python", "python3", current_py} or base.startswith("python3."):
        resolved_py = Path(sys.executable).resolve()
        if exe_path == resolved_py and len(argv) == 4 and argv[1] == "-I" and argv[2] == "-c":
            tools_str = str(repo_root / "tools")
            lsp_script = (
                f"import sys; sys.path.insert(0, {tools_str!r}); "
                "from toolchain.lsp_worker import serve_batch; raise SystemExit(serve_batch())"
            )
            if argv[3] == lsp_script:
                runtime_imports.update(("toolchain.lsp_worker", "toolchain.authoring_preview"))
                return
            pg_prefix = (
                f"import sys; sys.path.insert(0, {tools_str!r}); from pathlib import Path; "
                "from toolchain.playground_worker import serve_batch; "
                "raise SystemExit(serve_batch(mathematical_parser=Path("
            )
            if (
                argv[3].startswith(pg_prefix)
                and argv[3].endswith("))")
                and "\n" not in argv[3]
                and ";" not in argv[3][len(pg_prefix) :]
            ):
                runtime_imports.add("toolchain.playground_worker")
                flags["uses_parser_sources"] = True
                flags["uses_rocq_lib"] = True
                flags["uses_rocq_sources"] = True
                return
        if in_repo(cwd):
            uncacheable.add("child-python-in-repo")
            return
        if "-c" not in argv[1:]:
            script_tok = _first_python_script_arg(argv[1:])
            script_path = _resolve_candidate(script_tok, cwd) if script_tok is not None else None
            if script_path is None or not _is_under_any(script_path, temp_prefixes):
                uncacheable.add("child-python-in-repo")
                return
        digest_cache = hashing.persistent_cache_path()
        digest_resolved = digest_cache.resolve() if digest_cache is not None else None
        for tok in argv[1:]:
            cand = _resolve_candidate(tok, cwd)
            if cand is not None and in_repo(cand):
                rel = cand.relative_to(repo_root).as_posix()
                if not _is_ignored_in_repo_path(rel, cand, digest_resolved):
                    uncacheable.add("child-python-reads-repo")
                    return
        if exe_path != resolved_py:
            tool_executables.add(str(exe_path))
        return

    uncacheable.add(f"subprocess:{base}")


@contextlib.contextmanager
def record_module_provenance(repo_root: Path) -> Generator[ProvenanceHolder]:
    """Capture runtime reads, imports, and subprocesses for one test module execution."""
    _ensure_hooks_installed()
    _clear_parser_cli_lazy_attrs()
    resolved_root = repo_root.resolve()
    start_cwd = Path.cwd().resolve()
    holder = ProvenanceHolder()
    recorder = _ActiveRecorder()
    before_mods = frozenset(name for name in sys.modules if name == "toolchain" or name.startswith(("toolchain.", "tests.")))

    def observe_hash_read(path: Path) -> None:
        with recorder.lock:
            recorder.raw_hashing_reads.add(str(path))

    prev_observer = hashing.set_read_observer(observe_hash_read)
    _HOOK_STATE.active = recorder
    try:
        yield holder
    finally:
        _HOOK_STATE.active = None
        hashing.set_read_observer(prev_observer)
        after_mods = frozenset(
            name for name in sys.modules if name == "toolchain" or name.startswith(("toolchain.", "tests."))
        )
        runtime_imports = set(recorder.runtime_imports) | (after_mods - before_mods)
        ignored_prefixes = _ignored_external_prefixes(resolved_root)
        temp_prefixes = _temp_prefixes()
        repo_files: set[str] = set()
        repo_dirs: set[str] = set()
        external_files: set[str] = set()
        tool_executables: set[str] = set()
        uncacheable = set(recorder.uncacheable)
        git_head_ref = [False]
        flags: dict[str, bool] = {
            "uses_rocq_lib": False,
            "uses_rocq_sources": False,
            "uses_parser_sources": False,
            "uses_docs_web": False,
            "uses_editor_assets": False,
            "uses_rustc": False,
            "uses_git_index": False,
            "uses_repo_git_head": False,
        }

        resolve_cache: dict[str, Path | None] = {}

        def resolve_cached(raw: str) -> Path | None:
            if raw not in resolve_cache:
                resolve_cache[raw] = _resolve_candidate(raw, start_cwd)
            return resolve_cache[raw]

        for raw_path, is_write in recorder.raw_opens:
            resolved = resolve_cached(raw_path)
            if resolved is None:
                continue
            in_repo = resolved == resolved_root or resolved.is_relative_to(resolved_root)
            if is_write:
                if in_repo:
                    rel = resolved.relative_to(resolved_root).as_posix()
                    if not _is_pycache_path(rel) and not rel.startswith("out/"):
                        uncacheable.add(f"repo-write:{rel}")
                continue
            if in_repo:
                rel = resolved.relative_to(resolved_root).as_posix()
                _classify_repo_read(
                    rel,
                    resolved,
                    repo_files,
                    external_files,
                    uncacheable,
                    uses_repo_git_head_ref=git_head_ref,
                )
            elif not _is_under_any(resolved, ignored_prefixes):
                external_files.add(str(resolved))

        for raw_path in recorder.raw_hashing_reads:
            resolved = resolve_cached(raw_path)
            if resolved is None:
                continue
            if resolved == resolved_root or resolved.is_relative_to(resolved_root):
                rel = resolved.relative_to(resolved_root).as_posix()
                _classify_repo_read(
                    rel,
                    resolved,
                    repo_files,
                    external_files,
                    uncacheable,
                    uses_repo_git_head_ref=git_head_ref,
                )
            elif not _is_under_any(resolved, ignored_prefixes):
                external_files.add(str(resolved))

        for raw_dir in recorder.raw_dirs:
            resolved = resolve_cached(raw_dir)
            if resolved is None:
                continue
            if resolved == resolved_root or resolved.is_relative_to(resolved_root):
                rel = "." if resolved == resolved_root else resolved.relative_to(resolved_root).as_posix()
                if rel != "." and (
                    rel in {".git", "out"}
                    or rel.startswith((".git/", "out/"))
                    or _is_pycache_path(rel)
                ):
                    continue
                if rel in {"tools", "tools/toolchain", "tools/tests"}:
                    continue
                repo_dirs.add(rel)

        for exe, argv_raw, cwd_raw in dict.fromkeys(recorder.raw_subprocesses):
            _classify_subprocess(
                exe,
                argv_raw,
                cwd_raw,
                repo_root=resolved_root,
                start_cwd=start_cwd,
                temp_prefixes=temp_prefixes,
                runtime_imports=runtime_imports,
                repo_files=repo_files,
                repo_dirs=repo_dirs,
                tool_executables=tool_executables,
                uncacheable=uncacheable,
                flags=flags,
            )

        if git_head_ref[0]:
            flags["uses_repo_git_head"] = True
        if "toolchain.parser_checked" in runtime_imports:
            flags["uses_parser_sources"] = True
        if "toolchain.parser" in runtime_imports:
            flags["uses_parser_sources"] = True

        holder.provenance = ModuleProvenance(
            runtime_imports=frozenset(runtime_imports),
            repo_files=frozenset(repo_files),
            repo_dirs=frozenset(repo_dirs),
            external_files=frozenset(external_files),
            tool_executables=frozenset(tool_executables),
            uses_rocq_lib=flags["uses_rocq_lib"],
            uses_parser_sources=flags["uses_parser_sources"],
            uses_parser_checked="toolchain.parser_checked" in runtime_imports,
            uses_docs_web=flags["uses_docs_web"],
            uses_editor_assets=flags["uses_editor_assets"],
            uses_rustc=flags["uses_rustc"],
            uses_git_index=flags["uses_git_index"],
            uses_repo_git_head=flags["uses_repo_git_head"],
            uncacheable_reasons=tuple(sorted(uncacheable)),
            uses_rocq_sources=flags["uses_rocq_sources"],
        )


def _collect_toplevel_imports(tree: ast.Module) -> set[str]:
    """Collect module-level imports excluding ``if TYPE_CHECKING:`` and function/class bodies."""
    imports: set[str] = set()

    def visit_stmts(stmts: Sequence[ast.stmt]) -> None:
        for node in stmts:
            if isinstance(node, ast.FunctionDef | ast.AsyncFunctionDef | ast.ClassDef):
                continue
            if isinstance(node, ast.If):
                test = node.test
                is_tc = (isinstance(test, ast.Name) and test.id == "TYPE_CHECKING") or (
                    isinstance(test, ast.Attribute) and test.attr == "TYPE_CHECKING"
                )
                if not is_tc:
                    visit_stmts(node.body)
                visit_stmts(node.orelse)
            elif isinstance(node, ast.Try | ast.TryStar):
                visit_stmts(node.body)
                for handler in node.handlers:
                    visit_stmts(handler.body)
                visit_stmts(node.orelse)
                visit_stmts(node.finalbody)
            elif isinstance(node, ast.With | ast.AsyncWith):
                visit_stmts(node.body)
            elif isinstance(node, ast.For | ast.AsyncFor | ast.While):
                visit_stmts(node.body)
                visit_stmts(node.orelse)
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    imports.add(alias.name)
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module is not None:
                imports.add(node.module)
                for alias in node.names:
                    imports.add(f"{node.module}.{alias.name}")

    visit_stmts(tree.body)
    return imports


def _toplevel_import_graph(root: Path, tracked_files: frozenset[str]) -> tuple[dict[str, str], dict[str, set[str]]]:
    """Build ``(module_to_relpath, adjacency)`` across tracked ``tools/toolchain`` and ``tools/tests``."""
    mod_to_path: dict[str, str] = {}
    for rel in sorted(tracked_files):
        if not rel.endswith(".py"):
            continue
        if not rel.startswith(("tools/toolchain/", "tools/tests/")):
            continue
        inner = rel.removeprefix("tools/").removesuffix(".py")
        parts = inner.split("/")
        if parts[-1] == "__init__":
            parts = parts[:-1]
        mod_to_path[".".join(parts)] = rel

    adj: dict[str, set[str]] = {}
    for mod, rel in mod_to_path.items():
        deps: set[str] = set()
        parts = mod.split(".")
        for i in range(1, len(parts)):
            parent = ".".join(parts[:i])
            if parent in mod_to_path:
                deps.add(parent)
        try:
            tree = ast.parse((root / rel).read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, SyntaxError):
            adj[mod] = deps
            continue
        for imp in _collect_toplevel_imports(tree):
            if imp in mod_to_path:
                deps.add(imp)
                imp_parts = imp.split(".")
                for i in range(1, len(imp_parts)):
                    parent = ".".join(imp_parts[:i])
                    if parent in mod_to_path:
                        deps.add(parent)
            else:
                imp_parts = imp.split(".")
                for i in range(len(imp_parts) - 1, 0, -1):
                    prefix = ".".join(imp_parts[:i])
                    if prefix in mod_to_path:
                        deps.add(prefix)
                        break
        adj[mod] = deps
    return mod_to_path, adj


def _closed_modules(
    seeds: Sequence[str],
    mod_to_path: Mapping[str, str],
    adj: Mapping[str, set[str]],
) -> set[str]:
    seen = {seed for seed in seeds if seed in mod_to_path}
    stack = list(seen)
    while stack:
        current = stack.pop()
        for nxt in adj.get(current, ()):
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def _rustc_fingerprint(rustc_exe: Path) -> str:
    try:
        done = subprocess.run(
            [str(rustc_exe), "--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=10,
        )
        return sha256_bytes(f"{done.returncode}:{done.stdout.strip()}".encode())
    except (OSError, subprocess.SubprocessError):
        return _MISSING_SENTINEL


def _dir_listing_digest(path: Path) -> str:
    if not path.is_dir():
        return _MISSING_SENTINEL
    entries: list[list[object]] = []
    try:
        with os.scandir(path) as listing:
            for entry in listing:
                if entry.name == "__pycache__":
                    continue
                entries.append([entry.name, entry.is_dir(follow_symlinks=False)])
    except OSError:
        return _MISSING_SENTINEL
    entries.sort(key=lambda row: str(row[0]))
    return json_digest(entries)


def _hash_paths_with_missing(paths: Sequence[Path]) -> dict[Path, str]:
    unique = list(dict.fromkeys(paths))
    existing: list[Path] = []
    out: dict[Path, str] = {}
    for path in unique:
        if path.is_file() and not path.is_symlink():
            existing.append(path)
        else:
            out[path] = _MISSING_SENTINEL
    if existing:
        try:
            computed = file_sha256_many(existing)
            out.update(computed)
        except OSError:
            for path in existing:
                try:
                    out[path] = file_sha256(path)
                except OSError:
                    out[path] = _MISSING_SENTINEL
    return out


def _read_cache_entries(path: Path, context_key: str) -> list[dict[str, object]]:
    if not path.is_file():
        return []
    try:
        with path.open("rb") as stream:
            raw = read_bounded(stream, _MAX_CACHE_FILE_BYTES)
        if len(raw) > _MAX_CACHE_FILE_BYTES or exceeds_nesting(raw, 8):
            return []
        payload: object = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    except (OSError, UnicodeDecodeError, ValueError, RecursionError):
        return []
    if not isinstance(payload, dict):
        return []
    if payload.get("format") != _FORMAT or payload.get("context_key") != context_key:
        return []
    entries = payload.get("entries")
    if not isinstance(entries, list):
        return []
    return [
        cast("dict[str, object]", item)
        for item in entries
        if isinstance(item, dict) and isinstance(item.get("entry_digest"), str)
    ]


def _str_dict(raw: object) -> dict[str, str] | None:
    if not isinstance(raw, dict):
        return None
    out: dict[str, str] = {}
    for key, val in raw.items():
        if not isinstance(key, str) or not isinstance(val, str):
            return None
        out[key] = val
    return out


def _opt_str(raw: object) -> str | None:
    return raw if raw is None or isinstance(raw, str) else None


def lookup_many(
    cache_dir: Path,
    ctx: ContextSnapshot,
    names: Sequence[str],
) -> dict[str, CachedVerdict]:
    """Batch-validate cached test module verdicts against current workspace and tool digests."""
    bucket = cache_dir / ctx.context_key[:16]
    if not bucket.is_dir():
        return {}

    candidates_by_mod: dict[str, list[dict[str, object]]] = {}
    needed_repo_files: set[str] = set()
    needed_repo_dirs: set[str] = set()
    needed_external_files: set[str] = set()
    needed_rocq_fp = False
    needed_rustc: str | None = None

    for name in names:
        entries = _read_cache_entries(bucket / f"{name}.json", ctx.context_key)
        if not entries:
            continue
        candidates_by_mod[name] = entries
        for entry in entries:
            for field_name in ("python_files", "repo_files"):
                mapping = _str_dict(entry.get(field_name))
                if mapping is not None:
                    needed_repo_files.update(mapping)
            dirs_map = _str_dict(entry.get("repo_dirs"))
            if dirs_map is not None:
                needed_repo_dirs.update(dirs_map)
            for field_name in ("external_files", "tool_digests"):
                mapping = _str_dict(entry.get(field_name))
                if mapping is not None:
                    needed_external_files.update(mapping)
            if isinstance(entry.get("rocq_lib_fp"), str):
                needed_rocq_fp = True
            rustc_exe = entry.get("rustc_exe")
            if isinstance(rustc_exe, str) and needed_rustc is None:
                needed_rustc = rustc_exe

    if not candidates_by_mod:
        return {}

    repo_paths = [ctx.root / rel for rel in sorted(needed_repo_files)]
    ext_paths = [Path(ext) for ext in sorted(needed_external_files)]
    all_digests = _hash_paths_with_missing([*repo_paths, *ext_paths])
    live_repo_files = {rel: all_digests[ctx.root / rel] for rel in needed_repo_files}
    live_ext_files = {ext: all_digests[Path(ext)] for ext in needed_external_files}
    live_dirs = {
        rel: _dir_listing_digest(ctx.root if rel == "." else ctx.root / rel)
        for rel in needed_repo_dirs
    }
    live_rocq_fp: str | None = None
    if needed_rocq_fp:
        try:
            chk_exe = proofenv.rocqchk_command()[0]
            chk_resolved = shutil.which(chk_exe) or chk_exe
            live_rocq_fp = rocq_cache._rocqchk_lib_fingerprint(str(Path(chk_resolved).resolve()))
        except (OSError, SystemExit, ValueError):
            live_rocq_fp = _MISSING_SENTINEL
    live_rustc_fp: str | None = (
        _rustc_fingerprint(Path(needed_rustc)) if needed_rustc is not None else None
    )

    hits: dict[str, CachedVerdict] = {}
    for name, entries in candidates_by_mod.items():
        for entry in entries:
            py_map = _str_dict(entry.get("python_files"))
            rf_map = _str_dict(entry.get("repo_files"))
            dir_map = _str_dict(entry.get("repo_dirs"))
            ext_map = _str_dict(entry.get("external_files"))
            tool_map = _str_dict(entry.get("tool_digests"))
            if py_map is None or rf_map is None or dir_map is None or ext_map is None or tool_map is None:
                continue
            if any(live_repo_files.get(k) != v for k, v in py_map.items()):
                continue
            if any(live_repo_files.get(k) != v for k, v in rf_map.items()):
                continue
            if any(live_dirs.get(k) != v for k, v in dir_map.items()):
                continue
            if any(live_ext_files.get(k) != v for k, v in ext_map.items()):
                continue
            if any(live_ext_files.get(k) != v for k, v in tool_map.items()):
                continue
            stored_rocq = entry.get("rocq_lib_fp")
            if stored_rocq is not None and stored_rocq != live_rocq_fp:
                continue
            stored_rustc_exe = entry.get("rustc_exe")
            stored_rustc_fp = entry.get("rustc_fp")
            if stored_rustc_exe is not None:
                if not isinstance(stored_rustc_exe, str) or not isinstance(stored_rustc_fp, str):
                    continue
                if stored_rustc_exe != needed_rustc:
                    if _rustc_fingerprint(Path(stored_rustc_exe)) != stored_rustc_fp:
                        continue
                elif stored_rustc_fp != live_rustc_fp:
                    continue
            stored_index = entry.get("git_index_digest")
            if stored_index is not None and stored_index != ctx.git_index_digest:
                continue
            if "git_head" in entry and _opt_str(entry.get("git_head")) != ctx.git_head:
                continue
            cases = entry.get("cases")
            skipped_slow = entry.get("skipped_slow")
            skipped_lane = entry.get("skipped_lane")
            worker_seconds = entry.get("worker_seconds")
            entry_digest = entry.get("entry_digest")
            if (
                type(cases) is not int
                or type(skipped_slow) is not int
                or type(skipped_lane) is not int
                or not isinstance(worker_seconds, int | float)
                or isinstance(worker_seconds, bool)
                or not isinstance(entry_digest, str)
            ):
                continue
            hits[name] = CachedVerdict(
                module=name,
                cases=cases,
                skipped_slow=skipped_slow,
                skipped_lane=skipped_lane,
                worker_seconds=float(worker_seconds),
                entry_digest=entry_digest,
            )
            break
    return hits


def _expand_flag_repo_files(ctx: ContextSnapshot, prov: ModuleProvenance) -> set[str]:
    extra: set[str] = set()
    if prov.uses_parser_sources:
        extra.add("tools/opam/menhir.lock")
        for rel in ctx.tracked_files:
            if rel.startswith("tools/toolchain/parser/"):
                extra.add(rel)
    if prov.uses_parser_checked:
        extra.add("tools/opam/rocq.lock")
    if prov.uses_rocq_sources:
        extra.add("tools/opam/rocq.lock")
        for rel in ctx.tracked_files:
            if rel.startswith("tools/rocq/") and rel.endswith(".v"):
                extra.add(rel)
    if prov.uses_docs_web:
        for rel in ctx.tracked_files:
            if rel.startswith("docs/") and Path(rel).suffix in _DOCS_WEB_SUFFIXES:
                extra.add(rel)
    if prov.uses_editor_assets:
        for rel in ctx.tracked_files:
            if rel.startswith("tools/editor/"):
                extra.add(rel)
    return extra


def store_many(
    cache_dir: Path,
    ctx: ContextSnapshot,
    records: Mapping[str, tuple[int, int, int, float, ModuleProvenance]],
) -> None:
    """Persist cache entries for passing modules whose provenance is completely sound."""
    cacheable = {
        name: item
        for name, item in records.items()
        if not item[4].uncacheable_reasons
    }
    if not cacheable:
        return

    mod_to_path, adj = _toplevel_import_graph(ctx.root, ctx.tracked_files)
    expanded_python: dict[str, list[str]] = {}
    expanded_repo_files: dict[str, set[str]] = {}
    all_repo_files: set[str] = set()
    all_repo_dirs: set[str] = set()
    all_external_files: set[str] = set()
    needs_rocq_fp = False
    rustc_exes: set[str] = set()

    for name, (_, _, _, _, prov) in cacheable.items():
        seeds = [f"tests.{name}", *prov.runtime_imports]
        closed_mods = _closed_modules(seeds, mod_to_path, adj)
        py_files = sorted(mod_to_path[m] for m in closed_mods)
        expanded_python[name] = py_files
        parser_flag = prov.uses_parser_sources or "toolchain.parser" in closed_mods or "toolchain.parser_checked" in closed_mods
        checked_flag = prov.uses_parser_checked or "toolchain.parser_checked" in closed_mods
        adjusted_prov = ModuleProvenance(
            runtime_imports=prov.runtime_imports,
            repo_files=prov.repo_files,
            repo_dirs=prov.repo_dirs,
            external_files=prov.external_files,
            tool_executables=prov.tool_executables,
            uses_rocq_lib=prov.uses_rocq_lib,
            uses_parser_sources=parser_flag,
            uses_parser_checked=checked_flag,
            uses_docs_web=prov.uses_docs_web,
            uses_editor_assets=prov.uses_editor_assets,
            uses_rustc=prov.uses_rustc,
            uses_git_index=prov.uses_git_index,
            uses_repo_git_head=prov.uses_repo_git_head,
            uncacheable_reasons=prov.uncacheable_reasons,
            uses_rocq_sources=prov.uses_rocq_sources,
        )
        rf = set(prov.repo_files) | _expand_flag_repo_files(ctx, adjusted_prov)
        expanded_repo_files[name] = rf
        all_repo_files.update(py_files)
        all_repo_files.update(rf)
        all_repo_dirs.update(prov.repo_dirs)
        all_external_files.update(prov.external_files)
        all_external_files.update(prov.tool_executables)
        if prov.uses_rocq_lib:
            needs_rocq_fp = True
        if prov.uses_rustc:
            for exe in prov.tool_executables:
                if _tool_basename(Path(exe)) == "rustc":
                    rustc_exes.add(exe)

    all_paths = [ctx.root / rel for rel in sorted(all_repo_files)] + [Path(ext) for ext in sorted(all_external_files)]
    digests = _hash_paths_with_missing(all_paths)
    dir_digests = {
        rel: _dir_listing_digest(ctx.root if rel == "." else ctx.root / rel)
        for rel in all_repo_dirs
    }
    rocq_fp: str | None = None
    if needs_rocq_fp:
        try:
            chk_exe = proofenv.rocqchk_command()[0]
            chk_resolved = shutil.which(chk_exe) or chk_exe
            rocq_fp = rocq_cache._rocqchk_lib_fingerprint(str(Path(chk_resolved).resolve()))
        except (OSError, SystemExit, ValueError):
            rocq_fp = _MISSING_SENTINEL
    rustc_fps = {exe: _rustc_fingerprint(Path(exe)) for exe in rustc_exes}

    bucket = cache_dir / ctx.context_key[:16]
    bucket.mkdir(parents=True, exist_ok=True)
    for name, (cases, skipped_slow, skipped_lane, worker_seconds, prov) in cacheable.items():
        py_map = {rel: digests[ctx.root / rel] for rel in expanded_python[name]}
        rf_map = {rel: digests[ctx.root / rel] for rel in sorted(expanded_repo_files[name])}
        dir_map = {rel: dir_digests[rel] for rel in sorted(prov.repo_dirs)}
        ext_map = {ext: digests[Path(ext)] for ext in sorted(prov.external_files)}
        tool_map = {exe: digests[Path(exe)] for exe in sorted(prov.tool_executables)}
        rustc_exe = next((exe for exe in sorted(prov.tool_executables) if _tool_basename(Path(exe)) == "rustc"), None)
        fingerprint_payload: dict[str, object] = {
            "python_files": py_map,
            "repo_files": rf_map,
            "repo_dirs": dir_map,
            "external_files": ext_map,
            "tool_digests": tool_map,
            "rocq_lib_fp": rocq_fp if prov.uses_rocq_lib else None,
            "rustc_exe": rustc_exe,
            "rustc_fp": rustc_fps.get(rustc_exe) if rustc_exe is not None else None,
            "git_index_digest": ctx.git_index_digest if prov.uses_git_index else None,
        }
        if prov.uses_repo_git_head:
            fingerprint_payload["git_head"] = ctx.git_head
        entry_digest = json_digest(fingerprint_payload)
        entry: dict[str, object] = {
            **fingerprint_payload,
            "cases": cases,
            "skipped_slow": skipped_slow,
            "skipped_lane": skipped_lane,
            "worker_seconds": round(worker_seconds, 3),
            "entry_digest": entry_digest,
        }
        target = bucket / f"{name}.json"
        existing = [
            old for old in _read_cache_entries(target, ctx.context_key)
            if old.get("entry_digest") != entry_digest
        ]
        entries = [entry, *existing][:_MAX_ENTRIES_PER_MODULE]
        publish_report(target, {
            "format": _FORMAT,
            "context_key": ctx.context_key,
            "entries": entries,
        })
