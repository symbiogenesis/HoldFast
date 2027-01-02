# SPDX-License-Identifier: Apache-2.0
"""Content-addressed Rocq `.vo` support cache and batched kernel checking."""

import contextlib
import heapq
import json
import os
import shutil
import subprocess
import tempfile
import threading
import time
import weakref
from collections.abc import Callable, Generator, Mapping, Sequence
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from functools import cache, lru_cache
from pathlib import Path

from filelock import FileLock

from toolchain import elaborate_types, proofenv, solver_ledger
from toolchain.commands import NO_CACHE_ENV
from toolchain.hashing import file_sha256, file_sha256_many, inner_worker_budget, sha256_bytes

type CompileFn = Callable[[list[str], Path, str], subprocess.CompletedProcess[str]]

_ORIG_SUBPROCESS_RUN = subprocess.run
_ORIG_SUBPROCESS_RUN_ID = id(_ORIG_SUBPROCESS_RUN)
_ORIG_SUBPROCESS_POPEN = subprocess.Popen
_ORIG_SUBPROCESS_POPEN_ID = id(_ORIG_SUBPROCESS_POPEN)


def _unpatched_subprocess() -> bool:
    return id(subprocess.run) == _ORIG_SUBPROCESS_RUN_ID


def unpatched_subprocess() -> bool:
    """Return True when neither ``subprocess.run`` nor ``subprocess.Popen`` is patched."""
    return id(subprocess.run) == _ORIG_SUBPROCESS_RUN_ID and id(subprocess.Popen) == _ORIG_SUBPROCESS_POPEN_ID

_PRELUDE_UNIT = "HoldFastPrelude"
_PRELUDE_REQUIRES = elaborate_types.PROOF_PRELUDE_REQUIRE
_PRELUDE_IMPORTS = f"Export {_PRELUDE_UNIT}.\n" + elaborate_types.PROOF_PRELUDE_IMPORT
_ROCQLIB_ANCHOR_VOS: tuple[str, ...] = (
    "coq/theories/Init/Prelude.vo",
    "rocq-stdlib/rocq.d/Lists/List.vo",
    "rocq-stdlib/rocq.d/Arith/PeanoNat.vo",
    "rocq-stdlib/rocq.d/micromega/Lia.vo",
)

_NO_CACHE_LOCK = threading.Lock()
_NO_CACHE_STACK: list[str | None] = []


def cache_disabled() -> bool:
    """Return True when persistent Rocq caches are bypassed for clean-room replay."""
    with _NO_CACHE_LOCK:
        if _NO_CACHE_STACK:
            return True
    return os.environ.get(NO_CACHE_ENV, "").strip().lower() in {"1", "true", "yes", "on"}


@contextlib.contextmanager
def bypass_cache() -> Generator[None]:
    """Force clean-room Rocq compilation and kernel replay without cache reads or writes."""
    with _NO_CACHE_LOCK:
        # Save the initial value until the last caller exits, even if callers overlap across threads.
        _NO_CACHE_STACK.append(os.environ.get(NO_CACHE_ENV))
        os.environ[NO_CACHE_ENV] = "1"
    try:
        yield
    finally:
        with _NO_CACHE_LOCK:
            previous = _NO_CACHE_STACK.pop()
            if not _NO_CACHE_STACK:
                if previous is None:
                    os.environ.pop(NO_CACHE_ENV, None)
                else:
                    os.environ[NO_CACHE_ENV] = previous


def support_cache_root() -> Path | None:
    """Return the persistent native Rocq `.vo` cache root, or `None` if unavailable."""
    if cache_disabled():
        return None
    cache = proofenv.build_root() / "rocq-support-cache"
    kind = proofenv.filesystem(cache)
    if not kind or kind in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS:
        return None
    return cache


def rocqchk_cache_root() -> Path | None:
    """Return the persistent native `rocqchk` verdict cache root, or `None` if unavailable."""
    root = support_cache_root()
    return None if root is None else root / "rocqchk-cache"


def compile_cache_root() -> Path | None:
    """Return the persistent native Rocq unit-compilation cache root, or `None` if unavailable."""
    root = support_cache_root()
    return None if root is None else root / "rocq-compile-cache"


def graded_replay_cache_root() -> Path | None:
    """Return the persistent native graded source replay cache root, or `None` if unavailable."""
    root = support_cache_root()
    return None if root is None else root / "graded-replay-cache"


def compiler_sha256(compiler: Sequence[str]) -> str | None:
    """Return a stat-memoized SHA-256 hex digest for ``compiler[0]``."""
    candidate = Path(compiler[0])
    executable = str(candidate) if candidate.is_file() else shutil.which(compiler[0])
    if executable is None:
        return None
    path = Path(executable)
    if not path.is_file():
        return None
    try:
        return file_sha256(path)
    except OSError:
        return None


def _default_compile(compiler: list[str], directory: Path, name: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [*compiler, name],
        cwd=directory,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
        timeout=600,
    )


def _check_prerequisite(vo: Path, digest: str) -> None:
    if file_sha256(vo) != digest:
        raise RuntimeError(f"changed Rocq prerequisite {vo.name}")


def _compile_all(
    compiler: list[str],
    directory: Path,
    sources: dict[str, bytes],
    compile_fn: CompileFn,
) -> None:
    # Preserve serial clean-room order and existing prerequisites. Exclude
    # prior outputs of this build, even if they would satisfy a stale import.
    with tempfile.TemporaryDirectory(prefix="holdfast-rocq-serial-") as tmp:
        stage = Path(tmp)
        prior: dict[Path, str] = {}
        for vo in directory.glob("*.vo"):
            if vo.with_suffix(".v").name not in sources:
                shutil.copyfile(vo, stage / vo.name)
                prior[vo] = file_sha256(stage / vo.name)
        for name, source in sources.items():
            (stage / name).write_bytes(source)
            _compile_unit(compiler, stage, name, compile_fn)
        for vo, digest in prior.items():
            _check_prerequisite(vo, digest)
        for name, source in sources.items():
            if (stage / name).read_bytes() != source or not (stage / Path(name).with_suffix(".vo")).is_file():
                raise RuntimeError(f"incomplete Rocq support build at {name}")
        for name in sources:
            _copy_artifacts(stage, directory, name)


def _cache_hit(entry: Path, key: str, name: str, source_hash: str) -> bool:
    receipt_path = entry / "receipt.json"
    if not receipt_path.is_file():
        return False
    try:
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError):
        return False
    if not isinstance(receipt, dict) or receipt.get("key") != key:
        return False
    vo_digests = receipt.get("vo_sha256")
    vo_name = f"{Path(name).stem}.vo"
    if not isinstance(vo_digests, dict) or set(vo_digests) != {vo_name}:
        return False
    source_file = entry / name
    vo_file = entry / vo_name
    try:
        return (source_file.is_file() and vo_file.is_file()
                and file_sha256(source_file) == source_hash and file_sha256(vo_file) == vo_digests[vo_name])
    except OSError:
        return False


def _copy_atomic_file(src: Path, dst: Path) -> None:
    try:
        if dst.is_file() and dst.stat().st_size == src.stat().st_size and file_sha256(dst) == file_sha256(src):
            return
    except OSError:
        pass
    dst.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        dir=dst.parent, prefix=f".{dst.name}.", delete=False,
    ) as tmp:
        tmp_path = Path(tmp.name)
    try:
        shutil.copyfile(src, tmp_path)
        tmp_path.replace(dst)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def _artifacts(name: str) -> tuple[str, ...]:
    stem = Path(name).stem
    return name, f"{stem}.vo", f"{stem}.vos", f"{stem}.glob"


def _copy_artifacts(source_dir: Path, target_dir: Path, name: str) -> None:
    for artifact in _artifacts(name):
        src = source_dir / artifact
        if not src.is_file():
            continue
        _copy_atomic_file(src, target_dir / artifact)


_cached_imports = lru_cache(maxsize=32)(solver_ledger.unit_imports)


def _imports(gallina: str) -> tuple[str, ...]:
    """Share only syntax for identical text. Each replay resolves and hashes its own files."""
    return _cached_imports(gallina) if len(gallina) <= 512 * 1024 else solver_ledger.unit_imports(gallina)


def _local_dependencies(
    names: Sequence[str],
    sources: dict[str, bytes],
    directory: Path,
) -> tuple[dict[str, tuple[str, ...]], dict[str, list[tuple[str, str]]]]:
    """Return ``(local_deps, external_vo_deps)`` per unit."""
    stem_to_name = {Path(name).stem: name for name in names}
    local_deps: dict[str, tuple[str, ...]] = {}
    external_deps: dict[str, list[tuple[str, str]]] = {}
    for name in names:
        seen_local: list[str] = []
        seen_ext: list[tuple[str, str]] = []
        for tok in _imports(sources[name].decode("utf-8", errors="replace")):
            target = stem_to_name.get(tok)
            if target is not None and target != name:
                seen_local.append(target)
            elif target is None:
                ext_vo = directory / f"{tok}.vo"
                if ext_vo.is_file():
                    seen_ext.append((f"{tok}.vo", file_sha256(ext_vo)))
        local_deps[name] = tuple(seen_local)
        external_deps[name] = seen_ext
    return local_deps, external_deps


def _compile_unit(compiler: list[str], stage: Path, name: str, compile_fn: CompileFn) -> None:
    compiled = compile_fn(compiler, stage, name)
    if compiled.returncode:
        detail = (compiled.stderr or compiled.stdout).strip()
        raise RuntimeError(f"Rocq compilation of {name} failed: {detail}")
    if not (stage / Path(name).with_suffix(".vo")).is_file():
        raise RuntimeError(f"Rocq compilation of {name} produced no object")


def _materialize_unit(
    name: str,
    unit_key: str,
    source: bytes,
    source_hash: str,
    transitive_deps: tuple[str, ...],
    unit_entries: dict[str, Path],
    ext_vo_deps: list[tuple[str, str]],
    source_directory: Path,
    active_compiler: list[str],
    active_compile: CompileFn,
    active_cache: Path,
) -> None:
    entry = unit_entries[name]
    if _cache_hit(entry, unit_key, name, source_hash):
        return
    with FileLock(active_cache / f"{unit_key}.lock", timeout=600):
        if not _cache_hit(entry, unit_key, name, source_hash):
            shutil.rmtree(entry, ignore_errors=True)
            with tempfile.TemporaryDirectory(prefix=f"stage-{unit_key}-", dir=active_cache) as tmp:
                stage = Path(tmp)
                for dep in transitive_deps:
                    # The stage is private. Keep writable copies isolated from the shared cache.
                    for artifact in _artifacts(dep):
                        src = unit_entries[dep] / artifact
                        if src.is_file():
                            shutil.copyfile(src, stage / artifact)
                for ext_vo, digest in ext_vo_deps:
                    shutil.copyfile(source_directory / ext_vo, stage / ext_vo)
                    _check_prerequisite(stage / ext_vo, digest)
                (stage / name).write_bytes(source)
                _compile_unit(active_compiler, stage, name, active_compile)
                vo_name = f"{Path(name).stem}.vo"
                vo_digests = {vo_name: file_sha256(stage / vo_name)}
                # Publish only this unit. Each prerequisite already has its own verified entry.
                ready = stage / "ready"
                ready.mkdir()
                for artifact in _artifacts(name):
                    if (stage / artifact).is_file():
                        (stage / artifact).replace(ready / artifact)
                (ready / "receipt.json").write_text(
                    json.dumps({"key": unit_key, "vo_sha256": vo_digests}, sort_keys=True),
                    encoding="utf-8",
                    newline="\n",
                )
                ready.replace(entry)


def _schedule_units(
    order: tuple[str, ...],
    sources: Mapping[str, bytes],
    dependencies: Mapping[str, tuple[str, ...]],
    materialize: Callable[[str], None],
    workers: int,
) -> None:
    """Prefer the longest remaining dependency chain. Report failures in serial order."""
    if workers == 1:
        for name in order:
            materialize(name)
        return

    rank = {name: i for i, name in enumerate(order)}
    children: list[list[int]] = [[] for _ in order]
    remaining = [len(dependencies[name]) for name in order]
    for i, name in enumerate(order):
        for parent in dependencies[name]:
            children[rank[parent]].append(i)
    # Source bytes estimate work only. Never use the score in a cache key or a verdict.
    cost = [len(sources[name]) for name in order]
    for i in reversed(range(len(order))):
        cost[i] += max((cost[child] for child in children[i]), default=0)
    ready = [(-cost[i], i) for i, count in enumerate(remaining) if not count]
    heapq.heapify(ready)
    pending: dict[Future[None], int] = {}
    failure: Future[None] | None = None
    cutoff = len(order)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while ready or pending:
            while ready and len(pending) < workers:
                _, i = heapq.heappop(ready)
                if i < cutoff:
                    pending[pool.submit(materialize, order[i])] = i
            if not pending:
                break
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                i = pending.pop(future)
                if i >= cutoff:
                    continue
                if future.exception() is not None:
                    # Earlier units can still fail, including those waiting on a prerequisite.
                    cutoff, failure = i, future
                    continue
                for child in children[i]:
                    remaining[child] -= 1
                    if not remaining[child] and child < cutoff:
                        heapq.heappush(ready, (-cost[child], child))
    if failure is not None:
        failure.result()


def materialize_units(
    directory: Path,
    units: Sequence[tuple[str, bytes]],
    *,
    compiler: Sequence[str] | None = None,
    cache_dir: Path | None = None,
    compiler_digest: str | None = None,
    compile_fn: CompileFn | None = None,
    use_default_cache: bool = True,
    max_workers: int | None = None,
) -> dict[str, str]:
    """Compile or materialize cached `.v`/`.vo` artifacts into ``directory`` and return source SHA-256 hashes."""
    if not units:
        return {}
    names = [name for name, _ in units]
    sources = dict(units)
    if len(sources) != len(units):
        raise ValueError("duplicate Rocq support unit")
    hashes = {name: sha256_bytes(source) for name, source in units}
    active_compiler = list(compiler) if compiler is not None else [*proofenv.rocq_command(), "-q"]
    solver_ledger.check_prover_flags(active_compiler)
    active_compile = compile_fn if compile_fn is not None else _default_compile
    active_cache = (
        None
        if cache_disabled()
        else (cache_dir if cache_dir is not None else (support_cache_root() if use_default_cache else None))
    )
    active_digest = (
        compiler_digest
        if compiler_digest is not None
        else (compiler_sha256(active_compiler) if active_cache is not None and use_default_cache else None)
    )
    if active_cache is None or active_digest is None:
        _compile_all(active_compiler, directory, sources, active_compile)
        return hashes
    active_cache.mkdir(parents=True, exist_ok=True)
    local_deps, ext_deps = _local_dependencies(names, sources, directory)
    unit_keys: dict[str, str] = {}
    unit_entries: dict[str, Path] = {}
    transitive: dict[str, tuple[str, ...]] = {}

    def compute_unit(name: str, visiting: set[str]) -> str:
        if name in unit_keys:
            return unit_keys[name]
        if name in visiting:
            raise RuntimeError(f"cyclic Rocq unit dependency involving {name}")
        visiting.add(name)
        dep_keys = [[dep, compute_unit(dep, visiting)] for dep in sorted(local_deps[name])]
        visiting.remove(name)
        trans: list[str] = []
        seen_trans: set[str] = set()
        for dep in local_deps[name]:
            for item in transitive[dep]:
                if item not in seen_trans:
                    seen_trans.add(item)
                    trans.append(item)
            if dep not in seen_trans:
                seen_trans.add(dep)
                trans.append(dep)
        transitive[name] = tuple(trans)
        identity = json.dumps(
            {
                "schema": 2,
                "compiler_sha256": active_digest,
                "compiler_args": active_compiler[1:],
                "unit": name,
                "source_sha256": hashes[name],
                "deps": dep_keys,
                "external_vo": [[ext, digest] for ext, digest in sorted(ext_deps[name])],
            },
            separators=(",", ":"),
        )
        unit_key = sha256_bytes(identity.encode("utf-8"))
        unit_keys[name] = unit_key
        unit_entries[name] = active_cache / unit_key
        return unit_key

    for name in names:
        compute_unit(name, set())

    # An importer also needs the external objects of its local dependencies.
    # Their identities already participate in the transitive cache key.
    prerequisites = {name: sorted({pair for dep in (*transitive[name], name) for pair in ext_deps[dep]})
                     for name in names}

    # The cache contains reusable work. Only a complete dependency closure
    # can publish into the caller's directory, in requested order.
    completed: set[str] = set()
    lock = threading.Lock()

    def materialize(name: str) -> None:
        with lock:
            if not completed.issuperset(local_deps[name]):
                raise RuntimeError(f"unfinished Rocq prerequisite for {name}")
        _materialize_unit(
            name, unit_keys[name], sources[name], hashes[name], transitive[name],
            unit_entries, prerequisites[name], directory, active_compiler, active_compile, active_cache,
        )
        with lock:
            if name in completed:
                raise RuntimeError(f"duplicate Rocq completion for {name}")
            completed.add(name)

    # A fully warm build needs neither worker threads nor a second validation
    # of every receipt. A cold build must account for every scheduled job.
    def cached(name: str) -> bool:
        return _cache_hit(unit_entries[name], unit_keys[name], name, hashes[name])

    if not all(cached(name) for name in names):
        # compute_unit inserts each key only after all its dependencies.
        cap = len(unit_keys) if max_workers is None else min(max_workers, len(unit_keys))
        _schedule_units(tuple(unit_keys), sources, local_deps, materialize, inner_worker_budget(cap))
        for name in names:
            if name not in completed or not cached(name):
                raise RuntimeError(f"incomplete Rocq support build at {name}")
    for ext_vo, digest in sorted({pair for edges in ext_deps.values() for pair in edges}):
        _check_prerequisite(directory / ext_vo, digest)
    for name in names:
        _copy_artifacts(unit_entries[name], directory, name)
    return hashes


def materialize_repo_units(
    root: Path,
    directory: Path,
    names: Sequence[str],
    *,
    compiler: Sequence[str] | None = None,
) -> dict[str, str]:
    """Materialize cached `.vo` artifacts for tracked files under ``tools/rocq/``."""
    units: list[tuple[str, bytes]] = []
    for raw_name in names:
        file_name = raw_name if raw_name.endswith(".v") else f"{raw_name}.v"
        units.append((file_name, (root / "tools" / "rocq" / file_name).read_bytes()))
    return materialize_units(directory, units, compiler=compiler)


def prelude_source() -> bytes:
    """Return compiled-module Gallina source for the shared HoldFast elaboration prelude."""
    return elaborate_types._PRELUDE.encode("utf-8")


def materialize_prelude(directory: Path, *, compiler: Sequence[str] | None = None) -> None:
    """Ensure cached ``HoldFastPrelude.vo`` artifacts are present in ``directory``."""
    materialize_units(directory, [(f"{_PRELUDE_UNIT}.v", prelude_source())], compiler=compiler)


def with_shared_prelude(gallina: str) -> str | None:
    """Replace the exact inline prelude with an import of the same declarations."""
    prelude = elaborate_types._PRELUDE
    idx = gallina.find(prelude)
    if idx == -1:
        return None
    mod_pos = gallina.rfind("\nModule ", 0, idx)
    if mod_pos != -1:
        insert_at = mod_pos + 1
    elif gallina.startswith("Module "):
        insert_at = 0
    else:
        return None
    prefix = (
        gallina[:insert_at]
        + f"Require Import {_PRELUDE_UNIT}.\n"
        + _PRELUDE_REQUIRES
        + gallina[insert_at:idx]
    )
    suffix = gallina[idx + len(prelude):]
    return f"{prefix}{_PRELUDE_IMPORTS}{suffix}"


def use_cached_prelude(
    gallina: str,
    directory: Path,
    *,
    compiler: Sequence[str] | None = None,
) -> tuple[str, bool]:
    """Replace an inline prelude with a cached import when present."""
    if cache_disabled():
        return gallina, False
    shared = with_shared_prelude(gallina)
    if shared is None:
        return gallina, False
    materialize_prelude(directory, compiler=compiler)
    return shared, True


_SCRUBBED_CHECKER_ENV_VARS: frozenset[str] = frozenset({
    "COQPATH",
    "ROCQPATH",
    "COQLIB",
    "COQCORELIB",
    "COQBIN",
    "ROCQBIN",
    "COQ_FLAGS",
    "COQEXTRAFLAGS",
    "ROCQEXTRAFLAGS",
    "OCAMLPATH",
    "CAML_LD_LIBRARY_PATH",
})


def scrubbed_checker_env(
    base_env: Mapping[str, str] | None = None,
    *,
    extra_path: Path | None = None,
) -> dict[str, str]:
    """Return a clean environment for ``rocqchk`` with ambient prover search paths removed."""
    env = dict(os.environ if base_env is None else base_env)
    for var in _SCRUBBED_CHECKER_ENV_VARS:
        env.pop(var, None)
    if extra_path is not None:
        env["PATH"] = f"{extra_path}{os.pathsep}{env.get('PATH', '')}"
    return env


def compile_minicic_unit(compiler: list[str], directory: Path, name: str) -> subprocess.CompletedProcess[str]:
    """Compile one local dual-checker unit with a bounded, isolated search path."""
    return subprocess.run(
        [*compiler, name], cwd=directory, env=scrubbed_checker_env(),
        capture_output=True, text=True, encoding="utf-8", check=False, timeout=180,
    )


def _kernel_dependency_vos(directory: Path, units: Sequence[str]) -> list[tuple[str, Path]] | None:
    """Return sorted transitive local ``(rel_posix, path)`` `.vo` entries for ``units``, or ``None`` if opaque."""
    needed: dict[str, Path] = {}
    pending: list[Path] = []
    visited: set[str] = set()
    for unit in units:
        rel_stem = unit.replace(".", "/")
        vo_path = directory / f"{rel_stem}.vo"
        v_path = directory / f"{rel_stem}.v"
        if not vo_path.is_file() or not v_path.is_file():
            return None
        if vo_path.is_symlink() or v_path.is_symlink():
            raise ValueError(f"refusing symlinked compiled unit during kernel check: {vo_path}")
        rel_vo = f"{rel_stem}.vo"
        needed[rel_vo] = vo_path
        stem = Path(rel_stem).stem
        if stem not in visited:
            visited.add(stem)
            pending.append(v_path)
    while pending:
        v_file = pending.pop()
        for tok in _imports(v_file.read_text(encoding="utf-8", errors="replace")):
            stem = tok.rsplit(".", 1)[-1]
            if stem in visited:
                continue
            visited.add(stem)
            dep_vo = directory / f"{stem}.vo"
            if dep_vo.is_file():
                if dep_vo.is_symlink():
                    raise ValueError(f"refusing symlinked compiled unit during kernel check: {dep_vo}")
                dep_v = directory / f"{stem}.v"
                if not dep_v.is_file():
                    return None
                if dep_v.is_symlink():
                    raise ValueError(f"refusing symlinked source unit during kernel check: {dep_v}")
                needed[f"{stem}.vo"] = dep_vo
                pending.append(dep_v)
    return sorted(needed.items(), key=lambda item: item[0])


def _stage_readonly_vo(
    source_dir: Path,
    stage_dir: Path,
    *,
    needed_vos: Sequence[tuple[str, Path]] | None = None,
) -> None:
    """Copy compiled ``.vo`` artifacts into an isolated read-only staging directory."""
    created_dirs: list[Path] = []
    if needed_vos is not None:
        seen_dirs: set[Path] = set()
        for rel_posix, src in needed_vos:
            if src.is_symlink():
                raise ValueError(f"refusing symlinked compiled unit during kernel check: {src}")
            dst = stage_dir / rel_posix
            parent = dst.parent
            if parent != stage_dir and parent not in seen_dirs:
                parent.mkdir(parents=True, exist_ok=True)
                cur = parent
                while cur != stage_dir:
                    if cur not in seen_dirs:
                        seen_dirs.add(cur)
                        created_dirs.append(cur)
                    cur = cur.parent
            shutil.copyfile(src, dst)
            if os.name == "posix":
                dst.chmod(0o444)
        if os.name == "posix":
            created_dirs.sort(key=lambda p: len(p.parts), reverse=True)
            for d in created_dirs:
                d.chmod(0o555)
            stage_dir.chmod(0o555)
        return
    for root, dirs, files in os.walk(source_dir, followlinks=False):
        rel = Path(root).relative_to(source_dir)
        dirs[:] = [d for d in dirs if not (Path(root) / d).is_symlink()]
        dest_dir = stage_dir / rel
        if rel != Path():
            dest_dir.mkdir(parents=True, exist_ok=True)
            created_dirs.append(dest_dir)
        for name in files:
            if not name.endswith(".vo"):
                continue
            src = Path(root) / name
            if src.is_symlink():
                raise ValueError(f"refusing symlinked compiled unit during kernel check: {src}")
            dst = dest_dir / name
            shutil.copyfile(src, dst)
            if os.name == "posix":
                dst.chmod(0o444)
    if os.name == "posix":
        for d in reversed(created_dirs):
            d.chmod(0o555)
        stage_dir.chmod(0o555)


def _restore_writable_tree(root: Path) -> None:
    """Restore owner write/exec bits before removing a read-only POSIX staging tree."""
    if os.name != "posix" or not root.exists():
        return
    root.chmod(0o700)
    for cur_root, dirs, files in os.walk(root, topdown=True, followlinks=False):
        cur = Path(cur_root)
        cur.chmod(0o700)
        for d in dirs:
            (cur / d).chmod(0o700)
        for f in files:
            (cur / f).chmod(0o600)


def _collect_vo_digests(directory: Path, *, exclude: frozenset[str] = frozenset()) -> list[list[str]]:
    """Return sorted ``[rel_posix, sha256]`` pairs for all ``.vo`` files under ``directory``."""
    vo_entries: list[tuple[str, Path]] = []
    for root, dirs, files in os.walk(directory, followlinks=False):
        rel_dir = Path(root).relative_to(directory)
        dirs[:] = sorted(d for d in dirs if not (Path(root) / d).is_symlink())
        for name in sorted(files):
            if not name.endswith(".vo"):
                continue
            src = Path(root) / name
            if src.is_symlink():
                raise ValueError(f"refusing symlinked compiled unit during kernel check: {src}")
            rel_posix = (rel_dir / name).as_posix() if rel_dir != Path() else name
            if rel_posix in exclude:
                continue
            vo_entries.append((rel_posix, src))
    vo_entries.sort(key=lambda item: item[0])
    digests = file_sha256_many([src for _, src in vo_entries])
    return [[rel_posix, digests[src]] for rel_posix, src in vo_entries]


@cache
def _rocqchk_lib_fingerprint(resolved_chk_str: str) -> str:
    """Bind the `rocqchk` version string and installed Corelib/Stdlib anchor `.vo` digests."""
    resolved_chk = Path(resolved_chk_str)
    try:
        ver_proc = _ORIG_SUBPROCESS_RUN(
            [resolved_chk_str, "--print-version"],
            cwd=resolved_chk.parent,
            env=scrubbed_checker_env(),
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=10,
        )
        version_text = f"{ver_proc.returncode}:{ver_proc.stdout.strip()}"
    except (OSError, subprocess.SubprocessError):
        version_text = "unknown"
    lib_root = resolved_chk.parent.parent / "lib"
    anchor_paths = [lib_root / rel for rel in _ROCQLIB_ANCHOR_VOS if (lib_root / rel).is_file()]
    anchor_digests = file_sha256_many(anchor_paths)
    anchors = [[path.relative_to(lib_root).as_posix(), anchor_digests[path]] for path in anchor_paths]
    payload = json.dumps({"version": version_text, "anchors": anchors}, separators=(",", ":"))
    return sha256_bytes(payload.encode("utf-8"))


def _read_rocqchk_cache_hit(
    entry: Path,
    key: str,
    allowed_axioms: Sequence[str],
) -> list[str] | None:
    receipt_path = entry / "receipt.json"
    if not receipt_path.is_file():
        return None
    try:
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError):
        return None
    if not isinstance(receipt, dict) or receipt.get("key") != key:
        return None
    reported = receipt.get("reported_axioms")
    if not isinstance(reported, list) or not all(isinstance(ax, str) for ax in reported):
        return None
    if set(reported) != set(allowed_axioms):
        return None
    return sorted(reported)


def _run_rocqchk_live(
    directory: Path,
    cmd: list[str],
    units: Sequence[str],
    *,
    timeout: int,
    allowed_axioms: Sequence[str],
    isolate: bool,
    needed_vos: Sequence[tuple[str, Path]] | None = None,
) -> list[str]:
    env = scrubbed_checker_env()
    if isolate:
        stage_dir = Path(tempfile.mkdtemp(prefix="holdfast-rocqchk-iso-"))
        try:
            _stage_readonly_vo(directory, stage_dir, needed_vos=needed_vos)
            result = subprocess.run(
                cmd,
                cwd=stage_dir,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=timeout,
            )
        finally:
            _restore_writable_tree(stage_dir)
            shutil.rmtree(stage_dir, ignore_errors=False)
    else:
        result = subprocess.run(
            cmd,
            cwd=directory,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
    if result.returncode != 0:
        detail = (result.stderr or result.stdout).strip()
        raise RuntimeError(f"rocqchk failed for {' '.join(units)}: {detail}")
    return solver_ledger.audit_rocqchk_context(
        f"{result.stdout}\n{result.stderr}",
        allowed_axioms=allowed_axioms,
    )


def check_kernel(
    directory: Path,
    units: Sequence[str],
    *,
    timeout: int = 600,
    allowed_axioms: Sequence[str] = (),
    isolate: bool = True,
    use_cache: bool = True,
    cache_dir: Path | None = None,
) -> list[str]:
    """Run ``rocqchk -silent -o`` in a scrubbed, isolated directory and audit its context summary."""
    if not units:
        raise ValueError("rocqchk requires at least one unit")
    cmd = [*proofenv.rocqchk_command(), "-silent", "-o", *units]
    solver_ledger.check_prover_flags(cmd)
    needed_vos = _kernel_dependency_vos(directory, units)
    active_cache = (
        (
            cache_dir
            if cache_dir is not None
            else (rocqchk_cache_root() if _unpatched_subprocess() else None)
        )
        if use_cache and not cache_disabled()
        else None
    )
    chk_digest = compiler_sha256(cmd) if active_cache is not None else None
    chk_candidate = Path(cmd[0])
    chk_exec = str(chk_candidate) if chk_candidate.is_file() else shutil.which(cmd[0])
    chk_path = Path(chk_exec) if chk_exec is not None else None
    if active_cache is None or chk_digest is None or chk_path is None or not chk_path.is_file():
        return _run_rocqchk_live(
            directory,
            cmd,
            units,
            timeout=timeout,
            allowed_axioms=allowed_axioms,
            isolate=isolate,
            needed_vos=needed_vos,
        )
    if needed_vos is not None:
        digests = file_sha256_many([src for _, src in needed_vos])
        vo_digests = [[rel_posix, digests[src]] for rel_posix, src in needed_vos]
    else:
        vo_digests = _collect_vo_digests(directory)
    identity = json.dumps(
        {
            "schema": 1,
            "rocqchk_sha256": chk_digest,
            "rocqchk_args": ["-silent", "-o"],
            "rocqlib_fingerprint": _rocqchk_lib_fingerprint(str(chk_path.resolve())),
            "units": list(units),
            "vo_digests": vo_digests,
        },
        separators=(",", ":"),
    )
    chk_key = sha256_bytes(identity.encode("utf-8"))
    entry = active_cache / chk_key
    cached = _read_rocqchk_cache_hit(entry, chk_key, allowed_axioms)
    if cached is not None:
        return cached
    active_cache.mkdir(parents=True, exist_ok=True)
    with FileLock(active_cache / f"{chk_key}.lock", timeout=timeout):
        cached = _read_rocqchk_cache_hit(entry, chk_key, allowed_axioms)
        if cached is not None:
            return cached
        reported = _run_rocqchk_live(
            directory,
            cmd,
            units,
            timeout=timeout,
            allowed_axioms=allowed_axioms,
            isolate=isolate,
            needed_vos=needed_vos,
        )
        shutil.rmtree(entry, ignore_errors=True)
        stage = Path(tempfile.mkdtemp(prefix=f"stage-{chk_key}-", dir=active_cache))
        try:
            (stage / "receipt.json").write_text(
                json.dumps({"key": chk_key, "reported_axioms": reported}, sort_keys=True),
                encoding="utf-8",
                newline="\n",
            )
            stage.replace(entry)
        except BaseException:
            shutil.rmtree(stage, ignore_errors=True)
            raise
        return reported


def _compile_dependency_digests(directory: Path, name: str, src_bytes: bytes) -> list[list[str]]:
    """Collect sorted ``[rel_posix, sha256]`` digests for transitive ``.vo`` dependencies of ``name``."""
    self_vo = f"{Path(name).stem}.vo"
    pending_sources = [src_bytes.decode("utf-8", errors="replace")]
    visited_stems: set[str] = {Path(name).stem}
    needed_vos: dict[str, Path] = {}
    opaque_dep = False
    while pending_sources:
        for tok in _imports(pending_sources.pop()):
            stem = tok.rsplit(".", 1)[-1]
            if stem in visited_stems:
                continue
            visited_stems.add(stem)
            vo_path = directory / f"{stem}.vo"
            if vo_path.is_file():
                if vo_path.is_symlink():
                    raise ValueError(f"refusing symlinked compiled unit during compile: {vo_path}")
                needed_vos[vo_path.name] = vo_path
                v_path = directory / f"{stem}.v"
                if v_path.is_file():
                    pending_sources.append(v_path.read_text(encoding="utf-8", errors="replace"))
                else:
                    opaque_dep = True
    if opaque_dep:
        return _collect_vo_digests(directory, exclude=frozenset({self_vo}))
    if not needed_vos:
        return []
    digests = file_sha256_many(list(needed_vos.values()))
    return [[vo_name, digests[vo_path]] for vo_name, vo_path in sorted(needed_vos.items())]


def _read_compile_cache_hit(
    entry: Path,
    key: str,
    vo_name: str,
    redirect_outputs: Sequence[str],
) -> tuple[str, str] | None:
    receipt_path = entry / "receipt.json"
    if not receipt_path.is_file():
        return None
    try:
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError):
        return None
    if not isinstance(receipt, dict) or receipt.get("key") != key:
        return None
    stdout = receipt.get("stdout")
    stderr = receipt.get("stderr")
    vo_digest = receipt.get("vo_sha256")
    out_digests = receipt.get("output_sha256")
    if (
        not isinstance(stdout, str)
        or not isinstance(stderr, str)
        or not isinstance(vo_digest, str)
        or not isinstance(out_digests, dict)
        or set(out_digests) != set(redirect_outputs)
    ):
        return None
    vo_file = entry / vo_name
    try:
        if not vo_file.is_file() or file_sha256(vo_file) != vo_digest:
            return None
        for out_name in redirect_outputs:
            out_file = entry / out_name
            expected = out_digests.get(out_name)
            if not isinstance(expected, str) or not out_file.is_file() or file_sha256(out_file) != expected:
                return None
    except OSError:
        return None
    return stdout, stderr


def compile_cached_unit(
    directory: Path,
    name: str,
    source: bytes | None = None,
    *,
    compiler: Sequence[str] | None = None,
    timeout: int = 180,
    redirect_outputs: Sequence[str] = (),
    cache_dir: Path | None = None,
    use_default_cache: bool = True,
) -> subprocess.CompletedProcess[str]:
    """Compile ``name`` in ``directory``, caching successful ``.vo`` and ``Redirect`` outputs."""
    active_compiler = [*proofenv.rocq_command(), "-q"] if compiler is None else list(compiler)
    solver_ledger.check_prover_flags(active_compiler)
    source_path = directory / name
    if source is not None:
        source_path.write_bytes(source)
        src_bytes = source
    else:
        src_bytes = source_path.read_bytes()
    active_cache = (
        None
        if cache_disabled()
        else (
            cache_dir
            if cache_dir is not None
            else (compile_cache_root() if use_default_cache and _unpatched_subprocess() else None)
        )
    )
    comp_digest = compiler_sha256(active_compiler) if active_cache is not None else None
    cmd = [*active_compiler, name]
    if active_cache is None or comp_digest is None:
        return subprocess.run(
            cmd,
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
    dep_digests = _compile_dependency_digests(directory, name, src_bytes)
    sorted_redirects = sorted(redirect_outputs)
    identity = json.dumps(
        {
            "schema": 1,
            "compiler_sha256": comp_digest,
            "compiler_args": active_compiler[1:],
            "name": name,
            "source_sha256": sha256_bytes(src_bytes),
            "dep_vo_digests": dep_digests,
            "redirect_outputs": sorted_redirects,
        },
        separators=(",", ":"),
    )
    compile_key = sha256_bytes(identity.encode("utf-8"))
    entry = active_cache / compile_key
    stem = Path(name).stem
    vo_name = f"{stem}.vo"

    def materialize_hit(cached_stdout: str, cached_stderr: str) -> subprocess.CompletedProcess[str]:
        for artifact in (vo_name, f"{stem}.vos", f"{stem}.glob", *sorted_redirects):
            src = entry / artifact
            if src.is_file():
                _copy_atomic_file(src, directory / artifact)
        return subprocess.CompletedProcess(cmd, 0, cached_stdout, cached_stderr)

    hit = _read_compile_cache_hit(entry, compile_key, vo_name, sorted_redirects)
    if hit is not None:
        return materialize_hit(*hit)

    active_cache.mkdir(parents=True, exist_ok=True)
    with FileLock(active_cache / f"{compile_key}.lock", timeout=timeout):
        hit = _read_compile_cache_hit(entry, compile_key, vo_name, sorted_redirects)
        if hit is not None:
            return materialize_hit(*hit)
        result = subprocess.run(
            cmd,
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
        vo_path = directory / vo_name
        if result.returncode == 0 and vo_path.is_file() and all((directory / o).is_file() for o in sorted_redirects):
            shutil.rmtree(entry, ignore_errors=True)
            stage = Path(tempfile.mkdtemp(prefix=f"stage-{compile_key}-", dir=active_cache))
            try:
                for artifact in (vo_name, f"{stem}.vos", f"{stem}.glob", *sorted_redirects):
                    src = directory / artifact
                    if src.is_file():
                        shutil.copyfile(src, stage / artifact)
                out_digests = {out_name: file_sha256(stage / out_name) for out_name in sorted_redirects}
                (stage / "receipt.json").write_text(
                    json.dumps(
                        {
                            "key": compile_key,
                            "stdout": result.stdout,
                            "stderr": result.stderr,
                            "vo_sha256": file_sha256(stage / vo_name),
                            "output_sha256": out_digests,
                        },
                        sort_keys=True,
                    ),
                    encoding="utf-8",
                    newline="\n",
                )
                stage.replace(entry)
            except BaseException:
                shutil.rmtree(stage, ignore_errors=True)
                raise
        return result


def _cleanup_tempdir(temp_dir: tempfile.TemporaryDirectory[str]) -> None:
    if Path(temp_dir.name).exists():
        temp_dir.cleanup()


class BatchChecker:
    """Accumulate compiled Rocq units in one working directory and run ``rocqchk`` once."""

    def __init__(self, prefix: str = "holdfast-rocq-batch-") -> None:
        self._prefix = prefix
        self._temp_dir: tempfile.TemporaryDirectory[str] | None = None
        self._finalizer: Callable[[], object] | None = None
        self._units: list[str] = []
        self._seen_units: set[str] = set()
        self._stem_counts: dict[str, int] = {}

    @property
    def work_dir(self) -> Path:
        if self._temp_dir is None:
            self._temp_dir = tempfile.TemporaryDirectory(prefix=self._prefix)
            self._finalizer = weakref.finalize(self, _cleanup_tempdir, self._temp_dir)
        return Path(self._temp_dir.name)

    @property
    def units(self) -> tuple[str, ...]:
        return tuple(self._units)

    def unique_stem(self, stem: str) -> str:
        """Return a collision-free unit filename stem within this batch directory."""
        count = self._stem_counts.get(stem, 0) + 1
        self._stem_counts[stem] = count
        return stem if count == 1 else f"{stem}_{count}"

    def register(self, unit: str) -> None:
        """Record a compiled unit name for batched ``rocqchk`` verification."""
        if unit not in self._seen_units:
            self._seen_units.add(unit)
            self._units.append(unit)

    def compile_gallina(
        self,
        stem: str,
        gallina: str,
        *,
        compiler: Sequence[str] | None = None,
        timeout: int = 180,
    ) -> tuple[str, subprocess.CompletedProcess[str], bool]:
        """Write, prelude-rewrite, and compile ``gallina`` inside this batch's work directory."""
        active_compiler = [*proofenv.rocq_command(), "-q"] if compiler is None else list(compiler)
        solver_ledger.check_prover_flags(active_compiler)
        actual_stem = self.unique_stem(stem)
        unit_text, used_prelude = use_cached_prelude(gallina, self.work_dir, compiler=active_compiler)
        compiled = compile_cached_unit(
            self.work_dir,
            f"{actual_stem}.v",
            unit_text.encode("utf-8"),
            compiler=active_compiler,
            timeout=timeout,
        )
        if used_prelude and compiled.returncode == 0:
            self.register(_PRELUDE_UNIT)
        return actual_stem, compiled, used_prelude

    def verify_all(
        self,
        *,
        timeout: int = 180,
        allowed_axioms: Sequence[str] = (),
        use_cache: bool = True,
        cache_dir: Path | None = None,
    ) -> None:
        """Run ``rocqchk -silent -o`` once across all registered units and release temporary files."""
        try:
            if not self._units:
                raise RuntimeError("rocqchk batch has no registered units")
            check_kernel(
                self.work_dir,
                self._units,
                timeout=timeout,
                allowed_axioms=allowed_axioms,
                use_cache=use_cache,
                cache_dir=cache_dir,
            )
        finally:
            self.close()

    def close(self) -> None:
        """Clean up the temporary batch directory if it was created."""
        if self._finalizer is not None:
            self._finalizer()
            self._finalizer = None
        self._temp_dir = None


def _audit_source(imports: Sequence[str], theorem_refs: Sequence[str]) -> bytes:
    lines = [f"Require Import {' '.join(imports)}."]
    lines.extend(f"Print Assumptions {ref}." for ref in theorem_refs)
    return ("\n".join(lines) + "\n").encode("utf-8")


def verify_gallina_units(
    units: Sequence[tuple[str, bytes]],
    *,
    audit_imports: Sequence[str],
    theorem_refs: Sequence[str],
    module_name: str,
    allowed_axioms: Sequence[str] = (),
    compiler: Sequence[str] | None = None,
    audit_filename: str = "Audit.v",
    prefix: str = "holdfast-rocq-",
    timeout: int = 180,
    use_cache: bool = True,
    replay_workers: int | None = None,
) -> tuple[list[str], int, int]:
    """Compile, audit assumptions and check the kernel. An explicit worker budget permits overlapping checks."""
    active_compiler = [*proofenv.rocq_command(), "-q"] if compiler is None else list(compiler)
    solver_ledger.check_prover_flags(active_compiler)

    def audit(work: Path) -> int:
        report = compile_cached_unit(
            work,
            audit_filename,
            _audit_source(audit_imports, theorem_refs),
            compiler=active_compiler,
            timeout=timeout,
            use_default_cache=use_cache,
        )
        if report.returncode != 0:
            raise subprocess.CalledProcessError(
                report.returncode, report.args, output=report.stdout, stderr=report.stderr,
            )
        compile_ns = time.perf_counter_ns() - t_compile_start
        solver_ledger.audit(report.stdout, len(theorem_refs), module_name, ())
        return compile_ns

    def kernel() -> tuple[list[str], int]:
        t_chk_start = time.perf_counter_ns()
        reported_axioms = check_kernel(
            directory,
            [Path(name).stem for name, _ in units],
            timeout=timeout,
            allowed_axioms=allowed_axioms,
            use_cache=use_cache,
        )
        return reported_axioms, time.perf_counter_ns() - t_chk_start

    with tempfile.TemporaryDirectory(prefix=prefix) as tmp:
        directory = Path(tmp)
        t_compile_start = time.perf_counter_ns()
        materialize_units(directory, units, compiler=active_compiler, use_default_cache=use_cache,
                          max_workers=replay_workers)
        if (replay_workers is not None and use_cache and not cache_disabled()
                and inner_worker_budget(replay_workers) >= 2):
            # Keep audit products out of the [kernel inputs](rocq_cache.py#check_kernel).
            # Join in serial order even if the independent checker reports a failure first.
            with tempfile.TemporaryDirectory(prefix=prefix) as extra, ThreadPoolExecutor(max_workers=1) as pool:
                checked = pool.submit(kernel)
                compile_ns = audit(shutil.copytree(directory, Path(extra) / "audit"))
                reported_axioms, chk_ns = checked.result()
        else:
            compile_ns = audit(directory)
            reported_axioms, chk_ns = kernel()
    return reported_axioms, compile_ns, chk_ns


def measure_law_replay(
    path: Path, source: bytes, module: str, theorems: Sequence[str], *, replay_rocq: bool,
) -> tuple[bool, list[str], float, float]:
    """Time a fresh law and audit kernel check, then a separately primed incremental replay."""
    if not replay_rocq:
        return False, [], 0.0, 0.0

    imports = (path.stem,)
    refs = [f"{module}.{name}" for name in theorems]
    audit = f"Audit{module}"
    compiler = [*proofenv.rocq_command(), "-q"]
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix=f"holdfast-{path.stem}-cold-") as tmp:
        directory = Path(tmp)
        for name, data in ((path.name, source), (f"{audit}.v", _audit_source(imports, refs))):
            result = compile_cached_unit(directory, name, data, compiler=compiler, use_default_cache=False)
            if result.returncode:
                detail = (result.stderr or result.stdout).strip()
                raise RuntimeError(f"cold Rocq compilation of {name} failed: {detail}")
            if name == f"{audit}.v":
                solver_ledger.audit(result.stdout, len(refs), module, ())
        axioms = check_kernel(directory, (path.stem, audit), use_cache=False)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in {module}: {axioms}")
    cold_seconds = round(time.monotonic() - start, 3)

    def incremental() -> list[str]:
        reported, _, _ = verify_gallina_units(
            [(path.name, source)], audit_imports=imports, theorem_refs=refs, module_name=module,
            audit_filename=f"{audit}.v", prefix=f"holdfast-{path.stem}-warm-",
        )
        if reported:
            raise ValueError(f"warm rocqchk reported axioms in {module}: {reported}")
        return reported

    incremental()
    start = time.monotonic()
    warm_axioms = incremental()
    return True, warm_axioms, cold_seconds, round(time.monotonic() - start, 3)


def replay_gallina(
    stem: str,
    gallina: str,
    body: str,
    *,
    expected_reports: int,
    audit_module: str = "",
    entries: tuple[solver_ledger.TrustedObligation, ...] | None = None,
    batch: BatchChecker | None = None,
    separator: str = "\n",
    prefix: str = "holdfast-replay-",
    timeout: int = 180,
) -> None:
    """Compile elaborated ``gallina`` with consumer/audit ``body`` and kernel-check it."""
    active_entries = solver_ledger.ledger(gallina) if entries is None else entries
    if entries is None and active_entries:
        raise AssertionError(f"unexpected solver-trust axioms:\n{gallina}")
    compiler = [*proofenv.rocq_command(), "-q"]
    solver_ledger.check_prover_flags(compiler)
    with contextlib.ExitStack() as stack:
        if batch is None:
            directory = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix=prefix)))
            unit_stem = stem
        else:
            directory = batch.work_dir
            unit_stem = batch.unique_stem(stem)
        target_name = f"{unit_stem}.v"
        source = f"{gallina}{separator}{body}" if body else gallina
        unit_text, used_prelude = use_cached_prelude(source, directory, compiler=compiler)
        replay = compile_cached_unit(
            directory,
            target_name,
            unit_text.encode("utf-8"),
            compiler=compiler,
            timeout=timeout,
        )
        if replay.returncode != 0:
            raise AssertionError(f"rocq c failed:\n{replay.stderr}")
        solver_ledger.audit(replay.stdout, expected_reports, audit_module, active_entries)
        if batch is not None:
            if used_prelude:
                batch.register("HoldFastPrelude")
            batch.register(unit_stem)
        else:
            check_kernel(directory, [_PRELUDE_UNIT, unit_stem] if used_prelude else [unit_stem])
