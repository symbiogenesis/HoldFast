# SPDX-License-Identifier: Apache-2.0
"""Content-addressed Rocq `.vo` support cache and batched kernel checking."""

import contextlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
import weakref
from collections.abc import Callable, Mapping, Sequence
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from pathlib import Path

from filelock import FileLock

from toolchain import elaborate_types, proofenv, solver_ledger
from toolchain.hashing import file_sha256, sha256_bytes

type CompileFn = Callable[[list[str], Path, str], subprocess.CompletedProcess[str]]

_PRELUDE_UNIT = "HoldFastPrelude"
_PRELUDE_REQUIRES = "From Corelib Require Init.Datatypes Init.Nat Init.Logic Init.Specif Init.Peano.\n"
_PRELUDE_IMPORTS = (
    "Export HoldFastPrelude.\n"
    "Import Init.Datatypes Init.Nat Init.Logic Init.Specif Init.Peano.\n"
)

def support_cache_root() -> Path | None:
    """Return the persistent native Rocq `.vo` cache root, or `None` if unavailable."""
    cache = proofenv.build_root() / "rocq-support-cache"
    kind = proofenv.filesystem(cache)
    if not kind or kind in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS:
        return None
    return cache


def compiler_sha256(compiler: Sequence[str]) -> str | None:
    """Return a stat-memoized SHA-256 hex digest for ``compiler[0]``."""
    executable = shutil.which(compiler[0])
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


def _compile_all(
    compiler: list[str],
    directory: Path,
    sources: dict[str, bytes],
    compile_fn: CompileFn,
) -> None:
    for name, source in sources.items():
        (directory / name).write_bytes(source)
        compiled = compile_fn(compiler, directory, name)
        if compiled.returncode:
            detail = (compiled.stderr or compiled.stdout).strip()
            raise RuntimeError(f"Rocq compilation of {name} failed: {detail}")


def _cache_hit(
    entry: Path,
    key: str,
    names: Sequence[str],
    hashes: dict[str, str],
) -> bool:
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
    if not isinstance(vo_digests, dict):
        return False
    expected_vo = {f"{Path(name).stem}.vo" for name in names}
    if set(vo_digests) != expected_vo:
        return False
    try:
        for name in names:
            source_file = entry / name
            vo_name = f"{Path(name).stem}.vo"
            vo_file = entry / vo_name
            if not source_file.is_file() or not vo_file.is_file():
                return False
            if file_sha256(source_file) != hashes[name]:
                return False
            if file_sha256(vo_file) != vo_digests[vo_name]:
                return False
    except OSError:
        return False
    return True


def _copy_artifacts(source_dir: Path, target_dir: Path, names: Sequence[str]) -> None:
    for name in names:
        stem = Path(name).stem
        for artifact in (name, f"{stem}.vo", f"{stem}.vos", f"{stem}.glob"):
            src = source_dir / artifact
            if not src.is_file():
                continue
            with tempfile.NamedTemporaryFile(
                dir=target_dir, prefix=f".{artifact}.", delete=False,
            ) as tmp:
                tmp_path = Path(tmp.name)
            try:
                shutil.copyfile(src, tmp_path)
                tmp_path.replace(target_dir / artifact)
            except BaseException:
                tmp_path.unlink(missing_ok=True)
                raise


_REQUIRE_RE = re.compile(
    r"\b(?:From\s+\S+\s+)?Require\s+(?:(?:Import|Export)\s+)?([^.;]+)\."
)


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
        text = solver_ledger.strip_rocq_comments(
            sources[name].decode("utf-8", errors="replace"), strip_strings=True,
        )
        seen_local: list[str] = []
        seen_ext: list[tuple[str, str]] = []
        seen_tokens: set[str] = set()
        for match in _REQUIRE_RE.finditer(text):
            for tok in match.group(1).split():
                if tok in seen_tokens:
                    continue
                seen_tokens.add(tok)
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


def _materialize_legacy_tuple(
    directory: Path,
    names: list[str],
    sources: dict[str, bytes],
    hashes: dict[str, str],
    active_compiler: list[str],
    active_compile: CompileFn,
    active_cache: Path,
    active_digest: str,
) -> None:
    identity = json.dumps(
        {
            "compiler_sha256": active_digest,
            "compiler_args": active_compiler[1:],
            "files": [[name, hashes[name]] for name in names],
        },
        separators=(",", ":"),
    )
    key = sha256_bytes(identity.encode("utf-8"))
    entry = active_cache / key
    try:
        if _cache_hit(entry, key, names, hashes):
            _copy_artifacts(entry, directory, names)
            return
    except OSError:
        pass
    with FileLock(active_cache / f"{key}.lock", timeout=600):
        if not _cache_hit(entry, key, names, hashes):
            shutil.rmtree(entry, ignore_errors=True)
            stage = Path(tempfile.mkdtemp(prefix=f"stage-{key}-", dir=active_cache))
            try:
                _compile_all(active_compiler, stage, sources, active_compile)
                vo_digests = {
                    f"{Path(name).stem}.vo": file_sha256(stage / f"{Path(name).stem}.vo")
                    for name in names
                }
                (stage / "receipt.json").write_text(
                    json.dumps({"key": key, "vo_sha256": vo_digests}, sort_keys=True),
                    encoding="utf-8",
                    newline="\n",
                )
                stage.replace(entry)
            except BaseException:
                shutil.rmtree(stage, ignore_errors=True)
                raise
        _copy_artifacts(entry, directory, names)


def _compile_unit(compiler: list[str], stage: Path, name: str, compile_fn: CompileFn) -> None:
    compiled = compile_fn(compiler, stage, name)
    if compiled.returncode:
        detail = (compiled.stderr or compiled.stdout).strip()
        raise RuntimeError(f"Rocq compilation of {name} failed: {detail}")


def _materialize_unit(
    name: str,
    unit_key: str,
    source: bytes,
    source_hash: str,
    transitive_deps: tuple[str, ...],
    unit_entries: dict[str, Path],
    ext_vo_deps: list[tuple[str, str]],
    source_directory: Path,
    target_directory: Path,
    active_compiler: list[str],
    active_compile: CompileFn,
    active_cache: Path,
) -> None:
    entry = unit_entries[name]
    try:
        if _cache_hit(entry, unit_key, [name], {name: source_hash}):
            _copy_artifacts(entry, target_directory, [name])
            return
    except OSError:
        pass
    with FileLock(active_cache / f"{unit_key}.lock", timeout=600):
        if not _cache_hit(entry, unit_key, [name], {name: source_hash}):
            shutil.rmtree(entry, ignore_errors=True)
            stage = Path(tempfile.mkdtemp(prefix=f"stage-{unit_key}-", dir=active_cache))
            try:
                for dep in transitive_deps:
                    _copy_artifacts(unit_entries[dep], stage, [dep])
                for ext_vo, _ in ext_vo_deps:
                    src_vo = source_directory / ext_vo
                    if src_vo.is_file():
                        shutil.copyfile(src_vo, stage / ext_vo)
                (stage / name).write_bytes(source)
                _compile_unit(active_compiler, stage, name, active_compile)
                vo_name = f"{Path(name).stem}.vo"
                vo_digests = {vo_name: file_sha256(stage / vo_name)}
                (stage / "receipt.json").write_text(
                    json.dumps({"key": unit_key, "vo_sha256": vo_digests}, sort_keys=True),
                    encoding="utf-8",
                    newline="\n",
                )
                stage.replace(entry)
            except BaseException:
                shutil.rmtree(stage, ignore_errors=True)
                raise
        _copy_artifacts(entry, target_directory, [name])


def materialize_units(
    directory: Path,
    units: Sequence[tuple[str, bytes]],
    *,
    compiler: Sequence[str] | None = None,
    cache_dir: Path | None = None,
    compiler_digest: str | None = None,
    compile_fn: CompileFn | None = None,
    use_default_cache: bool = True,
) -> dict[str, str]:
    """Compile or materialize cached `.v`/`.vo` artifacts into ``directory`` and return source SHA-256 hashes."""
    if not units:
        return {}
    names = [name for name, _ in units]
    sources = dict(units)
    hashes = {name: sha256_bytes(source) for name, source in units}
    active_compiler = list(compiler) if compiler is not None else [*proofenv.rocq_command(), "-q"]
    solver_ledger.check_prover_flags(active_compiler)
    active_compile = compile_fn if compile_fn is not None else _default_compile
    active_cache = cache_dir if cache_dir is not None else (support_cache_root() if use_default_cache else None)
    active_digest = (
        compiler_digest
        if compiler_digest is not None
        else (compiler_sha256(active_compiler) if active_cache is not None and use_default_cache else None)
    )
    if active_cache is None or active_digest is None:
        _compile_all(active_compiler, directory, sources, active_compile)
        return hashes
    active_cache.mkdir(parents=True, exist_ok=True)
    # Preserve single-entry tuple caching when a caller injects a custom compile_fn (e.g. mocked tests).
    if compile_fn is not None:
        _materialize_legacy_tuple(
            directory, names, sources, hashes, active_compiler, active_compile, active_cache, active_digest,
        )
        return hashes

    local_deps, ext_deps = _local_dependencies(names, sources, directory)
    unit_keys: dict[str, str] = {}
    unit_entries: dict[str, Path] = {}
    transitive: dict[str, tuple[str, ...]] = {}
    in_degree: dict[str, int] = {}
    dependents: dict[str, list[str]] = {name: [] for name in names}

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
        in_degree[name] = len(local_deps[name])
        for dep in local_deps[name]:
            dependents[dep].append(name)

    if len(names) == 1:
        only = names[0]
        _materialize_unit(
            only, unit_keys[only], sources[only], hashes[only], transitive[only],
            unit_entries, ext_deps[only], directory, directory, active_compiler, active_compile, active_cache,
        )
        return hashes

    max_workers = min(os.process_cpu_count() or 1, len(names))
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        pending: dict[Future[None], str] = {}
        for name in names:
            if in_degree[name] == 0:
                fut = pool.submit(
                    _materialize_unit,
                    name, unit_keys[name], sources[name], hashes[name], transitive[name],
                    unit_entries, ext_deps[name], directory, directory, active_compiler, active_compile, active_cache,
                )
                pending[fut] = name
        while pending:
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for fut in done:
                finished = pending.pop(fut)
                fut.result()
                for child in dependents[finished]:
                    in_degree[child] -= 1
                    if in_degree[child] == 0:
                        cfut = pool.submit(
                            _materialize_unit,
                            child, unit_keys[child], sources[child], hashes[child], transitive[child],
                            unit_entries, ext_deps[child], directory, directory,
                            active_compiler, active_compile, active_cache,
                        )
                        pending[cfut] = child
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


def use_cached_prelude(
    gallina: str,
    directory: Path,
    *,
    compiler: Sequence[str] | None = None,
) -> tuple[str, bool]:
    """Replace an inline ``_PRELUDE`` in ``gallina`` with a cached ``HoldFastPrelude.vo`` import."""
    prelude = elaborate_types._PRELUDE
    idx = gallina.find(prelude)
    if idx == -1:
        return gallina, False
    mod_pos = gallina.rfind("\nModule ", 0, idx)
    if mod_pos != -1:
        insert_at = mod_pos + 1
    elif gallina.startswith("Module "):
        insert_at = 0
    else:
        return gallina, False
    materialize_prelude(directory, compiler=compiler)
    prefix = (
        gallina[:insert_at]
        + f"Require Import {_PRELUDE_UNIT}.\n"
        + _PRELUDE_REQUIRES
        + gallina[insert_at:idx]
    )
    suffix = gallina[idx + len(prelude):]
    return f"{prefix}{_PRELUDE_IMPORTS}{suffix}", True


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


def _stage_readonly_vo(source_dir: Path, stage_dir: Path) -> None:
    """Copy compiled ``.vo`` artifacts into an isolated read-only staging directory."""
    created_dirs: list[Path] = []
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


def check_kernel(
    directory: Path,
    units: Sequence[str],
    *,
    timeout: int = 600,
    allowed_axioms: Sequence[str] = (),
    isolate: bool = True,
) -> list[str]:
    """Run ``rocqchk -silent -o`` in a scrubbed, isolated directory and audit its context summary."""
    if not units:
        raise ValueError("rocqchk requires at least one unit")
    cmd = [*proofenv.rocqchk_command(), "-silent", "-o", *units]
    solver_ledger.check_prover_flags(cmd)
    env = scrubbed_checker_env()
    if isolate:
        stage_dir = Path(tempfile.mkdtemp(prefix="holdfast-rocqchk-iso-"))
        try:
            _stage_readonly_vo(directory, stage_dir)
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
        (self.work_dir / f"{actual_stem}.v").write_text(unit_text, encoding="utf-8", newline="\n")
        compiled = subprocess.run(
            [*active_compiler, f"{actual_stem}.v"],
            cwd=self.work_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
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
            )
        finally:
            self.close()

    def close(self) -> None:
        """Clean up the temporary batch directory if it was created."""
        if self._finalizer is not None:
            self._finalizer()
            self._finalizer = None
        self._temp_dir = None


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
) -> tuple[list[str], int, int]:
    """Materialize ``units``, run a ``Print Assumptions`` audit, and verify via ``rocqchk``."""
    active_compiler = [*proofenv.rocq_command(), "-q"] if compiler is None else list(compiler)
    solver_ledger.check_prover_flags(active_compiler)
    audit_lines = [f"Require Import {' '.join(audit_imports)}."]
    audit_lines.extend(f"Print Assumptions {ref}." for ref in theorem_refs)
    with tempfile.TemporaryDirectory(prefix=prefix) as tmp:
        directory = Path(tmp)
        t_compile_start = time.perf_counter_ns()
        materialize_units(directory, units, compiler=active_compiler)
        (directory / audit_filename).write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        report = subprocess.run(
            [*active_compiler, audit_filename],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=timeout,
        )
        compile_ns = time.perf_counter_ns() - t_compile_start
        solver_ledger.audit(report.stdout, len(theorem_refs), module_name, ())
        t_chk_start = time.perf_counter_ns()
        reported_axioms = check_kernel(
            directory,
            [Path(name).stem for name, _ in units],
            timeout=timeout,
            allowed_axioms=allowed_axioms,
        )
        chk_ns = time.perf_counter_ns() - t_chk_start
    return reported_axioms, compile_ns, chk_ns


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
        target = directory / f"{unit_stem}.v"
        source = f"{gallina}{separator}{body}" if body else gallina
        unit_text, used_prelude = use_cached_prelude(source, directory, compiler=compiler)
        target.write_text(unit_text, encoding="utf-8")
        replay = subprocess.run(
            [*compiler, target.name],
            cwd=directory,
            capture_output=True,
            check=False,
            text=True,
            encoding="utf-8",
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
