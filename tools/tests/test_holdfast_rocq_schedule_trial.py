# SPDX-License-Identifier: Apache-2.0
"""Compare support compilation policies on the same [proof trial](../../docs/extensions/unified-source-contract.md#compiler-latency-and-storage-trials)."""

import statistics
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable, Mapping
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import rocq_cache
from toolchain.hashing import file_sha256, sha256_bytes

# Independent local import inventory, in serial topological order.
_IMPORTS = {
    "handler_async_laws": (),
    "handler_scope": ("handler_async_laws",),
    "handler_request": ("handler_async_laws", "handler_scope"),
    "handler_reactions": ("handler_request",),
    "handler_storage": ("handler_request", "handler_reactions"),
    "handler_rounds": ("handler_async_laws", "handler_scope"),
    "handler_progress": ("handler_async_laws",),
    "bounded_pool": (),
}


def _static(order: tuple[str, ...], _sources: Mapping[str, bytes],
            dependencies: Mapping[str, tuple[str, ...]], materialize: Callable[[str], None], workers: int) -> None:
    """Assign every nth job to a fixed worker before compilation starts."""
    done = {name: threading.Event() for name in order}
    failures: dict[str, Exception] = {}
    finished: set[str] = set()
    lock = threading.Lock()

    def partition(jobs: tuple[str, ...]) -> None:
        for name in jobs:
            try:
                for dep in dependencies[name]:
                    ensure(done[dep].wait(600), f"missing predecessor {dep}")
                with lock:
                    if not finished.issuperset(dependencies[name]):
                        continue
                materialize(name)
                with lock:
                    finished.add(name)
            except Exception as exc:
                with lock:
                    failures[name] = exc
            finally:
                done[name].set()

    with ThreadPoolExecutor(max_workers=workers) as pool:
        for result in [pool.submit(partition, order[i::workers]) for i in range(workers)]:
            result.result()
    for name in order:
        if name in failures:
            raise failures[name]


def _recorder(trace: dict[str, tuple[int, int]]) -> rocq_cache.CompileFn:
    lock = threading.Lock()

    def compile_one(compiler: list[str], stage: Path, name: str) -> subprocess.CompletedProcess[str]:
        start = time.perf_counter_ns()
        result = rocq_cache._default_compile(compiler, stage, name)
        with lock:
            ensure(name not in trace, f"repeated compile {name}")
            trace[name] = start, time.perf_counter_ns()
        return result

    return compile_one


def _edit(root: Path, units: list[tuple[str, bytes]], baseline: dict[str, str],
          edited_baseline: dict[str, str]) -> str:
    # The helper still costs five. The proof of the bound must survive.
    dest = root / "edit"
    dest.mkdir()
    trace: dict[str, tuple[int, int]] = {}
    edited = [(name, src.replace(b"ParkHelper => 5", b"ParkHelper => 2 + 3")) for name, src in units]
    start = time.perf_counter_ns()
    rocq_cache.materialize_units(dest, edited, cache_dir=root / "cache", compile_fn=_recorder(trace))
    elapsed = (time.perf_counter_ns() - start) / 1e6
    ensure(list(trace) == ["handler_reactions.v", "handler_storage.v"], f"wrong invalidation {trace}")
    objects = {name: file_sha256(dest / f"{name}.vo") for name in _IMPORTS}
    ensure(objects["handler_reactions"] != baseline["handler_reactions"], "unchanged compiled definition")
    if not edited_baseline:
        ensure(not rocq_cache.check_kernel(dest, tuple(_IMPORTS), use_cache=False), "edited closure gained assumptions")
        edited_baseline.update(objects)
    ensure(objects == edited_baseline, "changed incremental output across schedules")
    # A valid provider rename must invalidate the old consumer proof.
    renamed = [(name, src.replace(b"every_cut", b"all_cuts") if name == "handler_reactions.v" else src)
               for name, src in units]
    trace.clear()
    with raises(RuntimeError) as stale:
        rocq_cache.materialize_units(dest, renamed, cache_dir=root / "cache", compile_fn=_recorder(trace))
    ensure("handler_storage.v failed" in str(stale.exception) and "every_cut" in str(stale.exception),
           f"lost stale proof: {stale.exception}")
    ensure(list(trace) == ["handler_reactions.v", "handler_storage.v"], f"wrong stale rebuild {trace}")
    ensure({name: file_sha256(dest / f"{name}.vo") for name in _IMPORTS} == objects, "published renamed provider")
    # Both independent files fail. The earlier refusal must win and the old
    # consumer and all earlier output must survive untouched.
    broken = [(name, src + b"\nLemma bad : False. Proof. reflexivity. Qed.\n"
               if name in ("handler_reactions.v", "bounded_pool.v") else src) for name, src in units]
    trace.clear()
    with raises(RuntimeError) as failure:
        rocq_cache.materialize_units(dest, broken, cache_dir=root / "cache", compile_fn=_recorder(trace))
    ensure("handler_reactions.v failed" in str(failure.exception), f"wrong refusal {failure.exception}")
    ensure("handler_storage.v" not in trace, "failed prerequisite reached its consumer")
    ensure({name: file_sha256(dest / f"{name}.vo") for name in _IMPORTS} == objects, "published stale closure")
    return f"edited 2 units in {elapsed:.1f} ms"


def _compare() -> str:
    units = [(f"{name}.v", (TOOLS / "rocq" / f"{name}.v").read_bytes()) for name in _IMPORTS]
    expected = {name: sha256_bytes(src) for name, src in units}
    baseline: dict[str, str] | None = None
    edited_baseline: dict[str, str] = {}
    notes = []
    ready = rocq_cache._schedule_units
    uncached = rocq_cache.cache_disabled()
    for label, workers, schedule in (("serial", 1, ready), ("static", 2, _static), ("ready", 2, ready)):
        if uncached and workers > 1:
            continue
        with (tempfile.TemporaryDirectory(prefix="holdfast-schedule-") as tmp,
              patch.object(rocq_cache, "inner_worker_budget", return_value=workers),
              patch.object(rocq_cache, "_schedule_units", schedule)):
            root = Path(tmp)
            cache = root / "cache"
            trace: dict[str, tuple[int, int]] = {}
            compile_one = _recorder(trace)
            warm = []
            for i in range(1 if uncached else 21):
                dest = root / str(i)
                dest.mkdir()
                start = time.perf_counter_ns()
                hashes = rocq_cache.materialize_units(dest, units, cache_dir=cache, compile_fn=compile_one)
                elapsed = (time.perf_counter_ns() - start) / 1e6
                ensure(list(hashes.items()) == list(expected.items()), f"{label}: changed serial output order")
                objects = {name: file_sha256(dest / f"{name}.vo") for name in _IMPORTS}
                if baseline is None:
                    ensure(not rocq_cache.check_kernel(dest, tuple(_IMPORTS), use_cache=False), "unexpected assumptions")
                    baseline = objects
                ensure(objects == baseline, f"{label}: changed objects {[k for k in objects if objects[k] != baseline[k]]}")
                if i:
                    warm.append(elapsed)
                    continue
                ensure(set(trace) == set(expected), f"missing jobs {trace}")
                for name, parents in _IMPORTS.items():
                    begin, _ = trace[f"{name}.v"]
                    for parent in parents:
                        ensure(trace[f"{parent}.v"][1] <= begin, f"early consumer {name} of {parent}")
                peak = max(sum(lo <= t < hi for lo, hi in trace.values()) for t, _ in trace.values())
                ensure(1 <= peak <= workers, f"unbounded workers {peak}")
                retained = sum(path.stat().st_size for path in dest.glob("*.vo"))
                notes.append(f"{label} cold {elapsed:.1f} ms, peak {peak}, objects {retained} B")
            if warm and baseline is not None:
                notes.append(f"warm median {statistics.median(warm):.2f} ms, p95 {sorted(warm)[18]:.2f} ms")
                notes.append(_edit(root, units, baseline, edited_baseline))
    return " | ".join(notes)


def cases() -> list[Case]:
    return [Case("serial, static and ready support builds agree on eight real units", _compare,
                 slow=True, lane="toolchain")]
