# SPDX-License-Identifier: Apache-2.0
"""Run the behavioral suite in isolated worker processes.

Cases must restore shared state because workers run multiple cases.
Reports preserve module order. Only independent modules split their
cases across shards. See the [tool guide](../../README.md#commands).
"""

import argparse
import importlib
import json
import math
import multiprocessing
import os
import re
import shutil
import sys
import time
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
from functools import partial
from io import StringIO
from pathlib import Path

from tests.harness import Case, Lane
from toolchain import (
    corpus,
    env,
    hashing,
    proofenv,
    sharding,
    test_cache,
    test_canaries,
    test_selection,
    timings,
)
from toolchain.atomic import publish_report
from toolchain.report import Reporter
from toolchain.sharding import Shard

# Execution lane of the current process.
LANE: Lane = "host" if sys.platform == "win32" else "guest"

TESTS = Path(__file__).resolve().parents[2] / "tests"

# Mark a module safe to shard by case. The worker checks the attribute against
# the parent's _DECLARED source scan.
INDEPENDENT = "INDEPENDENT_CASES"
_DECLARED = re.compile(rf"(?m)^{INDEPENDENT} = True$")
_TIMINGS_FORMAT = "holdfast-test-timings-v1"
_SLOW_GIT_SECONDS = 0.1
type ModuleFilter = str | tuple[str, ...] | None


class ModuleReport(Reporter):
    """Per-module test report, tracking executed case count and elapsed seconds."""

    def __init__(self) -> None:
        super().__init__()
        self.cases = 0
        self.skipped_slow = 0
        self.skipped_lane = 0
        self.seconds = 0.0
        self.worker_seconds = 0.0
        self.failure_messages: list[str] = []
        self.failed_cases: set[str] = set()
        self.captured_lines: list[str] = []
        self.notes: list[str] = []
        self.provenance: test_cache.ModuleProvenance | None = None


def _lanes() -> frozenset[Lane]:
    """Select OS, native toolchain, and live simulator cases by availability."""
    lanes: set[Lane] = {"any", LANE}
    if LANE == "guest":
        if not proofenv.toolchain_findings():
            lanes.add("toolchain")
        if shutil.which("readelf") is not None and not env.target_findings():
            lanes.add("target")
    return frozenset(lanes)


def _module_names(only: ModuleFilter) -> list[str]:
    """Select a sorted union. Every requested substring must match a discovered module."""
    names = sorted(path.stem for path in TESTS.glob("test_*.py"))
    if only is None:
        return names
    filters = (only,) if isinstance(only, str) else only
    if not filters or any(not part.strip() for part in filters):
        raise ValueError("--only requires a nonempty module-name substring")
    selected: set[str] = set()
    for part in dict.fromkeys(filters):
        matches = {name for name in names if part in name}
        if not matches:
            raise ValueError(f"nothing under tools/tests/ matches test_*.py and --only {part!r}")
        selected.update(matches)
    return sorted(selected)


def _load(name: str, split: bool | None = None) -> list[Case] | str:
    """Import a test module in its worker and return validated cases or an error.
    Worker imports support unpicklable closures and isolate patches. When split is set,
    require runtime INDEPENDENT_CASES to agree with the source scan.
    """
    try:
        module = importlib.import_module(f"tests.{name}")
        found: object = module.cases()
    except (Exception, SystemExit) as err:  # importing a test must not exit the runner
        return f"failed to load: {err!r}"
    declared = getattr(module, INDEPENDENT, False) is True
    if split is not None and declared != split:
        return (f"sets {INDEPENDENT} in a form a sharded run does not read; state it as "
                f"'{INDEPENDENT} = True' at the left margin" if declared else
                f"its source reads '{INDEPENDENT} = True', but the module does not set it")
    # Validate the dynamic return value of cases() before running.
    if not isinstance(found, list):
        return f"cases() returned {type(found).__name__}, not a list"
    if not found:
        return "cases() returned an empty list"
    narrowed: list[Case] = []
    for item in found:
        if not isinstance(item, Case):
            return f"cases() returned a member that is not a Case: {item!r}"
        narrowed.append(item)
    return narrowed


_HEAVY_RE = re.compile(
    r"\brocqchk\b|\bcheck_kernel\b|\buse_cached_prelude\b|\bBatchChecker\b"
    r"|\b_replay(?:_|\b)|\bproofenv\.rocq_command\b|\bcheck-grades\b"
    r"|\bbuild-package\b|\brustc\b|\bholdfast_borrow_compare\b|\bPlaygroundServer\b"
    r"|\binspection\.inspect\b|\bmath_inspection\b|\bauthoring_preview\b|\bcompiler_worker\b"
    r"|\bcompare_locked_packages\b|\bassurance_presets\b|\bDiagnosticSession\b"
    r"|\bparser\.cached_build\b|\bverify_in_rocq\b|\brun_repair_scenario\b"
    r"|\bsmt_trial\b|\brelease_closure\b|\bfreehold_handoff\b|\bproof_harness\b"
    r"|\bcopy_service_trial\b|\bopaque_loan_trial\b|\bcheck_arithmetic\b"
    r"|\bccomp\b|\bcompcert\b"
)
_CASE_RE = re.compile(r"\bCase\(")
_SHARED_FINAL_CHECK_RE = re.compile(r"\bfinal_check\s*=")
_EDITOR_RE = re.compile(r"\b(?:lsp|lsp_wire|bsp|DiagnosticSession|PlaygroundServer)\b|holdfast_(?:lsp|bsp)")
_LONG_REPLAY_RE = re.compile(r"\b(?:qualify_release_closure|service\.verify_projection)\(")


def _module_source(name: str) -> str:
    try:
        return (TESTS / f"{name}.py").read_text(encoding="utf-8")
    except OSError, UnicodeDecodeError:
        return ""


def _primary_checkout(root: Path | None) -> Path | None:
    if root is None:
        return None
    try:
        rows = corpus._git(root, "worktree", "list", "--porcelain", "-z")
    except (OSError, RuntimeError, ValueError):
        return None
    if not rows or not rows[0].startswith("worktree "):
        return None
    primary = Path(rows[0].removeprefix("worktree "))
    return primary if primary.is_absolute() and primary.is_dir() else None


def _worker_budget(jobs: int | None, checkout_seconds: float) -> int:
    """Limit contention for editor deadlines on Windows hosts with slow Git launches."""
    if jobs is not None:
        return jobs
    limit = 12
    if sys.platform == "win32":
        limit = 2 if checkout_seconds >= _SLOW_GIT_SECONDS else 8
    return min(limit, max(1, os.process_cpu_count() or 1))


def _timing_hints_path(baseline_root: Path | None, *, slow: bool, require_toolchain: bool) -> Path | None:
    if baseline_root is None:
        return None
    profile = "slow" if slow else "default"
    required = "-required" if require_toolchain else ""
    return baseline_root / "out" / "test-baselines" / f"{sys.platform}-{profile}{required}-timings.json"


def _load_timing_hints(path: Path | None) -> dict[str, float]:
    if path is None or not path.is_file():
        return {}
    try:
        raw = json.loads(path.read_text(encoding="utf-8"), parse_int=float)
    except (OSError, ValueError, RecursionError):
        return {}
    if not isinstance(raw, dict) or raw.get("format") != _TIMINGS_FORMAT:
        return {}
    modules = raw.get("modules")
    if not isinstance(modules, dict):
        return {}
    hints: dict[str, float] = {}
    for name, seconds in modules.items():
        # The scheduler rounds each weight to milliseconds. Ignore any hint that would overflow there.
        if isinstance(name, str) and isinstance(seconds, float) and seconds >= 0 and math.isfinite(seconds * 1000):
            hints[name] = seconds
    return hints


def _save_timing_hints(path: Path | None, modules: dict[str, float]) -> None:
    if path is None:
        return
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        publish_report(path, {"format": _TIMINGS_FORMAT, "modules": modules})
    except OSError:
        return


def _fanout_count(raw: str, total_modules: int, worker_budget: int, *,
                  heavy: bool, hint_seconds: float | None = None) -> int:
    if worker_budget <= 1 or _DECLARED.search(raw) is None or _SHARED_FINAL_CHECK_RE.search(raw) is not None:
        return 1
    case_count = len(_CASE_RE.findall(raw))
    if case_count <= 1:
        return 1
    if total_modules == 1:
        return min(worker_budget, case_count)
    if hint_seconds is not None:
        if total_modules <= 20:
            if hint_seconds < 3.0:
                return 1
            return min(worker_budget, case_count, max(2, math.ceil(hint_seconds / 4.0)))
        min_seconds, target_slice, max_slices = (8.0, 10.0, 3) if sys.platform == "win32" else (6.0, 8.0, 6)
        if hint_seconds < min_seconds:
            return 1
        return min(worker_budget, max_slices, case_count, max(2, math.ceil(hint_seconds / target_slice)))
    if total_modules <= 20 and worker_budget >= 8:
        if len(raw) > 40_000:
            return min(8, worker_budget, max(1, case_count))
        if heavy and len(raw) > 20_000 and case_count >= 4:
            return min(6, worker_budget, max(1, case_count))
    if len(raw) > 80_000 and worker_budget >= 6:
        return min(6, worker_budget, max(1, case_count))
    if len(raw) > 40_000 and worker_budget >= 4:
        return min(4, worker_budget, max(1, case_count))
    if heavy and worker_budget >= 4 and case_count >= 4:
        return min(4, max(2, worker_budget // 3), case_count)
    if heavy and worker_budget >= 4 and case_count >= 2:
        return min(2, case_count)
    return 1


def _run_cases(name: str, cases: list[Case] | str, slow: bool,
               lanes: frozenset[Lane], case_shard: Shard | None = None, *,
               emit: bool = True) -> ModuleReport:
    """Run selected cases, applying the shard stride before slow and lane filters."""
    reporter = ModuleReport()
    if isinstance(cases, str):
        reporter.failure_messages.append(cases)
        if emit:
            reporter.report(name, "module error(s):", [cases])
        else:
            reporter.findings += 1
        return reporter

    listed = len(cases)
    failures: list[str] = []
    final_checks: dict[Callable[[], None], list[str]] = {}
    for case in cases if case_shard is None else case_shard.select_cases(cases):
        if case.slow and not slow:
            reporter.skipped_slow += 1
            continue
        if case.lane not in lanes:
            reporter.skipped_lane += 1
            continue
        reporter.cases += 1
        try:
            note = case.fn()
        except (Exception, SystemExit) as err:  # an unexpected exit is a failed case
            reporter.failed_cases.add(case.name)
            failures.append(f"{case.name}: {err}")
        else:
            if note is not None:
                reporter.notes.append(note)
            if case.final_check is not None:
                final_checks.setdefault(case.final_check, []).append(case.name)
    for check, names in final_checks.items():
        try:
            check()
        except (Exception, SystemExit) as err:
            reporter.failed_cases.update(names)
            failures.append(f"shared check for {', '.join(names)}: {err}")
    reporter.failure_messages.extend(failures)
    if emit:
        reporter.report(name, "failure(s):", failures,
                        success_message=f"{reporter.cases} case(s)"
                        + ("" if case_shard is None else f", this shard's share of {listed}"))
        if reporter.skipped_slow or reporter.skipped_lane:
            reporter.line(f"       skipped: {reporter.skipped_slow} slow case(s), "
                          f"{reporter.skipped_lane} case(s) for unavailable lanes")
    else:
        reporter.findings += len(failures)
    return reporter


def _run_module(name: str, slow: bool, lanes: frozenset[Lane], shard: Shard | None = None,
                splits: frozenset[str] = frozenset(), *,
                worker_shard: Shard | None = None,
                record_provenance: bool = False,
                repo_root: Path | None = None) -> ModuleReport:
    """Run a module (or its case shard for split modules) and retain output on failure."""
    split = name in splits
    started = time.perf_counter()
    output = StringIO()
    holder: test_cache.ProvenanceHolder | None = None
    with redirect_stdout(output), redirect_stderr(output):
        case_shard = worker_shard if worker_shard is not None else (shard if split else None)
        if record_provenance and repo_root is not None:
            with test_cache.record_module_provenance(repo_root) as recorded:
                holder = recorded
                report = _run_cases(
                    name,
                    _load(name, None if shard is None else split),
                    slow,
                    lanes,
                    case_shard,
                    emit=worker_shard is None,
                )
        else:
            report = _run_cases(
                name,
                _load(name, None if shard is None else split),
                slow,
                lanes,
                case_shard,
                emit=worker_shard is None,
            )
    if holder is not None:
        report.provenance = holder.provenance
    if report.findings:
        lines = output.getvalue().splitlines()
        if worker_shard is None:
            report.lines.extend(lines)
        else:
            report.captured_lines.extend(lines)
    report.seconds = time.perf_counter() - started
    report.worker_seconds = report.seconds
    return report


def _run_work_item(
    item: tuple[str, Shard | None],
    *,
    slow: bool,
    lanes: frozenset[Lane],
    shard: Shard | None,
    splits: frozenset[str],
    record_provenance: bool = False,
    repo_root: Path | None = None,
    canaries: test_canaries.Selection | None = None,
    preview: bool = False,
) -> ModuleReport:
    name, worker_shard = item
    if canaries is not None:
        started = time.perf_counter()
        output = StringIO()
        with redirect_stdout(output), redirect_stderr(output):
            cases = _load(name)
            if isinstance(cases, list):
                try:
                    cases = test_canaries.resolve(cases, canaries[name], lanes)
                except ValueError as error:
                    cases = str(error)
            if preview and isinstance(cases, list):
                report = ModuleReport()
                for case in cases:
                    report.line(f"run {name}: {case.name} ({case.lane})")
            else:
                report = _run_cases(name, cases, True, lanes)
        if report.findings:
            report.lines.extend(output.getvalue().splitlines())
        report.seconds = report.worker_seconds = time.perf_counter() - started
        return report
    return _run_module(
        name,
        slow,
        lanes,
        shard,
        splits,
        worker_shard=worker_shard,
        record_provenance=record_provenance,
        repo_root=repo_root,
    )


def _merge_reports(name: str, parts: list[ModuleReport]) -> ModuleReport:
    if len(parts) == 1:
        return parts[0]
    merged = ModuleReport()
    failures: list[str] = []
    seen_failures: set[str] = set()
    provs: list[test_cache.ModuleProvenance] = []
    for part in parts:
        merged.failed_cases.update(part.failed_cases)
        merged.notes.extend(part.notes)
        merged.cases += part.cases
        merged.skipped_slow += part.skipped_slow
        merged.skipped_lane += part.skipped_lane
        if part.provenance is not None:
            provs.append(part.provenance)
        for message in part.failure_messages:
            if message not in seen_failures:
                seen_failures.add(message)
                failures.append(message)
        merged.seconds = max(merged.seconds, part.seconds)
        merged.worker_seconds += part.worker_seconds
    if len(provs) == len(parts):
        merged.provenance = test_cache.merge_provenance(provs)
    merged.report(name, "failure(s):", failures, success_message=f"{merged.cases} case(s)")
    if merged.skipped_slow or merged.skipped_lane:
        merged.line(f"       skipped: {merged.skipped_slow} slow case(s), "
                    f"{merged.skipped_lane} case(s) for unavailable lanes")
    if merged.findings:
        for part in parts:
            merged.lines.extend(part.captured_lines)
    return merged


def run(only: ModuleFilter = None, slow: bool = False, jobs: int | None = None,
        shard: Shard | None = None, record: Path | None = None,
        require_toolchain: bool = False, *, baseline_root: Path | None = None,
        affected: bool = False, preview: bool = False, use_cache: bool = False, canary: bool = False,
        progress: Callable[[str], None] | None = None) -> Reporter:
    """Run the suite and aggregate its verdicts. Optional record gets module counts and durations."""
    if jobs is not None and jobs < 1:
        raise ValueError("jobs must be positive")
    if only is not None and shard is not None:
        raise ValueError("--only cannot be combined with --shard")
    if affected and (baseline_root is None or only is not None or shard is not None):
        raise ValueError("affected selection requires an unfiltered checkout")
    if canary and (affected or baseline_root is None or only is not None or shard is not None or use_cache):
        raise ValueError("canary selection requires an unfiltered checkout without verdict reuse")
    if preview and not (affected or canary):
        raise ValueError("preview requires affected or canary selection")
    if use_cache and affected:
        raise ValueError("verdict cache cannot be combined with --affected")
    reporter = Reporter()
    reporter.line("=== tests ===")

    try:
        names = _module_names(only)
    except ValueError as err:
        reporter.report("tests", "invalid selection:", [str(err)])
        return reporter
    probe_start = time.monotonic()
    primary_root = _primary_checkout(baseline_root) if names else None
    editor_budget = _worker_budget(jobs, time.monotonic() - probe_start if primary_root is not None else 0.0)
    worker_budget = _worker_budget(jobs, 0.0)
    canaries = None
    if canary and baseline_root is not None:
        try:
            canaries = test_canaries.select(baseline_root, LANE, names, primary=primary_root)
        except (OSError, ValueError, RecursionError) as error:
            reporter.report("canaries", "invalid selection:", [str(error)])
            return reporter
        names = list(canaries)
        reporter.line(f"{LANE} canaries: {sum(map(len, canaries.values()))} required case(s), fresh execution")
    splits = frozenset[str]()
    sources: dict[str, str] = {}
    if shard is not None:
        total = len(names)
        try:
            selected = shard.select_modules(names)
        except ValueError as err:
            reporter.report("tests", "invalid partition:", [str(err)])
            return reporter
        # Partition all modules first so enabling case sharding leaves other module assignments stable.
        sources = hashing.probe_many(names, _module_source)
        splits = frozenset(name for name, raw in sources.items() if _DECLARED.search(raw) is not None)
        whole = set(selected) - splits
        reporter.line(f"shard {shard}: {len(whole)} of {total - len(splits)} modules"
                      + (f", and its share of the cases of {len(splits)} more" if splits else "")
                      + "; every shard must pass")
        names = [name for name in names if name in splits or name in whole]
    timing_entries: list[timings.TimingEntry] = []
    executed = cached_cases = cached_modules = skipped_slow = skipped_lane = 0
    verdict_ids: dict[str, str] = {}
    passed: set[str] = set()
    baseline: Path | None = None
    lanes: frozenset[Lane] = frozenset()
    cache_dir: Path | None = None
    cache_ctx: test_cache.ContextSnapshot | None = None
    cached_hits: dict[str, test_cache.CachedVerdict] = {}
    if not names:
        reporter.report("tests", "empty suite:", ["nothing under tools/tests/ matches test_*.py"])
    else:
        # Probe runnable lanes once before spawning workers.
        lanes = _lanes()
        if require_toolchain and "toolchain" not in lanes:
            missing = proofenv.toolchain_findings() if LANE == "guest" else ["Linux or WSL"]
            reporter.report("tests", "required lane unavailable:",
                            [f"native toolchain requires {', '.join(missing)}"])
            return reporter
        if baseline_root is not None and only is None and shard is None and not canary:
            baseline = test_selection.baseline_path(baseline_root, slow=slow, require_toolchain=require_toolchain)
            previous = test_selection.load(baseline) if affected else None
            if not affected or previous is not None:
                if use_cache or affected:
                    cache_dir = test_cache.cache_root(primary_root or baseline_root)
                cache_ctx = test_cache.capture_context(
                    test_selection.observe(baseline_root), lanes, slow=slow, require_toolchain=require_toolchain,
                )
            if affected:
                context = cache_ctx.baseline_key if cache_ctx is not None else None
                verified: dict[str, test_cache.CachedVerdict] = {}
                if (previous is not None and context == previous.context
                        and cache_ctx is not None and cache_dir is not None):
                    verified = test_cache.lookup_many(
                        cache_dir, cache_ctx, names, required=previous.modules, sources=cache_ctx.sources,
                    )
                decisions = test_selection.select(names, context, previous, verified)
                if preview:
                    for decision in decisions:
                        action = "run" if decision.run else "skip"
                        reporter.line(f"{action} {decision.name}: {decision.reason}")
                    return reporter
                names = [decision.name for decision in decisions if decision.run]
                reporter.line(f"affected: {len(names)} of {len(decisions)} modules selected")
                if previous is None or previous.context != context:
                    reporter.line(f"       full suite: {decisions[0].reason}")
                for decision in decisions:
                    if not decision.run:
                        reporter.line(f"       skip {decision.name}: {decision.reason}")
                cache_ctx = None
            elif use_cache and cache_ctx is not None and cache_dir is not None:
                cached_hits = test_cache.lookup_many(cache_dir, cache_ctx, names, sources=cache_ctx.sources)
    run_names = [name for name in names if name not in cached_hits]
    if names:
        timing_hints_path = _timing_hints_path(baseline_root, slow=slow, require_toolchain=require_toolchain)
        primary_hints_path = _timing_hints_path(primary_root, slow=slow, require_toolchain=require_toolchain)
        timing_hints = (
            _load_timing_hints(timing_hints_path) or _load_timing_hints(primary_hints_path)
            if shard is None else {}
        )
        if not timing_hints and isinstance(only, tuple) and len(only) > 1:
            # A complete local run may have useful costs even when the native lane was optional.
            timing_hints = _load_timing_hints(_timing_hints_path(
                TESTS.parents[1], slow=slow, require_toolchain=False,
            ))
        grouped: dict[str, list[ModuleReport]] = {name: [] for name in run_names}
        if run_names:
            if shard is None:
                sources = hashing.probe_many(run_names, _module_source)
            batches: dict[int, list[tuple[int, str, Shard | None]]] = {}
            cold_replays: set[str] = set()
            for name in run_names:
                raw = sources[name]
                # Protect timed editor requests without serializing unrelated Git and proof fixtures.
                limit = worker_budget
                if editor_budget < worker_budget and (not raw or _EDITOR_RE.search(raw) or _EDITOR_RE.search(name)):
                    limit = editor_budget
                work_entries = batches.setdefault(limit, [])
                hint_seconds = timing_hints.get(name)
                # Source size underestimates repeated service proofs and cold release builds.
                if LANE == "guest" and hint_seconds is None and _LONG_REPLAY_RE.search(raw):
                    cold_replays.add(name)
                heavy = hint_seconds is None and _HEAVY_RE.search(raw) is not None
                if hint_seconds is not None:
                    weight = max(1, round(hint_seconds * 1000))
                elif timing_hints:
                    weight = max(10_000, len(raw) // 2) if heavy else max(100, len(raw) // 10)
                else:
                    weight = len(raw) * (6 if heavy else 1)
                fanout = (
                    _fanout_count(raw, len(run_names), limit, heavy=heavy, hint_seconds=hint_seconds)
                    if shard is None and not canary else 1
                )
                if fanout > 1:
                    per_slice = max(1, weight // fanout)
                    work_entries.extend(
                        (per_slice, name, Shard(slice_index, fanout))
                        for slice_index in range(1, fanout + 1)
                    )
                else:
                    work_entries.append((weight, name, None))
            sources.clear()
            if progress is not None:
                counts = " then ".join(str(min(limit, len(entries))) for limit, entries in sorted(batches.items()))
                progress(f"Running {len(run_names)} of {len(names)} test module(s) "
                         f"with {counts} worker(s) ({len(cached_hits)} cached).")
            previous_workers = os.environ.get(hashing.TEST_WORKERS_ENV)
            previous_digest_cache = os.environ.get(hashing.DIGEST_CACHE_ENV)
            digest_cache_path = (
                hashing.persistent_cache_path(primary_root or baseline_root)
                if previous_digest_cache is None and baseline_root is not None
                else None
            )
            if digest_cache_path is not None:
                os.environ[hashing.DIGEST_CACHE_ENV] = str(digest_cache_path)
            hashing.flush_persistent_cache()
            run_item = partial(
                _run_work_item,
                slow=slow,
                lanes=lanes,
                shard=shard,
                splits=splits,
                record_provenance=cache_ctx is not None,
                repo_root=cache_ctx.root if cache_ctx is not None else None,
                canaries=canaries,
                preview=preview,
            )
            try:
                for limit, entries in sorted(batches.items()):
                    workers = min(limit, len(entries))
                    os.environ[hashing.TEST_WORKERS_ENV] = str(workers)
                    # Stable sort and ordered map preserve each module's equal-weight slice order.
                    entries.sort(key=lambda entry: (entry[1] not in cold_replays, -entry[0]))
                    items = [(name, split) for _, name, split in entries]
                    with ProcessPoolExecutor(max_workers=workers,
                                             mp_context=multiprocessing.get_context("spawn")) as pool:
                        for (name, _), part in zip(items, pool.map(run_item, items), strict=True):
                            grouped[name].append(part)
            finally:
                if previous_workers is None:
                    os.environ.pop(hashing.TEST_WORKERS_ENV, None)
                else:
                    os.environ[hashing.TEST_WORKERS_ENV] = previous_workers
                if digest_cache_path is not None:
                    os.environ.pop(hashing.DIGEST_CACHE_ENV, None)
        else:
            sources.clear()
        measured_modules: dict[str, float] = {}
        failures: set[test_canaries.Failure] = set()
        to_store: dict[str, tuple[int, int, int, float, test_cache.ModuleProvenance]] = {}
        for name in names:
            if name in cached_hits:
                cached_verdict = cached_hits[name]
                reporter.line(f"ok {name}: {cached_verdict.cases} case(s) (cached)")
                if cached_verdict.skipped_slow or cached_verdict.skipped_lane:
                    reporter.line(f"       skipped: {cached_verdict.skipped_slow} slow case(s), "
                                  f"{cached_verdict.skipped_lane} case(s) for unavailable lanes")
                cached_cases += cached_verdict.cases
                cached_modules += 1
                skipped_slow += cached_verdict.skipped_slow
                skipped_lane += cached_verdict.skipped_lane
                measured_modules[name] = round(cached_verdict.worker_seconds, 3)
                timing_entries.append({
                    "kind": "module",
                    "name": name,
                    "cases": cached_verdict.cases,
                    "skipped_slow": cached_verdict.skipped_slow,
                    "skipped_lane": cached_verdict.skipped_lane,
                    "share": str(shard) if name in splits else None,
                    "cached": True,
                    "seconds": 0.0,
                })
                if cached_verdict.cases and not cached_verdict.skipped_lane:
                    passed.add(name)
                    verdict_ids[name] = cached_verdict.entry_digest
                continue
            part = _merge_reports(name, grouped[name])
            failures.update((name, case) for case in part.failed_cases)
            if part.cases and not part.findings and not part.skipped_lane:
                passed.add(name)
            if (
                not part.findings
                and part.provenance is not None
                and not part.provenance.uncacheable_reasons
            ):
                to_store[name] = (
                    part.cases,
                    part.skipped_slow,
                    part.skipped_lane,
                    part.worker_seconds,
                    part.provenance,
                )
            reporter.lines.extend(part.lines)
            for note in dict.fromkeys(part.notes):
                reporter.line(f"       {note}")
            reporter.findings += part.findings
            executed += part.cases
            skipped_slow += part.skipped_slow
            skipped_lane += part.skipped_lane
            measured_modules[name] = round(part.worker_seconds, 3)
            timing_entries.append({"kind": "module", "name": name, "cases": part.cases,
                          "skipped_slow": part.skipped_slow,
                          "skipped_lane": part.skipped_lane,
                          "share": str(shard) if name in splits else None,
                          "seconds": round(part.seconds, 3)})
        if cache_ctx is not None and to_store and baseline_root is not None:
            if test_cache.capture_context(
                test_selection.observe(baseline_root), lanes, slow=slow, require_toolchain=require_toolchain,
            ) == cache_ctx:
                try:
                    verdict_ids.update(test_cache.store_many(cache_dir, cache_ctx, to_store, sources=cache_ctx.sources))
                except OSError as error:
                    reporter.line(f"       test verdicts and affected-test baseline not saved: {error}")
                    baseline = None
            else:
                reporter.line("       test verdicts and affected-test baseline not saved: tracked inputs changed during run")
                baseline = None
        hashing.flush_persistent_cache()
        if canaries is not None:
            if preview:
                return reporter
            required = sum(map(len, canaries.values()))
            if not required or executed != required or skipped_lane or skipped_slow:
                reporter.report("canaries", "incomplete execution:", [f"ran {executed} of {required} required cases"])
        elif not affected and only is None and shard is None and baseline_root is not None and failures:
            history = test_canaries.history(baseline_root, LANE)
            try:
                test_canaries.remember(history, failures)
                reporter.line(f"       retained {len(failures)} failed case(s) for test --canary in {history}")
            except (OSError, ValueError, RecursionError) as error:
                reporter.line(f"       failed cases could not be retained in {history}: {error}")
        if not affected and not canary and not reporter.findings and only is None and shard is None:
            _save_timing_hints(timing_hints_path, measured_modules)
            if primary_hints_path is not None and primary_hints_path != timing_hints_path:
                _save_timing_hints(primary_hints_path, measured_modules)
    timings.write(record, timing_entries)
    if not affected and not reporter.findings and baseline_root is not None and baseline is not None:
        # Recheck after verdict publication and timing outputs, including changes since the cache check.
        if cache_ctx is None or cache_ctx.baseline_key is None or test_cache.capture_context(
            test_selection.observe(baseline_root), lanes, slow=slow, require_toolchain=require_toolchain,
        ) != cache_ctx:
            reporter.line("       affected-test baseline not saved: tracked inputs changed or could not be bound")
        else:
            try:
                eligible = {name: digest for name, digest in verdict_ids.items() if name in passed}
                test_selection.save(baseline, test_selection.Snapshot(cache_ctx.baseline_key, eligible))
            except OSError as error:
                reporter.line(f"       affected-test baseline not saved: {error}")
    if cached_modules:
        reporter.line(f"{executed} case(s) run; {cached_cases} case(s) cached across {cached_modules} module(s); "
                      f"{skipped_slow} slow case(s) skipped; {skipped_lane} case(s) skipped for unavailable lanes.")
    else:
        reporter.line(f"{executed} case(s) run; {skipped_slow} slow case(s) skipped; "
                      f"{skipped_lane} case(s) skipped for unavailable lanes.")

    if reporter.findings:
        reporter.line(f"{reporter.findings} finding(s).")
    else:
        reporter.line("the tools behave as their tests hold them to.")
    return reporter


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(suggest_on_error=True, description="Run the tools' own behavioral tests.")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--only", action="append", metavar="SUBSTRING",
                           help="run modules matching any supplied substring once, fresh (repeatable)")
    selection.add_argument("--shard", type=sharding.parse, metavar="INDEX/TOTAL",
                           help="run a disjoint partition of the discovered modules, and "
                                "this shard's share of the cases of each module declaring "
                                "INDEPENDENT_CASES = True")
    selection.add_argument("--affected", action="store_true",
                           help="run modules affected since the last complete passing local run")
    selection.add_argument("--canary", action="store_true",
                           help="run pinned regression cases and all local full-suite failures fresh")
    parser.add_argument("--list", dest="preview", action="store_true",
                        help="show --affected or --canary selection without running tests")
    parser.add_argument("--slow", action="store_true",
                        help="include the cases marked slow")
    parser.add_argument("--require-toolchain", action="store_true",
                        help="fail unless the native toolchain lane is available")
    parser.add_argument("--no-cache", action="store_true",
                        help="run every selected module fresh without reusing cached passing verdicts")
    parser.add_argument("--jobs", type=int,
                        help="workers (up to 12 on Linux, 8 on Windows, 2 for editor tests with slow Git)")
    args = parser.parse_args(argv)
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.only is not None and any(not part.strip() for part in args.only):
        parser.error("--only requires a nonempty module-name substring")
    if args.preview and not (args.affected or args.canary):
        parser.error("--list requires --affected or --canary")

    report = run(only=None if args.only is None else tuple(args.only), slow=args.slow, jobs=args.jobs, shard=args.shard,
                 record=None if args.preview else timings.take_output_path(), require_toolchain=args.require_toolchain,
                 baseline_root=corpus.find_root() if args.only is None and args.shard is None else None,
                 affected=args.affected, preview=args.preview, canary=args.canary,
                 progress=partial(print, file=sys.stderr, flush=True) if args.only is None and args.shard is None else None,
                 use_cache=not args.no_cache and args.only is None and args.shard is None
                 and not args.affected and not args.canary)
    print("\n".join(report.lines))
    return 1 if report.findings else 0
