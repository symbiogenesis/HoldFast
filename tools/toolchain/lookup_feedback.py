# SPDX-License-Identifier: Apache-2.0
"""Run the [locked lookup rehearsal](../../docs/assurance/workflow-contract.md#locked-lookup-feedback-rehearsal)."""

import json
import os
import platform
import shutil
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Generator
from contextlib import contextmanager
from dataclasses import asdict, dataclass, field
from datetime import UTC, datetime
from pathlib import Path
from statistics import median
from time import perf_counter_ns
from typing import cast
from unittest.mock import patch

import starter
from toolchain import (
    clause_diagnostics,
    corpus,
    diagnostic_session,
    elaborate,
    package_cases,
    package_selection,
    packages,
    parser,
    proofenv,
    rocq_cache,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_holes import FailedClause, clause_observer
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import json_digest

type Object = dict[str, object]
CALLER = "examples/math-packages/settings/Lookup.hf"
SORT = "stdlib/sequences/byte-sequences/PairedSort.hf"
SEARCH = "stdlib/sequences/byte-sequences/Search.hf"
NATIVE = "duplicate-and-miss"
PROOF = "lookup-proof"
CASES = (NATIVE, PROOF)
LOCK = "examples/settings.lock.json"
MANIFEST = "lookup.cases.toml"
EXPECTED_STDOUT = "First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.\n"


def _require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def other_network(source: bytes) -> bytes:
    """Exchange the three-row comparison order, retaining the two-row path."""
    first = b"        CompareAdjacent(ref keys, ref payloads, 0usize);\n"
    last = first.replace(b"0usize", b"1usize")
    prefix, middle, suffix = source.split(first)
    _require(middle.endswith(last) and middle.count(b"            return true;") == 1,
             "the reviewed three-comparison network changed")
    two_rows = middle.removesuffix(last).replace(
        b"            return true;", b"    " + first + b"            return true;",
    )
    return prefix + two_rows + last + first + last + suffix


def _edits(workspace: Path) -> dict[str, bytes]:
    head, locate = (workspace / CALLER).read_bytes().split(b"public usize Locate(")
    sortedness = b"    requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])\n"
    search = (workspace / SEARCH).read_bytes()
    prefix = b"    ensures (forall (usize i) when 0usize <= i < result => keys[i] < key)\n"
    _require(locate.count(sortedness) == search.count(prefix) == 1, "missing or ambiguous lookup edit")
    return {CALLER: head + b"public usize Locate(" + locate.replace(sortedness, b""),
            SORT: other_network((workspace / SORT).read_bytes()), SEARCH: search.replace(prefix, b"")}


def _stage(root: Path, folder: Path) -> None:
    for package in starter.LESSON_PACKAGES:
        (folder / package).mkdir(parents=True)
        for source in (root / package).iterdir():
            if source.is_file():
                shutil.copyfile(source, folder / package / source.name)
    for name in starter.LESSON_FILES:
        if name != LOCK:
            shutil.copyfile(root / name, folder / name)
    starter.create_workspace_roots(folder)


def _usage() -> tuple[float, int, int]:
    if sys.platform != "linux":
        raise ValueError("the lookup rehearsal runs in the native guest")
    import resource

    parent, child = (resource.getrusage(who) for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    return (parent.ru_utime + parent.ru_stime + child.ru_utime + child.ru_stime,
            parent.ru_maxrss, child.ru_maxrss)


@dataclass
class _Trace:
    """Observe real producer calls and charge nested work once in this single-process rehearsal."""

    phase: str = "dispatch"
    tick: int = field(default_factory=perf_counter_ns)
    times: Counter[str] = field(default_factory=Counter)
    decisions: list[Object] = field(default_factory=list)
    outcomes: dict[str, Object] = field(default_factory=dict)
    calls: Counter[str] = field(default_factory=Counter)
    phases: list[str] = field(default_factory=list)
    replay: tuple[int, int] | None = None
    resources: Object = field(default_factory=dict)
    case: str = ""

    def switch(self, phase: str) -> None:
        now = perf_counter_ns()
        self.times[self.phase] += now - self.tick
        self.tick = now
        self.phase = phase

    def measure[**P, R](self, phase: str, function: Callable[P, R]) -> Callable[P, R]:
        def measured(*args: P.args, **kwargs: P.kwargs) -> R:
            previous = self.phase
            self.switch(phase)
            self.calls[phase] += 1
            cpu = _usage()[0] if phase == "kernel" else 0.0
            try:
                result = function(*args, **kwargs)
                if phase == "selection":
                    self.decisions = cast("tuple[object, object, list[Object], Object]", result)[2]
                elif phase == "kernel":
                    _, compile_ns, check_ns = cast("tuple[object, int, int]", result)
                    self.replay = compile_ns, check_ns
                    spent, rss, child_rss = _usage()
                    self.resources = {"cpu_ns": round((spent - cpu) * 1e9), "process_peak_kib": rss,
                                      "child_peak_kib": child_rss}
                return result
            finally:
                self.switch(previous)
        return measured

    @contextmanager
    def observe(self) -> Generator[None]:
        run_case = package_cases._run_case

        def run(root: Path, compiled: parser.Build, case: package_cases.Case, *,
                prepared: package_cases.CheckedCase | None = None) -> Object:
            self.case = case.name
            self.phases.append(case.name)
            self.switch("native" if case.name == NATIVE else "proof")
            result = run_case(root, compiled, case, prepared=prepared)
            self.outcomes[case.name] = result
            self.switch("dispatch")
            return result

        checked = package_cases.CheckedCase
        with (
            patch.object(package_selection, "_select", self.measure("selection", package_selection._select)),
            patch.object(package_selection, "_profile", self.measure("profile", package_selection._profile)),
            patch.object(package_cases, "_run_case", run),
            patch.object(checked, "check", staticmethod(self.measure("checking", checked.check))),
            patch.object(elaborate._Elaborator, "_prove_proposition",
                         self.measure("proof_search", elaborate._Elaborator._prove_proposition)),
            patch.object(rocq_cache, "verify_gallina_units", self.measure("kernel", rocq_cache.verify_gallina_units)),
        ):
            yield


def _diagnostic(error: ValueError, edit: str, source: bytes, search: bytes, clauses: list[FailedClause]) -> Object:
    chain: list[BaseException] = []
    cause: BaseException | None = error
    while cause is not None:
        chain.append(cause)
        cause = cause.__cause__
    located = next((item for item in chain if isinstance(item, HoldFastError) and item.source_module is not None), None)
    if (located is None or located.source_module != "Settings.Lookup" or located.kind != "type"
            or located.source_bytes != source or not clauses or clauses[0].error not in chain):
        raise ValueError(f"unexpected lookup refusal: {error}, observed roles {[item.role for item in clauses]}") from error
    finding = clause_diagnostics.diagnose_clause(clauses[0], max_models=0, smt=False)
    requirement = clause_diagnostics.provider_requirement(clauses[0])
    if edit == CALLER:
        _require(requirement is not None and requirement.module == "Sequences.Search"
                 and requirement.source_sha256 == sha256_bytes(search)
                 and requirement.statement == "requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])"
                 and requirement.span[0] == search.index(requirement.statement.encode()),
                 f"expected the first sortedness requirement in the locked search provider, got {requirement}")
    else:
        _require(requirement is None, "postcondition attributed to a provider requirement")
    line = source.splitlines()[located.line - 1].strip()
    owner, role, statement = {
        CALLER: (b"Locate", "precondition", b"return Search.LowerBound(in keys, query);"),
        SEARCH: (b"FirstMatch", "postcondition", b"ensures (forall (usize i) when 0usize <= i < result => keys[i] < query)"),
    }[edit]
    goal = ("int_le_u8(Span_Read(u8, keys, i), Span_Read(u8, keys, j))" if edit == CALLER
            else "int_lt_u8(Span_Read(u8, keys, i), query)")
    prefix = b"\n".join(source.splitlines()[:located.line - 1])
    _require(prefix.rsplit(b"public usize ", 1)[-1].startswith(owner + b"(") and line == statement
             and finding.role == role and goal in finding.goal and finding.status == "Unproved",
             f"wrong lookup obligation at {located.line}: {line!r}, {finding}")
    return {"module": located.source_module, "source_sha256": sha256_bytes(source), "line": located.line,
            "column": located.column, "statement": line.decode(), "role": role, "status": finding.status,
            "provider_requirement": asdict(requirement) if requirement is not None else None,
            "explanation": clause_diagnostics.explain_package(located, clauses),
            "goal": finding.goal, "hypotheses": finding.hypotheses, "message": located.message}


def _outcomes(trace: _Trace, lock: bytes, success: bool) -> Object:
    _require(tuple(trace.phases) == CASES, f"missing or reordered cases: {trace.phases}")
    native = trace.outcomes[NATIVE]
    observations = cast("Object", native["observations"])
    _require(observations["stdout"] == EXPECTED_STDOUT and set(cast("Object", observations["optimizations"])) == {"-O0", "-O2"},
             "native results differ from the frozen duplicate and gap cases")
    proof = trace.outcomes[PROOF]
    if success:
        _require(trace.replay is not None and proof["endpoint"] == "source-verified" and proof["kernel_assumptions"] == []
                 and proof["lock_sha256"] == sha256_bytes(lock) and cast("int", proof["checked_claims"]) > 0,
                 "missing checked caller replay or new assumptions")
    else:
        _require(trace.replay is None and proof.get("status") == "Unproved", "failed caller gained a verdict")
    return {NATIVE: {"stdout": observations["stdout"], "source_sha256": native["source_sha256"],
                     "harness_sha256": native["harness_sha256"], "optimizations": observations["optimizations"]},
            PROOF: proof}


def _expected(edit: str) -> list[Object]:
    changed = sorted((edit, LOCK))
    reason = (f"changed component inputs: {', '.join(changed)}" if edit == SORT
              else "no usable declaration graph, recheck whole component")
    return [{"name": NATIVE, "changes": [edit] if edit == SEARCH else [], "rerun": True,
             "reason": "untracked preprocessor inputs, rerun native case"},
            {"name": PROOF, "changes": changed, "rerun": True, "reason": reason}]


def _sample(root: Path, workspace: Path, baseline: Path, *, mode: str, edit: str = "", change: bytes = b"") -> Object:
    lock, manifest = workspace / LOCK, workspace / MANIFEST
    trace = _Trace()
    observed: list[FailedClause] = []
    with trace.observe(), clause_observer.set(observed):
        if edit:
            (workspace / edit).write_bytes(change)
        start = perf_counter_ns()
        cpu, _, _ = _usage()
        utc = datetime.now(UTC).isoformat()
        trace.tick = start
        if edit:
            trace.switch("lock")
            packages.lock_package(root, workspace, "settings", "v1", lock)
        trace.switch("dispatch")
        raw = lock.read_bytes()
        try:
            if mode == "baseline":
                package_selection.run(root, manifest, save_baseline=baseline)
            elif mode == "selected":
                package_selection.run(root, manifest, affected=baseline)
            else:
                package_cases.run_manifest(root, manifest)
        except ValueError as error:
            if edit not in (CALLER, SEARCH) or trace.case != PROOF:
                raise
            trace.switch("diagnostic")
            trace.outcomes[PROOF] = _diagnostic(error, edit, (workspace / CALLER).read_bytes(),
                                                (workspace / SEARCH).read_bytes(), observed)
            packages.recheck_locked_inputs(root, workspace, lock, raw)
        trace.switch("done")
        finish = trace.tick
        spent, rss, child_rss = _usage()
    outcomes = _outcomes(trace, raw, edit in ("", SORT))
    caller = file_sha256(workspace / CALLER)
    reference = sha256_bytes(change) if edit == CALLER else file_sha256(root / CALLER)
    _require(caller == reference and sum(trace.times.values()) == finish - start, "caller or phase accounting drift")
    return {"mode": mode, "start_utc": utc, "end_utc": datetime.now(UTC).isoformat(), "elapsed_ns": finish - start,
            "cpu_ns": round((spent - cpu) * 1e9), "process_peak_kib": rss, "child_peak_kib": child_rss,
            "phase_ns": dict(trace.times), "calls": dict(trace.calls), "kernel_compile_and_check_ns": trace.replay,
            "kernel_resources": trace.resources, "caller_sha256": caller, "lock_sha256": sha256_bytes(raw), "outcomes": outcomes,
            "ran": trace.phases, "selection": [{key: row[key] for key in ("name", "reason", "rerun", "changes")}
                                               for row in trace.decisions]}


def _late(workspace: Path, lock: bytes, baseline: Object, edit: str, change: bytes) -> Object:
    session = diagnostic_session.DiagnosticSession()
    inputs = {source.relative_to(workspace).as_posix(): source.read_bytes()
              for package in starter.LESSON_PACKAGES
              for source in (workspace / package).iterdir() if source.is_file()}
    inputs[packages.WORKSPACE_MANIFEST] = (workspace / packages.WORKSPACE_MANIFEST).read_bytes()
    session.update_document(inputs[CALLER], dependencies={**inputs, LOCK: lock})
    evidence = cast("Object", cast("Object", baseline["outcomes"])[PROOF])
    _require(evidence["lock_sha256"] == sha256_bytes(lock) and evidence["endpoint"] == "source-verified"
             and baseline["caller_sha256"] == sha256_bytes(inputs[CALLER]), "baseline reply has different inputs")
    goal = diagnostic_session.GoalRecord(PROOF, "obligation", 1, 1, (0, len(inputs[CALLER])),
                                         f"Settings.Lookup replay {json_digest(evidence)}", (), "discharged",
                                         session.generation, session.closure_sha256)
    success = diagnostic_session.SessionResult(session.generation, "discharged", session.closure_sha256, (goal,), (), ())
    _require(session.submit_worker_result(success), "current reply refused")
    inputs[edit] = change
    session.update_document(inputs[CALLER], dependencies={**inputs, LOCK: lock})
    _require(not session.submit_worker_result(success) and session.status == "stale-withdrawn"
             and session.dropped_stale_replies == 1 and session.goals[0].status == "stale-withdrawn",
             "late proof revived a withdrawn verdict")
    return {"baseline_proof_sha256": json_digest(evidence), "baseline_closure": success.closure_sha256,
            "edited_closure": session.closure_sha256, "status": session.status, "dropped": session.dropped_stale_replies}


def _compare(path: str, baseline: Object, left: Object, right: Object) -> None:
    _require(left["outcomes"] == right["outcomes"] and left["lock_sha256"] == right["lock_sha256"],
             f"selected and fresh results disagree for {path}")
    _require(left["lock_sha256"] != baseline["lock_sha256"], "edit did not renew the lock")
    if path == SORT:
        before = cast("Object", cast("Object", baseline["outcomes"])[PROOF])
        after = cast("Object", cast("Object", left["outcomes"])[PROOF])
        _require(before["gallina_sha256"] != after["gallina_sha256"]
                 and before["checked_claims"] == after["checked_claims"],
                 "edited sort did not refresh the replay or changed its claim count")


def _summary(values: list[int]) -> Object:
    _require(len(values) == 5 and min(values) >= 0, "expected five uninterrupted nonnegative samples")
    return {"raw": values, "median": median(values), "p95": sorted(values)[(95 * len(values) - 1) // 100],
            "max": max(values)}


def _statistics(samples: list[Object], mode: str, *, proof: bool) -> Object:
    rows = [row for row in samples if row["mode"] == mode]
    summary: Object = {}
    if proof:
        cold = rows.pop(0)
        summary["cold_proof_ns"] = cast("Object", cold["phase_ns"])["kernel"]
        summary["cold_batch_ns"] = cold["elapsed_ns"]
        timings = [cast("tuple[int, int]", row["kernel_compile_and_check_ns"]) for row in rows]
        summary["warm_compile_ns"] = _summary([compile_ns for compile_ns, _ in timings])
        summary["warm_rocqchk_ns"] = _summary([check_ns for _, check_ns in timings])
    phases = [cast("dict[str, int]", row["phase_ns"]) for row in rows]
    summary["phase_ns"] = {name: _summary([row.get(name, 0) for row in phases])
                           for name in sorted({key for row in phases for key in row})}
    intervals = [cast("int", row["elapsed_ns"]) for row in rows]
    summary["warm_batch_ns" if proof else "diagnostic_ns"] = _summary(intervals)
    if not proof:
        slowest = phases[intervals.index(max(intervals))]
        largest = max(slowest, key=slowest.__getitem__)
        summary.update(exceeds_two_seconds=max(intervals) > 2_000_000_000,
                       largest_phase_on_p95=largest, largest_phase_ns=slowest[largest])
    return summary


def run(root: Path, *, smoke: bool = False) -> Object:
    with tempfile.TemporaryDirectory(prefix="holdfast-lookup-") as tmp:
        workspace, clean = Path(tmp) / "selected", Path(tmp) / "clean"
        baseline, lock = Path(tmp) / "baseline.json", workspace / LOCK
        _stage(root, workspace)
        packages.lock_package(root, workspace, "settings", "v1", lock)
        raw = lock.read_bytes()
        initial = _sample(root, workspace, baseline, mode="baseline")
        edits = _edits(workspace)
        trials: dict[str, Object] = {}
        for path, change in edits.items():
            expected = _expected(path)
            source = workspace / path
            original = source.read_bytes()
            stale = _late(workspace, raw, initial, path, change)
            source.write_bytes(change)
            try:
                packages.recheck_locked_inputs(root, workspace, lock, raw)
            except ValueError as error:
                _require("stale package lock" in str(error), f"wrong original lock refusal: {error}")
                stale["original_lock_refusal"] = str(error)
            else:
                raise ValueError("original lock accepted the edited bytes")
            source.write_bytes(original)
            samples: list[Object] = []
            for index in range(1 if smoke else 7 if path == SORT else 5):
                pair = []
                for mode in (("selected", "fresh") if index % 2 == 0 else ("fresh", "selected")):
                    if mode == "fresh":
                        target = clean / str(len(trials)) / str(index)
                        _stage(root, target)
                        (target / LOCK).write_bytes(raw)
                    else:
                        target = workspace
                    sample = _sample(root, target, baseline, mode=mode, edit=path, change=change)
                    if mode == "selected":
                        _require(sample["selection"] == expected, f"unexpected reruns for {path}: {sample['selection']}")
                    pair.append(sample)
                    source.write_bytes(original)
                    lock.write_bytes(raw)
                _compare(path, initial, pair[0], pair[1])
                if path != SORT or index != 1:
                    samples.extend(pair)
            trials[path] = {"stale": stale, "samples": samples, "expected": expected, "before": sha256_bytes(original),
                            "after": sha256_bytes(change),
                            "statistics": {} if smoke else {
                                mode: _statistics(samples, mode, proof=path == SORT) for mode in ("selected", "fresh")
                            }}
        recovery = Path(tmp) / "offline"
        _stage(root, recovery)
        (recovery / LOCK).write_bytes(raw)
        restored = _sample(root, recovery, baseline, mode="recovery")
        _require(restored["outcomes"] == initial["outcomes"], "offline recovery differs from baseline")
        return {"schema": 1, "scope": "locked-lookup-development", "status": "smoke" if smoke else "sampled",
                "revision": corpus.git_revision(root), "instrument": file_sha256(Path(__file__)),
                "host": platform.platform(), "cpu_count": os.process_cpu_count(), "rocq": proofenv.ROCQ_VERSION,
                "profile": json.loads(baseline.read_bytes())["snapshot"]["profile"],
                "clock": "perf_counter_ns", "workers": 1, "cache": "live Rocq compile and rocqchk, OS caches uncontrolled",
                "contract_sha256": file_sha256(root / "docs/assurance/workflow-contract.md"),
                "agent_attempts": "unknown", "human_review": "unknown", "installed_first_hour": "n/a",
                "baseline": initial, "edits": trials, "recovery": restored}
