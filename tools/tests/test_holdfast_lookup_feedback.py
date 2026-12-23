# SPDX-License-Identifier: Apache-2.0
"""Freeze the lookup mutations, case inventory, sampling and late-reply controls."""

from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import lookup_feedback as trial
from toolchain.hashing import sha256_bytes


def _edits() -> None:
    workspace = TOOLS.parent / "examples/math-packages"
    edits = trial._edits(workspace)
    ensure(set(edits) == {trial.CALLER, trial.SEARCH, trial.SORT}, "incorrect lookup mutation inventory")
    before = (workspace / trial.CALLER).read_bytes()
    after = edits[trial.CALLER]
    ensure(before.split(b"public usize Locate")[0] == after.split(b"public usize Locate")[0]
           and after.count(b"when i <= j < keys.Length") == 3, "caller edit removed unrelated requirements")
    before = (workspace / trial.SEARCH).read_bytes()
    ensure(before.count(b"keys[i] < key") == edits[trial.SEARCH].count(b"keys[i] < key") + 1,
           "provider edit missed its strict prefix")
    changed = edits[trial.SORT]
    ensure(changed.count(b"CompareAdjacent(ref keys, ref payloads, 1usize);") == 2, "sort order unchanged")
    baseline: trial.Object = {"caller_sha256": sha256_bytes((workspace / trial.CALLER).read_bytes()),
                              "outcomes": {trial.PROOF: {"lock_sha256": sha256_bytes(b"baseline"),
                                                        "endpoint": "source-verified"}}}
    for path, change in edits.items():
        result = trial._late(workspace, b"baseline", baseline, path, change)
        ensure(result["dropped"] == 1 and result["status"] == "stale-withdrawn"
               and result["baseline_closure"] != result["edited_closure"], "stale reply escaped")
        with raises(ValueError):
            trial._late(workspace, b"baseline", baseline, path, (workspace / path).read_bytes())


def _statistics() -> None:
    rows: list[trial.Object] = [
        {"mode": "selected", "elapsed_ns": elapsed + 17, "phase_ns": {"checking": elapsed, "lock": 17}}
        for elapsed in (2_400_000_000, 21, 22, 20, 35)
    ]
    timings = trial._statistics(rows, "selected", proof=False)
    summary = cast("trial.Object", timings["diagnostic_ns"])
    ensure(timings["exceeds_two_seconds"] is True and timings["largest_phase_on_p95"] == "checking"
           and summary["p95"] == summary["max"] == 2_400_000_017 and summary["median"] == 39,
           "nearest-rank statistics lost an outlier")
    with raises(ValueError):
        trial._statistics(rows[:-1], "selected", proof=False)
    with raises(ValueError):
        trial._statistics(rows, "fresh", proof=False)
    with raises(ValueError):
        trial._outcomes(trial._Trace(phases=[trial.PROOF]), b"baseline", True)
    proof_runs: list[trial.Object] = [
        {"mode": "fresh", "elapsed_ns": elapsed + 17, "phase_ns": {"kernel": elapsed},
         "kernel_compile_and_check_ns": (elapsed - 1, 1)}
        for elapsed in (99, 35, 40, 42, 20, 38)
    ]
    proof = trial._statistics(proof_runs, "fresh", proof=True)
    ensure(proof["cold_proof_ns"] == 99 and cast("trial.Object", proof["warm_compile_ns"])["median"] == 37,
           "cold and warm timings mixed")


def _comparison() -> None:
    caller: trial.Object = {"lock_sha256": "after", "outcomes": {trial.PROOF: {"goal": "sorted", "line": 71}}}
    baseline: trial.Object = {"lock_sha256": "before", "outcomes": {
        trial.PROOF: {"checked_claims": 118, "gallina_sha256": {"provider.v": "before"}},
    }}
    trial._compare(trial.CALLER, baseline, caller, caller)
    for altered in ({"goal": "sorted", "line": 72}, {"goal": "different", "line": 71}, {"status": "verified"}):
        with raises(ValueError):
            trial._compare(trial.CALLER, baseline, caller, {**caller, "outcomes": {trial.PROOF: altered}})
    unchanged: trial.Object = {**baseline, "lock_sha256": "after"}
    with raises(ValueError):
        trial._compare(trial.SORT, baseline, unchanged, unchanged)


def cases() -> list[Case]:
    return [
        Case("lookup feedback freezes edits and retires baseline successes", _edits),
        Case("lookup feedback refuses missing samples and skipped cases", _statistics),
        Case("lookup feedback rejects changed diagnostics and stale replays", _comparison),
    ]
