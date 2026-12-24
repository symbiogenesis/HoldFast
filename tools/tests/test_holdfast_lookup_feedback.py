# SPDX-License-Identifier: Apache-2.0
"""Freeze the lookup mutations, case inventory, sampling and late-reply controls."""

import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_graded_client import _parser_command
from toolchain import lookup_feedback as trial
from toolchain import packages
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


def _stable_loop_proofs() -> None:
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        trial._stage(TOOLS.parent, folder)
        workspace, lock = folder / "math-packages", folder / trial.LOCK
        packages.lock_package(TOOLS.parent, workspace, "settings", "v1", lock)
        # The two seeds reverse the iteration order of the local names lo and hi.
        program = (
            "import sys; from pathlib import Path; from toolchain import packages; "
            "packages.build_package(Path.cwd().parent, *map(Path, sys.argv[1:]), linked_proofs=True)"
        )
        bundles = []
        for seed in ("1", "2"):
            output = folder / f"{seed}.json"
            subprocess.run([sys.executable, "-B", "-c", program, str(workspace), str(lock), str(output)],
                           cwd=TOOLS, env={**os.environ, "PYTHONHASHSEED": seed}, check=True, timeout=120)
            bundles.append(output.read_bytes())
        ensure(bundles[0] == bundles[1], "lookup proof bytes depend on Python hash randomization")


def _explain() -> None:
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        trial._stage(TOOLS.parent, folder)
        workspace = folder / "math-packages"
        edits = trial._edits(workspace)
        caller, provider = workspace / trial.CALLER, workspace / trial.SEARCH
        client, search = caller.read_bytes(), provider.read_bytes()
        lock, output = folder / "edited.lock.json", folder / "bundle.json"
        output.write_bytes(b"previous build")
        build = ["build-package", str(workspace), str(lock), "--output", str(output)]

        def refusal() -> str:
            packages.lock_package(TOOLS.parent, workspace, "settings", "v1", lock)
            frozen = lock.read_bytes()
            status, stdout, error = _parser_command([*build, "--explain"])
            ensure(status == 1 and not stdout and output.read_bytes() == b"previous build"
                   and lock.read_bytes() == frozen, f"explanation published an output or changed the lock: {error}")
            return error

        caller.write_bytes(edits[trial.CALLER])
        error = refusal()
        order = "requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])"
        ensure("Settings.Lookup:71:12  return Search.LowerBound(in keys, query);" in error
               and "Unproved precondition" in error and f"Sequences.Search:9:5  {order}" in error, error)
        status, _, plain = _parser_command(build)
        ensure(status == 1 and error.startswith(plain) and order not in plain, plain)

        # The same clause occurs on two declarations. Only the resolved one moves.
        provider.write_bytes(search.replace(b"    requires keys.CanRead", b"    // order\n    requires keys.CanRead", 1))
        status, _, stale = _parser_command([*build, "--explain"])
        ensure(status == 1 and "stale package lock" in stale and order not in stale, stale)
        moved = refusal()
        ensure(f"Sequences.Search:10:5  {order}" in moved and "Sequences.Search:9:5" not in moved, moved)

        caller.write_bytes(client)
        provider.write_bytes(edits[trial.SEARCH])
        missing = refusal()
        ensure("Settings.Lookup:29:" in missing and "keys[i] < query" in missing
               and "Unproved postcondition" in missing and order not in missing, missing)

        provider.write_bytes(search.replace(b"LowerBound", b"NewCut"))
        renamed = refusal()
        ensure("Search.LowerBound" in renamed and "Unproved" not in renamed and order not in renamed, renamed)


def cases() -> list[Case]:
    return [
        Case("lookup feedback freezes edits and retires baseline successes", _edits),
        Case("lookup feedback refuses missing samples and skipped cases", _statistics),
        Case("lookup feedback rejects changed diagnostics and stale replays", _comparison),
        Case("lookup proof bytes survive a new hash seed", _stable_loop_proofs, lane="toolchain"),
        Case("explain the locked lookup call and its provider obligation", _explain, lane="toolchain"),
    ]
