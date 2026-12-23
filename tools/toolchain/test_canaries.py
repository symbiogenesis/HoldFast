# SPDX-License-Identifier: Apache-2.0
"""Exact cases for [quick regression checks](../README.md#regression-canaries)."""

import json
from collections import Counter
from pathlib import Path

from filelock import FileLock

from tests.harness import Case, Lane
from toolchain.atomic import publish_report

type Selection = dict[str, frozenset[str]]
type Failure = tuple[str, str]

# Keep portable cases independent of the native tools. A guest must also
# execute the native entries, even on a machine missing a prerequisite.
PORTABLE: tuple[Failure, ...] = (
    ("test_holdfast_freehold_handoff", "Q25ar packet core live coverage binding"),
    ("test_holdfast_packet_clight_sites", "Typed packet sites match unique labels and the exact instruction registers"),
    ("test_holdfast_packet_clight_reject", "Clight packet rejections bind operation effects, kernel controls and audited assumptions"),
    ("test_holdfast_packet_clight_coverage", "Clight packet operation laws cover the exact observed fragment"),
    ("test_holdfast_packet_clight_coverage", "Clight packet cross-unit coverage fails closed on missing, stale and promoted laws"),
    ("test_holdfast_packet_source_core", "Q25at theorem erasure preserves contract statements across renumbering"),
    ("test_holdfast_native_stage0_opt", "NativeStage0Opt distinguishes literal zero folds from lost traps"),
    ("test_holdfast_incremental", "incremental-transitive-static-and-divisor-reads"),
    ("test_holdfast_import_reads", "miss-added-to-imported-namespace"),
    ("test_holdfast_import_reads", "aggregate-output-budget-preserves-refusal-location"),
    ("test_holdfast_minicic_arithmetic", "changed map arithmetic invalidates a dependent claim"),
    ("test_holdfast_minicic_arithmetic", "shadow catches corrupted memos, arithmetic and leaking declines"),
    ("test_holdfast_elaboration_trace", "shadow isolates speculative unification and checks rollback"),
)
NATIVE: tuple[Failure, ...] = (
    ("test_holdfast_value_order", "save a value before a later call modifies its storage"),
    ("test_holdfast_packet_erasure", "inline proofs erase from the compiled packet"),
    ("test_holdfast_finite_maps", "stale maps, changed bounds and invalid client assertions"),
    ("test_holdfast_native_stage0_opt", "NativeStage0Opt rejects a wrong Python fold through Rocq"),
    ("test_holdfast_package_selection", "affected package baseline and stale-input controls"),
    ("test_holdfast_proof_probe", "MCP probes exact proof occurrences without accepting open goals"),
    ("test_holdfast_proof_probe", "Snapshot branches match reordered cold probes without rechecking the prefix"),
    ("test_holdfast_proof_probe", "Cold and forked probes refuse nested self-references like full declarations"),
    ("test_holdfast_import_reads", "diagnostic-session-rechecks-edited-provider-in-kernel"),
)


def history(root: Path, lane: Lane) -> Path:
    return root / "out" / "test-canaries" / f"{lane}-v1.json"


def _read(path: Path) -> set[Failure]:
    try:
        data = path.read_bytes()
    except FileNotFoundError:
        return set()
    rows = json.loads(data.decode("utf-8"))
    if not isinstance(rows, list) or not rows:
        raise ValueError(f"invalid regression history in {path}")
    result: set[Failure] = set()
    for row in rows:
        if (not isinstance(row, list) or len(row) != 2
                or not all(isinstance(value, str) and value.strip() for value in row)):
            raise ValueError(f"invalid regression case in {path}")
        result.add((row[0], row[1]))
    if len(result) != len(rows):
        raise ValueError(f"duplicate regression case in {path}")
    return result


def remember(path: Path, failures: set[Failure]) -> None:
    """Accumulate case identities, never executable paths, logs or failure text."""
    if failures:
        path.parent.mkdir(parents=True, exist_ok=True)
        with FileLock(path.with_suffix(".lock"), timeout=5):
            publish_report(path, sorted(_read(path) | failures))


def select(root: Path, lane: Lane, discovered: list[str], *, primary: Path | None = None) -> Selection:
    seeds = PORTABLE + (NATIVE if lane == "guest" else ())
    if not seeds or len(set(seeds)) != len(seeds):
        raise ValueError("empty or duplicate regression canaries")
    selected: dict[str, set[str]] = {}
    population = set(seeds) | _read(history(root, lane))
    if primary is not None and primary != root:
        population.update(_read(history(primary, lane)))
    for name, case in sorted(population):
        if name not in discovered:
            raise ValueError(f"missing canary module {name!r}")
        selected.setdefault(name, set()).add(case)
    return {name: frozenset(cases) for name, cases in selected.items()}


def resolve(cases: list[Case], expected: frozenset[str], lanes: frozenset[Lane]) -> list[Case]:
    """Resolve in original case order. Never report success on partial coverage."""
    found = [case for case in cases if case.name in expected]
    counts = Counter(case.name for case in found)
    for label in sorted(expected):
        if counts[label] != 1:
            raise ValueError(f"expected exactly one canary {label!r}, found {counts[label]}")
    for case in found:
        if case.lane not in lanes:
            raise ValueError(f"canary {case.name!r} requires unavailable lane {case.lane}")
    return found
