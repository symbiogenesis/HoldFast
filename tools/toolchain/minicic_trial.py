# SPDX-License-Identifier: Apache-2.0
"""Work and coverage checks for the [locked map replay](../../docs/tooling/map-replay.md)."""

import os
import platform
import tracemalloc
from dataclasses import asdict, dataclass
from pathlib import Path
from time import perf_counter_ns

from toolchain import minicic_checker as checker
from toolchain.hashing import file_sha256, sha256_bytes


@dataclass(frozen=True)
class Budget:
    previous_reductions: int
    max_reductions: int
    max_comparisons: int


@dataclass(frozen=True)
class Baseline:
    accepted: str
    rejected: str
    declarations: str
    accepted_steps: Budget
    rejected_steps: Budget


# Exact closures and ordered declarations before instrumenting the checker.
_BASELINES = {
    "v1": Baseline(
        "c497325ad2b19a29f4204ee066088ebfc7dc6f027de69dc1e6017246baa040d6",
        "12f4598679bc04361cb618b041491257158f1ce9f271ade89c1b535b05225817",
        "87f284769f3517dfcc1f75365bb9152dacd9be53670f6ce5fc2ea259149d6a44",
        Budget(12288, 8346, 507), Budget(12681, 8551, 513),
    ),
    "v2": Baseline(
        "9a9a888d277c0791234b3f20818be1187e6006eb920b40b3ed0b93230bde1b88",
        "7842564909c79bf9282ffc5ad3a815b25a867e45b1a5c9aae4dae5ac4ba6052b",
        "f112af26329e6858cc7a6cb9a37d05641b0d137007f741fd1221e6e0158f2982",
        Budget(14679, 9663, 568), Budget(15210, 9934, 574),
    ),
}
_DEPTH = b"Inductive deep : Type := intro (f : "
_PROBES = {
    "at_budget": (_DEPTH + b"Prop -> " * 255 + b"deep) : deep.", "accepted", ""),
    "over_budget": (_DEPTH + b"Prop -> " * 256 + b"deep) : deep.", "exhausted", "positivity fuel exhausted"),
    "assumption": (b"Axiom missing : Prop.", "unsupported", "minimal CIC profile forbids unledgered assumption"),
    "truncated": (b"Definition t : Type := Prop. (*", "rejected", "unterminated comment"),
    "trailing": (b"Definition t : Type := Prop. Definition t : Type := Prop.", "rejected", "duplicate declaration"),
    "positivity": (b"Inductive bad : Type := mk (f : bad -> Prop) : bad.", "rejected",
                   "inductive 'Probe.bad' fails strict positivity"),
    "guard": (b"Inductive n : Type := z : n. Fixpoint loop (x : n) : n := loop x.",
              "rejected", "recursive call arg 0 does not apply to a strict structural subterm"),
}


def controls() -> dict[str, object]:
    """Keep unsupported and exhausted distinct even if every implementation agrees."""
    results: dict[str, object] = {}
    for name, (data, status, reason) in _PROBES.items():
        units = {"Probe": data}
        expected = checker.check_gallina_package("Probe", units, reference=True)
        if expected.status != status or (reason and not expected.error.startswith(f"Probe: {reason}")):
            raise ValueError(f"wrong reference outcome for {name}: {expected}")
        if expected.accepted and expected.checked_declarations != ("Inductive:Probe.deep",):
            raise ValueError("missing declaration at the positivity budget")
        for mode in ("serial", "shadow", "parallel"):
            actual = checker.check_gallina_package("Probe", units, shadow=mode == "shadow",
                                                   jobs=2 if mode == "parallel" else 1)
            if actual != expected:
                raise ValueError(f"{mode} changed {name}: {actual}")
        results[name] = {"sha256": sha256_bytes(data), "status": status, "diagnostic": expected.error}
    return {
        "probes": results, "instrument_sha256": file_sha256(Path(__file__)),
        "platform": platform.platform(), "cpu_count": os.process_cpu_count(), "python": platform.python_version(),
        "baseline_revision": "ef99b87b05d9f97e445d574d83d6ada0c40604ef",
        "memo_limit": checker.MAX_MEMO_ENTRIES, "conversion_fuel": checker.MAX_CONV_FUEL,
    }


def _summary(samples: list[int]) -> dict[str, object]:
    if len(samples) != 6 or min(samples) < 0:
        raise ValueError("expected one initial and five warm timings")
    cold, *warm = samples
    ordered = sorted(warm)
    return {"first_ns": cold, "warm_ns": warm, "median_ns": ordered[2], "p95_ns": ordered[4], "max_ns": ordered[-1]}


def _pair(root: str, units: dict[str, bytes], expected: checker.MiniCicVerdict) -> dict[str, object]:
    """Measure fresh single-process checks, excluding separate allocation tracing."""
    if tracemalloc.is_tracing():
        raise ValueError("MiniCIC measurements require allocation tracing to be off at entry")
    samples: dict[str, list[int]] = {"reference": [], "optimized": []}
    results = {"optimized": expected}
    report: dict[str, object] = {}

    def run(mode: str) -> int:
        started = perf_counter_ns()
        answer = checker.check_gallina_package(root, units, reference=mode == "reference")
        duration = perf_counter_ns() - started
        if answer != expected:
            raise ValueError(f"{mode} changed the verdict for {root}: {answer}")
        first = results.setdefault(mode, answer)
        if (answer.work != first.work or answer.memo_hits != first.memo_hits
                or answer.arithmetic_hits != first.arithmetic_hits):
            raise ValueError(f"unstable {mode} work counts for {root}")
        return duration

    for index in range(7):
        for mode in (reversed(samples) if index % 2 else samples):
            elapsed = run(mode)
            if index != 1:
                samples[mode].append(elapsed)
    fast, ordinary = results["optimized"], results["reference"]
    if (ordinary.memo_hits or ordinary.arithmetic_hits or ordinary.work.beta_fusions
            or not fast.arithmetic_hits or not fast.memo_hits or not fast.work.beta_fusions
            or fast.work.reduction_steps >= ordinary.work.reduction_steps
            or fast.work.conversion_steps > ordinary.work.conversion_steps):
        raise ValueError(f"{root} requires fewer reductions without extra comparisons")
    for mode, answer in results.items():
        tracemalloc.start()
        try:
            run(mode)
            peak = tracemalloc.get_traced_memory()[1]
        finally:
            tracemalloc.stop()
        report[mode] = {
            **_summary(samples[mode]), "peak_python_bytes": peak, "work": asdict(answer.work),
            "memo_hits": answer.memo_hits, "arithmetic_hits": answer.arithmetic_hits,
        }
    for limit in (0, 1):
        capped = checker.check_gallina_package(root, units, memo_limit=limit)
        if capped != expected:
            raise ValueError(f"cache pressure changed {root} at capacity {limit}: {capped}")
        work = capped.work
        if (work.reduction_peak != limit or work.conversion_peak != limit
                or not work.reduction_bypasses or not work.conversion_bypasses
                or bool(work.reduction_resets) != bool(limit) or bool(work.conversion_resets) != bool(limit)):
            raise ValueError(f"{root} missed saturation at capacity {limit}")
        report[f"capacity_{limit}"] = asdict(work)
    return report


def _digest(units: dict[str, bytes]) -> str:
    return checker.package_digest(tuple(units), {k: sha256_bytes(v) for k, v in units.items()})


def profile(version: str, units: dict[str, bytes], wrong: dict[str, bytes],
            accepted: checker.MiniCicVerdict, rejected: checker.MiniCicVerdict) -> dict[str, object]:
    """Time only the exact accepted and refused closures already qualified in both kernels."""
    baseline = _BASELINES[version]
    if (_digest(units) != baseline.accepted or _digest(wrong) != baseline.rejected
            or not accepted.accepted or accepted.assumptions or accepted.error or accepted.digest_sha256 != baseline.accepted
            or accepted.checked_units != tuple(units)
            or sha256_bytes("\n".join(accepted.checked_declarations).encode()) != baseline.declarations
            or rejected.status != "rejected" or not rejected.error.startswith("WrongGap: type mismatch")):
        raise ValueError(f"{version} differs from the frozen MiniCIC workload")
    for verdict, budget in ((accepted, baseline.accepted_steps), (rejected, baseline.rejected_steps)):
        work = verdict.work
        if not (0 < work.reduction_steps <= budget.max_reductions < budget.previous_reductions
                and 0 < work.conversion_steps <= budget.max_comparisons):
            raise ValueError(f"{version} exceeds the frozen work budget or omits counts: {work}")
    return {
        "baseline": asdict(baseline),
        "accepted": _pair("MapClaims", units, accepted),
        "rejected": _pair("WrongGap", wrong, rejected),
    }
