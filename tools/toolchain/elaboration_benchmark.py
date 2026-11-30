# SPDX-License-Identifier: Apache-2.0
"""Run parameterized native parser and mathematical elaborator workloads."""

from __future__ import annotations

import subprocess
import tempfile
import time
from pathlib import Path
from typing import TYPE_CHECKING

from toolchain import (
    elaborate,
    elaboration_conversion_trial,
    elaboration_trace,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import _term
from toolchain.hashing import file_sha256, sha256_bytes

if TYPE_CHECKING:
    from collections.abc import Sequence

    from toolchain.elaborate_types import CheckedElaboration

SAMPLE_COUNT = 3
MAX_SIZES = 8


def workloads(size: int) -> dict[str, bytes]:
    if not 1 <= size <= 64:
        raise ValueError("elaboration benchmark size must be between 1 and 64")
    telescope = ", ".join(f"Vec<Nat, length> values{i}" for i in range(size))
    definitions = ["definition Nat Layer0(Nat value) => value;"]
    definitions.extend(f"definition Nat Layer{i}(Nat value) => Layer{i - 1}(value) + 1;"
                       for i in range(1, size + 1))
    definitions.append(f"const Nat Result = Layer{size}(0);")
    lets = ["let step0 = value + 1 in"]
    lets.extend(f"let step{i} = step{i - 1} + step{i - 1} in" for i in range(1, size + 1))
    return {
        "dependent-telescope": ("module Telescope;\n"
                                "definition Vec<Nat, length> First(Nat length, "
                                f"{telescope}) => values0;\n").encode("ascii"),
        "definition-chain": ("module Chain;\n" + "\n".join(definitions) + "\n").encode("ascii"),
        "shared-lets": ("module Sharing;\n"
                        "definition Nat Extend(Nat value) =>\n    " + "\n    ".join(lets) + f"\n    step{size};\n"
                        "lemma Reflexive(Nat value)\n"
                        "    ensures Extend(value) == Extend(value)\n"
                        "    proof { assert Extend(value) == Extend(value); }\n").encode("ascii"),
    }


def _sample(compiled: parser.Build, source: bytes) -> tuple[int, int, CheckedElaboration | dict[str, str | int]]:
    start = time.perf_counter_ns()
    syntax = parser.parse_source(compiled, source, surface=True)
    parsed = time.perf_counter_ns()
    try:
        result = elaborate.elaborate(source, syntax)
    except HoldFastError as error:
        result = elaboration_trace.diagnostic(error)
    finish = time.perf_counter_ns()
    return parsed - start, finish - parsed, result


def _replay(result: CheckedElaboration) -> dict[str, object]:
    compiler = proofenv.rocq_command()
    checker = proofenv.rocqchk_command()
    solver_ledger.check_kernel_profile(result.gallina)
    with tempfile.TemporaryDirectory(prefix="holdfast-elaboration-bench-") as tmp:
        directory = Path(tmp)
        (directory / "Bench.v").write_bytes(result.gallina.encode("utf-8"))
        command = [*compiler, "-q", "Bench.v"]
        solver_ledger.check_prover_flags(command)
        start = time.perf_counter_ns()
        outcome = subprocess.run(command, cwd=directory, env=rocq_cache.scrubbed_checker_env(),
                                 capture_output=True, check=False, timeout=30)
        compiled = time.perf_counter_ns()
        if outcome.returncode:
            raise ValueError(f"elaboration benchmark Rocq compilation failed: {outcome.stderr.decode()[:1024]}")
        axioms = rocq_cache.check_kernel(directory, ["Bench"], timeout=30)
        finish = time.perf_counter_ns()
    return {"compile_ns": compiled - start, "rocqchk_ns": finish - compiled, "axioms": axioms,
            "compiler_sha256": rocq_cache.compiler_sha256(compiler),
            "checker_sha256": rocq_cache.compiler_sha256(checker)}


def _dag_probe(depth: int) -> dict[str, int] | None:
    """Use a shared pair tower with an independently known expanded size."""
    root = _term("var", value=1)
    for _ in range(depth):
        root = _term("pair", root, root)
    return elaboration_trace._term_sharing((root,), node_limit=elaboration_trace.MAX_TERM_NODES)


def measure(compiled: parser.Build, sizes: Sequence[int], *, replay: bool = False,
            compare_conversion: bool = False) -> dict[str, object]:
    if not 1 <= len(sizes) <= MAX_SIZES or len(set(sizes)) != len(sizes):
        raise ValueError(f"choose up to {MAX_SIZES} distinct elaboration benchmark sizes")
    producer = elaboration_trace.producer_identity(compiled)
    benchmark_sha256 = file_sha256(Path(__file__))
    conversion_source = Path(elaboration_conversion_trial.__file__)
    conversion_sha256 = file_sha256(conversion_source) if compare_conversion else None
    cases = []
    for size in sizes:
        for name, source in workloads(size).items():
            first_parse, first_elaboration, expected = _sample(compiled, source)
            _, _, warm = _sample(compiled, source)
            if warm != expected:
                raise ValueError(f"{name} {size} did not reproduce elaboration during warmup")
            samples = []
            for _ in range(SAMPLE_COUNT):
                parse_ns, elaborate_ns, repeated = _sample(compiled, source)
                if repeated != expected:
                    raise ValueError(f"{name} {size} did not reproduce elaboration")
                samples.append({"parse_ns": parse_ns, "elaborate_ns": elaborate_ns})
            traced = elaboration_trace.report(compiled, source, infer_grades=False, measure_terms=True)
            gallina = None if isinstance(expected, dict) else expected.gallina.encode("utf-8")
            identity = sha256_bytes(gallina) if gallina is not None else None
            if (traced["gallina_sha256"] != identity
                    or traced["diagnostic"] != (expected if isinstance(expected, dict) else None)):
                raise ValueError(f"{name} {size} did not reproduce the baseline when recording")
            cases.append({
                "name": name, "size": size, "first": {"parse_ns": first_parse, "elaborate_ns": first_elaboration},
                "samples": samples, "trace": traced, "gallina_bytes": len(gallina) if gallina is not None else None,
                "rocq_replay": _replay(expected) if replay and not isinstance(expected, dict) else None,
            })
    comparisons = []
    if compare_conversion:
        for depth in dict.fromkeys(min(size, 12) for size in sizes):
            comparisons.extend(elaboration_conversion_trial.trials(depth))
    if (elaboration_trace.producer_identity(compiled) != producer or file_sha256(Path(__file__)) != benchmark_sha256
            or (compare_conversion and file_sha256(conversion_source) != conversion_sha256)):
        raise ValueError("elaboration benchmark producer changed during measurement")
    return {"schema": 1, "producer": producer, "clock": "monotonic", "unit": "nanoseconds", "warmups": 1,
            "benchmark_sha256": benchmark_sha256, "conversion_trial_sha256": conversion_sha256,
            "conversion_trials": comparisons, "cases": cases,
            "shared_towers": {str(size): _dag_probe(size) for size in sizes}}
