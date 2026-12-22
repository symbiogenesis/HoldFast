# SPDX-License-Identifier: Apache-2.0
"""Replay the [ownership loop](../../docs/language/reference.md#ownership-loops)
clients against independent bounded calls and the inductive transfer laws.
"""

import subprocess
import tempfile
from pathlib import Path

from toolchain import ownership_loops, parser, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes

_THEOREMS = (
    "worker_transfers", "worker_call_bound", "publication_transfers",
    "publication_attempt_bound", "transfer_progress",
)


def run_native(directory: Path, *command: str) -> str:
    process = subprocess.run(command, cwd=directory, timeout=30, capture_output=True, text=True, check=False)
    if process.returncode:
        raise ValueError(f"{command[0]} exited {process.returncode}: {process.stderr}")
    return process.stdout


def measure_functions(directory: Path, unit: str, names: tuple[str, ...]) -> dict[str, dict[str, int]]:
    """Read static frames and code sizes for selected external symbols in a C object."""
    stack = {}
    for line in (directory / f"{unit}.su").read_text(encoding="utf-8").splitlines():
        location, size, category = line.split("\t")
        name = location.rsplit(":", 1)[-1]
        if name in names:
            if category != "static":
                raise ValueError(f"{name} has a variable stack frame")
            stack[name] = int(size)
    code = {}
    for line in run_native(directory, "nm", "-S", "--defined-only", f"{unit}.o").splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[2] == "T" and parts[3] in names:
            code[parts[3]] = int(parts[1], 16)
    if set(stack) != set(names) or set(code) != set(names):
        raise ValueError(f"missing stack or symbol data for {unit}")
    return {name: {"static_frame_bytes": stack[name], "code_bytes": code[name]} for name in names}


def replay_c(code: str, baseline: bytes) -> dict[str, object]:
    with tempfile.TemporaryDirectory(prefix="hf-ownership-loops-") as tmp:
        directory = Path(tmp)
        (directory / "loops.c").write_text(code, encoding="utf-8")
        (directory / "baseline.c").write_bytes(baseline)
        results: dict[str, object] = {"compiler": run_native(directory, "cc", "--version").splitlines()[0]}
        for level in ("-O0", "-O2"):
            for unit in ("loops", "baseline"):
                run_native(directory, "cc", "-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror",
                           level, "-fno-inline", "-fstack-usage", "-c", f"{unit}.c")
            run_native(directory, "cc", "baseline.o", "loops.o", "-o", "compare")
            output = run_native(directory, "./compare")
            if output != "worker and publication traces agree\n":
                raise ValueError("missing bounded-call replay")
            results[level] = {
                **measure_functions(directory, "loops", ("Work", "Publish")),
                **measure_functions(directory, "baseline", ("BaselineWork", "BaselinePublish")),
                "observations": output.strip(),
            }
        return results


def qualify(root: Path, path: Path | None = None) -> dict[str, object]:
    fixtures = root / "tools" / "tests" / "fixtures"
    source = parser.read_source(path or fixtures / "ownership-loops.hf")
    baseline = (fixtures / "ownership-baseline.c").read_bytes()
    with parser.cached_build(root) as compiled:
        lowered = ownership_loops.lower(compiled, source)
    execution = replay_c(lowered.c_source, baseline)
    proof = (root / "tools" / "rocq" / "ownership_loops.v").read_bytes()
    solver_ledger.check_kernel_profile(proof.decode("utf-8"))
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("ownership_loops.v", proof)], audit_imports=("ownership_loops",),
        theorem_refs=[f"OwnershipLoops.{name}" for name in _THEOREMS],
        module_name="OwnershipLoops", prefix="hf-ownership-proofs-",
    )
    return {
        "schema": 1,
        "scope": "Work and Publish over sequential total operation interfaces",
        "source_sha256": sha256_bytes(source),
        "baseline_sha256": sha256_bytes(baseline),
        "proof_sha256": sha256_bytes(proof),
        "c_sha256": sha256_bytes(lowered.c_source.encode("utf-8")),
        "transfers": lowered.transfers,
        "c_source": lowered.c_source,
        "execution": execution,
        "theorems": list(_THEOREMS),
        "axioms": axioms,
    }
