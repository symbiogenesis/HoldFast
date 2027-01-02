# SPDX-License-Identifier: Apache-2.0
"""Measure the [bounded counter](../../examples/systems/WordCountSpans.hf) separately from its proof and setup."""

from pathlib import Path
from tempfile import TemporaryDirectory

from toolchain import (
    elaborate,
    gallina_module_name,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.ownership_trial import measure_functions, run_native
from toolchain.source_file import ensure_unchanged, read_source

_SCENARIOS = ("insert", "hit_at_capacity", "refuse_at_capacity")
_COMPILER_FLAGS = ("-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fstack-usage")
_KEY_BYTE_STORE = "backing[dst->cursor + i] = backing[src->cursor + i];"
_COUNTER_WRAPPER = """
#include "counter.h"
int count_word(unsigned char *arena, struct holdfast_WordTable *table,
               struct holdfast_span_byte *keys, struct holdfast_span_byte *word) {
    return CountWord(arena, table, keys, word);
}
"""


def _parse_samples(output: str, *, stores: bool = False) -> tuple[dict[str, int], dict[str, list[int]]]:
    header, *rows = output.splitlines()
    calls_per_batch, samples_per_case, table_bytes, span_bytes = map(int, header.split())
    if (
        (calls_per_batch, samples_per_case) != (1024, 7)
        or min(table_bytes, span_bytes) <= 0
        or len(rows) != samples_per_case * len(_SCENARIOS)
    ):
        raise ValueError("incomplete word benchmark")
    measurements: dict[str, list[int]] = {name: [] for name in _SCENARIOS}
    minimum = 0 if stores else 1
    for index, row in enumerate(rows):
        scenario_index, measurement = map(int, row.split())
        round_index, case_offset = divmod(index, len(_SCENARIOS))
        if scenario_index != (round_index + 1 + case_offset) % len(_SCENARIOS) or measurement < minimum:
            raise ValueError("invalid word benchmark sample")
        measurements[_SCENARIOS[scenario_index]].append(measurement)
    return {"calls_per_batch": calls_per_batch, "table_bytes": table_bytes, "span_bytes": span_bytes}, measurements


def _measure_native(code: str, driver: bytes) -> dict[str, object]:
    if code.count(_KEY_BYTE_STORE) != 1:
        raise ValueError("cannot identify the key copy store")
    with TemporaryDirectory(prefix="holdfast-words-") as tmp:
        directory = Path(tmp)
        (directory / "driver.c").write_bytes(driver)
        (directory / "counter.c").write_text(_COUNTER_WRAPPER, encoding="utf-8")
        header = directory / "counter.h"
        header.write_text(code, encoding="utf-8")
        run_native(directory, "cc", *_COMPILER_FLAGS, "-c", "counter.c")
        run_native(directory, "cc", *_COMPILER_FLAGS, "counter.o", "driver.c", "-o", "plain")
        layout, timings = _parse_samples(run_native(directory, "./plain"))
        function = measure_functions(directory, "counter", ("count_word",))["count_word"]
        # Only the counter translation unit owns the store counter.
        header.write_text("extern unsigned long copied;\n" + code.replace(_KEY_BYTE_STORE, "++copied; " + _KEY_BYTE_STORE),
                          encoding="utf-8")
        (directory / "counter.c").write_text("unsigned long copied;\n" + _COUNTER_WRAPPER, encoding="utf-8")
        run_native(directory, "cc", *_COMPILER_FLAGS, "-DTRACK_STORES", "counter.c", "driver.c", "-o", "counted")
        counted_layout, stores = _parse_samples(run_native(directory, "./counted"), stores=True)
        if counted_layout != layout or any(
            value != (layout["calls_per_batch"] if name == "insert" else 0)
            for name, counts in stores.items() for value in counts
        ):
            raise ValueError("inconsistent key copy counts or layout")
        return {
            "compiler": run_native(directory, "cc", "--version").splitlines()[0],
            "flags": list(_COMPILER_FLAGS), "clock": "CLOCK_MONOTONIC", "warmup_batches_per_case": 1,
            "executable_bytes": (directory / "plain").stat().st_size,
            "executable_sha256": file_sha256(directory / "plain"),
            "entry_wrapper": function, **layout, "key_capacity_bytes": 3, "entry_capacity": 2,
            "cases": {name: {"batch_ns": timings[name], "copied_bytes_per_batch": stores[name]} for name in _SCENARIOS},
        }


def measure(root: Path, *, replay: bool = False) -> dict[str, object]:
    source = read_source(root / "examples/systems/WordCountSpans.hf")
    driver = read_source(Path(__file__).with_suffix(".c"))
    with parser.cached_build(root) as compiled:
        syntax = parser.parse_source(compiled, source.data, surface=True)
    checked = elaborate.elaborate(source.data, syntax)
    if solver_ledger.ledger(checked.gallina):
        raise ValueError("word benchmark relies on solver assumptions")
    lowered = sync_lowering.lower_module(source.data, syntax, checked=checked)
    proof = None
    if replay:
        exports = solver_ledger.math_exports(checked.gallina)
        if not any(name.endswith("_CountWord") for name in exports):
            raise ValueError("no CountWord export to audit")
        module = gallina_module_name("Examples.WordCountSpans")
        axioms, compile_ns, check_ns = rocq_cache.verify_gallina_units(
            [("Words.v", checked.gallina.encode())], audit_imports=("Words",),
            theorem_refs=[f"{module}.{name}" for name in exports], module_name=module, use_cache=False,
        )
        if axioms:
            raise ValueError(f"unexpected counter assumptions: {axioms}")
        proof = {"compile_and_audit_ns": compile_ns, "rocqchk_ns": check_ns, "exports": len(exports)}
    native = _measure_native(lowered.c_source, driver.data)
    ensure_unchanged(source)
    ensure_unchanged(driver)
    return {
        "schema": 1, "scope": "local C11 word updates", "source_sha256": sha256_bytes(source.data),
        "driver_sha256": sha256_bytes(driver.data), "producer_sha256": file_sha256(Path(__file__)),
        "c_sha256": sha256_bytes(lowered.c_source.encode()), "gallina_sha256": sha256_bytes(checked.gallina.encode()),
        "uncached_source_proof": proof, "native": native,
    }
