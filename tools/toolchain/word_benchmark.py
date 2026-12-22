# SPDX-License-Identifier: Apache-2.0
"""Measure the [bounded counter](../../examples/word_count_spans.hf) separately from its proof and setup."""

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

_CASES = ("insert", "hit_at_capacity", "refuse_at_capacity")
_FLAGS = ("-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fstack-usage")
_STORE = "backing[dst->cursor + i] = backing[src->cursor + i];"
_WRAPPER = """
#include "counter.h"
int count_word(unsigned char *arena, struct holdfast_WordTable *table,
               struct holdfast_span_byte *keys, struct holdfast_span_byte *word) {
    return CountWord(arena, table, keys, word);
}
"""


def _samples(output: str) -> tuple[dict[str, int], dict[str, list[int]]]:
    header, *rows = output.splitlines()
    batch, samples, table, span = map(int, header.split())
    if (batch, samples) != (1024, 7) or min(table, span) <= 0 or len(rows) != samples * len(_CASES):
        raise ValueError("incomplete word benchmark")
    values: dict[str, list[int]] = {name: [] for name in _CASES}
    for index, row in enumerate(rows):
        tag, count = map(int, row.split())
        round_index, offset = divmod(index, len(_CASES))
        if tag != (round_index + 1 + offset) % len(_CASES) or count < 0:
            raise ValueError("invalid word benchmark sample")
        values[_CASES[tag]].append(count)
    return {"calls_per_batch": batch, "table_bytes": table, "span_bytes": span}, values


def _native(code: str, driver: bytes) -> dict[str, object]:
    if code.count(_STORE) != 1:
        raise ValueError("cannot identify the key copy store")
    with TemporaryDirectory(prefix="holdfast-words-") as tmp:
        directory = Path(tmp)
        (directory / "driver.c").write_bytes(driver)
        (directory / "counter.c").write_text(_WRAPPER, encoding="utf-8")
        header = directory / "counter.h"
        header.write_text(code, encoding="utf-8")
        run_native(directory, "cc", *_FLAGS, "-c", "counter.c")
        run_native(directory, "cc", *_FLAGS, "counter.o", "driver.c", "-o", "plain")
        layout, timings = _samples(run_native(directory, "./plain"))
        function = measure_functions(directory, "counter", ("count_word",))["count_word"]
        # Only the counter translation unit owns the store counter.
        header.write_text("extern unsigned long copied;\n" + code.replace(_STORE, "++copied; " + _STORE),
                          encoding="utf-8")
        (directory / "counter.c").write_text("unsigned long copied;\n" + _WRAPPER, encoding="utf-8")
        run_native(directory, "cc", *_FLAGS, "-DTRACK_STORES", "counter.c", "driver.c", "-o", "counted")
        counted_layout, stores = _samples(run_native(directory, "./counted"))
        if counted_layout != layout or any(
            value != (layout["calls_per_batch"] if name == "insert" else 0)
            for name, counts in stores.items() for value in counts
        ):
            raise ValueError("inconsistent key copy counts or layout")
        return {
            "compiler": run_native(directory, "cc", "--version").splitlines()[0],
            "flags": list(_FLAGS), "clock": "CLOCK_MONOTONIC", "warmup_batches_per_case": 1,
            "executable_bytes": (directory / "plain").stat().st_size,
            "executable_sha256": file_sha256(directory / "plain"),
            "entry_wrapper": function, **layout, "key_capacity_bytes": 3, "entry_capacity": 2,
            "cases": {name: {"batch_ns": timings[name], "copied_bytes_per_batch": stores[name]} for name in _CASES},
        }


def measure(root: Path, *, replay: bool = False) -> dict[str, object]:
    source = read_source(root / "examples/word_count_spans.hf")
    driver = read_source(Path(__file__).with_suffix(".c"))
    with parser.cached_build(root) as compiled:
        syntax = parser.parse_source(compiled, source.data, surface=True)
    checked = elaborate.elaborate(source.data, syntax)
    solver_ledger.check_kernel_profile(checked.gallina)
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
    native = _native(lowered.c_source, driver.data)
    ensure_unchanged(source)
    ensure_unchanged(driver)
    return {
        "schema": 1, "scope": "local C11 word updates", "source_sha256": sha256_bytes(source.data),
        "driver_sha256": sha256_bytes(driver.data), "producer_sha256": file_sha256(Path(__file__)),
        "c_sha256": sha256_bytes(lowered.c_source.encode()), "gallina_sha256": sha256_bytes(checked.gallina.encode()),
        "uncached_source_proof": proof, "native": native,
    }
