# SPDX-License-Identifier: Apache-2.0
"""Exercise the generated map against an independent dictionary and time both library lookups."""

from dataclasses import replace
from statistics import median

from tests.harness import TOOLS, Case, ensure, temporary_directory
from tests.span_imports import lower_pair
from toolchain import parser, sync_lowering

_ROOT = TOOLS.parent
_COLLECTIONS = _ROOT / "stdlib/collections/bounded-collections"
_DRIVER = TOOLS / "tests/fixtures/hashmap.c"


def _bytes() -> sync_lowering.LoweredModule:
    source = (_COLLECTIONS / "Bytes.hf").read_bytes()
    with parser.cached_build(_ROOT) as compiled:
        return sync_lowering.lower_module(source, parser.parse_source(compiled, source, surface=True))


def _hashmap() -> sync_lowering.LoweredModule:
    unit, _ = lower_pair("bounded-collections", "Collections.HashMap", "Core.UInt32Codec",
                         {"ReadLittleEndian32": 1, "WriteLittleEndian32": 1})
    return unit


def _native() -> None:
    unit = _hashmap()
    code = "extern void abort(void);\nstatic unsigned long probes, payload_reads, writes;\n" + unit.c_source
    for site, counter in (
        ("return backing[s->cursor + idx];", "if (s->cursor == 1) ++probes; else ++payload_reads;"),
        ("backing[s->cursor + idx] = val;", "++writes;"),
    ):
        ensure(code.count(site) == 2, f"missing caller or provider span access: {site}")
        code = code.replace(site, f"if (idx >= s->length) {{ abort(); }} {counter} {site}")
    sync_lowering.verify_lowered_c(
        replace(unit, c_source=code), _DRIVER.read_text(encoding="utf-8"),
        expected_stdout="hash map histories passed\n",
    )


def _benchmark() -> str:
    # Both lowerings expose unqualified C names in the same translation unit.
    shared = ("Lookup", "Put", "Remove")
    with temporary_directory() as directory:
        path = directory / "benchmark.c"
        path.write_text("\n".join((
            "#define _POSIX_C_SOURCE 200809L", "#define BENCHMARK",
            _hashmap().c_source,
            *(f"#define {name} Byte{name}" for name in shared),
            _bytes().c_source,
            *(f"#undef {name}" for name in shared),
            _DRIVER.read_text(encoding="utf-8"),
        )), encoding="utf-8")
        output = sync_lowering.run_c11(path, "-O2").stdout
    samples: dict[int, list[tuple[float, float]]] = {8: [], 128: [], 32768: []}
    for line in output.splitlines():
        size, calls, lookup, other = map(int, line.split())
        ensure(calls == 131072 and min(lookup, other) >= 0, f"invalid map timings: {line}")
        samples[size].append((lookup / calls, other / calls))
    results = []
    for size, times in samples.items():
        ensure(len(times) == 7, f"missing map samples for {size} entries")
        lookup_ns, other_ns = zip(*times, strict=True)
        if size == 32768:
            results.append(f"{size} u32 entries {median(lookup_ns):.2f} ns/lookup, "
                           f"{median(other_ns):.2f} ns/remove+insert pair")
        else:
            results.append(f"{size} entries {median(lookup_ns):.2f}/{median(other_ns):.2f} ns/lookup (HashMap/Bytes)")
    return "C11 -O2 medians (50% lookup hits), " + ", ".join(results)


def cases() -> list[Case]:
    return [
        Case("hash map collisions, churn, refusal and span bounds", _native, lane="toolchain"),
        Case("generated map lookup and full-width key churn timings", _benchmark, lane="toolchain"),
    ]
