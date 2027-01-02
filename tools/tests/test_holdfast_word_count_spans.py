# SPDX-License-Identifier: Apache-2.0
"""Compare the [represented word counter](../../examples/systems/WordCountSpans.hf) with an ordered dictionary."""

from collections.abc import Iterator
from dataclasses import replace
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    elaborate,
    gallina_module_name,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
    utf8_scan,
    word_benchmark,
)
from toolchain.ast import HoldFastError

INDEPENDENT_CASES = True
_ROOT = TOOLS.parent
_SOURCE = _ROOT / "examples/systems/WordCountSpans.hf"
_WORDS = (b"", b"a", b"b", b"c", b"ab", b"red", b"rex", b"blue", "é".encode(), b"\0")


def _verify_counter_proofs() -> None:
    units: list[tuple[str, bytes]] = []
    refs: list[str] = []
    with parser.cached_build(_ROOT) as compiled:
        for path, name in ((_SOURCE.with_name("WordCount.hf"), "Examples.WordCount"),
                           (_SOURCE, "Examples.WordCountSpans")):
            source = path.read_bytes()
            checked = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
            ensure(not solver_ledger.ledger(checked.gallina), "solver trust in word counter")
            exports = solver_ledger.math_exports(checked.gallina)
            if path == _SOURCE:
                obligations = [item for item in exports if "_restores_" in item]
                ensure(len(obligations) == 10, f"missing span descriptor guarantees: {obligations}")
            else:
                lemmas = ("_ScratchKeysSurviveAndSlotsDoNotOverflow", "_ExhaustionPreservesTable",
                          "_ExhaustionPreservesTable_ensures_1")
                obligations = [item for item in exports if item.endswith(lemmas)]
                ensure(len(obligations) == 3, f"missing mathematical word-count guarantees: {exports}")
            refs.extend(f"{gallina_module_name(name)}.{item}" for item in obligations)
            units.append((path.stem + ".v", checked.gallina.encode()))
        overlap = _SOURCE.read_bytes().replace(b"keys.Disjoint(word) && ", b"")
        with raises(HoldFastError) as rejected:
            elaborate.elaborate(overlap, parser.parse_source(compiled, overlap, surface=True))
        error = rejected.exception
        ensure(error.kind == "type" and "call precondition" in error.message
               and overlap.splitlines()[error.line - 1].strip().startswith(b"SaveWord("),
               f"unexpected alias refusal at {error.line}: {error.message}")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("word_count", "word_count_spans"), theorem_refs=refs, module_name="WordCount",
    )
    ensure(not axioms, f"word-count replay declared assumptions: {axioms}")


def _expected_updates() -> Iterator[tuple[int, ...]]:
    for sequence in range(len(_WORDS) ** 4):
        remaining_words = sequence
        counts: dict[bytes, int] = {}
        for _ in range(4):
            remaining_words, word_index = divmod(remaining_words, len(_WORDS))
            word = _WORDS[word_index]
            copied = 0
            outcome = 1
            if word in counts:
                counts[word] += 1
            elif len(counts) == 2:
                outcome = 3
            elif sum(map(len, counts)) + len(word) > 3:
                outcome = 2
            else:
                counts[word] = 1
                copied = len(word)
            written = b"".join(counts)
            metadata: list[int] = []
            offset = 0
            for key, count in counts.items():
                metadata.extend((offset, len(key), count))
                offset += len(key)
            yield (outcome, copied, len(written), *written.ljust(3, b"\xee"), *metadata, *([0] * (6 - len(metadata))))
    maximum = 2**64 - 1
    for _ in range(2):
        yield (4, 0, 3, *b"abc", 0, 2, maximum, 2, 1, maximum)


def _check_native_updates() -> None:
    source = _SOURCE.read_bytes()
    with parser.cached_build(_ROOT) as compiled:
        unit = sync_lowering.lower_module(source, parser.parse_source(compiled, source, surface=True))
    site = "backing[dst->cursor + i] = backing[src->cursor + i];"
    ensure(unit.c_source.count(site) == 1, "cannot instrument key byte stores")
    code = "static unsigned long copied;\n" + unit.c_source.replace(site, "++copied; " + site)
    rows = ", ".join("{" + (", ".join(map(str, word)) or "0") + "}" for word in _WORDS)
    sizes = ", ".join(str(len(word)) for word in _WORDS)
    driver = (utf8_scan.tables().c_preamble() + f"#define WORDS {len(_WORDS)}UL\n"
              f"static const unsigned char words[WORDS][4] = {{{rows}}};\n"
              f"static const unsigned long sizes[WORDS] = {{{sizes}}};\n"
              + (TOOLS / "tests/fixtures/word_count_spans.c").read_text(encoding="utf-8"))

    def compare(program: str) -> None:
        report = sync_lowering.verify_lowered_c(replace(unit, c_source=program), driver)
        output = cast("str", report["stdout"]).splitlines()
        for index, (line, expected) in enumerate(zip(output, _expected_updates(), strict=True)):
            actual = tuple(map(int, line.split()))
            ensure(actual == expected, f"word step {index}: observed {actual}, expected {expected}")

    compare(code)
    for good, bad in (
        ("holdfast_span_read(backing, word, wordIndex)", "holdfast_span_read(backing, word, 0UL)"),
        ("return HF_TAG_Update_EntriesFull;", "return HF_TAG_Update_KeyBytesFull;"),
        ("return HF_TAG_Update_KeyBytesFull;", "table->Written = 0; return HF_TAG_Update_KeyBytesFull;"),
    ):
        ensure(code.count(good) == 1, f"lost word-count mutation site: {good}")
        with raises(AssertionError) as rejected:
            compare(code.replace(good, bad))
        ensure("word step " in str(rejected.exception), str(rejected.exception))


def _check_benchmark() -> None:
    result = word_benchmark.measure(_ROOT)
    native = cast("dict[str, object]", result["native"])
    cases = cast("dict[str, dict[str, list[int]]]", native["cases"])
    ensure(native["entry_capacity"] == 2 and native["key_capacity_bytes"] == 3
           and native["calls_per_batch"] == 1024 and result["uncached_source_proof"] is None,
           "wrong benchmark capacity or unexpected proof timing")
    for name, copies in (("insert", 1024), ("hit_at_capacity", 0), ("refuse_at_capacity", 0)):
        ensure(cases[name]["copied_bytes_per_batch"] == [copies] * 7 and len(cases[name]["batch_ns"]) == 7,
               f"wrong copy count or warmup retained for {name}")
    call = "return CountWord(arena, table, keys, word);"
    for build, guard, fault in (("plain", "ifndef", "word->perm_write = 1;"), ("counted", "ifdef", "keys->base = 1;")):
        wrapper = word_benchmark._COUNTER_WRAPPER.replace(call, f"""
    int result = CountWord(arena, table, keys, word);
#{guard} TRACK_STORES
    static unsigned calls;
    if (++calls == 1024) {fault}
#endif
    return result;""")
        with patch.object(word_benchmark, "_COUNTER_WRAPPER", wrapper), raises(ValueError) as rejected:
            word_benchmark.measure(_ROOT)
        ensure(str(rejected.exception).startswith(f"./{build} exited 5:"), str(rejected.exception))


def _benchmark_samples() -> None:
    order = (1, 2, 0, 2, 0, 1, 0, 1, 2) * 2 + (1, 2, 0)
    rows = "1024 7 56 40\n" + "".join(f"{scenario} 1\n" for scenario in order)
    word_benchmark._parse_samples(rows)
    zero = rows.replace("1 1\n", "1 0\n", 1)
    with raises(ValueError):
        word_benchmark._parse_samples(zero)
    _, counts = word_benchmark._parse_samples(zero, stores=True)
    ensure(counts["hit_at_capacity"][0] == 0, "zero-copy hit lost")
    with raises(ValueError):
        word_benchmark._parse_samples("1024 7 56 40\n" + "0 1\n" * 21)
    with raises(ValueError):
        word_benchmark._parse_samples("1024 7 56 40\n1 1\n")


def cases() -> list[Case]:
    return [
        Case("mathematical word-count and represented descriptor proofs, alias refusal", _verify_counter_proofs, lane="toolchain"),
        Case("word-count paths, full keys, scratch reuse, overflow and three mutants", _check_native_updates, lane="toolchain"),
        Case("refuse incomplete, reordered or zero-duration word timings", _benchmark_samples),
        Case("separate word update timing and key-store counts", _check_benchmark, lane="toolchain"),
    ]
