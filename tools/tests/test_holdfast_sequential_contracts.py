# SPDX-License-Identifier: Apache-2.0
"""Check ordered guard premises at contract and loop boundaries."""

from functools import partial

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError

_ENTRY = b"""module SequentialEntry;
public usize Measure(in Span<byte> data, usize lo, usize hi, usize divisor)
    requires data.CanRead
    requires hi <= data.Length
    requires (forall (usize i) when lo <= i < hi => data[i] != 0u8)
    requires lo < hi ==> data[lo] != 0u8
    requires hi != 0usize && lo / hi <= lo
    requires lo <= hi
    requires hi - lo <= hi
    requires divisor != 0usize
    requires hi / divisor <= hi
    ensures result == hi - lo
{
    return hi - lo;
}
"""

_POST = b"""module SequentialExit;
public usize Limit(in Span<byte> data, usize count)
    requires data.CanRead
    requires count <= data.Length
    ensures result <= data.Length
    ensures (forall (usize i) when i < result => data[i] == data[i])
    => count;
public usize Denominator(usize numerator)
    ensures result != 0usize
    ensures numerator / result == numerator / result
    => 1usize;
public usize Range(usize lo, usize hi)
    requires lo <= hi
    ensures lo <= result
    ensures result - lo == hi - lo
    => hi;
"""

_LOOP = b"""module SequentialLoop;
public usize Visit(in Span<byte> data, usize limit)
    requires data.CanRead
    requires limit <= data.Length
    ensures result == limit
{
    var usize seen = 0usize;
    while (seen < limit)
        invariant seen <= limit
        invariant (forall (usize i) when i < seen => data[i] == data[i])
        decreases limit - seen
    {
        seen += 1usize;
    }
    return seen;
}
"""


_WORD = b"""module WordSpans;
public i64 Lookup(in Span<i64> a, usize k)
    ~> reads(a)
    requires a.CanRead
    requires (forall (usize i, usize j) when i <= j < a.Length => a[i] <= a[j])
    requires k < a.Length
    requires (forall (usize i) when 0usize <= i < k + 1usize => a[i] <= a[k])
    requires k < a.Length ==> a[k] == a[k]
    requires k < a.Length && a[k] == a[k]
    ensures result == a[k]
    => a[k];
"""


def _word_cases(batch: rocq_cache.BatchChecker) -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for element in (b"i64", b"usize"):
            lookup = _WORD.replace(b"i64", element)
            post = _POST.replace(b"Span<byte>", b"Span<" + element + b">")
            loop = _LOOP.replace(b"Span<byte>", b"Span<" + element + b">")
            for source in (lookup, post, loop):
                _check(source, batch)
            for source, old, new, reason in (
                (lookup, b"requires a.CanRead", b"", "Span.CanRead"),
                (lookup, b"j < a.Length", b"j <= a.Length", "Span.Length bounds"),
                (lookup, b"i < k + 1usize", b"i <= k + 1usize", "Span.Length bounds"),
                (lookup, b"i <= j < a.Length", b"j < a.Length", "Span.Length bounds"),
                (post, b"i < result", b"i <= result", "Span.Length bounds"),
                (loop, b"i < seen", b"i <= seen", "Span.Length bounds"),
                (loop, b"data[i] == data[i]", b"data[i] == 0u8", "type"),
            ):
                invalid = source.replace(old, new)
                parsed = parser.parse_source(compiled, invalid, surface=True)
                with raises(HoldFastError, msg=f"accepted {invalid!r}") as failure:
                    elaborate.elaborate(invalid, parsed)
                ensure(reason in failure.exception.message or reason == failure.exception.kind,
                       f"{new!r}: {failure.exception}")


def _check(source: bytes, batch: rocq_cache.BatchChecker) -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        try:
            tree = parser.parse_source(compiled, source, surface=True)
            checked = elaborate.elaborate(source, tree, require_word_proofs=True)
        except HoldFastError as err:
            raise AssertionError(f"{err.kind} at {err.line}:{err.column}: {err.message}") from err
        module = elaborate.gallina_module_name(checked.module)
        words = solver_ledger.word_exports(checked.gallina)
        if b"Lookup" in source:
            ensure("@holdfast_WordSpan_Read" in checked.gallina, "lost typed read")
        if b"seen +=" in source:
            increment = source.index(b"seen +=")
            ensure(any(name.startswith(f"holdfast_word_{increment}_") for name in words), str(words))
        elif b"Lookup" not in source:
            for operation in ((b"hi - lo", b"hi / divisor", b"lo / hi") if source == _ENTRY
                              else (b"numerator / result", b"result - lo")):
                start = source.index(operation)
                ensure(any(name.startswith(f"holdfast_word_{start}_{start + len(operation)}_") for name in words),
                       f"missing word proof at {operation!r}: {words}")
        names = solver_ledger.math_exports(checked.gallina) + words
        ensure(any("_ensures_" in name for name in names), f"missing postcondition in {names}")
        rocq_cache.replay_gallina(
            checked.module, checked.gallina, "".join(f"Print Assumptions {module}.{name}.\n" for name in names),
            expected_reports=len(names), audit_module=module, batch=batch,
        )


def _refusals() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for source, old, new, reason in (
            (_ENTRY, b"    requires data.CanRead\n", b"", "Span.CanRead"),
            (_ENTRY, b"lo <= i < hi", b"lo <= i <= hi", "Span.Length bounds"),
            (_ENTRY, b"lo < hi ==>", b"lo <= hi ==>", "Span.Length bounds"),
            (_ENTRY, b"hi != 0usize &&", b"hi != 0usize ||", "nonzero divisor"),
            (_ENTRY, b"    requires lo <= hi\n", b"", "subtraction"),
            (_ENTRY, b"requires divisor != 0usize\n    requires hi / divisor <= hi",
             b"requires hi / divisor <= hi\n    requires divisor != 0usize", "nonzero divisor"),
            (_POST, b"i < result", b"i <= result", "Span.Length bounds"),
            (_LOOP, b"i < seen", b"i <= seen", "Span.Length bounds"),
            (_LOOP, b"invariant seen <= limit\n        invariant (forall (usize i) when i < seen => data[i] == data[i])",
             b"invariant (forall (usize i) when i < seen => data[i] == data[i])\n        invariant seen <= limit",
             "Span.Length bounds"),
            (_LOOP, b"data[i] == data[i]", b"data[i] == 0u8", "assertion"),
            (_LOOP, b"seen += 1usize;", b"seen = seen;", "strictly decrease"),
        ):
            invalid = source.replace(old, new)
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg=f"accepted {invalid!r}") as failure:
                elaborate.elaborate(invalid, parsed)
            ensure(reason in failure.exception.message, f"{new!r}: {failure.exception}")


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("ordered requirements and short-circuit guards", partial(_check, _ENTRY, batch), lane="toolchain"),
        Case("ordered exit bounds and guarded reads", partial(_check, _POST, batch), lane="toolchain"),
        Case("quantified loop invariant and decreasing distance", partial(_check, _LOOP, batch), lane="toolchain"),
        Case("missing, weakened and reordered guards refuse", _refusals, lane="toolchain"),
        Case("signed and unsigned span contract formation", partial(_word_cases, batch), lane="toolchain"),
        Case("kernel replay of ordered contract and word checks", batch.verify_all, lane="toolchain"),
    ]
