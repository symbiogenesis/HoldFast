# SPDX-License-Identifier: Apache-2.0
"""Independent replay of guarded universal instantiation and partition laws."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, lower_bound, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError

_PARTITIONS = b"""module Partitions;
public usize Split(in Span<byte> data, usize lo, usize pivot, usize hi, byte key)
    requires data.CanRead
    requires lo <= pivot <= hi <= data.Length
    requires (forall (usize k) when lo <= k < hi => data[k] < key)
    ensures (forall (usize i) when lo <= i < pivot => data[i] < key)
    ensures (forall (usize i) when pivot <= i < hi => data[i] < key)
    => pivot;
public usize Join(in Span<byte> data, usize lo, usize pivot, usize hi, byte key)
    requires data.CanRead
    requires lo <= pivot <= hi <= data.Length
    requires (forall (usize k) when lo <= k < pivot => data[k] < key)
    requires (forall (usize j) when pivot <= j < hi => data[j] < key)
    ensures (forall (usize i) when lo <= i < hi => data[i] < key)
    => pivot;
public usize Frame(in Span<byte> data, in Span<byte> copy, usize lo, usize hi, byte key)
    requires data.CanRead
    requires copy.CanRead
    requires hi <= data.Length
    requires hi <= copy.Length
    requires (forall (usize k) when lo <= k < hi => data[k] == copy[k])
    requires (forall (usize j) when lo <= j < hi => data[j] < key)
    ensures (forall (usize i) when lo <= i < hi => copy[i] < key)
    => lo;
public usize Extend(in Span<byte> data, usize lo, usize pivot, byte key)
    requires data.CanRead
    requires lo <= pivot < data.Length
    requires (forall (usize k) when lo <= k < pivot => data[k] < key)
    requires data[pivot] < key
    ensures (forall (usize i) when lo <= i < pivot + 1usize => data[i] < key)
    => pivot;
"""

_SEARCH = b"""module SearchStep;
public usize Advance(in Span<byte> a, byte key, usize mid)
    requires a.CanRead
    requires mid < a.Length
    requires (forall (usize i, usize j) when i <= j < a.Length => a[i] <= a[j])
    requires a[mid] < key
    ensures (forall (usize i) when 0usize <= i < mid + 1usize => a[i] < key)
    => mid;
public usize Retreat(in Span<byte> a, byte key, usize mid)
    requires a.CanRead
    requires mid < a.Length
    requires (forall (usize i, usize j) when i <= j < a.Length => a[i] <= a[j])
    requires key <= a[mid]
    ensures (forall (usize k) when mid <= k < a.Length => key <= a[k])
    => mid;
"""

_EMPTY = b"""module EmptyRange;
public usize Empty(in Span<usize> a, usize key)
    requires a.CanRead
    ensures (forall (usize i) when 0usize <= i < 0usize => a[i] < key)
    ensures (forall (usize i) when a.Length <= i < a.Length => key <= a[i])
    => 0usize;
public Nat Narrow(Nat lo, Nat stop, Nat hi, Nat key)
    requires stop <= hi
    requires (forall (Nat k) when lo <= k < hi => k < key)
    ensures (forall (Nat i) when lo <= i < stop => i < key)
    => stop;
"""


def _check(source: bytes, expected: int, batch: rocq_cache.BatchChecker, *, bridge: bool = False) -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        try:
            tree = parser.parse_source(compiled, source, surface=True)
            checked = elaborate.elaborate(source, tree, require_word_proofs=True)
        except HoldFastError as err:
            raise AssertionError(f"{err.kind} at {err.line}:{err.column}: {err.message}") from err
    module = elaborate.gallina_module_name(checked.module)
    names = solver_ledger.math_exports(checked.gallina) + solver_ledger.word_exports(checked.gallina)
    ensure(sum("_ensures_" in name for name in names) == expected, str(names))
    ensure("Axiom " not in checked.gallina, "range proofs must not require solver assumptions")
    audit = [f"Print Assumptions {module}.{name}." for name in names]
    count = len(names)
    if bridge:
        units = [("WordSearchPrelude.v", lower_bound.word_prelude())]
        units.extend((name, (TOOLS / "rocq" / name).read_bytes()) for name in ("lower_bound.v", "lower_bound_words.v"))
        rocq_cache.materialize_units(batch.work_dir, units)
        for name, _ in units:
            batch.register(name.removesuffix(".v"))
        audit.append("Require Import lower_bound_words.")
        for name in ("index_value", "value_index", "word_step", "simulation", "represented_search", "i64_cut", "usize_cut"):
            audit.append(f"Print Assumptions LowerBoundWords.{name}.")
            count += 1
    rocq_cache.replay_gallina(checked.module, checked.gallina, "\n".join(audit),
                              expected_reports=count, audit_module=module, batch=batch)


def _refusals() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for source, before, after in (
            (_PARTITIONS, b"pivot <= j < hi", b"hi <= j < hi"),
            (_PARTITIONS, b"data[k] == copy[k]", b"data[k] == data[k]"),
            (_PARTITIONS, b"requires data[pivot] < key", b"requires data[pivot] <= key"),
            (_SEARCH, b"a[i] <= a[j]", b"a[j] <= a[i]"),
            (_SEARCH, b"requires a[mid] < key", b"requires a[mid] <= key"),
        ):
            changed = source.replace(before, after)
            parsed = parser.parse_source(compiled, changed, surface=True)
            with raises(HoldFastError, msg=f"accepted {changed!r}") as failure:
                elaborate.elaborate(changed, parsed)
            ensure("assertion" in failure.exception.message, str(failure.exception))


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    signed = _SEARCH.replace(b"byte", b"i64")
    unsigned = _SEARCH.split(b";", 1)[1].replace(b"byte", b"usize")
    steps = signed + unsigned.replace(b"Advance", b"AdvanceUsize").replace(b"Retreat", b"RetreatUsize")
    return [
        Case("split, join, frame and point extension", lambda: _check(_PARTITIONS, 5, batch), lane="toolchain"),
        Case("both search updates and represented cuts", lambda: _check(steps, 4, batch, bridge=True), lane="toolchain"),
        Case("empty entry partitions and Nat narrowing", lambda: _check(_EMPTY, 3, batch), lane="toolchain"),
        Case("missing points, frames and order refuse", _refusals, lane="toolchain"),
        Case("zero-assumption range replay", batch.verify_all, lane="toolchain"),
    ]
