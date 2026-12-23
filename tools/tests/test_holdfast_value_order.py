# SPDX-License-Identifier: Apache-2.0
"""Check left-to-right value observations against the synchronous C11 backend."""

from __future__ import annotations

from collections.abc import Callable

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import _BOOL, Node, _Binding, _term

SOURCE = b"""module EvalOrder;
private byte First(byte a, byte b) ~> none {
    if (a == b) { return a; }
    return a;
}
private byte Bump(ref byte x) ~> writes(x) {
    x = x.WrappingAdd(1u8);
    return x;
}
public byte Direct(ref byte p) ~> writes(p) {
    return First(p, Bump(ref p));
}
public byte Saved(ref byte p) ~> writes(p) {
    let previous = p;
    let next = Bump(ref p);
    return First(previous, next);
}
"""


def _symbols(gallina: str) -> Callable[[str], str]:
    module = elaborate.gallina_module_name("EvalOrder")
    exports = solver_ledger.math_exports(gallina)

    def symbol(name: str) -> str:
        [export] = [e for e in exports if e.endswith(f"_{name}")]
        return f"{module}.{export}"

    return symbol


def _value_before_call() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, SOURCE, surface=True)
    checked = elaborate.elaborate(SOURCE, parsed)
    lowered = sync_lowering.lower_module(SOURCE, parsed, checked=checked)
    driver = """
int main(void) {
    for (unsigned int i = 0; i < 256; ++i) {
        unsigned char direct = i, saved = i;
        if (Direct(&direct) != i || Saved(&saved) != i) return 1;
        if (direct != (unsigned char)(i + 1) || direct != saved) return 2;
    }
    return 0;
}
"""
    sync_lowering.verify_lowered_c(lowered, driver)
    symbol = _symbols(checked.gallina)
    proof = rf"""
Theorem saved_value_and_single_write : forall x : holdfast_int 0,
    {symbol("Direct")} x = x /\
    {symbol("Direct")} x = {symbol("Saved")} x /\
    {symbol("Direct")}_post_p x = {symbol("Saved")}_post_p x /\
    {symbol("Direct")}_post_p x = {symbol("Bump")}_post_x x.
Proof.
  intro x. repeat split; try reflexivity.
  unfold {symbol("Direct")}, {symbol("First")}.
  destruct (holdfast_int_eq 0 x ({symbol("Bump")} x)); reflexivity.
Qed.
Print Assumptions saved_value_and_single_write.
"""
    rocq_cache.replay_gallina("EvalOrderReplay", checked.gallina, proof, expected_reports=1)


def _shared_loan() -> None:
    shared = SOURCE.replace(b"First(byte a, byte b) ~> none", b"First(in byte a, byte b) ~> reads(a)")
    shared = shared.replace(b"First(p,", b"First(in p,").replace(b"First(previous,", b"First(in previous,")
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, shared, surface=True)
    with raises(HoldFastError, msg="nested mutation invalidated an earlier shared loan") as error:
        elaborate.elaborate(shared, parsed)
    ensure("competing-loans" in str(error.exception), str(error.exception))


def _sibling_values() -> None:
    source = SOURCE + b"""
public byte Mixed(ref byte p) { return First(p, b: Bump(ref p)); }
public byte Nested(ref byte p) { return First(p, First(p, Bump(ref p))); }
public byte Local(byte initial) {
    var p = initial;
    return First(p, Bump(ref p));
}
public byte Bits(ref byte p) { return p ^ Bump(ref p); }
public byte Wrap(ref byte p) { return p.WrappingAdd(Bump(ref p)); }
public bool Same(ref byte p) { return p == Bump(ref p); }
public bool Less(ref byte p) { return p < Bump(ref p); }
public bool Chain(ref byte p) { return p < Bump(ref p) <= 127u8; }
public bool Guard(byte p) { return 0u8 < p <= 255u8 / p; }
public record Pair(byte Before, byte After);
public Result<Pair, ArithmeticError> Fields(ref byte p) {
    return Ok(Pair(p, First(Bump(ref p), 0u8)));
}
private byte Initial(Pair pair, byte next) { return First(pair.Before, next); }
private byte Update(ref Pair pair) {
    pair.Before = pair.Before.WrappingAdd(1u8);
    return pair.Before;
}
public byte Composite(byte p) {
    var pair = Pair(p, 0u8);
    return Initial(pair, Update(ref pair));
}
private Unit Save(ref byte dst, byte before, byte next) {
    dst = First(before, next);
}
public Unit Standalone(ref byte p, ref byte dst) {
    Save(ref dst, p, Bump(ref p));
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    lowered = sync_lowering.lower_module(source, parsed)
    driver = """
int main(void) {
    for (unsigned int i = 0; i < 256; ++i) {
        unsigned char p = i, next = i + 1;
        if (Mixed(&p) != i || p != next) return 1;
        p = i;
        if (Nested(&p) != i || p != next) return 2;
        if (Local(i) != i) return 3;
        p = i;
        if (Bits(&p) != (i ^ next) || p != next) return 4;
        p = i;
        if (Wrap(&p) != (unsigned char)(i + next) || p != next) return 5;
        p = i;
        if (Same(&p) || p != next) return 6;
        p = i;
        if (Less(&p) != (i < next) || p != next) return 7;
        p = i;
        if (Chain(&p) != (i < next && next <= 127) || p != next) return 8;
        if (Guard(i) != (i && i <= 255 / i)) return 9;
        p = i;
        struct holdfast_result_Pair__ArithmeticError pair;
        Fields(&pair, &p);
        if (!pair.is_ok || pair.ok.Before != i || pair.ok.After != next || p != next) return 10;
        if (Composite(i) != i) return 11;
        unsigned char dst = 0;
        p = i;
        Standalone(&p, &dst);
        if (dst != i || p != next) return 12;
    }
    return 0;
}
"""
    sync_lowering.verify_lowered_c(lowered, driver)


def _operand_probe(*, written: bool) -> None:
    checker = elaborate._Elaborator(_SurfaceSyntaxDecoder(b"p"))
    checker.in_executable_function = True
    place: Node = {"kind": "name", "span": [0, 1], "name": {"text": "p", "span": [0, 1]}}
    old = _Binding(_term("bool", value=0), _BOOL)
    if written:
        checker.last_call_updates.append((place, _Binding(_term("bool", value=1), _BOOL), None))
    ensure(checker.expression(place, {"p": old}).term == old.term, "the write reached this operand")


def _later_read() -> None:
    source = SOURCE + b"""
private byte Add(byte a, byte b) => a.WrappingAdd(b);
public byte After(ref byte p) => Add(Bump(ref p), p);
public byte Twice(ref byte p) { return Add(Bump(ref p), Bump(ref p)); }
public byte Difference(ref byte p) { return Bump(ref p) ^ p; }
public bool Both(ref byte p, bool go) => go && Bump(ref p) == p;
public bool Either(ref byte p, bool go) => go || Bump(ref p) == p;
public byte Choice(ref byte p, bool go) => if (go) Bump(ref p) else p;
public byte Selected(ref byte p, bool go) {
    return Add(if (go) Bump(ref p) else p, p);
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver = """
int main(void) {
    for (unsigned int i = 0; i < 256; ++i) {
        unsigned char p = i, once = i + 1, twice = i + 2;
        if (After(&p) != (unsigned char)(once + once) || p != once) return 1;
        p = i;
        if (Twice(&p) != (unsigned char)(once + twice) || p != twice) return 2;
        p = i;
        if (Difference(&p) != 0 || p != once) return 3;
        for (int go = 0; go <= 1; ++go) {
            unsigned char expected = go ? once : i;
            p = i;
            if (Both(&p, go) != go || p != expected) return 4;
            p = i;
            if (!Either(&p, go) || p != (go ? i : once)) return 5;
            p = i;
            if (Choice(&p, go) != expected || p != expected) return 6;
            p = i;
            if (Selected(&p, go) != (unsigned char)(expected + expected) || p != expected) return 7;
        }
    }
    return 0;
}
"""
    sync_lowering.verify_lowered_c(lowered, driver)
    symbol = _symbols(checked.gallina)
    proof = rf"""
Theorem reached_updates : forall (x : holdfast_int 0) (go : bool),
    let once := {symbol("Bump")} x in
    let twice := {symbol("Bump")} once in
    let selected := if go then once else x in
    {symbol("After")} x = {symbol("Add")} once once /\
    {symbol("After")}_post_p x = once /\
    {symbol("Twice")} x = {symbol("Add")} once twice /\
    {symbol("Twice")}_post_p x = twice /\
    {symbol("Difference")} x = holdfast_int_xor 0 once once /\
    {symbol("Both")}_post_p x go = selected /\
    {symbol("Either")}_post_p x go = (if go then x else once) /\
    {symbol("Choice")} x go = selected /\
    {symbol("Choice")}_post_p x go = selected /\
    {symbol("Selected")} x go = {symbol("Add")} selected selected /\
    {symbol("Selected")}_post_p x go = selected.
Proof. intros x go. destruct go; repeat split; reflexivity. Qed.
Print Assumptions reached_updates.
"""
    rocq_cache.replay_gallina("LaterReadReplay", checked.gallina, proof, expected_reports=1)


def _stale_precondition() -> None:
    source = SOURCE + b"""
private byte Clear(ref byte p) ~> writes(p) { p = 0u8; return p; }
public byte Unsafe(ref byte p) ~> writes(p) requires p != 0u8 {
    return Clear(ref p) / p;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    with raises(HoldFastError, msg="division relied on a pre-call fact after a write") as error:
        elaborate.elaborate(source, parsed)
    ensure("zero" in str(error.exception).lower(), str(error.exception))


def _span_arguments() -> None:
    source = SOURCE + b"""
private byte Advance(ref usize i) {
    i = i.WrappingAdd(1usize);
    return 7u8;
}
public usize Index(ref Span<byte> dst, ref usize i)
    requires dst.CanWrite && dst.CanRead && i < dst.Length {
    dst.Write(i, Advance(ref i));
    return i;
}
public usize Indexed(ref Span<byte> dst, ref usize i)
    requires dst.CanWrite && dst.CanRead && i < dst.Length {
    dst[i] = Advance(ref i);
    return i;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver = """
int main(void) {
    unsigned char backing[2] = {0, 0};
    struct holdfast_span_byte dst = {0UL, 0UL, 2UL, 1, 1, 1};
    unsigned long i = 0UL;
    if (Index(backing, &dst, &i) != 1UL || i != 1UL || backing[0] != 7 || backing[1]) return 1;
    backing[0] = 0;
    i = 0UL;
    if (Indexed(backing, &dst, &i) != 1UL || i != 1UL || backing[0] != 7 || backing[1]) return 2;
    return 0;
}
"""
    sync_lowering.verify_lowered_c(lowered, driver)
    symbol = _symbols(checked.gallina)
    proof = rf"""
Theorem index_before_advance : forall dst i,
    let next := {symbol("Advance")}_post_i i in
    let written := holdfast_Span_Write _ dst i ({symbol("Advance")} i) in
    {symbol("Index")} dst i = next /\ {symbol("Indexed")} dst i = next /\
    {symbol("Index")}_post_dst dst i = written /\ {symbol("Indexed")}_post_dst dst i = written /\
    {symbol("Index")}_post_i dst i = next /\ {symbol("Indexed")}_post_i dst i = next.
Proof. intros. repeat split; reflexivity. Qed.
Print Assumptions index_before_advance.
"""
    rocq_cache.replay_gallina("WriteIndexReplay", checked.gallina, proof, expected_reports=1)


def _conditional_match() -> None:
    source = SOURCE + b"""
public byte Conditional(ref byte p, Result<byte, bool> flag) {
    return match (flag) { Ok(_) => Bump(ref p), Err(_) => p, };
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver = """
int main(void) {
    unsigned char p = 7;
    struct holdfast_result_u8__bool flag = {0};
    if (Conditional(&p, &flag) != 7 || p != 7) return 1;
    flag.is_ok = 1;
    if (Conditional(&p, &flag) != 8 || p != 8) return 2;
    return 0;
}
"""
    sync_lowering.verify_lowered_c(lowered, driver)
    symbol = _symbols(checked.gallina)
    proof = rf"""
Theorem reached_match_arm : forall x flag,
    let selected := match flag with inl _ => x | inr _ => {symbol("Bump")} x end in
    {symbol("Conditional")} x flag = selected /\ {symbol("Conditional")}_post_p x flag = selected.
Proof. intros x flag. destruct flag; split; reflexivity. Qed.
Print Assumptions reached_match_arm.
"""
    rocq_cache.replay_gallina("ReachedMatchReplay", checked.gallina, proof, expected_reports=1)


def cases() -> list[Case]:
    return [
        Case("save a value before a later call modifies its storage", _value_before_call, lane="toolchain"),
        Case("a shared argument still blocks the nested write", _shared_loan, lane="toolchain"),
        Case("ordered evaluation and guarded comparison across expression forms", _sibling_values, lane="toolchain"),
        Case("later reads and guarded writes follow the path taken", _later_read, lane="toolchain"),
        Case("a stale nonzero fact cannot discharge division", _stale_precondition, lane="toolchain"),
        Case("span writes save the earlier index before evaluating the value", _span_arguments, lane="toolchain"),
        Case("only the selected match arm writes", _conditional_match, lane="toolchain"),
    ]
