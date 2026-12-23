# SPDX-License-Identifier: Apache-2.0
"""Check left-to-right value observations against the synchronous C11 backend."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError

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
    module = elaborate.gallina_module_name("EvalOrder")
    exports = solver_ledger.math_exports(checked.gallina)

    def symbol(name: str) -> str:
        [export] = [e for e in exports if e.endswith(f"_{name}")]
        return f"{module}.{export}"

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


def _later_read() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for probe in (
            b"public byte After(ref byte p) => First(Bump(ref p), p);",
            b"public bool Both(ref byte p, bool go) => go && Bump(ref p) == 8u8;",
            b"public byte Choice(ref byte p, bool go) => if (go) Bump(ref p) else p;",
        ):
            source = SOURCE + probe
            parsed = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg="a stale write reached the proof model") as error:
                elaborate.elaborate(source, parsed)
            ensure("[PHASE0_TRIPWIRE:ELAB-CALL_STATE-45a26964]" in str(error.exception), str(error.exception))


def cases() -> list[Case]:
    return [
        Case("save a value before a later call modifies its storage", _value_before_call, lane="toolchain"),
        Case("a shared argument still blocks the nested write", _shared_loan, lane="toolchain"),
        Case("ordered evaluation and guarded comparison across expression forms", _sibling_values, lane="toolchain"),
        Case("later reads and guarded writes follow the path taken", _later_read, lane="toolchain"),
    ]
