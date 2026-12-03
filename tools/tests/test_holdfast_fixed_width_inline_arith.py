# SPDX-License-Identifier: Apache-2.0
"""Rocq 9.3.0 + rocqchk replay and refusal tests for fixed-width inline integer order proofs."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.elaborate import _Elaborator
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import _BOOL, _INT_SPECS, _apps, _Binding, _constant, _term
from toolchain.proof_certificates import FixedWidthIntOrderProver

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _replay_assertions(module_name: str, source: bytes, expected_asserts: int) -> None:
    mod = elaborate.gallina_module_name(module_name)
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    gallina = elaborate.elaborate(source, parsed).gallina
    solver_ledger.check_kernel_profile(gallina)
    ensure(not solver_ledger.ledger(gallina), f"{module_name} declared unexpected solver axioms")
    assert_exports = [name for name in solver_ledger.math_exports(gallina) if "_assert_" in name]
    ensure(
        len(assert_exports) == expected_asserts,
        f"{module_name}: expected {expected_asserts} assertion witnesses, got {len(assert_exports)} ({assert_exports})",
    )
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in assert_exports) + "\n"
    rocq_cache.replay_gallina(
        module_name,
        gallina,
        consumers,
        expected_reports=expected_asserts,
        audit_module=mod,
        entries=(),
        prefix="holdfast-fixed-width-",
    )


def _unsigned_literal_chaining() -> None:
    source = b"""module FixedWidthUnsignedChain;

public usize UsizeThreshold(usize x)
{
    if (x < 4usize) {
        assert x <= 8usize;
    }
    return x;
}

public u32 U32Threshold(u32 n)
{
    if (n <= 10u32) {
        assert n < 16u32;
    }
    return n;
}

public u8 U8Threshold(u8 b)
{
    if (b >= 200u8) {
        assert b > 100u8;
    }
    return b;
}

public u16 U16Threshold(u16 w)
{
    if (w > 1000u16) {
        assert w >= 500u16;
    }
    return w;
}

public u64 U64MaxChain(u64 q)
{
    if (q < 18446744073709551615u64) {
        assert q <= 18446744073709551615u64;
    }
    return q;
}
"""
    _replay_assertions("FixedWidthUnsignedChain", source, 5)


def _signed_literal_chaining() -> None:
    source = b"""module FixedWidthSignedChain;

public i32 SignedNegativeChain(i32 d)
{
    if (d > -4i32) {
        assert d >= -10i32;
    }
    return d;
}

public i8 SignedCrossZero(i8 b)
{
    if (b <= -1i8) {
        assert b < 0i8;
    }
    return b;
}

public i16 SignedPositiveToNeg(i16 s)
{
    if (s >= 100i16) {
        assert s > -5i16;
    }
    return s;
}

public i64 Signed64Chain(i64 k)
{
    if (k < -9223372036854775807i64) {
        assert k <= 0i64;
        assert -9223372036854775808i64 <= k;
    }
    return k;
}
"""
    _replay_assertions("FixedWidthSignedChain", source, 5)


def _universal_width_bounds_and_unreachable() -> None:
    source = b"""module FixedWidthUniversalBounds;

public u8 BoundsU8(u8 x)
{
    assert 0u8 <= x;
    assert x <= 255u8;
    if (x > 255u8) {
        assert false;
    }
    return x;
}

public u16 BoundsU16(u16 x)
{
    assert 0u16 <= x;
    assert x <= 65535u16;
    return x;
}

public u32 BoundsU32(u32 x)
{
    assert 0u32 <= x;
    assert x <= 4294967295u32;
    return x;
}

public u64 BoundsU64(u64 x)
{
    assert 0u64 <= x;
    assert x <= 18446744073709551615u64;
    if (x > 18446744073709551615u64) {
        assert false;
    }
    return x;
}

public usize BoundsUsize(usize x)
{
    assert 0usize <= x;
    assert x <= 18446744073709551615usize;
    if (x < 0usize) {
        assert false;
    }
    return x;
}

public i8 BoundsI8(i8 x)
{
    assert -128i8 <= x;
    assert x <= 127i8;
    if (x < -128i8) {
        assert false;
    }
    if (x > 127i8) {
        assert false;
    }
    return x;
}

public i16 BoundsI16(i16 x)
{
    assert -32768i16 <= x;
    assert x <= 32767i16;
    return x;
}

public i32 BoundsI32(i32 x)
{
    assert -2147483648i32 <= x;
    assert x <= 2147483647i32;
    return x;
}

public i64 BoundsI64(i64 x)
{
    assert -9223372036854775808i64 <= x;
    assert x <= 9223372036854775807i64;
    if (x < -9223372036854775808i64) {
        assert false;
    }
    if (x > 9223372036854775807i64) {
        assert false;
    }
    return x;
}
"""
    _replay_assertions("FixedWidthUniversalBounds", source, 25)


def _unsigned_widening_bounds_and_mono() -> None:
    source = b"""module FixedWidthWidening;

public usize WideningAllBounds(u8 b, u16 w, u32 v)
{
    assert u16.From(b) <= 255u16;
    assert u32.From(b) <= 255u32;
    assert u64.From(b) <= 255u64;
    assert usize.From(b) <= 255usize;
    assert u32.From(w) <= 65535u32;
    assert u64.From(w) <= 65535u64;
    assert usize.From(w) <= 65535usize;
    assert u64.From(v) <= 4294967295u64;
    assert usize.From(v) <= 4294967295usize;
    if (usize.From(b) > 255usize) {
        assert false;
    }
    return usize.From(v);
}

public usize WideningMonoAndThresholds(u8 a, u8 b)
{
    if (a < b) {
        assert usize.From(a) < usize.From(b);
    }
    if (b <= 4u8) {
        assert usize.From(b) <= 8usize;
    }
    if (b < 4u8) {
        assert usize.From(b) < 4usize;
    }
    return usize.From(b);
}
"""
    _replay_assertions("FixedWidthWidening", source, 13)


def _strict_diseq_contradictions_and_budget() -> None:
    source = b"""module FixedWidthDiseqContra;

public u16 DirectEqNe(u16 x, u16 y)
{
    if (x == 5u16 && x != 5u16) {
        assert y == 0u16;
    }
    return y;
}

public u8 AntisymNe(u8 x, u8 y)
{
    if (x <= 4u8 && 4u8 <= x && x != 4u8) {
        assert y == 0u8;
    }
    return y;
}

public i32 FlippedEqNe(i32 a, i32 b, i32 c)
{
    if (a == b) {
        if (b != a) {
            assert c < 0i32;
        }
    }
    return c;
}

public u32 NeElseBranch(u32 a, u32 b)
{
    if (a != b) {
        return a;
    } else {
        assert a <= b;
        return b;
    }
}
"""
    _replay_assertions("FixedWidthDiseqContra", source, 4)

    # Direct FixedWidthIntOrderProver unit checks for eq==false/ne==true and strict MAX_INT_ORDER_STEPS.
    proto = _SurfaceSyntaxDecoder(b"module DirectOrderUnit;")
    elab = _Elaborator(proto)
    prover = FixedWidthIntOrderProver(elab)
    u32_spec = _INT_SPECS["u32"]
    a = _constant("a")
    b = _constant("b")
    c = _constant("c")
    d = _constant("d")
    for sym in (a, b, c, d):
        elab.constants[str(sym.value)] = _Binding(sym, u32_spec.const)
    goal = _apps(_constant("Eq"), _BOOL, _apps(_constant("int_lt_u32"), a, d), _term("bool", value=1))

    eq_ab = _Binding(_constant("h_eq"), _apps(_constant("Eq"), _BOOL, _apps(_constant("int_eq_u32"), a, b), _term("bool", value=1)))
    eq_ba_false = _Binding(_constant("h_ne"), _apps(_constant("Eq"), _BOOL, _apps(_constant("int_eq_u32"), b, a), _term("bool", value=0)))
    contra = prover.find_contradiction(goal, {}, (eq_ab, eq_ba_false))
    ensure(contra is not None, "find_contradiction missed eq==true vs reversed eq==false contradiction")

    p_ab = _Binding(_constant("p_ab"), _apps(_constant("Eq"), _BOOL, _apps(_constant("int_lt_u32"), a, b), _term("bool", value=1)))
    p_bc = _Binding(_constant("p_bc"), _apps(_constant("Eq"), _BOOL, _apps(_constant("int_lt_u32"), b, c), _term("bool", value=1)))
    p_cd = _Binding(_constant("p_cd"), _apps(_constant("Eq"), _BOOL, _apps(_constant("int_lt_u32"), c, d), _term("bool", value=1)))
    p_da = _Binding(_constant("p_da"), _apps(_constant("Eq"), _BOOL, _apps(_constant("int_le_u32"), d, a), _term("bool", value=1)))
    ensure(prover.prove(goal, {}, (p_ab, p_bc, p_cd), max_steps=1) is None, "prove bypassed max_steps=1 budget")
    ensure(prover.prove(goal, {}, (p_ab, p_bc, p_cd)) is not None, "prove failed within default MAX_INT_ORDER_STEPS")
    ensure(
        prover.find_contradiction(goal, {}, (p_ab, p_bc, p_cd, p_da), max_steps=1) is None,
        "find_contradiction bypassed max_steps=1 budget",
    )
    ensure(
        prover.find_contradiction(goal, {}, (p_ab, p_bc, p_cd, p_da)) is not None,
        "find_contradiction failed within default MAX_INT_ORDER_STEPS",
    )


def _negative_refusal_controls() -> None:
    controls: tuple[tuple[str, bytes], ...] = (
        (
            "unsound tighter bound",
            b"""module BadTighterBound;
public usize Bad(usize x)
{
    if (x <= 8usize) {
        assert x <= 4usize;
    }
    return x;
}
""",
        ),
        (
            "signed boundary confusion",
            b"""module BadSignedBoundary;
public i8 Bad(i8 s)
{
    if (s >= -10i8) {
        assert s >= -4i8;
    }
    return s;
}
""",
        ),
        (
            "fact leaked past if/else join",
            b"""module BadBranchLeak;
public usize Bad(usize x)
{
    var usize y = 0usize;
    if (x < 4usize) {
        y = 1usize;
    } else {
        y = 2usize;
    }
    assert x < 4usize;
    return y;
}
""",
        ),
        (
            "unjustified widening bound",
            b"""module BadWideningBound;
public usize Bad(u8 b)
{
    assert usize.From(b) <= 254usize;
    return usize.From(b);
}
""",
        ),
    )
    with parser.cached_build(ROOT) as compiled:
        for label, source in controls:
            parsed = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg=f"{label} must be refused") as raised:
                elaborate.elaborate(source, parsed)
            ensure(
                raised.exception.kind == "type"
                and "assertion could not be established" in raised.exception.message,
                f"unexpected refusal for {label}: {raised.exception}",
            )


def cases() -> list[Case]:
    return [
        Case("unsigned literal-threshold chaining with Rocq 9.3.0 + rocqchk", _unsigned_literal_chaining, lane="toolchain"),
        Case("signed literal-threshold chaining with Rocq 9.3.0 + rocqchk", _signed_literal_chaining, lane="toolchain"),
        Case("universal width bounds across u8..i64 with Rocq 9.3.0 + rocqchk", _universal_width_bounds_and_unreachable, lane="toolchain"),
        Case("unsigned widening bounds and monotonicity with Rocq 9.3.0 + rocqchk", _unsigned_widening_bounds_and_mono, lane="toolchain"),
        Case("strict disequality contradictions and step budget bounds", _strict_diseq_contradictions_and_budget, lane="toolchain"),
        Case("negative refusal controls refuse unsound fixed-width assertions", _negative_refusal_controls, lane="toolchain"),
    ]
