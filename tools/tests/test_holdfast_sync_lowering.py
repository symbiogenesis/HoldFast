# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25az general synchronous lowering to freestanding C11/Clight."""

from __future__ import annotations

import json
import os
from dataclasses import replace
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import (
    elaborate,
    env,
    first_slice,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _parse_and_elaborate(source: bytes) -> tuple[object, CheckedElaboration]:
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    return parsed, checked


def _multi_feature_client_case() -> None:
    source = b"""module SyncMultiFeature;

public union Shape
{
    Empty;
    Rect(u32 Width, u32 Height);
    Circle(u32 Radius);
}

public record Point(i32 X, i32 Y);

public record Box(Point Origin, u32 Size)
    invariant PosSize: Size >= 1u32;

public interface IDispose
{
    Unit Dispose(ref This value);
}

public record LogHandle(byte Id, Span<byte> Log, usize Slot)
    invariant Log.CanRead && Log.CanWrite && Slot < Log.Length;

public impl LogHandle : IDispose
{
    public Unit Dispose(ref LogHandle value)
    {
        var logBuf = value.Log;
        logBuf[value.Slot] = value.Id;
        return ();
    }
}

public Result<u32, ArithmeticError> CheckedStep(u32 a, u32 b)
{
    let sum = u32.CheckedAdd(a, b)?;
    let diff = u32.CheckedSub(sum, 1u32)?;
    let sh = diff.CheckedShiftLeft(1usize)?;
    let q = HoldFast.Numerics.CheckedDiv(sh, 2u32)?;
    return Ok(q);
}

public u32 ArithmeticAndRecords(u32 x, u8 small)
    requires x <= 1000u32
{
    let w = x.WrappingAdd(u32.Max);
    let neg_w = 1u32.WrappingNeg();
    let sat = 250u8.SaturatingAdd(20u8);
    let ssub = 5u8.SaturatingSub(10u8);
    let widened = u32.From(small);
    let sh = x.ShiftLeft(1usize);
    let shr = sh.ShiftRight(1usize);

    let p0 = Point(3i32, -4i32);
    let p1 = p0 with { Y = 7i32 };
    var box = Box(p1, 4u32);
    open (ref box) lifts PosSize
    {
        box.Size = 0u32;
        box.Size = 5u32;
    }

    let sh_val = Circle(3u32);
    let area = match (sh_val)
    {
        Empty => 0u32,
        Rect(rw, rh) => rw.WrappingMul(rh),
        Circle(r) => r.WrappingMul(r)
    };

    var u32 total = w.WrappingAdd(neg_w).WrappingAdd(u32.From(sat)).WrappingAdd(u32.From(ssub));
    total = total.WrappingAdd(widened).WrappingAdd(shr).WrappingAdd(box.Size).WrappingAdd(area);
    if (p1.X == 3i32 && p1.Y == 7i32) {
        total = total.WrappingAdd(10u32);
    }
    return total;
}

public Result<u8, ConversionError> ConvertSmall(u32 v) => u8.TryFrom(v);

public Result<char, ConversionError> ConvertChar(u32 cp) => char.TryFrom(cp);

public u32 LoopsAndExits()
{
    var u32 acc = 0u32;
    foreach (let i in 0usize..5usize)
    {
        if (i == 1usize) { continue; }
        else if (i == 4usize) { break; }
        else { acc = acc.WrappingAdd(10u32); }
    }
    var u32 k = 0u32;
    while (k < 4u32)
        invariant k <= 4u32
        decreases 4u32 - k
    {
        k += 1u32;
        if (k == 3u32) { break; }
        else { acc = acc.WrappingAdd(1u32); }
    }
    return acc;
}

public Result<u32, ArithmeticError> UsingExits(Span<byte> log, u32 mode, u32 a, u32 b)
    requires log.CanRead && log.CanWrite && log.Length >= 4usize
{
    var logMut = log;
    logMut.Fill(0usize, 4usize, 0x00u8);
    {
        using let h1 = LogHandle(0xA1u8, log, 0usize);
        using (let h2 = LogHandle(0xB2u8, log, 1usize)) {
            if (mode == 1u32) {
                return Ok(77u32);
            }
            if (mode == 2u32) {
                return Ok(CheckedStep(a, b)?);
            }
            let _fall = 0u32;
        }
        var logTail = log;
        logTail[2usize] = 0xCCu8;
    }
    return Ok(99u32);
}
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)

    driver_c = """\
#include <stdio.h>
int main(void) {
    unsigned char backing[16] = {0};
    struct holdfast_span_byte log_span = {0UL, 0UL, 8UL, 1, 1, 1};
    struct holdfast_result_u32_arith cs_ok = {0};
    struct holdfast_result_u32_arith cs_err = {0};
    struct holdfast_result_u8_conv conv_ok = {0};
    struct holdfast_result_u8_conv conv_err = {0};
    struct holdfast_result_char_conv ch_ok = {0};
    struct holdfast_result_char_conv ch_err = {0};
    struct holdfast_result_u32_arith u_norm = {0};
    struct holdfast_result_u32_arith u_ret = {0};
    struct holdfast_result_u32_arith u_err = {0};

    CheckedStep(&cs_ok, 10u, 5u);
    CheckedStep(&cs_err, 0xFFFFFFFFu, 1u);
    unsigned int ar = ArithmeticAndRecords(12u, 3u);
    ConvertSmall(&conv_ok, 200u);
    ConvertSmall(&conv_err, 300u);
    ConvertChar(&ch_ok, 0x1F600u);
    ConvertChar(&ch_err, 0xD800u);
    unsigned int lp = LoopsAndExits();

    UsingExits(backing, &u_norm, &log_span, 0u, 1u, 2u);
    unsigned char n0 = backing[0], n1 = backing[1], n2 = backing[2];

    UsingExits(backing, &u_ret, &log_span, 1u, 1u, 2u);
    unsigned char r0 = backing[0], r1 = backing[1], r2 = backing[2];

    UsingExits(backing, &u_err, &log_span, 2u, 0xFFFFFFFFu, 1u);
    unsigned char e0 = backing[0], e1 = backing[1], e2 = backing[2];

    printf("cs=%d:%u,%d:%d ar=%u conv=%d:%u,%d ch=%d:%u,%d lp=%u\\n",
           cs_ok.is_ok, cs_ok.ok, cs_err.is_ok, cs_err.err, ar,
           conv_ok.is_ok, (unsigned int)conv_ok.ok, conv_err.is_ok,
           ch_ok.is_ok, ch_ok.ok, ch_err.is_ok, lp);
    printf("using_norm=%d:%u:%02x,%02x,%02x using_ret=%d:%u:%02x,%02x,%02x using_err=%d:%d:%02x,%02x,%02x\\n",
           u_norm.is_ok, u_norm.ok, n0, n1, n2,
           u_ret.is_ok, u_ret.ok, r0, r1, r2,
           u_err.is_ok, u_err.err, e0, e1, e2);
    return 0;
}
"""
    exec_report = sync_lowering.verify_lowered_c(lowered, driver_c)
    stdout = str(exec_report["stdout"])
    # ArithmeticAndRecords(12, 3):
    # w = 12 + 0xFFFFFFFF = 11; neg_w = 0xFFFFFFFF (-1); sat = 255; ssub = 0;
    # widened = 3; shr = 12; box.Size = 5; area = 9; + 10 = 11 - 1 + 255 + 0 + 3 + 12 + 5 + 9 + 10 = 304
    # LoopsAndExits(10): i in 0,2,3 -> 30; k=1 (+1), k=2 (+1), k=3 (break) -> 32
    expected = (
        "cs=1:14,0:1 ar=304 conv=1:200,0 ch=1:128512,0 lp=32\n"
        "using_norm=1:99:a1,b2,cc using_ret=1:77:a1,b2,00 using_err=0:1:a1,b2,00\n"
    )
    ensure(stdout == expected, f"multi-feature output mismatch:\nexpected: {expected!r}\ngot:      {stdout!r}")

    # Verify reverse-order Dispose emission in C source for UsingExits: h2 must appear before h1 on exits
    idx_norm_h2 = lowered.c_source.find("hf_dispose_LogHandle(backing, &h2);")
    idx_norm_h1 = lowered.c_source.find("hf_dispose_LogHandle(backing, &h1);")
    ensure(0 < idx_norm_h2 < idx_norm_h1, "Dispose must be emitted in reverse declaration order (h2 before h1)")


def _shadowed_names() -> None:
    source = b"""module Shadow;
public const bool x = false;
public const bool saved = x;
public union State { Ready; Busy; }
public bool Identity(bool x) => x;
public bool Constructor(bool Ready) => Ready;
public bool Builtin(bool Overflow) => Overflow;
public bool Local() { let x = !x; return x && !saved; }
public bool Keywords(bool switch, bool switch_) {
    var volatile = switch;
    volatile = volatile && !switch_;
    return volatile;
}
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    sync_lowering.verify_lowered_c(lowered, """
int main(void) {
    return Identity(0) || !Identity(1) || Constructor(0) || !Constructor(1)
        || Builtin(0) || !Builtin(1) || !Local() || !Keywords(1, 0) || Keywords(1, 1);
}
""")


def _signed_remainder() -> None:
    source = b"""module Remainder;
public i32 Rem32(i32 x, i32 y) requires y != 0i32 => x % y;
public i64 Rem64(i64 x, i64 y) requires y != 0i64 => x % y;
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    sync_lowering.verify_lowered_c(lowered, """
int main(void) {
    return Rem32(-2147483647 - 1, -1) != 0 || Rem64(-9223372036854775807L - 1L, -1L) != 0L
        || Rem32(-7, 3) != -1 || Rem64(7L, -3L) != 1L;
}
""")


def _pattern_expression_bindings() -> None:
    source = b"""module Bindings;
public bool Guard(bool x) => match (x) {
    y when y => true,
    z when (if (z) false else true) => false,
    _ => true,
};
public bool Test(bool x) => x is y && y;
public bool Branch(bool x) => if (x is y) y else false;
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    sync_lowering.verify_lowered_c(lowered, """
int main(void) {
    return Guard(0) || !Guard(1) || Test(0) || !Test(1) || Branch(0) || !Branch(1);
}
""")


def _closed_pattern_conveniences() -> None:
    source = b"""module ClosedPatterns;
public union Status { Ready; Complete; Failed; }
private u32 Choose(Status status) => match (status) {
    Ready or Complete => 1u32,
    Failed => 2u32,
};
private u32 Negate(Status status) {
    if (status is not Failed) { return 3u32; }
    else { return 4u32; }
}
private bool NotFailed(Status status) => status is not Failed;
public bool ExprCheck() => NotFailed(Ready) && !NotFailed(Failed);
private Unit Init(out u32 value) { value = 10u32; }
public u32 Evaluate()
    ensures result == 23u32
{
    Init(out let count);
    return count + Choose(Ready) + Choose(Complete) + Choose(Failed)
        + Negate(Ready) + Negate(Complete) + Negate(Failed) - 1u32;
}
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver = """#include <stdio.h>
int main(void) { printf("%u:%d\\n", Evaluate(), ExprCheck()); return 0; }
"""
    report = sync_lowering.verify_lowered_c(lowered, driver)
    ensure(report["stdout"] == "23:1\n", f"closed pattern/output local behavior: {report['stdout']!r}")
    with parser.cached_build(ROOT) as compiled:
        for invalid, expected in (
            (source.replace(b"Ready or Complete", b"other or Complete"), "must bind the same names"),
            (source.replace(b"status is not Failed", b"status is not other"), "cannot introduce bindings"),
            (source.replace(b"Ready or Complete =>", b"Ready or Complete when true =>"), "once-only guard"),
            (source.replace(b"return count +", b"count = 11u32; return count +"), "immutable"),
        ):
            with raises(HoldFastError, msg="invalid closed pattern or immutable output succeeded") as raised:
                elaborate.elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            ensure(expected in raised.exception.message, f"wrong refusal: {raised.exception}")


def _proof_erasure_byte_identity_case() -> None:
    base = b"""module ProofErasureTest;

public u32 Compute(u32 a, u32 b)
    requires a <= 100u32 && b <= 100u32
    ensures result >= a
{
    let s = a + b;
    /*PROOF_SLOT*/
    return s;
}
"""
    clean_src = base.replace(b"/*PROOF_SLOT*/", b"")
    proof_src = base.replace(
        b"/*PROOF_SLOT*/",
        b"assert s == a + b;\n    proof {\n        assert s == a + b;\n    }",
    )

    clean_parsed, clean_checked = _parse_and_elaborate(clean_src)
    proof_parsed, proof_checked = _parse_and_elaborate(proof_src)

    clean_low = sync_lowering.lower_module(clean_src, clean_parsed, checked=clean_checked)
    proof_low = sync_lowering.lower_module(proof_src, proof_parsed, checked=proof_checked)

    ensure(
        clean_low.c_source == proof_low.c_source,
        "adding assert and proof { ... } blocks must produce byte-identical lowered C",
    )
    proof_sites = proof_low.receipt["erased_proof_sites"]
    clean_sites = clean_low.receipt["erased_proof_sites"]
    ensure(
        isinstance(proof_sites, list) and isinstance(clean_sites, list) and len(proof_sites) > len(clean_sites),
        "expected erased_proof_sites to record assert and proof blocks",
    )
    erased_maps = [e for e in proof_low.source_map if e["rule_family"] == "erased_proof"]
    ensure(len(erased_maps) >= 2, f"expected erased_proof entries in source_map, got {erased_maps!r}")

    driver_c = """\
#include <stdio.h>
int main(void) {
    printf("%u\\n", Compute(17u, 25u));
    return 0;
}
"""
    res_clean = sync_lowering.verify_lowered_c(clean_low, driver_c)
    res_proof = sync_lowering.verify_lowered_c(proof_low, driver_c)
    ensure(res_clean["stdout"] == "42\n" and res_proof["stdout"] == "42\n", "proof erasure execution mismatch")


def _text_builder_interpolation_rollback() -> None:
    source = b"""module TextRollback;

public TextBuilder<9> Start()
{
    let TextBuilder<9> tb = TextBuilder.Empty();
    return tb.Write($"A");
}

public Unit Append(ref TextBuilder<9> tb, bool value)
{
    tb.Write($"B{value}\\0\\u{E9}");
    return ();
}

public TextBuilder<9> WithSuffix(TextBuilder<9> tb, bool value) => tb.Write($"B{value}\\0\\u{E9}");
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)

    driver_c = r"""
#include <stdio.h>
#include <string.h>
int main(void) {
    struct holdfast_text_builder exact;
    Start(&exact);
    struct holdfast_text_builder overflow = exact;
    const unsigned char prefix[] = {'A'};
    const unsigned char expected[] = {'A', 'B', 't', 'r', 'u', 'e', 0U, 0xc3U, 0xa9U};
    printf("initial %d %lu %d\n", exact.fits, exact.written,
           memcmp(exact.bytes, prefix, sizeof prefix) == 0);
    struct holdfast_text_builder copy;
    WithSuffix(&copy, &exact, 1);
    if (!copy.fits || copy.written != sizeof expected || memcmp(copy.bytes, expected, sizeof expected)) return 1;
    if (!exact.fits || exact.written != 1 || memcmp(exact.bytes, overflow.bytes, sizeof exact.bytes)) return 2;
    WithSuffix(&copy, &exact, 0);
    if (copy.fits || copy.written != 1 || memcmp(copy.bytes, overflow.bytes, sizeof copy.bytes)) return 3;
    if (!exact.fits || exact.written != 1 || memcmp(exact.bytes, overflow.bytes, sizeof exact.bytes)) return 4;
    Append(&exact, 1);
    printf("exact %d %lu %d\n", exact.fits, exact.written,
           memcmp(exact.bytes, expected, sizeof expected) == 0);
    struct holdfast_text_builder before = overflow;
    Append(&overflow, 0);
    printf("overflow %d %lu %d %d\n", overflow.fits, overflow.written,
           overflow.capacity == before.capacity,
           memcmp(overflow.bytes, before.bytes, sizeof overflow.bytes) == 0);
    return 0;
}
"""
    result = sync_lowering.verify_lowered_c(lowered, driver_c)
    expected = "initial 1 1 1\nexact 1 9 1\noverflow 0 1 1 1\n"
    ensure(result["stdout"] == expected, f"TextBuilder mismatch: {result['stdout']!r}")


def _text_builder_preflight() -> None:
    source = """module DirectAppend;
public TextBuilder<6> Fresh(byte value) =>
    TextBuilder<6>.Empty().Write($"é").Write($"={value}");
public Unit Append(ref TextBuilder<6> tb, byte value) {
    tb.Write($"={value}");
    return ();
}
public Unit Scalar(ref TextBuilder<6> tb, char value)
    requires value <= 'Z'
{
    tb.Write($"!{value}?");
    return ();
}
""".encode()
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    ensure(lowered.c_source.count("struct holdfast_text_builder hf_tmp_") == 1,
           "the fresh chain should need one private result and neither ref write should allocate a builder")
    operations = cast("list[dict[str, object]]", lowered.receipt["operation_receipts"])
    writes = [op for op in operations if op["holdfast_op"] == "TextBuilder.Write"]
    ensure(len(writes) == 4 and all(
        op["c_symbol"] == "holdfast_sync_tb_begin"
        and op["rocq_theorem"] == "RuntimePrimitives.tb_write_preflight_equivalent" for op in writes
    ), "direct writes lost the source operation or the checked preflight law")
    bounded = [op for op in operations if op["holdfast_op"] == "TextBuilder.WriteBound"]
    ensure(sorted(str(op["declaration"]) for op in bounded) == ["Append", "Fresh"] and all(
        op["rocq_theorem"] == "RuntimePrimitives.tb_write_bounded_equivalent" for op in bounded
    ), "only complete templates with proven bounds can bypass exact measurement")
    driver = r"""
#include <stdio.h>
#include <string.h>
int main(void) {
    struct holdfast_text_builder tb;
    Fresh(&tb, 255U);
    if (!tb.fits || tb.capacity != 6 || tb.written != 6 || memcmp(tb.bytes, "\xc3\xa9=255", 6)) return 1;
    for (unsigned int n = 0; n <= 255; ++n) {
        char suffix[5];
        unsigned long length = (unsigned long)snprintf(suffix, sizeof suffix, "=%u", n);
        for (unsigned long start = 0; start <= 6; ++start) {
            for (int prior = 0; prior <= 1; ++prior) {
                holdfast_sync_tb_init(&tb, 6);
                memset(tb.bytes, 'A', sizeof tb.bytes);
                tb.written = start;
                tb.fits = prior;
                struct holdfast_text_builder want = tb;
                want.fits = prior && start + length <= 6;
                if (want.fits) {
                    memcpy(want.bytes + start, suffix, length);
                    want.written += length;
                }
                Append(&tb, (unsigned char)n);
                if (tb.fits != want.fits || tb.written != want.written || tb.capacity != 6 ||
                    memcmp(tb.bytes, want.bytes, sizeof tb.bytes)) return 2;
            }
        }
    }
    holdfast_sync_tb_init(&tb, 6);
    Scalar(&tb, 'Z');
    if (!tb.fits || tb.written != 3 || memcmp(tb.bytes, "!Z?", 3)) return 3;
    /* Negative controls for malformed scalars at the C boundary. */
    const unsigned int invalid[] = {0xD800U, 0x110000U, 0x200000U};
    for (unsigned int i = 0; i < 3; ++i) {
        holdfast_sync_tb_init(&tb, 6);
        struct holdfast_text_builder before = tb;
        Scalar(&tb, invalid[i]);
        if (tb.fits || tb.written || memcmp(tb.bytes, before.bytes, sizeof tb.bytes)) return 4;
    }
    return 0;
}
"""
    sync_lowering.verify_lowered_c(lowered, driver)
    for marker, fault in (
        ("cursor->next = write ?", "cursor->next = (write || !write) ?"),
        ("holdfast_tb_has_room((tb), 4UL)", "holdfast_tb_has_room((tb), 3UL)"),
    ):
        ensure(lowered.c_source.count(marker) == 1, f"could not isolate preflight guard {marker}")
        faulty = replace(lowered, c_source=lowered.c_source.replace(marker, fault))
        with raises(sync_lowering.NativeExitError, msg=f"oracle missed {fault}"):
            sync_lowering.verify_lowered_c(faulty, driver)


def _text_builder_capacity() -> None:
    source = f"""module BuilderCapacity;
TextBuilder<2> Append(TextBuilder<2> b) => b.Write($"xyz");
public TextBuilder<0> Zero() => TextBuilder.Empty().Write($"z");
public TextBuilder<2> Small() => Append(TextBuilder.Empty());
public TextBuilder<256> Exact() => TextBuilder<256>.Empty().Write($"{'x' * 256}");
""".encode()
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver = r"""
#include <stdio.h>
int main(void) {
    struct holdfast_text_builder zero, small, exact;
    Zero(&zero);
    Small(&small);
    Exact(&exact);
    unsigned long matched = 0;
    for (unsigned long i = 0; i < exact.written; ++i)
        matched += exact.bytes[i] == 'x';
    printf("%lu %d %lu\n", zero.capacity, zero.fits, zero.written);
    printf("%lu %d %lu\n", small.capacity, small.fits, small.written);
    printf("%lu %d %lu %lu\n", exact.capacity, exact.fits, exact.written, matched);
    return 0;
}
"""
    expected = "0 0 0\n2 0 0\n256 1 256 256\n"
    ensure(sync_lowering.verify_lowered_c(lowered, driver)["stdout"] == expected,
           "C11 builder disagrees with the checked capacity or exact-fit bytes")
    operations = cast("list[dict[str, object]]", lowered.receipt["operation_receipts"])
    receipts = [row for row in operations if row["holdfast_op"] == "TextBuilder.Empty"]
    ensure(len(receipts) == 3 and all(row["c_symbol"] == "holdfast_sync_tb_init" for row in receipts),
           "builder construction receipt does not identify the emitted initializer")

    module = elaborate.gallina_module_name("BuilderCapacity")
    exports = solver_ledger.math_exports(checked.gallina)
    proof = []
    for name, capacity, fits, written in (("Zero", 0, "false", 0), ("Small", 2, "false", 0), ("Exact", 256, "true", 256)):
        [render] = [export for export in exports if export.endswith(f"_{name}")]
        proof.append(f"Example observed_{name} : holdfast_Fits {capacity} ({module}.{render} tt) = {fits} /\\ "
                     f"holdfast_Written {capacity} ({module}.{render} tt) = {written} := conj eq_refl eq_refl.\n"
                     f"Print Assumptions observed_{name}.\n")
    rocq_cache.replay_gallina("BuilderCapacityReplay", checked.gallina, "".join(proof), expected_reports=len(proof))

    for expression in (
        b"public TextBuilder<257> Build() => TextBuilder.Empty();",
        b"public bool Build() { let b = TextBuilder<257>.Empty(); return b.Fits; }",
    ):
        over = b"module TooWide;\n" + expression + b"\n"
        over_parsed, over_checked = _parse_and_elaborate(over)
        with raises(ValueError, msg="unrepresentable TextBuilder capacity accepted") as failure:
            sync_lowering.lower_module(over, over_parsed, checked=over_checked)
        ensure("C11 TextBuilder capacity 257 exceeds 256 bytes" in str(failure.exception), str(failure.exception))


def _text_builder_interpolation_hole_effects() -> None:
    source = b"""module TextHoleEffects;

bool Tick(ref u8 count)
{
    count = count.WrappingAdd(1u8);
    return count == 1u8;
}

public TextBuilder<10> Start()
{
    let TextBuilder<10> tb = TextBuilder.Empty();
    return tb.Write($"A");
}

public Unit Append(ref TextBuilder<10> tb, ref u8 count, bool addPrefix)
{
    if (addPrefix) {
        tb.Write($"BCDEFG");
    }
    tb.Write($"{Tick(ref count)}{Tick(ref count)}");
    return ();
}
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver_c = r"""
#include <stdio.h>
#include <string.h>
int main(void) {
    struct holdfast_text_builder exact;
    Start(&exact);
    struct holdfast_text_builder overflow = exact;
    unsigned char count = 0U;
    Append(&exact, &count, 0);
    printf("exact %u %d %lu %d\n", (unsigned int)count, exact.fits, exact.written,
           memcmp(exact.bytes, "Atruefalse", 10U) == 0);

    count = 0U;
    Append(&overflow, &count, 1);
    unsigned char expected[HOLDFAST_TB_INLINE_MAX] = "ABCDEFG";
    printf("overflow %u %d %lu %d\n", (unsigned int)count, overflow.fits,
           overflow.written, memcmp(overflow.bytes, expected, sizeof expected) == 0);

    count = 0U;
    Append(&overflow, &count, 0);
    printf("prior overflow %u %d %lu %d\n", (unsigned int)count, overflow.fits,
           overflow.written, memcmp(overflow.bytes, expected, sizeof expected) == 0);
    return 0;
}
"""
    result = sync_lowering.verify_lowered_c(lowered, driver_c)
    expected = "exact 2 1 10 1\noverflow 2 0 7 1\nprior overflow 2 0 7 1\n"
    ensure(result["stdout"] == expected, f"interpolation evaluation mismatch: {result['stdout']!r}")


def _text_builder_byte_digits(
    formats: tuple[tuple[str, int], ...],
    boundaries: tuple[int, ...],
    *,
    c_faults: tuple[tuple[str, str], ...] = (),
) -> None:
    definitions = ["module ByteDigits;\n"]
    calls = []
    for spec, capacity in formats:
        hole = f"{{value:{spec}}}"
        unprefixed_hole = "{value}" if spec == "d" else hole
        definitions.append(f"""
public TextBuilder<{capacity}> Render{spec}(byte value, bool prefix)
{{
    var TextBuilder<{capacity}> tb = TextBuilder.Empty();
    if (prefix) {{
        tb.Write($"!");
        return tb.Write($"{hole}");
    }}
    return tb.Write($"{unprefixed_hole}");
}}
""")
        calls.append(f"    observe(Render{spec});\n")
    source = "".join(definitions).encode("ascii")
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver = r"""
#include <stdio.h>
static void observe(void (*render)(struct holdfast_text_builder *, unsigned char, int)) {
    for (unsigned int value = 0; value < 256; ++value) {
        for (int prefix = 0; prefix <= 1; ++prefix) {
            struct holdfast_text_builder tb;
            render(&tb, (unsigned char)value, prefix);
            printf("%d %lu ", tb.fits, tb.written);
            for (unsigned long i = 0; i < tb.capacity; ++i) printf("%02x", (unsigned int)tb.bytes[i]);
            putchar('\n');
        }
    }
}
int main(void) {
""" + "".join(calls) + "    return 0;\n}\n"
    expected_lines = []
    proofs = []
    exports = solver_ledger.math_exports(checked.gallina)
    module = elaborate.gallina_module_name("ByteDigits")
    for spec, capacity in formats:
        [render] = [name for name in exports if name.endswith(f"_Render{spec}")]
        python_spec = spec if len(spec) == 1 else f"0{spec[1:]}{spec[0]}"
        for value in range(256):
            for prefixed in (False, True):
                prefix = b"!" if prefixed else b""
                data = prefix + format(value, python_spec).encode("ascii")
                fits = len(data) <= capacity
                written = data if fits else prefix
                expected_lines.append(f"{int(fits)} {len(written)} {written.hex().ljust(2 * capacity, '0')}")
                if value in boundaries:
                    seq = "(holdfast_Seq_Empty nat)"
                    for byte in reversed(written):
                        seq = f"(holdfast_Seq_Cons nat {byte} {seq})"
                    name = f"digits_{spec}_{value}_{int(prefixed)}"
                    proofs.append(
                        f"Example {name} : {module}.{render} (holdfast_mk_int 0 (holdfast_nat_to_bits 8 {value})) "
                        f"{str(prefixed).lower()} = holdfast_text_builder {capacity} {str(fits).lower()} {seq} := eq_refl.\n"
                        f"Print Assumptions {name}.\n"
                    )
    expected = "\n".join(expected_lines) + "\n"
    result = sync_lowering.verify_lowered_c(lowered, driver)
    ensure(result["stdout"] == expected, f"lowered {formats} bytes or rollback differ")
    for original, fault in c_faults:
        ensure(lowered.c_source.count(original) == 1, f"could not isolate lowered hex formatter text {original!r}")
        changed = replace(lowered, c_source=lowered.c_source.replace(original, fault))
        result = sync_lowering.verify_lowered_c(changed, driver)
        ensure(result["stdout"] != expected, f"native oracle missed formatter fault {fault!r}")
    rocq_cache.replay_gallina("ByteDigitReplay", checked.gallina, "".join(proofs), expected_reports=len(proofs))


def _text_builder_decimal_bytes() -> None:
    _text_builder_byte_digits((("d", 3),), (0, 9, 10, 99, 100, 255))


def _text_builder_binary_bytes() -> None:
    _text_builder_byte_digits((("b", 8),), (0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255))
    invalid = b"""module BadFormat;
public TextBuilder<8> Show(byte value) {
    var TextBuilder<8> tb = TextBuilder.Empty();
    return tb.Write($"{value:b2}");
}
"""
    with raises(HoldFastError, msg="unrecognized binary width specifier was accepted") as raised:
        _parse_and_elaborate(invalid)
    ensure("unsupported format specifier 'b2'" in raised.exception.message, str(raised.exception))


def _text_builder_hexadecimal_bytes() -> None:
    _text_builder_byte_digits(
        (("x", 2), ("x2", 2), ("x4", 4), ("x8", 8), ("X", 2), ("X2", 2), ("X4", 4), ("X8", 8)),
        (0, 1, 9, 10, 15, 16, 26, 175, 255),
        c_faults=(("0123456789ABCDEF", "0123456789abcdef"),
                  ("rev[n++] = (unsigned char)'0';", "rev[n++] = (unsigned char)'1';")),
    )
    source = b"""module BadFormat;
public TextBuilder<4> Show(u8 value) {
    var TextBuilder<4> tb = TextBuilder.Empty();
    return tb.Write($"{value:x}");
}
"""
    for invalid, message in (
        (source.replace(b":x}", b":x3}"), "unsupported format specifier 'x3'"),
        (source.replace(b"u8 value", b"i8 value"), "format 'x' needs a concrete value for a i8 hole"),
    ):
        with raises(HoldFastError, msg="unsupported hexadecimal format was accepted") as raised:
            _parse_and_elaborate(invalid)
        error = raised.exception
        ensure(error.kind == "type" and error.line == 4 and message in error.message, str(error))


def _text_builder_signed_decimal() -> None:
    definitions = ["module SignedDecimal;\n"]
    driver = [r"""
#include <stdio.h>
static void observe(const struct holdfast_text_builder *tb) {
    printf("%d %lu ", tb->fits, tb->written);
    for (unsigned long i = 0; i < tb->capacity; ++i) printf("%02x", (unsigned int)tb->bytes[i]);
    putchar('\n');
}
int main(void) {
    struct holdfast_text_builder tb;
"""]
    cases_by_width: dict[int, tuple[int, int, list[int]]] = {}
    for width, c_type, suffix, tag in ((32, "int", "", 7), (64, "long", "L", 8)):
        minimum = -(1 << (width - 1))
        maximum = -minimum - 1
        capacity = len(str(minimum))
        values = {minimum, minimum + 1, maximum - 1, maximum, -1, 0, 1}
        for power in (10**n for n in range(1, len(str(maximum)))):
            for value in (power - 1, power, power + 1):
                values.update((-value, value))
        ordered = sorted(values)
        cases_by_width[width] = (capacity, tag, ordered)
        definitions.append(f"""
public TextBuilder<{capacity}> Render{width}(i{width} value, bool prefix)
{{
    var TextBuilder<{capacity}> tb = TextBuilder.Empty();
    if (prefix) {{
        tb.Write($"!");
        return tb.Write($"{{value:d}}");
    }}
    return tb.Write($"{{value}}");
}}
""")
        items = [f"({minimum + 1}{suffix} - 1{suffix})", *(f"{value}{suffix}" for value in ordered[1:])]
        driver.append(f"""
    static const {c_type} values{width}[] = {{{", ".join(items)}}};
    for (unsigned long i = 0; i < sizeof(values{width}) / sizeof(values{width}[0]); ++i) {{
        for (int prefix = 0; prefix <= 1; ++prefix) {{
            Render{width}(&tb, values{width}[i], prefix);
            observe(&tb);
        }}
    }}
""")
    driver.append("    return 0;\n}\n")
    source = "".join(definitions).encode("ascii")
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    exports = solver_ledger.math_exports(checked.gallina)
    module = elaborate.gallina_module_name("SignedDecimal")
    expected = []
    proofs = []
    for width, (capacity, tag, values) in cases_by_width.items():
        [render] = [name for name in exports if name.endswith(f"_Render{width}")]
        proof_values = set(values[:2] + values[-2:] + [-101, -100, -99, -10, -9, -1, 0, 1, 9, 10, 99, 100, 101])
        for index, value in enumerate(values):
            for prefixed in (False, True):
                prefix = b"!" if prefixed else b""
                text = prefix + str(value).encode("ascii")
                fits = len(text) <= capacity
                written = text if fits else prefix
                expected.append(f"{int(fits)} {len(written)} {written.hex().ljust(2 * capacity, '0')}\n")
                if value not in proof_values:
                    continue
                bits = "holdfast_bnil"
                for bit in reversed(f"{value % (1 << width):0{width}b}"):
                    bits = f"(holdfast_bcons {'true' if bit == '1' else 'false'} {bits})"
                sequence = "(holdfast_Seq_Empty nat)"
                for byte in reversed(written):
                    sequence = f"(holdfast_Seq_Cons nat {byte} {sequence})"
                name = f"signed_{width}_{index}_{int(prefixed)}"
                proofs.append(f"""
Example {name} : {module}.{render} (holdfast_mk_int {tag} {bits}) {str(prefixed).lower()}
    = holdfast_text_builder {capacity} {str(fits).lower()} {sequence}.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions {name}.
""")
    witness = "".join(expected)
    program = "".join(driver)
    ensure(sync_lowering.verify_lowered_c(lowered, program)["stdout"] == witness,
           "signed decimal interpolation disagrees with the decimal oracle")
    prelude, c_function, formatters = lowered.c_source.partition("static inline int holdfast_sync_tb_write_i32(")
    ensure(bool(c_function), "missing signed decimal lowering helper")
    for correct, fault in (
        ("mag = (0UL - (unsigned long)(unsigned int)val) & 0xFFFFFFFFUL;",
         "mag = (0UL - (unsigned long)(unsigned int)val) & 0x7FFFFFFFUL;"),
        ("mag = 0UL - (unsigned long)val;",
         "mag = (0UL - (unsigned long)val) & 0x7FFFFFFFFFFFFFFFUL;"),
    ):
        ensure(formatters.count(correct) == 1, f"could not isolate signed magnitude: {correct}")
        mutated = replace(lowered, c_source=prelude + c_function + formatters.replace(correct, fault))
        ensure(sync_lowering.verify_lowered_c(mutated, program)["stdout"] != witness,
               f"decimal oracle missed signed minimum mutation: {fault}")
    rocq_cache.replay_gallina("SignedDecimalReplay", checked.gallina, "".join(proofs), expected_reports=len(proofs))
    for spec in (b"x", b"b"):
        invalid = source.replace(b"{value:d}", b"{value:" + spec + b"}")
        with raises(HoldFastError, msg="symbolic signed nondecimal formatting was accepted") as rejected:
            _parse_and_elaborate(invalid)
        ensure(f"format '{spec.decode()}' needs a concrete value for a i32 hole" in rejected.exception.message,
               str(rejected.exception))


def _text_builder_unsigned_decimal() -> None:
    definitions = ["module UnsignedDecimal;\n"]
    driver = [r"""
#include <stdio.h>
static void observe(const struct holdfast_text_builder *tb) {
    printf("%d %lu ", tb->fits, tb->written);
    for (unsigned long i = 0; i < tb->capacity; ++i) printf("%02x", (unsigned int)tb->bytes[i]);
    putchar('\n');
}
int main(void) {
    struct holdfast_text_builder tb;
"""]
    widths = (
        ("16", "u16", 16, "unsigned short", "U", 1),
        ("32", "u32", 32, "unsigned int", "U", 2),
        ("64", "u64", 64, "unsigned long", "UL", 3),
        ("Usize", "usize", 64, "unsigned long", "UL", 4),
    )
    cases_by_label: dict[str, tuple[str, int, int, int, list[int]]] = {}
    for label, hf_type, bits, c_type, suffix, tag in widths:
        maximum = (1 << bits) - 1
        capacity = len(str(maximum))
        values = {0, 1, maximum - 1, maximum}
        for power in (10**n for n in range(1, len(str(maximum)))):
            values.update((power - 1, power, power + 1))
        ordered = sorted(values)
        cases_by_label[label] = (hf_type, bits, capacity, tag, ordered)
        definitions.append(f"""
public TextBuilder<{capacity}> Render{label}({hf_type} value, bool prefix)
{{
    var TextBuilder<{capacity}> tb = TextBuilder.Empty();
    if (prefix) {{
        tb.Write($"!");
        return tb.Write($"{{value:d}}");
    }}
    return tb.Write($"{{value}}");
}}
""")
        items = [f"{value}{suffix}" for value in ordered]
        driver.append(f"""
    static const {c_type} values{label}[] = {{{", ".join(items)}}};
    for (unsigned long i = 0; i < sizeof(values{label}) / sizeof(values{label}[0]); ++i) {{
        for (int prefix = 0; prefix <= 1; ++prefix) {{
            Render{label}(&tb, values{label}[i], prefix);
            observe(&tb);
        }}
    }}
""")
    driver.append("    return 0;\n}\n")
    source = "".join(definitions).encode("ascii")
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    exports = solver_ledger.math_exports(checked.gallina)
    module = elaborate.gallina_module_name("UnsignedDecimal")
    expected = []
    proofs = []
    for label, (_hf_type, bits, capacity, tag, values) in cases_by_label.items():
        [render] = [name for name in exports if name.endswith(f"_Render{label}")]
        maximum = (1 << bits) - 1
        proof_values = {0, 1, 9, 10, 99, 100, 999, 1000, 10 ** (capacity - 1) - 1, 10 ** (capacity - 1), maximum - 1, maximum}
        for index, value in enumerate(values):
            for prefixed in (False, True):
                prefix = b"!" if prefixed else b""
                text = prefix + str(value).encode("ascii")
                fits = len(text) <= capacity
                written = text if fits else prefix
                expected.append(f"{int(fits)} {len(written)} {written.hex().ljust(2 * capacity, '0')}\n")
                if value not in proof_values:
                    continue
                bits_term = "holdfast_bnil"
                for bit in reversed(f"{value:0{bits}b}"):
                    bits_term = f"(holdfast_bcons {'true' if bit == '1' else 'false'} {bits_term})"
                sequence = "(holdfast_Seq_Empty nat)"
                for byte in reversed(written):
                    sequence = f"(holdfast_Seq_Cons nat {byte} {sequence})"
                name = f"unsigned_{label.lower()}_{index}_{int(prefixed)}"
                proofs.append(f"""
Example {name} : {module}.{render} (holdfast_mk_int {tag} {bits_term}) {str(prefixed).lower()}
    = holdfast_text_builder {capacity} {str(fits).lower()} {sequence}.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions {name}.
""")
    witness = "".join(expected)
    program = "".join(driver)
    ensure(sync_lowering.verify_lowered_c(lowered, program)["stdout"] == witness,
           "unsigned decimal interpolation disagrees with the decimal oracle")
    marker = "static inline int holdfast_sync_tb_write_usize("
    prelude, c_function, after_start = lowered.c_source.partition(marker)
    ensure(bool(c_function), "missing unsigned decimal lowering helper")
    end_marker = "static inline int holdfast_sync_tb_write_u8("
    helper_body, next_function, rest = after_start.partition(end_marker)
    ensure(bool(next_function), "could not bound holdfast_sync_tb_write_usize helper")
    for correct, fault in (
        ("if (val == 0UL) { buf[0] = (unsigned char)'0'; return holdfast_sync_tb_write_bytes(tb, buf, 1UL); }",
         "if (val == 0UL) { buf[0] = (unsigned char)'1'; return holdfast_sync_tb_write_bytes(tb, buf, 1UL); }"),
        ("for (i = 0UL; i < n; i += 1UL) buf[i] = rev[n - 1UL - i];",
         "for (i = 0UL; i < n; i += 1UL) buf[i] = rev[i];"),
    ):
        ensure(helper_body.count(correct) == 1, f"could not isolate unsigned decimal helper line: {correct}")
        mutated = replace(lowered, c_source=prelude + c_function + helper_body.replace(correct, fault) + next_function + rest)
        ensure(sync_lowering.verify_lowered_c(mutated, program)["stdout"] != witness,
               f"decimal oracle missed unsigned mutation: {fault}")
    rocq_cache.replay_gallina("UnsignedDecimalReplay", checked.gallina, "".join(proofs), expected_reports=len(proofs))
    for hf_type in ("i8", "i16"):
        for spec in ("b", "x"):
            invalid = f"""module SignedNonDecimalRefusal;
public TextBuilder<64> Render({hf_type} value)
{{
    var TextBuilder<64> tb = TextBuilder.Empty();
    return tb.Write($"{{value:{spec}}}");
}}
""".encode("ascii")
            with raises(HoldFastError, msg=f"symbolic {hf_type} {spec} formatting was accepted") as rejected:
                _parse_and_elaborate(invalid)
            ensure(f"format '{spec}' needs a concrete value for a {hf_type} hole" in rejected.exception.message,
                   str(rejected.exception))


def _text_builder_small_signed_and_unsigned_radix() -> None:
    def bits_literal(value: int, width: int) -> str:
        bits = "holdfast_bnil"
        for bit in reversed(f"{value % (1 << width):0{width}b}"):
            bits = f"(holdfast_bcons {'true' if bit == '1' else 'false'} {bits})"
        return bits

    def seq_literal(data: bytes) -> str:
        seq = "(holdfast_Seq_Empty nat)"
        for byte in reversed(data):
            seq = f"(holdfast_Seq_Cons nat {byte} {seq})"
        return seq

    # Part A: symbolic i8 and i16 default and :d decimal formatting
    signed_defs = ["module SmallSignedDecimal;\n"]
    signed_driver = [r"""
#include <stdio.h>
static void observe(const struct holdfast_text_builder *tb) {
    printf("%d %lu ", tb->fits, tb->written);
    for (unsigned long i = 0; i < tb->capacity; ++i) printf("%02x", (unsigned int)tb->bytes[i]);
    putchar('\n');
}
int main(void) {
    struct holdfast_text_builder tb;
"""]
    signed_specs: tuple[tuple[int, str, int, list[int]], ...] = (
        (8, "signed char", 5, [-128, -100, -99, -10, -9, -1, 0, 1, 9, 10, 99, 100, 127]),
        (
            16,
            "short",
            6,
            [
                -32768, -10000, -9999, -1000, -999, -100, -99, -10, -9, -1,
                0, 1, 9, 10, 99, 100, 999, 1000, 9999, 10000, 32767,
            ],
        ),
    )
    signed_expected: list[str] = []
    signed_proofs: list[str] = []
    for width, c_type, _tag, values in signed_specs:
        capacity = len(str(-(1 << (width - 1))))
        signed_defs.append(f"""
public TextBuilder<{capacity}> Render{width}(i{width} value, bool prefix)
{{
    var TextBuilder<{capacity}> tb = TextBuilder.Empty();
    if (prefix) {{
        tb.Write($"!");
        return tb.Write($"{{value:d}}");
    }}
    return tb.Write($"{{value}}");
}}
""")
        items = [f"({values[0] + 1} - 1)", *(str(v) for v in values[1:])]
        signed_driver.append(f"""
    static const {c_type} values{width}[] = {{{", ".join(items)}}};
    for (unsigned long i = 0; i < sizeof(values{width}) / sizeof(values{width}[0]); ++i) {{
        for (int prefix = 0; prefix <= 1; ++prefix) {{
            Render{width}(&tb, values{width}[i], prefix);
            observe(&tb);
        }}
    }}
""")
    signed_driver.append("    return 0;\n}\n")
    signed_source = "".join(signed_defs).encode("ascii")
    signed_parsed, signed_checked = _parse_and_elaborate(signed_source)
    signed_lowered = sync_lowering.lower_module(signed_source, signed_parsed, checked=signed_checked)
    signed_exports = solver_ledger.math_exports(signed_checked.gallina)
    signed_module = elaborate.gallina_module_name("SmallSignedDecimal")
    for width, _c_type, tag, values in signed_specs:
        capacity = len(str(-(1 << (width - 1))))
        [render] = [name for name in signed_exports if name.endswith(f"_Render{width}")]
        for index, value in enumerate(values):
            for prefixed in (False, True):
                prefix = b"!" if prefixed else b""
                text = prefix + str(value).encode("ascii")
                fits = len(text) <= capacity
                written = text if fits else prefix
                signed_expected.append(f"{int(fits)} {len(written)} {written.hex().ljust(2 * capacity, '0')}\n")
                name = f"small_signed_{width}_{index}_{int(prefixed)}"
                signed_proofs.append(f"""
Example {name} : {signed_module}.{render} (holdfast_mk_int {tag} {bits_literal(value, width)}) {str(prefixed).lower()}
    = holdfast_text_builder {capacity} {str(fits).lower()} {seq_literal(written)}.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions {name}.
""")
    signed_witness = "".join(signed_expected)
    signed_program = "".join(signed_driver)
    ensure(sync_lowering.verify_lowered_c(signed_lowered, signed_program)["stdout"] == signed_witness,
           "small signed decimal interpolation disagrees with the decimal oracle")
    signed_marker = "static inline int holdfast_sync_tb_write_i64("
    s_pre, s_fn, s_rest = signed_lowered.c_source.partition(signed_marker)
    ensure(bool(s_fn), "missing holdfast_sync_tb_write_i64 helper")
    s_end = "static inline int holdfast_sync_tb_write_hex("
    s_body, s_next, s_tail = s_rest.partition(s_end)
    ensure(bool(s_next), "could not bound holdfast_sync_tb_write_i64 helper")
    s_correct = "mag = 0UL - (unsigned long)val;"
    s_fault = "mag = (0UL - (unsigned long)val) & 0x7FUL;"
    ensure(s_body.count(s_correct) == 1, f"could not isolate signed magnitude: {s_correct}")
    s_mutated = replace(signed_lowered, c_source=s_pre + s_fn + s_body.replace(s_correct, s_fault) + s_next + s_tail)
    ensure(sync_lowering.verify_lowered_c(s_mutated, signed_program)["stdout"] != signed_witness,
           "decimal oracle missed small signed magnitude mutation")
    rocq_cache.replay_gallina(
        "SmallSignedDecimalReplay", signed_checked.gallina, "".join(signed_proofs), expected_reports=len(signed_proofs)
    )

    # Part B: symbolic u16, u32, u64, usize :b binary formatting
    widths = (
        ("16", "u16", 16, "unsigned short", "U", 1),
        ("32", "u32", 32, "unsigned int", "U", 2),
        ("64", "u64", 64, "unsigned long", "UL", 3),
        ("Usize", "usize", 64, "unsigned long", "UL", 4),
    )
    bin_defs = ["module UnsignedBinary;\n"]
    bin_driver = [r"""
#include <stdio.h>
static void observe(const struct holdfast_text_builder *tb) {
    printf("%d %lu ", tb->fits, tb->written);
    for (unsigned long i = 0; i < tb->capacity; ++i) printf("%02x", (unsigned int)tb->bytes[i]);
    putchar('\n');
}
int main(void) {
    struct holdfast_text_builder tb;
"""]
    bin_values_by_label: dict[str, tuple[int, int, list[int]]] = {}
    for label, hf_type, bits, c_type, suffix, tag in widths:
        maximum = (1 << bits) - 1
        vals = {0, 1, maximum}
        for k in range(1, bits):
            vals.add((1 << k) - 1)
            vals.add(1 << k)
        ordered = sorted(vals)
        bin_values_by_label[label] = (bits, tag, ordered)
        bin_defs.append(f"""
public TextBuilder<{bits}> RenderBin{label}({hf_type} value, bool prefix)
{{
    var TextBuilder<{bits}> tb = TextBuilder.Empty();
    if (prefix) {{
        tb.Write($"!");
        return tb.Write($"{{value:b}}");
    }}
    return tb.Write($"{{value:b}}");
}}
""")
        items = [f"{v}{suffix}" for v in ordered]
        bin_driver.append(f"""
    static const {c_type} bin{label}[] = {{{", ".join(items)}}};
    for (unsigned long i = 0; i < sizeof(bin{label}) / sizeof(bin{label}[0]); ++i) {{
        for (int prefix = 0; prefix <= 1; ++prefix) {{
            RenderBin{label}(&tb, bin{label}[i], prefix);
            observe(&tb);
        }}
    }}
""")
    bin_driver.append("    return 0;\n}\n")
    bin_source = "".join(bin_defs).encode("ascii")
    bin_parsed, bin_checked = _parse_and_elaborate(bin_source)
    bin_lowered = sync_lowering.lower_module(bin_source, bin_parsed, checked=bin_checked)
    bin_exports = solver_ledger.math_exports(bin_checked.gallina)
    bin_module = elaborate.gallina_module_name("UnsignedBinary")
    bin_expected: list[str] = []
    bin_proofs: list[str] = []
    for label, (bits, tag, ordered) in bin_values_by_label.items():
        [render] = [name for name in bin_exports if name.endswith(f"_RenderBin{label}")]
        maximum = (1 << bits) - 1
        proof_vals = {0, 1, 2, 3, 7, 8, 255, 256, (1 << (bits - 1)) - 1, 1 << (bits - 1), maximum}
        for index, value in enumerate(ordered):
            for prefixed in (False, True):
                prefix = b"!" if prefixed else b""
                text = prefix + format(value, "b").encode("ascii")
                fits = len(text) <= bits
                written = text if fits else prefix
                bin_expected.append(f"{int(fits)} {len(written)} {written.hex().ljust(2 * bits, '0')}\n")
                if value not in proof_vals:
                    continue
                name = f"ubin_{label.lower()}_{index}_{int(prefixed)}"
                bin_proofs.append(f"""
Example {name} : {bin_module}.{render} (holdfast_mk_int {tag} {bits_literal(value, bits)}) {str(prefixed).lower()}
    = holdfast_text_builder {bits} {str(fits).lower()} {seq_literal(written)}.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions {name}.
""")
    bin_witness = "".join(bin_expected)
    bin_program = "".join(bin_driver)
    ensure(sync_lowering.verify_lowered_c(bin_lowered, bin_program)["stdout"] == bin_witness,
           "unsigned binary interpolation disagrees with the binary oracle")
    bin_marker = "static inline int holdfast_sync_tb_write_bin("
    b_pre, b_fn, b_rest = bin_lowered.c_source.partition(bin_marker)
    ensure(bool(b_fn), "missing holdfast_sync_tb_write_bin helper")
    b_end = "static inline void holdfast_sync_char_try_from_u32("
    b_body, b_next, b_tail = b_rest.partition(b_end)
    ensure(bool(b_next), "could not bound holdfast_sync_tb_write_bin helper")
    for correct, fault in (
        ("rev[n++] = (unsigned char)('0' + (val & 1UL));",
         "rev[n++] = (unsigned char)('1' - (val & 1UL));"),
        ("for (i = 0UL; i < n; i += 1UL) buf[i] = rev[n - 1UL - i];",
         "for (i = 0UL; i < n; i += 1UL) buf[i] = rev[i];"),
    ):
        ensure(b_body.count(correct) == 1, f"could not isolate binary helper line: {correct}")
        b_mutated = replace(bin_lowered, c_source=b_pre + b_fn + b_body.replace(correct, fault) + b_next + b_tail)
        ensure(sync_lowering.verify_lowered_c(b_mutated, bin_program)["stdout"] != bin_witness,
               f"binary oracle missed mutation: {fault}")
    rocq_cache.replay_gallina("UnsignedBinaryReplay", bin_checked.gallina, "".join(bin_proofs), expected_reports=len(bin_proofs))

    # Part C: symbolic u16, u32, u64, usize :x, :x4, :X, :X8 hexadecimal formatting
    hex_specs = ("x", "x4", "X", "X8")
    raw_hex_transitions = (0, 0xF, 0x10, 0xFF, 0x100, 0xFFFF, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF)
    hex_defs = ["module UnsignedHex;\n"]
    hex_driver = [r"""
#include <stdio.h>
static void observe(const struct holdfast_text_builder *tb) {
    printf("%d %lu ", tb->fits, tb->written);
    for (unsigned long i = 0; i < tb->capacity; ++i) printf("%02x", (unsigned int)tb->bytes[i]);
    putchar('\n');
}
int main(void) {
    struct holdfast_text_builder tb;
"""]
    hex_values_by_label: dict[str, tuple[int, int, int, list[int]]] = {}
    for label, hf_type, bits, c_type, suffix, tag in widths:
        maximum = (1 << bits) - 1
        capacity = max(bits // 4, 8)
        ordered = sorted({v & maximum for v in raw_hex_transitions})
        hex_values_by_label[label] = (bits, capacity, tag, ordered)
        hex_defs.extend(
            f"""
public TextBuilder<{capacity}> RenderHex{label}_{spec}({hf_type} value, bool prefix)
{{
    var TextBuilder<{capacity}> tb = TextBuilder.Empty();
    if (prefix) {{
        tb.Write($"!");
        return tb.Write($"{{value:{spec}}}");
    }}
    return tb.Write($"{{value:{spec}}}");
}}
"""
            for spec in hex_specs
        )
        items = [f"{v}{suffix}" for v in ordered]
        hex_driver.append(f"""
    static const {c_type} hex{label}[] = {{{", ".join(items)}}};
""")
        hex_driver.extend(
            f"""
    for (unsigned long i = 0; i < sizeof(hex{label}) / sizeof(hex{label}[0]); ++i) {{
        for (int prefix = 0; prefix <= 1; ++prefix) {{
            RenderHex{label}_{spec}(&tb, hex{label}[i], prefix);
            observe(&tb);
        }}
    }}
"""
            for spec in hex_specs
        )
    hex_driver.append("    return 0;\n}\n")
    hex_source = "".join(hex_defs).encode("ascii")
    hex_parsed, hex_checked = _parse_and_elaborate(hex_source)
    hex_lowered = sync_lowering.lower_module(hex_source, hex_parsed, checked=hex_checked)
    hex_exports = solver_ledger.math_exports(hex_checked.gallina)
    hex_module = elaborate.gallina_module_name("UnsignedHex")
    hex_expected: list[str] = []
    hex_proofs: list[str] = []
    for label, (bits, capacity, tag, ordered) in hex_values_by_label.items():
        for spec in hex_specs:
            [render] = [name for name in hex_exports if name.endswith(f"_RenderHex{label}_{spec}")]
            python_spec = spec if len(spec) == 1 else f"0{spec[1:]}{spec[0]}"
            for index, value in enumerate(ordered):
                for prefixed in (False, True):
                    prefix = b"!" if prefixed else b""
                    text = prefix + format(value, python_spec).encode("ascii")
                    fits = len(text) <= capacity
                    written = text if fits else prefix
                    hex_expected.append(f"{int(fits)} {len(written)} {written.hex().ljust(2 * capacity, '0')}\n")
                    name = f"uhex_{label.lower()}_{spec}_{index}_{int(prefixed)}"
                    hex_proofs.append(f"""
Example {name} : {hex_module}.{render} (holdfast_mk_int {tag} {bits_literal(value, bits)}) {str(prefixed).lower()}
    = holdfast_text_builder {capacity} {str(fits).lower()} {seq_literal(written)}.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions {name}.
""")
    hex_witness = "".join(hex_expected)
    hex_program = "".join(hex_driver)
    ensure(sync_lowering.verify_lowered_c(hex_lowered, hex_program)["stdout"] == hex_witness,
           "unsigned hexadecimal interpolation disagrees with the hexadecimal oracle")
    hex_marker = "static inline int holdfast_sync_tb_write_hex("
    h_pre, h_fn, h_rest = hex_lowered.c_source.partition(hex_marker)
    ensure(bool(h_fn), "missing holdfast_sync_tb_write_hex helper")
    h_end = "static inline int holdfast_sync_tb_write_bin("
    h_body, h_next, h_tail = h_rest.partition(h_end)
    ensure(bool(h_next), "could not bound holdfast_sync_tb_write_hex helper")
    for correct, fault in (
        ('"0123456789ABCDEF"', '"0123456789abcdef"'),
        ("rev[n++] = (unsigned char)'0';", "rev[n++] = (unsigned char)'1';"),
    ):
        ensure(h_body.count(correct) == 1, f"could not isolate hex helper line: {correct}")
        h_mutated = replace(hex_lowered, c_source=h_pre + h_fn + h_body.replace(correct, fault) + h_next + h_tail)
        ensure(sync_lowering.verify_lowered_c(h_mutated, hex_program)["stdout"] != hex_witness,
               f"hex oracle missed mutation: {fault}")
    rocq_cache.replay_gallina("UnsignedHexReplay", hex_checked.gallina, "".join(hex_proofs), expected_reports=len(hex_proofs))

    # Part D: negative controls refusing symbolic :b, :x, :X on i8 and i16
    for hf_type in ("i8", "i16"):
        for spec in ("b", "x", "X"):
            invalid = f"""module SignedRadixRefusal;
public TextBuilder<64> Render({hf_type} value)
{{
    var TextBuilder<64> tb = TextBuilder.Empty();
    return tb.Write($"{{value:{spec}}}");
}}
""".encode("ascii")
            with raises(HoldFastError, msg=f"symbolic {hf_type} {spec} formatting was accepted") as rejected:
                _parse_and_elaborate(invalid)
            ensure(f"format '{spec}' needs a concrete value for a {hf_type} hole" in rejected.exception.message,
                   str(rejected.exception))


def _text_builder_interpolation_shadowing() -> None:
    source = r'''module TextShadowing;

public const Vec<Nat, 11> Label = """"
    A"""\raw
    é
    """";

public TextBuilder<15> Format(bool flag)
{
    var TextBuilder<15> tb = TextBuilder.Empty();
    tb.Write($"{Label}");
    let bool Label = flag;
    tb.Write($"{Label}");
    return tb;
}
'''.replace("\n", "\r\n").encode("utf-8")
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver_c = r"""
#include <stdio.h>
#include <string.h>
int main(void) {
    struct holdfast_text_builder exact;
    struct holdfast_text_builder short_result;
    const unsigned char prefix[] = {'A', '"', '"', '"', '\\', 'r', 'a', 'w', '\n', 0xc3U, 0xa9U};
    Format(&exact, 1);
    printf("exact %d %lu %d %d\n", exact.fits, exact.written,
           memcmp(exact.bytes, prefix, sizeof prefix) == 0,
           memcmp(exact.bytes + sizeof prefix, "true", 4U) == 0);
    Format(&short_result, 0);
    printf("overflow %d %lu %d\n", short_result.fits, short_result.written,
           memcmp(short_result.bytes, prefix, sizeof prefix) == 0);
    return 0;
}
"""
    result = sync_lowering.verify_lowered_c(lowered, driver_c)
    expected = "exact 1 15 1 1\noverflow 0 11 1\n"
    ensure(result["stdout"] == expected, f"interpolation binding mismatch: {result['stdout']!r}")


def _wordcount_client_case() -> None:
    source = b"""module WordCountClient;

public record WordSlot(usize Off, usize Len, usize Count);
public record WordTable(TextBuilder<3> Keys, WordSlot First, WordSlot Second);

public WordTable MakeTable()
{
    let TextBuilder<3> tb = TextBuilder.Empty();
    return WordTable(tb, WordSlot(0usize, 0usize, 0usize), WordSlot(0usize, 0usize, 0usize));
}

public u8 CountOneByte(ref WordTable tbl, byte ch)
    requires ch <= 0x7Fu8
{
    let c = char.From(ch);
    if (tbl.First.Count > 0usize && tbl.First.Len == 1usize && tbl.Keys.Fits) {
        if (tbl.First.Off == 0usize && ch == 0x61u8) {
            tbl.First = tbl.First with { Count = tbl.First.Count.WrappingAdd(1usize) };
            return 0u8;
        }
    }
    if (tbl.Second.Count > 0usize && tbl.Second.Len == 1usize) {
        if (ch == 0x62u8) {
            tbl.Second = tbl.Second with { Count = tbl.Second.Count.WrappingAdd(1usize) };
            return 0u8;
        }
    }
    if (tbl.First.Count != 0usize && tbl.Second.Count != 0usize) {
        return 2u8;
    }
    let before = usize.TryFrom(tbl.Keys.Written);
    match (before)
    {
        Err(_) => { return 1u8; },
        Ok(off) => {
            tbl.Keys.Write($"{c}");
            if (!tbl.Keys.Fits) {
                return 1u8;
            }
            if (tbl.First.Count == 0usize) {
                tbl.First = WordSlot(off, 1usize, 1usize);
            } else {
                tbl.Second = WordSlot(off, 1usize, 1usize);
            }
            return 0u8;
        }
    }
}

public u8 InsertThreeBytes(ref WordTable tbl, byte c0, byte c1, byte c2)
    requires c0 <= 0x7Fu8 && c1 <= 0x7Fu8 && c2 <= 0x7Fu8
{
    let before = usize.TryFrom(tbl.Keys.Written);
    match (before)
    {
        Err(_) => { return 1u8; },
        Ok(off) => {
            tbl.Keys.Write($"{char.From(c0)}{char.From(c1)}{char.From(c2)}");
            if (!tbl.Keys.Fits) {
                return 1u8;
            }
            if (tbl.First.Count == 0usize) {
                tbl.First = WordSlot(off, 3usize, 1usize);
            } else {
                tbl.Second = WordSlot(off, 3usize, 1usize);
            }
            return 0u8;
        }
    }
}
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)

    driver_c = """\
#include <stdio.h>
int main(void) {
    struct holdfast_WordTable wt;
    MakeTable(&wt);
    unsigned char scratch = 'a';
    unsigned char s1 = CountOneByte(&wt, scratch);
    scratch = 'b';
    unsigned char s2 = CountOneByte(&wt, scratch);
    scratch = 'a';
    unsigned char s3 = CountOneByte(&wt, scratch);
    scratch = 'c';
    unsigned char s4 = CountOneByte(&wt, scratch);

    struct holdfast_WordTable wt2;
    MakeTable(&wt2);
    unsigned char f1 = InsertThreeBytes(&wt2, 'r', 'e', 'd');
    unsigned char f2 = CountOneByte(&wt2, 'x');
    printf("scratch=%u,%u,%u,%u w=%lu bytes=%c%c cnt=%lu,%lu\\n",
           s1, s2, s3, s4, wt.Keys.written, wt.Keys.bytes[0], wt.Keys.bytes[1],
           wt.First.Count, wt.Second.Count);
    printf("full=%u,%u fits=%d w=%lu bytes=%c%c%c cnt=%lu,%lu\\n",
           f1, f2, wt2.Keys.fits, wt2.Keys.written,
           wt2.Keys.bytes[0], wt2.Keys.bytes[1], wt2.Keys.bytes[2],
           wt2.First.Count, wt2.Second.Count);
    return 0;
}
"""
    exec_report = sync_lowering.verify_lowered_c(lowered, driver_c)
    expected = (
        "scratch=0,0,0,2 w=2 bytes=ab cnt=2,1\n"
        "full=0,1 fits=0 w=3 bytes=red cnt=1,0\n"
    )
    ensure(exec_report["stdout"] == expected, f"WordCount mismatch: {exec_report['stdout']!r}")


def _slot_lifetimes_and_local_members() -> None:
    source = b"""module DescriptorFields;
public usize Count() {
    var s = Slots.AllocVacant<byte, 4>(0usize);
    s.Write(0usize, 7u8);
    return s.LiveCount;
}
public bool Fits() {
    var TextBuilder<4> tb = TextBuilder.Empty();
    tb.Write($"ok");
    return tb.Fits && tb.Written == 2;
}
public usize Length(in Span<byte> data) {
    let invalid = data.ReadOnly().Invalidate();
    return if (invalid.CanRead || invalid.CanWrite) 0usize else invalid.Length;
}
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    ops = cast("list[dict[str, object]]", lowered.receipt["operation_receipts"])
    ensure(any(op["holdfast_op"] == "Slots.Write" and op["c_symbol"] == "holdfast_slots_u8_push" for op in ops),
           "slot append lost its Write operation receipt")
    ensure(any(op["c_symbol"] == "holdfast_span_invalidate"
               and op["rocq_theorem"] == "PacketSpanLayout.restricted_metadata_authority" for op in ops),
           "invalidation lost its metadata law")
    sync_lowering.verify_lowered_c(lowered, """
int main(void) {
    unsigned char backing[3] = {0};
    struct holdfast_span_byte s = {0UL, 0UL, 3UL, 1, 1, 1};
    return Count() != 1UL || !Fits() || Length(backing, &s) != 3UL;
}
""")
    for result, value in (("Slots<byte, 4>", "s"), ("(Slots<byte, 4>, bool)", "(s, true)")):
        escaping = f"""module Escape;
public {result} EscapeSlots() {{
    var s = Slots.AllocVacant<byte, 4>(0usize);
    s.Push(7u8);
    return {value};
}}
""".encode()
        parsed, checked = _parse_and_elaborate(escaping)
        with raises(ValueError, msg="returned pointers to local slot storage") as refused:
            sync_lowering.lower_module(escaping, parsed, checked=checked)
        ensure("caller-owned backing" in str(refused.exception), str(refused.exception))


def _slots_relocation_client_case() -> None:
    source = b"""module SlotsRelocationClient;

public u32 RelocateAndRead(ref Slots<u32, 4> src, ref Slots<u32, 4> dst)
    requires src.CanWrite && src.CanRead && dst.CanRead && dst.CanWrite
    requires src.LivePrefix(2usize)
    requires src.VacantRange(2usize, 4usize)
    requires dst.VacantRange(0usize, 2usize)
    requires Slots.Disjoint(src, dst)
    ensures dst.CanRead && dst.LivePrefix(2usize)
    ensures src.VacantRange(0usize, 4usize)
{
    let saved = src[0usize];
    CopyRepresentation(src, ref dst, 2usize);
    TransferType<u32>(ref src, ref dst, 2usize);
    return saved;
}

public u32 LocalSlotsClient()
{
    var s = Slots.AllocVacant<u32, 4>(0x1000usize);
    var d = Slots.AllocVacant<u32, 4>(0x2000usize);
    s.Push(42u32);
    s.Push(99u32);
    let first = s[0usize];
    CopyRepresentation(s, ref d, 2usize);
    TransferType<u32>(ref s, ref d, 2usize);
    return first.WrappingAdd(d.Read(1usize));
}
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)

    driver_c = """\
#include <stdio.h>
int main(void) {
    unsigned int total = LocalSlotsClient();
    unsigned int src_buf[4] = {0};
    unsigned int dst_buf[4] = {0};
    unsigned int dst_rep[4] = {0};
    struct holdfast_slots_u32 src = holdfast_slots_u32_init(0x1000UL, 4UL, src_buf, src_buf);
    struct holdfast_slots_u32 dst = holdfast_slots_u32_init(0x2000UL, 4UL, dst_buf, dst_rep);
    holdfast_slots_u32_push(&src, 11U);
    holdfast_slots_u32_push(&src, 22U);
    unsigned int r = RelocateAndRead(&src, &dst);
    printf("total=%u r=%u src_live=%lu dst_live=%lu d=%u,%u\\n",
           total, r, src.live_count, dst.live_count,
           holdfast_slots_u32_read(&dst, 0UL), holdfast_slots_u32_read(&dst, 1UL));
    return 0;
}
"""
    exec_report = sync_lowering.verify_lowered_c(lowered, driver_c)
    expected = "total=141 r=11 src_live=0 dst_live=2 d=11,22\n"
    ensure(exec_report["stdout"] == expected, f"Slots relocation mismatch: {exec_report['stdout']!r}")


def _first_slice_parity_case() -> None:
    source = (ROOT / first_slice.EXAMPLE).read_bytes()
    parsed, checked = _parse_and_elaborate(source)

    # 1. Verify first_slice.lower_to_c is unchanged and produces expected baseline
    fs_c_before, checks_count = first_slice.lower_to_c(source, parsed, checked=checked)
    ensure(checks_count == 20, f"expected 20 first_slice checks, got {checks_count}")

    # 2. Lower through sync_lowering.lower_module
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    span_laws = {
        "holdfast_span_fill": "PacketSpanLayout.represented_fill_byte",
        "holdfast_span_copy_prefix": "PacketSpanLayout.logical_disjoint_matches_backing",
        "holdfast_span_slice": "PacketSpanLayout.represented_slice",
        "holdfast_span_readonly": "PacketSpanLayout.restricted_metadata_authority",
    }
    lines = lowered.c_source.splitlines()
    seen: set[str] = set()
    for op in cast("list[dict[str, object]]", lowered.receipt["operation_receipts"]):
        symbol = str(op["c_symbol"])
        if symbol in span_laws:
            statement = "\n".join(lines[cast("int", op["c_start_line"]) - 1:cast("int", op["c_end_line"])])
            ensure(op["rocq_theorem"] == span_laws[symbol] and symbol + "(" in statement,
                   f"incorrect span operation receipt for {statement}: {op}")
            seen.add(symbol)
    ensure(seen == span_laws.keys(), f"missing span operations: {span_laws.keys() - seen}")
    unit = "packet_span_layout.v"
    assumptions, _, _ = rocq_cache.verify_gallina_units(
        [(unit, (TOOLS / "rocq" / unit).read_bytes())], audit_imports=("packet_span_layout",),
        theorem_refs=list(span_laws.values()), module_name="PacketSpanLayout",
    )
    ensure(not assumptions, f"span operation laws have unexpected assumptions: {assumptions}")

    # Verify first_slice.lower_to_c is still byte-identical
    fs_c_after, _ = first_slice.lower_to_c(source, parsed, checked=checked)
    ensure(fs_c_before == fs_c_after, "first_slice.lower_to_c output must remain unchanged")

    # 3. Run all 5 packet exits through lowered PrepareAndValidatePacket
    driver_c = """\
#include <stdio.h>
#include <string.h>
int main(void) {
    unsigned char backing[64];
    struct holdfast_span_byte dst;
    struct holdfast_span_byte pkt;
    struct holdfast_result_ValidatedPacket__ValidationError res;

    /* 1. FramingShort (pkt length < 4) */
    memset(backing, 0xEE, sizeof(backing));
    dst = (struct holdfast_span_byte){0UL, 0UL, 16UL, 1, 1, 1};
    pkt = (struct holdfast_span_byte){32UL, 32UL, 3UL, 1, 1, 0};
    PrepareAndValidatePacket(backing, &res, &dst, &pkt);
    printf("short=%d:%d:b0=%02x\\n", res.is_ok, res.err, backing[0]);

    /* 2. BadMagicOrFlags */
    memset(backing, 0xEE, sizeof(backing));
    backing[32] = 0x55U; backing[33] = 0x00U; backing[34] = 0x5AU; backing[35] = 0x01U;
    pkt = (struct holdfast_span_byte){32UL, 32UL, 4UL, 1, 1, 0};
    PrepareAndValidatePacket(backing, &res, &dst, &pkt);
    printf("magic=%d:%d:b0=%02x\\n", res.is_ok, res.err, backing[0]);

    /* 3. LengthOutOfBounds */
    memset(backing, 0xEE, sizeof(backing));
    backing[32] = 0x56U; backing[33] = 0x05U; backing[34] = 0x5FU; backing[35] = 0x01U;
    pkt = (struct holdfast_span_byte){32UL, 32UL, 8UL, 1, 1, 0};
    PrepareAndValidatePacket(backing, &res, &dst, &pkt);
    printf("len=%d:%d:b0=%02x\\n", res.is_ok, res.err, backing[0]);

    /* 4. ChecksumRejected (scrubs dst[0..8]) */
    memset(backing, 0xEE, sizeof(backing));
    backing[32] = 0x56U; backing[33] = 0x02U; backing[34] = 0x00U; backing[35] = 0x01U;
    backing[36] = 0x11U; backing[37] = 0x22U;
    pkt = (struct holdfast_span_byte){32UL, 32UL, 6UL, 1, 1, 0};
    PrepareAndValidatePacket(backing, &res, &dst, &pkt);
    printf("cksum=%d:%d:b4=%02x:b7=%02x:b8=%02x\\n", res.is_ok, res.err, backing[4], backing[7], backing[8]);

    /* 5. Ok (partial packet 2 bytes, scrubs trailing bytes 6..8, read-only view) */
    memset(backing, 0xEE, sizeof(backing));
    backing[32] = 0x56U; backing[33] = 0x02U; backing[34] = (0x5AU ^ 0x02U ^ 0xAAU ^ 0xBBU);
    backing[35] = 0x01U; backing[36] = 0xAAU; backing[37] = 0xBBU;
    pkt = (struct holdfast_span_byte){32UL, 32UL, 6UL, 1, 1, 0};
    PrepareAndValidatePacket(backing, &res, &dst, &pkt);
    printf("ok=%d:copied=%lu:vlen=%lu:vw=%d:b=%02x,%02x,%02x,%02x:b8=%02x\\n",
           res.is_ok, res.ok.CopiedBytes, res.ok.PayloadView.length, res.ok.PayloadView.perm_write,
           backing[4], backing[5], backing[6], backing[7], backing[8]);
    return 0;
}
"""
    exec_report = sync_lowering.verify_lowered_c(lowered, driver_c)
    expected = (
        "short=0:1:b0=ee\n"
        "magic=0:2:b0=00\n"
        "len=0:3:b0=00\n"
        "cksum=0:4:b4=00:b7=00:b8=ee\n"
        "ok=1:copied=2:vlen=2:vw=0:b=aa,bb,00,00:b8=ee\n"
    )
    ensure(exec_report["stdout"] == expected, f"first_slice parity mismatch:\n{exec_report['stdout']!r}")
    compcert_sail = exec_report["compcert_sail"]
    if env.resolve_ccomp() is not None:
        ensure(
            isinstance(compcert_sail, dict)
            and compcert_sail["available"] is True
            and compcert_sail["exit_code"] == 0,
            f"expected compcert_sail.available=True with default ccomp, got {compcert_sail!r}",
        )
        with patch.object(env, "DEFAULT_CCOMP_CANDIDATES", ()), patch.dict(os.environ, HOLDFAST_CCOMP=""):
            no_ccomp_report = sync_lowering.verify_lowered_c(lowered, driver_c)
        compcert_sail = no_ccomp_report["compcert_sail"]
    ensure(
        isinstance(compcert_sail, dict) and compcert_sail["available"] is False,
        "expected compcert_sail.available=False without ccomp",
    )


def _source_map_receipt_and_lower_file_case() -> None:
    source = b"""module MapAndReceipt;

public Result<u32, ArithmeticError> AddAndDouble(u32 a, u32 b)
{
    let sum = u32.CheckedAdd(a, b)?;
    return Ok(sum.WrappingAdd(sum));
}

public u32 CallAdd(u32 x)
{
    let r = AddAndDouble(x, 1u32);
    match (r)
    {
        Ok(v) => { return v; },
        Err(_) => { return 0u32; }
    }
}

public u8 ConvertOrWrap(u32 x, u8 fallback)
{
    return match (u8.TryFrom(x)) {
        Ok(value) => value,
        Err(_) => fallback.WrappingAdd(1u8)
    };
}
"""
    with temporary_directory(prefix="holdfast-sync-file-") as tmp_dir:
        hf_path = tmp_dir / "map_test.hf"
        c_path = tmp_dir / "out.c"
        rc_path = tmp_dir / "out.receipt.json"
        hf_path.write_bytes(source)

        receipt = sync_lowering.lower_file(ROOT, hf_path, output_c=c_path, output_receipt=rc_path)
        ensure(c_path.is_file() and rc_path.is_file(), "lower_file must write C and receipt atomically")
        loaded_receipt = json.loads(rc_path.read_text(encoding="utf-8"))
        ensure(loaded_receipt == receipt, "written receipt differs from returned receipt")

    ensure(receipt["schema"] == 1, f"expected schema 1, got {receipt['schema']!r}")
    for key in (
        "source_sha256",
        "syntax_sha256",
        "gallina_sha256",
        "lowered_c_sha256",
        "source_map_sha256",
        "executable_signatures",
        "resolved_calls",
        "erased_proof_sites",
        "operation_receipts",
        "pending_external_producers",
    ):
        ensure(key in receipt, f"receipt missing key {key!r}")

    pending = receipt["pending_external_producers"]
    ensure(
        isinstance(pending, dict) and {"Q25am", "Q25an", "Q25ao", "Q25aq"} <= set(pending),
        f"pending_external_producers missing required items: {pending!r}",
    )

    ops = receipt["operation_receipts"]
    ensure(
        isinstance(ops, list)
        and any(op["rocq_theorem"] == "RuntimePrimitives.checked_add_sound" for op in ops)
        and any(op["declaration"] == "AddAndDouble" and op["rocq_theorem"] == "RuntimePrimitives.wrapping_in_range"
                for op in ops)
        and {op["holdfast_op"] for op in ops if op["declaration"] == "ConvertOrWrap"}
        == {"u8.TryFrom(u32)", "u8.WrappingAdd"},
        f"operation_receipts missing primitive laws: {ops!r}",
    )

    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    c_lines = lowered.c_source.splitlines()
    for op in cast("list[dict[str, object]]", ops):
        statement = "\n".join(c_lines[cast("int", op["c_start_line"]) - 1:cast("int", op["c_end_line"])])
        ensure(f"{op['c_symbol']}(" in statement, f"receipt cites an absent C helper in {statement}: {op}")
    fn_start = next(i for i, ln in enumerate(c_lines, 1) if "AddAndDouble(" in ln and ln.rstrip().endswith("{"))
    checked_add_line = next(i for i, ln in enumerate(c_lines[fn_start:], fn_start + 1) if "holdfast_sync_checkedadd_u32(" in ln and "a, b)" in ln)
    hit = sync_lowering.lookup_source_for_c_line(lowered.source_map, checked_add_line)
    ensure(
        hit is not None and hit["declaration"] == "AddAndDouble",
        f"bad source_map lookup at line {checked_add_line} ({c_lines[checked_add_line - 1]!r}): {hit!r}, maps={[m for m in lowered.source_map if m['declaration'] == 'AddAndDouble']!r}",
    )
    ensure(sync_lowering.lookup_source_for_c_line(lowered.source_map, 999999) is None, "expected None out of range")


def _refusal_cases() -> None:
    # 1. Mismatched source_sha256 / syntax
    src1 = b"module M1;\npublic u32 F(u32 x) => x;\n"
    src2 = b"module M1;\npublic u32 F(u32 y) => y;\n"
    p1, c1 = _parse_and_elaborate(src1)
    p2, _ = _parse_and_elaborate(src2)
    with raises(ValueError, msg="mismatched source must be refused"):
        sync_lowering.lower_module(src2, p1, checked=c1)
    with raises(ValueError, msg="mismatched syntax must be refused"):
        sync_lowering.lower_module(src1, p2, checked=c1)

    # 2. Recursive function
    rec_src = b"""module RecMod;
public u32 CountDown(Nat n, u32 acc)
    decreases n
{
    match (n)
    {
        0 => { return acc; },
        Succ(k) => { return CountDown(k, acc.WrappingAdd(1u32)); }
    }
}
"""
    rec_p, rec_c = _parse_and_elaborate(rec_src)
    with raises(ValueError, msg="recursive function must be refused") as r_exc:
        sync_lowering.lower_module(rec_src, rec_p, checked=rec_c)
    ensure("recursive" in str(r_exc.exception), f"unexpected recursive error: {r_exc.exception}")

    # 3. Unconstrained Nat parameter/local/result
    nat_src = b"module NatMod;\npublic Nat Id(Nat x) => x;\n"
    nat_p, nat_c = _parse_and_elaborate(nat_src)
    with raises(ValueError, msg="unconstrained Nat must be refused") as n_exc:
        sync_lowering.lower_module(nat_src, nat_p, checked=nat_c)
    ensure("Nat" in str(n_exc.exception), f"unexpected Nat error: {n_exc.exception}")

    # 4. Duplicate sibling local binding name
    dup_src = b"""module DupMod;
public u32 SiblingDup(bool flag)
{
    if (flag) {
        let tmp = 1u32;
        return tmp;
    } else {
        let tmp = 2u32;
        return tmp;
    }
}
"""
    dup_p, dup_c = _parse_and_elaborate(dup_src)
    with raises(ValueError, msg="duplicate sibling local name must be refused") as d_exc:
        sync_lowering.lower_module(dup_src, dup_p, checked=dup_c)
    ensure("reuses runtime local binding" in str(d_exc.exception), f"unexpected duplicate error: {d_exc.exception}")

    # 5. Missing checked.integer_operations
    op_src = b"module OpMod;\npublic u32 Add(u32 a, u32 b) requires a <= 10u32 && b <= 10u32 => a + b;\n"
    op_p, op_c = _parse_and_elaborate(op_src)
    tampered = CheckedElaboration(
        module=op_c.module,
        gallina=op_c.gallina,
        source_sha256=op_c.source_sha256,
        syntax=op_c.syntax,
        contextual_literal_types=op_c.contextual_literal_types,
        call_declarations=op_c.call_declarations,
        recursive_declarations=op_c.recursive_declarations,
        constructor_suggestions=op_c.constructor_suggestions,
        semantic_lints=op_c.semantic_lints,
        empty_caller_domains=op_c.empty_caller_domains,
        integer_operations={},
        runtime=op_c.runtime,
        borrow_origins=op_c.borrow_origins,
        proof_unit=op_c.proof_unit,
    )
    with raises(ValueError, msg="missing integer_operations must be refused") as o_exc:
        sync_lowering.lower_module(op_src, op_p, checked=tampered)
    ensure("integer_operations" in str(o_exc.exception), f"unexpected integer_operations error: {o_exc.exception}")

    # 6. Unsupported construct (higher-order lambda)
    lam_src = b"module LamMod;\npublic Fn(u32) -> u32 Make() => (u32 x) => x;\n"
    lam_p, lam_c = _parse_and_elaborate(lam_src)
    with raises(ValueError, msg="lambda must be refused"):
        sync_lowering.lower_module(lam_src, lam_p, checked=lam_c)


def cases() -> list[Case]:
    return [
        Case("Q25az multi-feature synchronous C11 client (-O0 and -O2)", _multi_feature_client_case, lane="toolchain"),
        Case("closed patterns and immutable output lower with explicit behavior", _closed_pattern_conveniences, lane="toolchain"),
        Case("pattern expressions bind before guards and short-circuit operands", _pattern_expression_bindings, lane="toolchain"),
        Case("signed remainder handles minimum values and negative divisors", _signed_remainder, lane="toolchain"),
        Case("C name resolution preserves local shadowing of constants and constructors", _shadowed_names, lane="toolchain"),
        Case("Q25az proof erasure byte-identity and erased_proof source_map", _proof_erasure_byte_identity_case, lane="toolchain"),
        Case("lowered text interpolation preserves the backing on exhaustion", _text_builder_interpolation_rollback, lane="toolchain"),
        Case("direct text writes preflight all chunks and reuse private builders", _text_builder_preflight, lane="toolchain"),
        Case("TextBuilder preserves checked inline capacity and refuses larger builders", _text_builder_capacity, lane="toolchain"),
        Case("lowered text interpolation evaluates holes on capacity refusal", _text_builder_interpolation_hole_effects, lane="toolchain"),
        Case("checked and lowered symbolic byte decimals agree on digits and capacity", _text_builder_decimal_bytes, lane="toolchain"),
        Case("checked and lowered symbolic byte binaries agree on digits and capacity", _text_builder_binary_bytes, lane="toolchain"),
        Case("checked and lowered symbolic byte hex agrees on case, padding and capacity", _text_builder_hexadecimal_bytes, lane="toolchain"),
        Case("symbolic signed decimal preserves exact values and rolls back on exhaustion", _text_builder_signed_decimal, lane="toolchain"),
        Case("symbolic unsigned decimal preserves exact values and rolls back on exhaustion", _text_builder_unsigned_decimal, lane="toolchain"),
        Case("symbolic small signed decimal and unsigned binary/hex preserve exact values and roll back", _text_builder_small_signed_and_unsigned_radix, lane="toolchain"),
        Case("lowered interpolation preserves checked bindings around shadowing", _text_builder_interpolation_shadowing, lane="toolchain"),
        Case("Q25az represented WordCount TextBuilder<3> client", _wordcount_client_case, lane="toolchain"),
        Case("Q25az represented Slots<u32, 4> relocation client", _slots_relocation_client_case, lane="toolchain"),
        Case("descriptor member access and Slots storage lifetime", _slot_lifetimes_and_local_members, lane="toolchain"),
        Case("Q25az examples/first_slice.hf parity and lower_to_c preservation", _first_slice_parity_case, lane="toolchain"),
        Case("Q25az source_map lookup, schema-1 receipt, and lower_file", _source_map_receipt_and_lower_file_case, lane="toolchain"),
        Case("Q25az explicit located refusals", _refusal_cases, lane="toolchain"),
    ]
