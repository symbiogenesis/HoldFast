# SPDX-License-Identifier: Apache-2.0
"""Controls for mutable byte spans in the [parser loops](../toolchain/parser/Pure.hf)."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import HoldFastError, elaborate, parser, solver_ledger, sync_lowering
from toolchain.elaborate import _Elaborator
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import (
    _BOOL,
    _INT_SPECS,
    _U8,
    _app,
    _apps,
    _constant,
    _int_term,
    _term,
)


def _branches() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b""))
    span = _app(_constant("Span"), _U8)
    entry = elab.fresh(span)
    guard = elab.fresh(_BOOL)
    offset = _int_term(_INT_SPECS["usize"], 0)
    stored = _int_term(_INT_SPECS["u8"], 7)
    first = _apps(_constant("Span_Write"), _U8, entry, offset, stored)
    for changed in (entry, elab.fresh(span), _apps(_constant("Span_Invalidate"), _U8, entry),
                    _apps(_constant("Span_ReadOnly"), _U8, entry),
                    _apps(_constant("Span_Slice"), _U8, entry, offset, offset)):
        for left, right in ((first, changed), (changed, first)):
            before = _term("if", span, guard, left, right)
            after = _apps(_constant("Span_Write"), _U8, before, offset, stored)
            for value in (before, after):
                ensure(elab._loop_preserves_span(entry, value) == (changed == entry),
                       f"wrong descriptor verdict for {changed}")


def _source() -> None:
    source = b"""module Driver;
public record Event(byte Value, bool Changed);
public Event Run(ref Span<byte> dst, usize count, bool touch)
    ~> writes(dst)
    requires dst.CanRead && dst.CanWrite && dst.Length == 2usize
{
    var left = count;
    while (left > 0usize)
        invariant dst.CanRead && dst.CanWrite && dst.Length == 2usize
        decreases left
    {
        if (touch) { dst[0usize] = 8u8; }
        dst[1usize] = dst[1usize].WrappingAdd(1u8);
        left = left - 1usize;
    }
    return Event(dst[1usize], touch && count > 0usize);
}"""
    view = b"""module Views;
public record ByteView<region 'r>(in<'r> Span<byte> Data);
public ByteView<'r> Select<region 'r>(ref<'r> Span<byte> dst)
    ~> writes(dst)
    requires dst.CanRead && dst.CanWrite && dst.Length == 2usize
{
    let selected = dst.Slice(0usize, 1usize).ReadOnly();
    dst[1usize] = 7u8;
    return ByteView(in selected);
}"""
    with parser.cached_build(TOOLS.parent) as built:
        syntax = parser.parse_source(built, source, surface=True)
        proof = elaborate.elaborate(source, syntax)
        ensure("Span_ReplaceStore" in proof.gallina and not solver_ledger.ledger(proof.gallina),
               "lost the final store or relied on an assumption")
        lowered = sync_lowering.lower_module(source, syntax, checked=proof)
        elaborate.elaborate(view, parser.parse_source(built, view, surface=True))
        stale = view.replace(b"dst[1usize]", b"dst[0usize]")
        parsed = parser.parse_source(built, stale, surface=True)
        with raises(HoldFastError) as caught:
            elaborate.elaborate(stale, parsed)
        ensure(caught.exception.kind == "type" and "disjoint" in caught.exception.message, str(caught.exception))
    result = sync_lowering.verify_lowered_c(lowered, r"""
#include <stdio.h>
int main(void) {
    unsigned char bytes[] = {19, 4, 254, 37};
    struct holdfast_span_byte dst = {1, 1, 2, 1, 1, 1};
    struct holdfast_Event event;
    for (int i = 0; i < 3; ++i) {
        Run(bytes, &event, &dst, i, i != 1);
        printf("%u:%u,%u,%u,%u:%lu,%lu,%d\n", (unsigned)event.Value,
               (unsigned)bytes[0], (unsigned)bytes[1], (unsigned)bytes[2], (unsigned)bytes[3],
               dst.cursor, dst.length, event.Changed);
    }
    return 0;
}
""")
    ensure(result["stdout"] == "254:19,4,254,37:1,2,0\n255:19,4,255,37:1,2,0\n1:19,8,1,37:1,2,1\n",
           "wrong symbolic loop or backing bytes")


def cases() -> list[Case]:
    return [
        Case("span loop preservation requires every branch to keep the descriptor", _branches),
        Case("span loop writeback and returned record overlap", _source, lane="toolchain"),
    ]
