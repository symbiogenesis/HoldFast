# SPDX-License-Identifier: Apache-2.0
"""Check nested record updates against explicit reconstruction and refusal controls."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, sync_lowering
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent
SOURCE = b"""module NestedUpdates;

public record Cell(u32 Low, u32 High)
    invariant Ordered: Low <= High;
public record Pair(Cell First, Cell Second);

public u32 Observe()
{
    let pair = Pair(Cell(1u32, 2u32), Cell(5u32, 6u32));
    let updated = pair with { First.Low = 3u32, First.High = 4u32, Second.High = 7u32 };
    return updated.First.Low.WrappingAdd(updated.First.High)
        .WrappingAdd(updated.Second.Low).WrappingAdd(updated.Second.High);
}
"""


def _checked() -> None:
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, SOURCE, surface=True)
        checked = elaborate.elaborate(SOURCE, parsed)
        explicit = SOURCE.replace(
            b"First.Low = 3u32, First.High = 4u32, Second.High = 7u32",
            b"First = pair.First with { Low = 3u32, High = 4u32 }, Second = pair.Second with { High = 7u32 }",
        )
        explicit_checked = elaborate.elaborate(explicit, parser.parse_source(compiled, explicit, surface=True))
        ensure(
            checked.gallina.replace(checked.source_sha256, "") ==
            explicit_checked.gallina.replace(explicit_checked.source_sha256, ""),
            "nested update changes elaborated term relative to explicit reconstruction",
        )
        lower = sync_lowering.lower_module(SOURCE, parsed, checked=checked)
        driver = r"""
#include <stdio.h>
int main(void) {
    printf("%u\n", Observe());
    return 0;
}
"""
        report = sync_lowering.verify_lowered_c(lower, driver)
        ensure(report["stdout"] == "19\n", "nested update did not preserve untouched fields or update both leaves")

        original = b"First.Low = 3u32, First.High = 4u32, Second.High = 7u32"
        for patch, diagnostic in (
            (b"First.Missing = 0u32", "no field"),
            (b"First = Cell(1u32, 2u32), First.High = 3u32", "overlapping"),
            (b"First.High = 3u32, First = Cell(1u32, 2u32)", "overlapping"),
            (b"First.Low = 1u32, First.Low = 2u32", "duplicate"),
            (b"First.High = 3u32, First.Low = 1u32", "declaration order"),
            (b"Second.High = 7u32, First.High = 3u32", "declaration order"),
            (b"First.Low = 3u32", "Ordered"),
            (b"First.High.Missing = 0u32", "requires a record value"),
        ):
            negative = SOURCE.replace(original, patch)
            parsed_negative = parser.parse_source(compiled, negative, surface=True)
            with raises(HoldFastError) as refused:
                elaborate.elaborate(negative, parsed_negative)
            ensure(diagnostic in str(refused.exception),
                   f"expected {diagnostic!r} refusal, got {refused.exception}")
        noncopyable = b"""module NestedUpdates;
public record Cell(u32 Low, u32 High);
public record Pair(Cell First, Span<byte> Data);
public Pair Update(Pair value) => value with { First.Low = 1u32 };
"""
        with raises(HoldFastError) as refused:
            elaborate.elaborate(noncopyable, parser.parse_source(compiled, noncopyable, surface=True))
        ensure("copyable records" in str(refused.exception), f"expected copyability refusal, got {refused.exception}")


def cases() -> list[Case]:
    return [Case("nested record updates retain invariants, order and copyability", _checked, lane="toolchain")]
