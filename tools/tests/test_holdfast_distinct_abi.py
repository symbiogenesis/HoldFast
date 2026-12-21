# SPDX-License-Identifier: Apache-2.0
"""Check [nominal types](../../docs/tooling/elaboration-prototype.md#nominal-types-resources-and-modules) across C calls."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate import elaborate

SOURCE = b"""module NominalReadings;

public distinct Tenths = u16;
public distinct Sensor = u16;
public distinct Adjustment = i64;
public distinct Count = usize;

public Tenths Wrap(u16 raw) => Tenths(raw);
public u16 Read(Tenths sample) => sample.Value;
public Adjustment Signed(Adjustment x) => Adjustment(x.Value);
public Count Size(Count n) => n;
public Sensor Identify(u16 raw) => Sensor(raw);
public u16 ReadAgain(u16 raw)
    ensures result == raw
{
    let wrapped = Wrap(raw);
    return Read(wrapped);
}
public Tenths Echo(Tenths sample) => Tenths(sample.Value);
public u16 FromCall(u16 raw) => Identify(raw).Value;
public Unit Update(ref Tenths sample, u16 next) {
    sample = Tenths(next);
}
"""

DRIVER = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

_Static_assert(_Generic(&Wrap, uint16_t (*)(uint16_t): 1, default: 0), "wrap");
_Static_assert(_Generic(&Read, uint16_t (*)(uint16_t): 1, default: 0), "project");
_Static_assert(_Generic(&Update, void (*)(uint16_t *, uint16_t): 1, default: 0), "update");
_Static_assert(_Generic(&Signed, int64_t (*)(int64_t): 1, default: 0), "signed");
_Static_assert(_Generic(&Size, size_t (*)(size_t): 1, default: 0), "size");

int main(void) {
    if (Signed(INT64_MIN) != INT64_MIN || Signed(INT64_MAX) != INT64_MAX ||
        Size(SIZE_MAX) != SIZE_MAX || Size(0) != 0) return 1;
    for (unsigned n = 0; n <= UINT16_MAX; ++n) {
        uint16_t slot = (uint16_t)~n;
        Update(&slot, n);
        if (slot != n || ReadAgain(n) != n || FromCall(n) != n ||
            Read(Echo(Wrap(n))) != n) return 2;
    }
    puts("65536 readings");
    return 0;
}
"""


def _runtime() -> None:
    with parser.cached_build(TOOLS.parent) as build:
        tree = parser.parse_source(build, SOURCE, surface=True)
    checked = elaborate(SOURCE, tree)
    lowered = sync_lowering.lower_module(SOURCE, tree, checked=checked)
    ensure("struct holdfast_Tenths" not in lowered.c_source, "distinct wrapper introduced aggregate storage")
    report = sync_lowering.verify_lowered_c(lowered, DRIVER)
    ensure(report["stdout"] == "65536 readings\n", "round trip lost a payload")
    exports = solver_ledger.math_exports(checked.gallina)
    ensure(any("ReadAgain_ensures" in name for name in exports), "missing round-trip theorem")
    audit = "".join(f"Print Assumptions HoldFast_NominalReadings.{name}.\n" for name in exports)
    rocq_cache.replay_gallina("NominalReadings", checked.gallina, audit,
                              expected_reports=len(exports), audit_module="HoldFast_NominalReadings")


def _refusals() -> None:
    with parser.cached_build(TOOLS.parent) as build:
        for changed in (b"Identify(raw)", b"raw"):
            source = SOURCE.replace(b"Read(wrapped)", b"Read(" + changed + b")")
            tree = parser.parse_source(build, source, surface=True)
            with raises(HoldFastError) as refusal:
                sync_lowering.lower_module(source, tree)
            ensure(refusal.exception.kind == "type" and
                   refusal.exception.line == source[:source.index(b"return Read(")].count(b"\n") + 1,
                   f"nominal mismatch reached the wrong rule: {refusal.exception}")
        for declaration, name in (
            ("distinct Pair = (u16, u16);", "Pair"),
            ("distinct Box<T> = T;", "Box<u16>"),
            ("distinct Positive = u16 invariant this.Value > 0u16;", "Positive"),
        ):
            source = f"module Wider; public {declaration} public {name} Echo({name} p) => p;".encode()
            tree = parser.parse_source(build, source, surface=True)
            checked = elaborate(source, tree)
            with raises(ValueError) as rejected:
                sync_lowering.lower_module(source, tree, checked=checked)
            ensure("distinct" in str(rejected.exception), f"wrong unsupported carrier: {rejected.exception}")


def cases() -> list[Case]:
    return [
        Case("distinct scalar values have the exact underlying C ABI", _runtime, lane="toolchain"),
        Case("nominal mismatches and unsupported wrappers refuse", _refusals, lane="toolchain"),
    ]
