# SPDX-License-Identifier: Apache-2.0
"""Check left-to-right value observations against the synchronous C11 backend."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, sync_lowering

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
    with raises(ValueError, msg="late read of a value argument reached C") as error:
        sync_lowering.lower_module(SOURCE, parsed, checked=checked)
    ensure("[PHASE0_TRIPWIRE:LOWER-VALUE_ORDER-62731afe]" in str(error.exception), str(error.exception))


def cases() -> list[Case]:
    return [Case("save a value before a later call modifies its storage", _value_before_call, lane="toolchain")]
