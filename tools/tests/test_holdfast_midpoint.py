# SPDX-License-Identifier: Apache-2.0
"""Check the binary search midpoint on represented words."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError

_STEP = b"""module Midpoint;
public usize Step(in Span<i64> a, usize start, usize stop, i64 key)
    ~> reads(a)
    requires a.CanRead
    requires start < stop
    requires stop <= a.Length
{
    let mid = start + (stop - start) / 2usize;
    if (a[mid] < key) { return mid + 1usize; }
    return mid;
}
"""


def _check() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, _STEP, surface=True)
        try:
            checked = elaborate.elaborate(_STEP, parsed, require_word_proofs=True)
        except HoldFastError as err:
            raise AssertionError(f"{err.line}:{err.column}: {err.message}") from err
    module = elaborate.gallina_module_name(checked.module)
    names = solver_ledger.word_exports(checked.gallina)
    ensure(len(names) == 4, str(names))
    for expression in (b"stop - start", b"(stop - start) / 2usize", b"start + (stop - start) / 2usize", b"mid + 1usize"):
        start = _STEP.index(expression)
        ensure(any(name.startswith(f"holdfast_word_{start}_{start + len(expression)}_") for name in names),
               f"missing equation at {expression!r}: {names}")
    rocq_cache.replay_gallina(
        "Midpoint", checked.gallina, "".join(f"Print Assumptions {module}.{name}.\n"
                                           for name in [*names, "HoldFastMidpoint.midpoint"]),
        expected_reports=len(names) + 1, audit_module=module,
    )


def _refuse() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for before, after, reason in (
            (b"start + (stop - start) / 2usize", b"(start + stop) / 2usize", "addition"),
            (b"stop - start", b"start - stop", "subtraction"),
            (b"start < stop", b"start <= stop", "addition"),
            (b"2usize", b"0usize", "nonzero divisor"),
            (b"mid + 1usize", b"mid + 2usize", "addition"),
            (b"stop <= a.Length", b"start < a.Length", "Span.Length bounds"),
        ):
            source = _STEP.replace(before, after)
            parsed = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg=f"accepted {source!r}") as error:
                elaborate.elaborate(source, parsed)
            ensure(reason in error.exception.message, f"{after!r}: {error.exception}")


def cases() -> list[Case]:
    return [
        Case("checked midpoint, guarded lookup and advance", _check, lane="toolchain"),
        Case("unsafe midpoint and changed guards refuse", _refuse, lane="toolchain"),
    ]
