# SPDX-License-Identifier: Apache-2.0
"""Check the authored choice program, its grade and complete reaction history."""

from itertools import product
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import handler_source, parser
from toolchain.ast import HoldFastError

_FIXTURE = TOOLS / "tests" / "fixtures" / "handler-snapshot.hf"


def _source() -> None:
    source = _FIXTURE.read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        report = handler_source.qualify(TOOLS.parent, compiled, source)
        ensure(report["result"] == 6 and report["calls"] == 2, "wrong combined result")
        ensure(report["rocqchk_axioms"] == [], "unexpected assumption")
        origins = cast("dict[str, object]", report["origins"])
        resumes = cast("list[list[int]]", origins["resumptions"])
        ensure([source[a:b] for a, b in resumes] == [b"resume k(false)", b"resume k(true)"],
               "wrong continuation sites")
        # The second argument performs its own operation in each deep resumption.
        nested = (source.replace(b"bool bit", b"bool bit, bool bit2")
                  .replace(b"pick.Choose()", b"pick.Choose(), pick.Choose()")
                  .replace(b"NatExact(2)", b"NatBound(5)").replace(b"1 + 2", b"8 + 7"))
        four = handler_source.qualify(TOOLS.parent, compiled, nested)
        ensure(four["result"] == 60 and four["peak"] == 3 and four["work"] == 29,
               f"wrong nested call result {four}")
        expected = [(list(bits), 15) for bits in product((False, True), repeat=2)]
        ensure(four["responses"] == expected, "lost a reply history")
        for old, new, diagnostic in (
            (b"NatExact(2)", b"NatExact(1)", "2 callback uses"),
            (b"NatExact(2)", b"NatBound(1)", "2 callback uses"),
            (b"resume k(false)", b"resume k(true)", "expects False"),
            (b"resume k(true)", b"resume x(true)", "expects 'k'"),
            (b"pick.Choose()", b"other.Choose()", "expects 'pick'"),
            (b"return answer => answer", b"return answer => bit", "expects 'answer'"),
            (b"resumes(0..2)", b"resumes(0..1)", "expects '2'"),
            (b"1 + 2", b"1 + 256", "up to 255"),
            (b"1 + 2", b"1 * 2", "expects '+'"),
            (b"1 + 2", b"1 + owner", "natural literal"),
        ):
            with raises(HoldFastError) as rejected:
                handler_source.project(compiled, source.replace(old, new))
            error = rejected.exception
            ensure(error.kind == "type" and error.line > 1 and diagnostic in error.message, f"{old}: {error}")


def cases() -> list[Case]:
    return [Case("authored deep choices preserve each graded callback history", _source, lane="toolchain")]
