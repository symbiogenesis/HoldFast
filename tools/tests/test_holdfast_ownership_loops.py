# SPDX-License-Identifier: Apache-2.0
"""Contextual syntax and linear exits for bounded ownership loops."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import HoldFastError, mathematical_authoring, parser, surface_syntax

SOURCE = (TOOLS / "tests" / "fixtures" / "ownership-loops.hf").read_bytes()


def _contextual_syntax() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        sample = SOURCE.replace(b"loop (Job", b"loop/* typed */ ( Job").replace(
            b"if (left == 0", b"Worker.recur(current); if (left == 0"
        ) + b"\npublic Unit Other(Job x){loop(x);recur(x);}\n"
        formatted = mathematical_authoring.format_syntax(compiled, sample)
        ensure(b"loop /* typed */ (Job" in formatted and b"loop(x);" in formatted, "loop spacing")
        ensure(b"Worker.recur(current);" in formatted, "qualified recur call")
        ensure(mathematical_authoring.format_syntax(compiled, formatted) == formatted, "idempotence")
        tree = parser.parse_source(compiled, formatted, surface=True)
        kinds: dict[str, list[bytes]] = {}
        for item in surface_syntax.nodes(tree):
            span = item["span"]
            assert isinstance(span, list) and isinstance(span[0], int) and isinstance(span[1], int)
            kinds.setdefault(str(item["kind"]), []).append(formatted[span[0]:span[1]])
        ensure(len(kinds["ownership_loop"]) == 2 and len(kinds["loop_binding"]) == 4, "header roles")
        ensure(kinds["recur"] == [b"recur(move next, left - 1);", b"recur(move restored, left - 1usize);"],
               "ordered repeat steps and spans")
        ensure(kinds["value_break"] == [b"break move current;", b"break Success(move done);",
                                        b"break Retry(error, move restored);"], "value break spans")
        ensure({b"loop(x)", b"recur(x)", b"Worker.recur(current)"} <= set(kinds["call"]), "call roles")
        for before, after in (
            (b"Job current =", b"Job current"),
            (b"decreases left", b""),
            (b"invariant left <= limit", b""),
            (b"move next, left - 1", b""),
            (b"move next, left - 1", b"current: move next, left - 1"),
        ):
            with raises(HoldFastError) as refusal:
                parser.parse_source(compiled, SOURCE.replace(before, after, 1), surface=True)
            ensure(refusal.exception.kind == "syntax", f"unexpected refusal for {before!r}")


def cases() -> list[Case]:
    return [
        Case("Contextual ownership loop syntax and layout", _contextual_syntax, lane="toolchain"),
    ]
