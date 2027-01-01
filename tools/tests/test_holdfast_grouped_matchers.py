# SPDX-License-Identifier: Apache-2.0
"""Check grouped constructor arms from their authored tokens through executable C."""

from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, loans, mathematical_authoring, parser, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.surface_syntax import nodes

_SOURCE = b"""module Dispatch;
public union Event { Left(u32 First, u32 Second); Right(u32 First, u32 Second); Stop; }
private Event Read(Event event) => event;
private u32 Select(Event event) => match (Read(event)) {
    {Left, Right}(First: value, Second: _) => value,
    Stop => 0u32,
};
private u32 Reorder(Event event) {
    match (event) {
        Stop => return 0u32;
        Left(x, y) or Right(y, x) => return if (x == 2u32) y else x;
    }
}
public bool TestEvents()
    ensures result
    => Select(Left(2u32, 3u32)) == 2u32 && Select(Right(4u32, 5u32)) == 4u32
    && Select(Stop) == 0u32 && Reorder(Left(2u32, 3u32)) == 3u32
    && Reorder(Right(4u32, 5u32)) == 5u32 && Reorder(Stop) == 0u32;
"""


def _runtime() -> None:
    explicit = _SOURCE.replace(
        b"{Left, Right}(First: value, Second: _)", b"Left(value, _) or Right(value, _)",
    )
    generated: list[str] = []
    with parser.cached_build(TOOLS.parent) as compiled:
        for source in (_SOURCE, explicit):
            tree = parser.parse_source(compiled, source, surface=True)
            checked = elaborate.elaborate(source, tree)
            formatted = mathematical_authoring.format_syntax(compiled, source)
            if source == _SOURCE:
                ensure(b"{Left, Right}(First: value, Second: _)" in formatted, str(formatted))
            ensure(mathematical_authoring.format_syntax(compiled, formatted) == formatted, "unstable arm layout")
            for function in ("Select", "Reorder"):
                graph = loans.lower_function(tree, function)
                report = loans.analyze(graph.owners, graph.graph)
                arms = [item for item in graph.graph.nodes if item.name.startswith("arm_")]
                ensure(len(arms) == 3 and bool(report.paths) and all(not path.issues for path in report.paths), str(report.paths))
            lowered = sync_lowering.lower_module(source, tree, checked=checked)
            generated.append(lowered.c_source)
            sync_lowering.verify_lowered_c(lowered, "int main(void) { return TestEvents() ? 0 : 1; }")
    ensure(generated[0] == generated[1], "the two grouped spellings lowered differently")
    ensure(generated[0].count("Read(&") == 1, "expected one call to the grouped subject")


def _dependent() -> None:
    source = b"""module Data;
union Input {
    Local(Nat Length, Vec<Nat, Length> Values);
    Remote(Nat Count, Vec<Nat, Count> Values);
    Cached(Nat Size, Vec<Nat, Size> Values);
}
definition Nat Length(Input input) => match (input) {
    {Local, Remote}(n, values) or Cached(n, values) => n,
};
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
        bad = source.replace(b"Vec<Nat, Size>", b"Vec<Nat, (Size + 1)>")
        with raises(HoldFastError) as failure:
            elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
        ensure("different types" in failure.exception.message, str(failure.exception))


def _refusals() -> None:
    source = b"""module F;
union Event { Late(Nat First); Slow(Nat Second); }
definition bool Try(Event event) => match (event) { {Late, Slow}(n) => true };
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        for before, after, reason in (
            (b"Slow(Nat", b"Slow(bool", "different types"),
            (b"Slow(Nat", b"Slow(in Nat", "loan modes"),
            (b"{Late, Slow}", b"{Late, late}", "uppercase"),
            (b"{Late, Slow}", b"{Late}", "syntax"),
            (b"{Late, Slow}(n)", b"{Late, Slow}()", "nullary"),
            (b"{Late, Slow}(n)", b"Late(n) or Slow(other)", "same names"),
            (b"{Late, Slow}(n)", b"Late(n) or Slow(_)", "same names"),
            (b"{Late, Slow}(n)", b"Late(n) or Slow(n) when true", "once-only guard"),
            (b"{Late, Slow}(n)", b"{Late, Slow}(n) when true", "once-only guard"),
            (b"{Late, Slow}", b"{Late, Slow, Late}", "unreachable match arm"),
            (b"{Late, Slow}(n)", b"Late(0) or Late(Succ(_)) or Late(_) or Slow(_)", "earlier cases cover"),
            (b"Slow(Nat Second);", b"Slow(Nat Second); Other;", "non-exhaustive"),
            (b"Slow(Nat Second);", b"Slow(Nat Second, Nat Third);", "expects 2 pattern arguments"),
            (b"Slow(Nat Second);", b"Slow(Nat Second); Other(Span<byte> Data);", "copyable scrutinee"),
            (b"Slow(Nat Second);", b"Slow(Nat Second); Other(Result<u32, ArithmeticError> R);", "verdict obligations"),
            (b"match (event) { {Late, Slow}(n) => true }", b"event is not Late(n)", "cannot introduce bindings"),
        ):
            bad = source.replace(before, after)
            with raises(HoldFastError, msg=f"accepted {bad!r}") as failure:
                elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
            error = failure.exception
            ensure(reason in error.message or reason == error.kind, f"expected {reason} for {bad!r}, got {error}")

        inductive = source.replace(b"union Event", b"inductive Event")
        elaborate.elaborate(inductive, parser.parse_source(compiled, inductive, surface=True))
        for payload in (b"Span<byte>", b"Result<u32, ArithmeticError>"):
            bad = inductive.replace(b"Nat ", payload + b" ")
            with raises(HoldFastError) as failure:
                elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
            ensure("copyable scrutinee" in failure.exception.message, str(failure.exception))

        tree = parser.parse_source(compiled, source, surface=True)
        group = next(item for item in nodes(tree) if item["kind"] == "grouped_pattern")
        names = cast("list[parser.Json]", group["names"])
        names.reverse()
        with raises(HoldFastError) as failure:
            elaborate.elaborate(source, tree)
        ensure(failure.exception.kind == "protocol", "accepted detached constructor order")


def cases() -> list[Case]:
    return [
        Case("grouped constructor bindings, selection and loan branches", _runtime, lane="toolchain"),
        Case("dependent payload alignment across grouped and ordinary alternatives", _dependent, lane="toolchain"),
        Case("grouped constructor syntax, source, resource, type and coverage refusals", _refusals, lane="toolchain"),
    ]
