# SPDX-License-Identifier: Apache-2.0
"""Compare a live pure compiler session with independent cold checks after edits."""

from collections.abc import Callable
from typing import cast
from unittest.mock import patch

import toolchain as holdfast
from tests.harness import Case, ensure, raises
from toolchain import facts, pure_session

_SOURCE = b"""module Pipeline;
/// Initial gain.
public const Nat Gain = 2;
public Nat Scale(const Nat factor, Nat x) => factor * x;
public Nat First(Nat x) => Scale(Gain, x);
public Nat Last(Nat x) => Scale(3, First(x));
"""


def _same_refusal(kind: str, cold: Callable[[], object], warm: Callable[[], object]) -> None:
    def diagnostic(operation: Callable[[], object]) -> tuple[str, int, int, str]:
        with raises(holdfast.HoldFastError, msg=f"expected {kind} refusal") as raised:
            operation()
        error = raised.exception
        ensure(error.kind == kind, f"unexpected {error.kind} diagnostic: {error.message}")
        return error.kind, error.line, error.column, error.message

    ensure(diagnostic(cold) == diagnostic(warm), "incremental diagnostic differs from cold check")


def _dependent_edits() -> None:
    session = pure_session.PureSession()
    tail = _SOURCE.replace(b"Scale(3,", b"Scale(4,")
    changed = tail.replace(b"Gain = 2", b"Gain = 5")
    for source, expected in ((_SOURCE, 12), (tail, 16), (changed, 40),
                             (changed.replace(b"factor * x", b"factor + x"), 11)):
        value = session.evaluate(source, "Last(2)", "Nat")
        ensure(value == holdfast.evaluate(source, "Last(2)", "Nat") == holdfast.StaticEvaluation("Nat", expected),
               f"stale specialized result after editing {source!r}")
        ensure(session.translate(source) == holdfast.translate(source),
               "incremental emission changed source identity, specialized terms or fresh binders")

    prefix = _SOURCE.split(b"public Nat Last")[0]
    ensure(session.translate(prefix) == holdfast.translate(prefix), "deleted definition survived in output")
    _same_refusal("name", lambda: holdfast.evaluate(prefix, "Last(2)", "Nat"),
                  lambda: session.evaluate(prefix, "Last(2)", "Nat"))
    for invalid, kind in ((_SOURCE.replace(b"First(x)", b"First(true)"), "type"),
                          (_SOURCE.replace(b"Gain = 2", b"Seed = 2"), "name"),
                          (_SOURCE[:-3], "syntax")):
        _same_refusal(kind, lambda invalid=invalid: holdfast.translate(invalid),
                      lambda invalid=invalid: session.translate(invalid))
    ensure(session.translate(_SOURCE) == holdfast.translate(_SOURCE), "failed edit poisoned repair")


def _indirect_reads() -> None:
    session = pure_session.PureSession()
    source = b"""module Indirect;
public const Nat Base = 2;
public Nat Read() => Base;
public Nat Proxy() => Read();
public const Nat Limit = Proxy();
public Nat Divide(Nat x) => x / Proxy();
"""
    changed = source.replace(b"Base = 2", b"Base = 5")
    doubled = changed.replace(b"=> Base;", b"=> Base * 2;")
    for current, expected in ((source, 2), (changed, 5), (doubled, 10)):
        ensure(session.translate(current) == holdfast.translate(current), "stale transitive static call")
        ensure(session.evaluate(current, "Limit", "Nat") == holdfast.StaticEvaluation("Nat", expected),
               "indirect call retained an earlier body or constant")
    zero = doubled.replace(b"Base = 5", b"Base = 0")
    _same_refusal("type", lambda: holdfast.translate(zero), lambda: session.translate(zero))


def _binding_edits() -> None:
    session = pure_session.PureSession()
    source = b"""module Bindings;
public Nat Step(Nat x) => x;
public Nat Call(Nat y) => Step(x: y);
"""
    session.translate(source)
    for invalid, kind in ((source.replace(b"Nat x) => x", b"Nat z) => z"), "name"),
                          (source.replace(b"Nat x", b"const Nat x"), "unsupported"),
                          (source.replace(b"Nat Step", b"Nat Call"), "name"),
                          (source.replace(b"Nat Step(Nat x) => x", b"bool Step(Nat x) => true"), "type")):
        _same_refusal(kind, lambda invalid=invalid: holdfast.translate(invalid),
                      lambda invalid=invalid: session.translate(invalid))


def _inspection_views() -> None:
    session = pure_session.PureSession()
    edited = _SOURCE.replace(b"Initial", "Revised 🚀".encode()).replace(b"\n", b"\r\n")
    for source in (_SOURCE, edited, edited.replace(b"First(x)", b"First(1)"), _SOURCE):
        for tree, choices in ((False, True), (True, True), (True, False), (False, False)):
            actual = session.inspect(source, syntax_tree=tree, completion_options=choices)
            expected = holdfast.inspect_source(source, syntax_tree=tree, completion_options=choices)
            ensure(actual == expected, "inspection profile, documentation, sites or choices became stale")
            cast("list[dict[str, object]]", actual["symbols"])[0].clear()
            if tree:
                cast("dict[str, object]", actual["syntax"]).clear()
            ensure(session.inspect(source, syntax_tree=tree, completion_options=choices) == expected,
                   "a caller mutated retained compiler facts")

    session.inspect(_SOURCE, completion_options=True)
    with patch.object(facts, "MAX_COMPLETION_OPTIONS", 0):
        _same_refusal("inspection-limit", lambda: holdfast.inspect_source(_SOURCE, completion_options=True),
                      lambda: session.inspect(_SOURCE, completion_options=True))
        ensure(session.translate(_SOURCE) == holdfast.translate(_SOURCE),
               "completion limits changed ordinary translation")


def _resolver_edits() -> None:
    source = b"""module Choices;
public const Nat Spare = 1;
public Nat Identity(Nat x) => x;
public Nat Call(Nat Spare) => Identity(x: Spare) + 1;
"""
    # Renaming the constant removes shadowing and adds a completion in Call.
    renamed = source.replace(b"Nat Spare =", b"Nat Other =")
    extra = renamed.replace(b"=> x;", b"{ let copy = x; return copy; }")
    for choices in (False, True):
        session = pure_session.PureSession()
        for current in (source, renamed, extra, source):
            ensure(session.inspect(current, completion_options=choices)
                   == holdfast.inspect_source(current, completion_options=choices),
                   "stale symbol, argument label or visible completion after an earlier edit")


def _counter_edits() -> None:
    session = pure_session.PureSession()
    independent = _SOURCE.replace(b"First(x)", b"x")
    for current in (independent, independent.replace(b"Scale(Gain, x)", b"x"), independent):
        ensure(session.translate(current) == holdfast.translate(current), "stale specialization binder")

    source = b"""module Work;
public const Nat Base = 1;
public Nat Zero() => 0;
public Nat Choose(const Nat x) { if (Zero() == x) { return 1; } else { return 2; } }
public Nat Use() => Choose(0);
"""
    costly = source.replace(b"Base = 1", b"Base = 1 + 0")
    # The costlier initializer exhausts optional guard evaluation during specialization.
    with patch.object(holdfast, "MAX_STATIC_WORK", 14):
        for current in (costly, source, costly):
            emitted = session.translate(current)
            ensure(emitted == holdfast.translate(current), "stale guard evaluation")
            ensure(("(if " in emitted.gallina.split("Definition f_Use")[1]) == (current == costly),
                   "expected only the expensive initializer to leave the guard undecided")
    with patch.object(holdfast, "MAX_STATIC_WORK", 10):
        session.translate(source)
        _same_refusal("limit", lambda: holdfast.translate(costly), lambda: session.translate(costly))


def _budgets() -> None:
    session = pure_session.PureSession()
    prefix = b"module Budget; public const Nat Base = 1;"
    source = prefix + b" public const Nat Next = Base;"
    emitted = session.translate(source)
    with patch.object(holdfast, "MAX_OUTPUT_BYTES", len(emitted.gallina.encode()) - 1):
        _same_refusal("limit", lambda: holdfast.translate(source), lambda: session.translate(source))
    with patch.object(holdfast, "MAX_STATIC_WORK", 5):
        _same_refusal("limit", lambda: holdfast.translate(source), lambda: session.translate(source))
        session.translate(prefix)
        _same_refusal("limit", lambda: holdfast.translate(source), lambda: session.translate(source))
        _same_refusal("limit", lambda: holdfast.evaluate(prefix, "Base", "Nat"),
                      lambda: session.evaluate(prefix, "Base", "Nat"))
    ensure(session.translate(source) == emitted, "restored budgets failed to restore translation")


def cases() -> list[Case]:
    return [Case("incremental-dependencies-refusals-and-repair", _dependent_edits),
            Case("incremental-transitive-static-and-divisor-reads", _indirect_reads),
            Case("incremental-signature-and-duplicate-refusals", _binding_edits),
            Case("incremental-inspection-modes-and-detached-results", _inspection_views),
            Case("incremental-symbol-and-completion-edits", _resolver_edits),
            Case("incremental-binders-and-static-work", _counter_edits),
            Case("incremental-budget-changes-and-prefix-accounting", _budgets)]
