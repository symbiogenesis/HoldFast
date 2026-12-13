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
            Case("incremental-inspection-modes-and-detached-results", _inspection_views),
            Case("incremental-budget-changes-and-prefix-accounting", _budgets)]
