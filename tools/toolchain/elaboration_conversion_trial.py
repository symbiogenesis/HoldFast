# SPDX-License-Identifier: Apache-2.0
"""Bounded lazy conversion trial over closed pure benchmark terms."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain import elaborate
from toolchain.ast import HoldFastError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import _BOOL, _NAT, MAX_REDUCTIONS, MAX_WORK, _app, _constant, _term

if TYPE_CHECKING:
    from collections.abc import Generator, Iterable, Mapping

    from toolchain.elaborate_types import _Term

type _Process[R] = Generator[None, None, R]
MAX_STEPS = 40_000


@dataclass(slots=True)
class _Thunk:
    code: _Term
    bindings: dict[int, _Thunk]
    value: _Head | None = None


@dataclass(slots=True)
class _Head:
    kind: str
    symbol: str | int
    arguments: tuple[_Thunk, ...] = ()
    abstraction: _Thunk | None = None
    unfolded: _Head | None = None


def _race(processes: Iterable[_Process[bool]], *, stop_when: bool) -> _Process[bool]:
    pending = deque(processes)
    while pending:
        process = pending.popleft()
        try:
            next(process)
        except StopIteration as finished:
            if finished.value is stop_when:
                return stop_when
        else:
            pending.append(process)
        yield
    return not stop_when


class _Comparison:
    def __init__(self, definitions: Mapping[str, _Term]) -> None:
        self.definitions = definitions
        self.unfoldings = 0

    def _head(self, delayed: _Thunk) -> _Process[_Head]:
        if delayed.value is not None:
            return delayed.value
        yield
        code, bindings = delayed.code, delayed.bindings
        if code.kind == "app":
            function = yield from self._head(_Thunk(code.args[0], bindings))
            value = yield from self._apply(function, _Thunk(code.args[1], bindings))
        elif code.kind == "var":
            value = yield from self._head(bindings[cast("int", code.value)])
        elif code.kind == "lam":
            value = _Head(code.kind, code.value, abstraction=delayed)
        elif code.kind in {"const", "nat", "bool", "pair"}:
            value = _Head(code.kind, code.value, tuple(_Thunk(child, bindings) for child in code.args))
        else:
            raise ValueError(f"no trial reduction rule for {code.kind}")
        delayed.value = value
        return value

    def _apply(self, function: _Head, argument: _Thunk) -> _Process[_Head]:
        yield
        if abstraction := function.abstraction:
            formal = cast("int", abstraction.code.value)
            return (yield from self._head(_Thunk(abstraction.code.args[1], {**abstraction.bindings, formal: argument})))
        if function.kind != "const":
            raise ValueError("trial application has a non-function head")
        return _Head("const", function.symbol, (*function.arguments, argument))

    def _definition(self, value: _Head) -> _Term | None:
        return self.definitions.get(cast("str", value.symbol)) if value.kind == "const" else None

    def _unfold(self, value: _Head, code: _Term) -> _Process[_Head]:
        if value.unfolded is not None:
            return value.unfolded
        self.unfoldings += 1
        yield
        expanded = yield from self._head(_Thunk(code, {}))
        for argument in value.arguments:
            expanded = yield from self._apply(expanded, argument)
        value.unfolded = expanded
        return expanded

    def _terms(self, left: _Thunk, right: _Thunk) -> _Process[bool]:
        if left is right or (left.code == right.code and not left.bindings and not right.bindings):
            return True
        first = yield from self._head(left)
        second = yield from self._head(right)
        return (yield from self._heads(first, second))

    def _expanded(self, left: _Head, right: _Head, left_code: _Term | None, right_code: _Term | None) -> _Process[bool]:
        if left_code is not None:
            left = yield from self._unfold(left, left_code)
        if right_code is not None:
            right = yield from self._unfold(right, right_code)
        return (yield from self._heads(left, right))

    def _heads(self, left: _Head, right: _Head) -> _Process[bool]:
        yield
        if left.abstraction is not None or right.abstraction is not None:
            raise ValueError("trial comparison expects data results")
        left_code, right_code = self._definition(left), self._definition(right)
        same_head = (left.kind == right.kind and left.symbol == right.symbol
                     and len(left.arguments) == len(right.arguments))
        if same_head:
            arguments = _race((self._terms(x, y) for x, y in zip(left.arguments, right.arguments, strict=True)),
                              stop_when=False)
            if left_code is None:
                return (yield from arguments)
            return (yield from _race((arguments, self._expanded(left, right, left_code, right_code)), stop_when=True))
        if left_code is not None or right_code is not None:
            return (yield from self._expanded(left, right, left_code, right_code))
        return False

    def compare(self, left: _Term, right: _Term, *, budget: int = MAX_STEPS) -> dict[str, object]:
        if not 1 <= budget <= MAX_STEPS:
            raise ValueError("conversion trial budget exceeds the supported range")
        process = self._terms(_Thunk(left, {}), _Thunk(right, {}))
        for step in range(budget):
            try:
                next(process)
            except StopIteration as finished:
                return {"outcome": "equal" if finished.value else "unequal", "steps": step + 1,
                        "unfoldings": self.unfoldings}
        return {"outcome": "limit", "steps": budget, "unfoldings": self.unfoldings}


def _baseline(definitions: Mapping[str, _Term], left: _Term, right: _Term) -> dict[str, object]:
    checker = elaborate._Elaborator(_SurfaceSyntaxDecoder(b"module ConversionTrial;"))
    checker.definitions.update(definitions)
    outcome = "equal"
    try:
        checker.unify(left, right)
    except HoldFastError as error:
        if error.kind not in {"type", "limit"}:
            raise
        outcome = "unequal" if error.kind == "type" else "limit"
    except RecursionError:
        outcome = "limit"
    return {"outcome": outcome, "work": MAX_WORK - checker.work, "reductions": MAX_REDUCTIONS - checker.reductions}


def trials(depth: int) -> list[dict[str, object]]:
    """Compare both paths on synthetic positive and negative closed natural/Boolean terms."""
    if not 1 <= depth <= 12:
        raise ValueError("conversion trial depth must be between 1 and 12")
    n = _term("var", value=0)
    zero, one = _term("nat", value=0), _term("nat", value=1)
    definitions = {"Layer0": _term("lam", _NAT, n, value=0), "KeepZero": _term("lam", _NAT, zero, value=0)}
    for index in range(1, depth + 1):
        smaller = _constant(f"Layer{index - 1}")
        definitions[f"Layer{index}"] = _term("lam", _NAT, _app(smaller, _app(smaller, n)), value=0)
    slow = _constant(f"Layer{depth}")
    expensive_zero, expensive_one = _app(slow, zero), _app(slow, one)
    cases = (
        ("same-head", expensive_zero, _app(slow, _app(_constant("Layer0"), zero)), "equal"),
        ("discarded-argument", _app(_constant("KeepZero"), expensive_zero),
         _app(_constant("KeepZero"), expensive_one), "equal"),
        ("rigid-sibling", _term("pair", _NAT, _BOOL, expensive_zero, _term("bool", value=0)),
         _term("pair", _NAT, _BOOL, expensive_one, _term("bool", value=1)), "unequal"),
        ("transparent-mismatch", _app(_constant("Layer0"), zero), _app(_constant("Layer0"), one), "unequal"),
    )
    reports: list[dict[str, object]] = []
    for name, left, right, expected in cases:
        baseline = _baseline(definitions, left, right)
        candidate = _Comparison(definitions).compare(left, right)
        if baseline["outcome"] not in {expected, "limit"} or candidate["outcome"] != expected:
            raise ValueError(f"conversion trial {name} disagreed with the expected result")
        reports.append({"name": name, "depth": depth, "expected": expected, "baseline": baseline, "lazy": candidate})
    return reports
