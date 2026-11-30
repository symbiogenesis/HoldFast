# SPDX-License-Identifier: Apache-2.0
"""Compare finite mode solvers under [the modal contract](../../docs/extensions/modal-staged-polymorphism.md#modal-and-adjoint-unification)."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from itertools import product
from typing import TYPE_CHECKING, Literal

if TYPE_CHECKING:
    from collections.abc import Mapping

    from .modal_algebra import Mode

type ModeExpr = Mode | str | LatticeOp
type ModeRow = tuple[Mode, ...]


@dataclass(frozen=True)
class LatticeOp:
    operator: Literal["meet", "join"]
    left: ModeExpr
    right: ModeExpr


def _variables(expression: ModeExpr) -> frozenset[str]:
    if isinstance(expression, str):
        return frozenset((expression,))
    if isinstance(expression, LatticeOp):
        return _variables(expression.left) | _variables(expression.right)
    return frozenset[str]()


def _evaluate(expression: ModeExpr, assignment: dict[str, Mode]) -> Mode:
    if isinstance(expression, str):
        return assignment[expression]
    if isinstance(expression, LatticeOp):
        left = _evaluate(expression.left, assignment)
        right = _evaluate(expression.right, assignment)
        return left.meet(right) if expression.operator == "meet" else left.join(right)
    return expression


@dataclass(frozen=True)
class ModeOrder:
    smaller: ModeExpr
    larger: ModeExpr

    def variables(self) -> frozenset[str]:
        return _variables(self.smaller) | _variables(self.larger)

    def holds(self, assignment: dict[str, Mode]) -> bool:
        return _evaluate(self.smaller, assignment).leq(_evaluate(self.larger, assignment))


@dataclass(frozen=True)
class ModeComparison:
    variables: tuple[str, ...]
    direct: frozenset[ModeRow]
    decision_diagram: frozenset[ModeRow]
    propagation_passes: int
    residual_candidates: int
    diagram_nodes: int


def _direct(
    variables: tuple[str, ...],
    domains: Mapping[str, tuple[Mode, ...]],
    constraints: tuple[ModeOrder, ...],
) -> tuple[frozenset[ModeRow], int, int]:
    # Each inequality restricts the supported values of every variable it mentions.
    # Repeat those restrictions to a fixed point before enumerating residual choices.
    possible = {name: set(values) for name, values in domains.items()}
    relations = []
    for constraint in constraints:
        referenced = constraint.variables()
        scope = tuple(name for name in variables if name in referenced)
        rows = tuple(
            row for row in product(*(domains[name] for name in scope))
            if constraint.holds(dict(zip(scope, row, strict=True)))
        )
        if not rows:
            return frozenset[ModeRow](), 0, 0
        relations.append((scope, rows))

    passes = 0
    changed = True
    while changed:
        passes += 1
        changed = False
        for scope, rows in relations:
            live_rows = [row for row in rows if all(
                value in possible[name] for name, value in zip(scope, row, strict=True)
            )]
            if not live_rows:
                return frozenset[ModeRow](), passes, 0
            for index, name in enumerate(scope):
                supported = {row[index] for row in live_rows}
                if possible[name] != supported:
                    possible[name] = supported
                    changed = True

    candidates = 0
    accepted: set[ModeRow] = set()
    for row in product(*(possible[name] for name in variables)):
        candidates += 1
        assignment = dict(zip(variables, row, strict=True))
        if all(constraint.holds(assignment) for constraint in constraints):
            accepted.add(row)
    return frozenset(accepted), passes, candidates


@dataclass(frozen=True, eq=False)
class _Decision:
    index: int
    branches: tuple[bool | _Decision, ...]


def _diagram(
    variables: tuple[str, ...],
    domains: Mapping[str, tuple[Mode, ...]],
    constraints: tuple[ModeOrder, ...],
) -> tuple[frozenset[ModeRow], int]:
    # Intern reduced nodes for fixed variable and branch order. Compile each
    # inequality over the variables it mentions and conjoin its diagram.
    choices = tuple(domains[name] for name in variables)

    @cache
    def node(index: int, branches: tuple[bool | _Decision, ...]) -> bool | _Decision:
        first = branches[0]
        if all(branch is first for branch in branches):
            return first
        return _Decision(index, branches)

    def compile_order(constraint: ModeOrder) -> bool | _Decision:
        referenced = constraint.variables()
        scope = tuple(index for index, name in enumerate(variables) if name in referenced)

        def build(position: int, assignment: dict[str, Mode]) -> bool | _Decision:
            if position == len(scope):
                return constraint.holds(assignment)
            index = scope[position]
            name = variables[index]
            return node(index, tuple(build(position + 1, assignment | {name: mode}) for mode in choices[index]))

        return build(0, {})

    @cache
    def conjoin(left: bool | _Decision, right: bool | _Decision) -> bool | _Decision:
        if isinstance(left, bool):
            return right if left else False
        if isinstance(right, bool):
            return left if right else False
        index = min(left.index, right.index)
        size = len(choices[index])
        left_branches = left.branches if left.index == index else (left,) * size
        right_branches = right.branches if right.index == index else (right,) * size
        return node(index, tuple(conjoin(a, b) for a, b in zip(left_branches, right_branches, strict=True)))

    root: bool | _Decision = True
    for constraint in constraints:
        root = conjoin(root, compile_order(constraint))

    reachable: set[_Decision] = set()

    @cache
    def models(current: bool | _Decision, index: int) -> tuple[ModeRow, ...]:
        if isinstance(current, bool):
            return tuple(product(*choices[index:])) if current else ()
        reachable.add(current)
        alternatives = zip(choices[current.index], current.branches, strict=True)
        tails = tuple((choice, *tail) for choice, branch in alternatives for tail in models(branch, current.index + 1))
        return tuple((*prefix, *tail) for prefix in product(*choices[index:current.index]) for tail in tails)

    result = frozenset(models(root, 0))
    return result, len(reachable)


def compare_mode_solvers(
    domains: Mapping[str, tuple[Mode, ...]],
    constraints: tuple[ModeOrder, ...],
) -> ModeComparison:
    """Return both exact solution sets over finite declared mode choices, in declaration order."""
    if any(not values or len(set(values)) != len(values) for values in domains.values()):
        raise ValueError("mode domains must be nonempty and contain distinct choices")
    for constraint in constraints:
        unknown = constraint.variables() - domains.keys()
        if unknown:
            raise ValueError(f"undeclared mode variables: {', '.join(sorted(unknown))}")
    variables = tuple(domains)
    direct, passes, candidates = _direct(variables, domains, constraints)
    diagram, nodes = _diagram(variables, domains, constraints)
    return ModeComparison(variables, direct, diagram, passes, candidates, nodes)
