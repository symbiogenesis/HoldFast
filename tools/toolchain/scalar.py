# SPDX-License-Identifier: Apache-2.0
"""Portable decisions for [pure expressions](../../docs/tooling/pure-prototype.md#extended-pure-expressions).

Keep syntax trees, proof evidence, budgets and diagnostic locations with the host.
The [browser emitter](scalar_codegen.py) accepts only the scalar expressions below.
"""

from collections.abc import Callable
from typing import Literal, NamedTuple


class Operator(NamedTuple):
    operand: Literal["Nat", "bool", "same"]
    result: Literal["Nat", "bool"]
    gallina: str = ""
    arity: Literal[1, 2] = 2


TYPES = {"Nat": "Corelib.Init.Datatypes.nat", "bool": "Corelib.Init.Datatypes.bool"}
TRUE = "Corelib.Init.Datatypes.true"
FALSE = "Corelib.Init.Datatypes.false"
SATURATING_SUB = "Nat.SaturatingSub"
OPERATORS = {
    "+": Operator("Nat", "Nat", "add"),
    "-": Operator("Nat", "Nat", "sub"),
    "*": Operator("Nat", "Nat", "mul"),
    "/": Operator("Nat", "Nat", "div"),
    "%": Operator("Nat", "Nat", "modulo"),
    SATURATING_SUB: Operator("Nat", "Nat", "sub"),
    "<": Operator("Nat", "bool", "ltb"),
    "<=": Operator("Nat", "bool", "leb"),
    ">": Operator("Nat", "bool", "ltb"),
    ">=": Operator("Nat", "bool", "leb"),
    "==": Operator("same", "bool", "eqb"),
    "!=": Operator("same", "bool", "eqb"),
    "!": Operator("bool", "bool", arity=1),
    "&&": Operator("bool", "bool"),
    "||": Operator("bool", "bool"),
}
PREMISES = {
    "-": "Nat subtraction requires proof that the left operand is at least the right operand. "
         "Use Nat.SaturatingSub to clamp at zero",
    "/": "Nat division requires proof of a nonzero divisor",
    "%": "Nat remainder requires proof of a nonzero divisor",
}


def operand_error(op: str, expected: str, left: str, right: str) -> str | None:
    if op == "!":
        return None if left == expected else "'!' operand must be bool"
    if left != right and (expected == "same" or op in ("<", "<=", ">", ">=")):
        return f"'{op}' operands must have the same type"
    if expected != "same" and (left != expected or right != expected):
        return f"'{op}' operands must be {expected}"
    return None


def label_error(named: bool, label: str | None, parameter: str, index: int, callee: str) -> str | None:
    if label is None:
        return "positional arguments cannot follow a named argument" if named else None
    if label != parameter:
        return f"argument {index} to '{callee}' must name parameter '{parameter}', got '{label}'"
    return None


def arithmetic(op: str, left: int, right: int) -> int | None:
    if op == "+":
        return left + right
    if op == "*":
        return left * right
    if op == SATURATING_SUB:
        return left - right if left >= right else 0
    if op == "-":
        return left - right if left >= right else None
    if right == 0:
        return None
    if op == "/":
        return left // right
    if op == "%":
        return left % right
    raise ValueError("unknown arithmetic operation")


def comparison(op: str, left: int, right: int) -> bool:
    if op == "==":
        return left == right
    if op == "!=":
        return left != right
    if op == "<":
        return left < right
    if op == "<=":
        return left <= right
    if op == ">":
        return left > right
    if op == ">=":
        return left >= right
    raise ValueError("unknown comparison")


def logical(op: str, left: bool | None, right: bool | None) -> bool | None:
    if op == "!":
        return None if left is None else not left
    decisive = op == "||"
    if left is decisive or right is decisive:
        return decisive
    return None if left is None or right is None else not decisive


def premise(op: str, left: str, right: str) -> tuple[str, str, str]:
    if op == ">":
        return "<", right, left
    if op == ">=":
        return "<=", right, left
    if op in ("==", "!=") and left > right:
        return op, right, left
    return op, left, right


def inverse(op: str) -> str:
    if op == "==":
        return "!="
    if op == "!=":
        return "=="
    if op == "<":
        return ">="
    if op == "<=":
        return ">"
    if op == ">":
        return "<="
    return "<"


def justified(op: str, left: str, right: str, left_min: int, right_min: int, right_known: int | None,
              zero: str, one: str, has: Callable[[str, str, str], bool],
              closed_left: Callable[[], int | None], closed_right: Callable[[], int | None]) -> bool:
    # Delay closed evaluation until weaker facts fail. Evaluation consumes the caller's budget.
    if op == "-":
        if (left == right or (right_known is not None and left_min >= right_known)
                or has("<=", right, left) or has("<", right, left) or has("==", left, right)):
            return True
        bound = closed_right()
        if bound is None:
            return False
        if left_min >= bound:
            return True
        actual = closed_left()
        return actual is not None and actual >= bound
    if op in ("/", "%"):
        if (right_min > 0 or has("<", zero, right) or has("<=", one, right)
                or has("==", one, right) or has("!=", zero, right)):
            return True
        divisor = closed_right()
        return divisor is not None and divisor != 0
    return True


def lower_bound(op: str, left: int, right: int, known: int | None, limit: int) -> int:
    if op in ("+", "*"):
        bound = left + right if op == "+" else left * right
        return min(bound, limit)
    return 0 if known is None else known


def emit(op: str, primitive: str, operand: str, left: str, right: str) -> str:
    if op == "!":
        return f"(if {left} then {FALSE} else {TRUE})"
    if op == "&&":
        return f"(if {left} then {right} else {FALSE})"
    if op == "||":
        return f"(if {left} then {TRUE} else {right})"
    if op in (">", ">="):
        return (f"(let holdfast_cmp_left := {left} in let holdfast_cmp_right := {right} in "
                f"Corelib.Init.Nat.{primitive} holdfast_cmp_right holdfast_cmp_left)")
    # Bind both operands exactly once, with names disjoint from source locals.
    if operand == "bool":
        equality = (f"(let holdfast_eq_left := {left} in let holdfast_eq_right := {right} in "
                    "if holdfast_eq_left then holdfast_eq_right else "
                    f"(if holdfast_eq_right then {FALSE} else {TRUE}))")
        return equality if op == "==" else f"(if {equality} then {FALSE} else {TRUE})"
    term = f"(Corelib.Init.Nat.{primitive} {left} {right})"
    return f"(if {term} then {FALSE} else {TRUE})" if op == "!=" else term
