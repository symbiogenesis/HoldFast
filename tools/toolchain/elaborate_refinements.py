# SPDX-License-Identifier: Apache-2.0
"""Explain a rejected use from checked operand versions, without re-running proof search."""

from collections.abc import Iterator
from typing import TYPE_CHECKING, cast

from toolchain.ast import FactLoss, HoldFastError
from toolchain.elaborate_types import Node, _Binding, _constant, _Term, _Write

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator

type Span = tuple[int, int]
MAX_COMPARISONS = 4096
_PRESERVE_LENGTH = frozenset({"Span_Write", "Span_Fill", "Span_CopyPrefix", "Span_Restore"})
_REVERSE = {"==": "==", "!=": "!=", "<": ">", ">": "<", "<=": ">=", ">=": "<="}
_NEGATE = {"==": "!=", "!=": "==", "<": ">=", ">": "<=", "<=": ">", ">=": "<"}


def _span(node: Node) -> Span:
    start, end = cast("list[int]", node["span"])
    return start, end


def _version(checker: _Elaborator, node: Node, value: _Term,
             env: dict[str, _Binding]) -> tuple[str, _Write] | None:
    """Use identity to distinguish equal-valued locals and separate execution paths."""
    name, _ = checker._extract_ref_or_var_name(node)
    if name is None:
        return None
    binding = env.get(name)
    # An earlier argument can write before statement writeback.
    for target, update, index in reversed(checker.last_call_updates):
        if index is None and checker._extract_ref_or_var_name(target)[0] == name:
            binding = update
            break
    if binding is None or binding.term is not value or binding.write is None:
        return None
    write = binding.write
    if write.before is None or write.before == value:
        return None
    if name in checker.local_borrows:
        _, owner, path = checker.local_borrows[name]
        if path:
            return None
        name = owner
    return name, write


def _conditions(checker: _Elaborator, write: _Write) -> Iterator[tuple[Span, str, _Term, _Term]]:
    """Only follow positive conjunctions and the selected branch of a negation."""
    pending = [(fact, True) for fact in checker.active_facts[-MAX_COMPARISONS:]]
    seen: set[tuple[int, bool]] = set()
    while pending and len(seen) < MAX_COMPARISONS:
        term, truth = pending.pop()
        if (id(term), truth) in seen:
            continue
        seen.add((id(term), truth))
        head, args = checker.spine(term)
        if head == _constant("!") and len(args) == 1:
            pending.append((args[0], not truth))
        elif len(args) == 2 and head == _constant("&&" if truth else "||"):
            pending.extend((arg, truth) for arg in args)
        elif len(args) == 2 and (source := checker.comparison_sites.get(id(term))) is not None:
            original, site, operator = source
            if original is not term or site[1] > write.site[0]:
                continue
            yield site, operator if truth else _NEGATE[operator], args[0], args[1]


def _literal(value: _Term) -> int | None:
    if value.kind in {"int", "nat"} and isinstance(value.value, int):
        return value.value
    return None


def _excludes_zero(operator: str, bound: _Term) -> bool:
    literal = _literal(bound)
    if literal is None:
        return False
    return {"!=": literal == 0, "==": literal != 0, ">": literal >= 0,
            ">=": literal > 0, "<": literal <= 0, "<=": literal < 0}[operator]


def divisor(checker: _Elaborator, error: HoldFastError, node: Node, value: _Term,
            env: dict[str, _Binding]) -> None:
    version = _version(checker, cast("Node", node["right"]), value, env)
    if version is None:
        return
    name, write = version
    old = cast("_Term", write.before)
    origin = write.origin if _literal(old) not in (None, 0) else None
    if old.kind == "var":
        for site, operator, left, right in _conditions(checker, write):
            if ((left == old and _excludes_zero(operator, right))
                    or (right == old and _excludes_zero(_REVERSE[operator], left))):
                origin = site
                break
    if origin is not None:
        change = f"{write.operation} '{name}'"
        if _literal(value) == 0:
            change += " with value 0"
        error.explain_fact_loss(FactLoss(origin, write.site, _span(node),
                                         f"'{name}' was nonzero", change), checker.protocol.sites)


def length_parent(checker: _Elaborator, value: _Term) -> _Term | None:
    """Recognize [span updates](elaborate_whnf.py#_whnf_span_op) that retain the receiver length."""
    head, args = checker.spine(value)
    if head.kind == "const" and head.value in _PRESERVE_LENGTH and len(args) >= 2:
        return args[1]
    return None


def _length(checker: _Elaborator, value: _Term) -> int | None:
    while (parent := length_parent(checker, value)) is not None:
        value = parent
    head, args = checker.spine(value)
    if ((head == _constant("Span_AllocZeroed") and len(args) == 3)
            or (head == _constant("Span_Slice") and len(args) == 4)):
        return _literal(args[-1])
    return None


def span_index(checker: _Elaborator, error: HoldFastError, node: Node, receiver: Node, index: Node,
               span: _Term, offset: _Term, env: dict[str, _Binding]) -> HoldFastError:
    """Require a bound for the same index and receiver before the responsible write."""
    changes = [(_version(checker, operand, value, env), operand is receiver)
               for operand, value in ((receiver, span), (index, offset))]
    # Do not combine values from two writes into a hypothetical earlier state.
    for version, changed_span in changes:
        if version is None or any(other is not None and other is not version and other[1].site[1] >= version[1].site[1]
                                  for other, _ in changes):
            continue
        name, write = version
        before = cast("_Term", write.before)
        earlier_span = before if changed_span else span
        earlier_offset = offset if changed_span else before
        length, position = _length(checker, earlier_span), _literal(earlier_offset)
        origin, fact = None, ""
        change = f"{write.operation} '{name}'"
        if length is not None and position is not None and position < length and write.origin is not None:
            if changed_span:
                fact = f"'{name}.Length' was {length}, enough for index {position}"
                if (now := _length(checker, span)) is not None:
                    change += f" with length {now}"
            else:
                fact = f"Index '{name}' was {position}, within length {length}"
                if (now := _literal(offset)) is not None:
                    change += f" with value {now}"
            origin = write.origin
        elif before.kind == "var":
            for site, operator, left, right in _conditions(checker, write):
                lower, upper = (right, left) if operator == ">" else (left, right)
                head, args = checker.spine(upper)
                if (operator in {"<", ">"} and lower == earlier_offset and head == _constant("Span_Length")
                        and len(args) == 2 and args[1] == earlier_span):
                    origin = site
                    fact = f"The index bound used the earlier value of '{name}'"
                    break
        if origin is not None:
            error.explain_fact_loss(FactLoss(origin, write.site, _span(node), fact, change), checker.protocol.sites)
            break
    return error


def equality(checker: _Elaborator, error: HoldFastError, node: Node, goal: _Term,
             env: dict[str, _Binding]) -> None:
    """Explain a direct equality to the preceding literal, never an arbitrary failed assertion."""
    head, args = checker.spine(goal)
    expr = checker._unwrap_group(cast("Node", node["value"]))
    if head != _constant("Eq") or len(args) != 3 or expr["kind"] != "binary":
        return
    if cast("Node", expr["operator"])["text"] != "==":
        return
    for side, value, wanted in (("left", args[1], args[2]), ("right", args[2], args[1])):
        version = _version(checker, cast("Node", expr[side]), value, env)
        if version is not None:
            name, write = version
            if write.origin is not None and _literal(wanted) is not None and write.before == wanted:
                change = f"{write.operation} '{name}'"
                if (now := _literal(value)) is not None:
                    change += f" with value {now}"
                error.explain_fact_loss(FactLoss(write.origin, write.site, _span(node),
                                                 f"'{name}' was {wanted.value}", change), checker.protocol.sites)
                return
