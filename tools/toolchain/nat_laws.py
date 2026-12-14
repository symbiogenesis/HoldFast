# SPDX-License-Identifier: Apache-2.0
"""Bounded reconstruction of Euclidean division and natural subtraction facts."""

from collections.abc import Iterator, Sequence
from itertools import islice
from typing import TYPE_CHECKING

from toolchain.elaborate_types import _BOOL, _NAT, _apps, _Binding, _constant, _Term, _term

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator

_ZERO = _term("nat", value=0)
_ONE = _term("nat", value=1)
_TRUE = _term("bool", value=1)
_FALSE = _term("bool", value=0)
_MAX_NODES = 128
_MAX_OPERATIONS = 4


def arithmetic_facts(
    elab: _Elaborator, facts: tuple[_Binding, ...],
) -> Iterator[tuple[_Term, _Term, _Term, _Term]]:
    """Expose natural equalities from proposition and Boolean contexts."""
    for fact in facts:
        elab.tick()
        equality = elab._extract_equality(fact.type)
        if equality is None:
            continue
        kind, lhs, rhs = equality
        witness = fact.term
        if kind == _BOOL and rhs == _TRUE:
            head, args = elab.spine(elab.resolve(lhs))
            if head == _constant("eq_nat") and len(args) == 2:
                witness = _apps(_constant("holdfast_nat_eq_of_eqb"), *args, witness)
                kind, lhs, rhs = _NAT, args[0], args[1]
        yield kind, lhs, rhs, witness


def natural_bounds(
    elab: _Elaborator, facts: tuple[_Binding, ...],
) -> Iterator[tuple[_Term, _Term, bool, _Term]]:
    """Yield lower and upper endpoints, strictness and evidence in the same orientation."""
    for kind, lhs, rhs, evidence in arithmetic_facts(elab, facts):
        witness = evidence
        if kind == _NAT:
            yield lhs, rhs, False, _apps(_constant("holdfast_nat_leb_of_eq"), lhs, rhs, witness)
            reverse = _apps(_constant("Symm"), _NAT, lhs, rhs, witness)
            yield rhs, lhs, False, _apps(_constant("holdfast_nat_leb_of_eq"), rhs, lhs, reverse)
            continue
        if kind != _BOOL or rhs.kind != "bool":
            continue
        head, args = elab.spine(elab.resolve(lhs))
        if len(args) != 2:
            continue
        a, b = args
        if (head == _constant("ne_nat") and rhs == _TRUE) or (head == _constant("eq_nat") and rhs == _FALSE):
            if head == _constant("ne_nat"):
                witness = _apps(_constant("holdfast_ne_nat_false"), a, b, witness)
            if a == _ZERO:
                witness = _apps(
                    _constant("Trans"), _BOOL, _apps(_constant("eq_nat"), b, a), _apps(_constant("eq_nat"), a, b),
                    _FALSE, _apps(_constant("holdfast_eq_nat_comm"), b, a), witness,
                )
                a, b = b, a
            if b == _ZERO:
                yield _ONE, a, False, _apps(_constant("holdfast_nat_positive"), a, witness)
            continue
        if head not in {_constant("<="), _constant("<"), _constant(">="), _constant(">")}:
            continue
        if head in {_constant(">="), _constant(">")}:
            a, b = b, a
        strict = head in {_constant("<"), _constant(">")}
        if rhs == _FALSE:
            lemma = "holdfast_nat_leb_of_ltb_false" if strict else "holdfast_nat_ltb_of_leb_false"
            witness = _apps(_constant(lemma), a, b, witness)
            a, b, strict = b, a, not strict
        yield a, b, strict, witness


def _bounds(elab: _Elaborator, facts: tuple[_Binding, ...]) -> dict[tuple[_Term, _Term], _Term]:
    """Index scoped proofs of a <= b, including 1 <= d for nonzero divisors."""
    bounds: dict[tuple[_Term, _Term], _Term] = {}
    for a, b, strict, witness in natural_bounds(elab, facts[:_MAX_NODES]):
        if strict:
            # Nat.ltb a b reduces to Nat.leb (S a) b.
            bounds[_ONE, b] = witness if a == _ZERO else _apps(
                _constant("holdfast_nat_leb_trans"), _ONE, _apps(_constant("Succ"), a), b,
                _apps(_constant("holdfast_nat_zero_leb"), a), witness,
            )
        bounds[a, b] = _apps(_constant("holdfast_nat_leb_of_ltb"), a, b, witness) if strict else witness
    return bounds


def _test(operator: str, a: _Term, b: _Term) -> _Term:
    return _apps(_constant("Eq"), _BOOL, _apps(_constant(operator), a, b), _TRUE)


def natural_laws(elab: _Elaborator, terms: Sequence[_Term], facts: tuple[_Binding, ...]) -> tuple[_Binding, ...]:
    """Instantiate laws only for operations reached through natural arithmetic."""
    operations: dict[tuple[str, _Term, _Term], None] = {}
    visited: set[_Term] = set()
    pending = list(islice(terms, _MAX_NODES))
    pending.reverse()
    while pending and len(visited) < _MAX_NODES and len(operations) < _MAX_OPERATIONS:
        elab.tick()
        term = elab.resolve(pending.pop())
        if term in visited:
            continue
        visited.add(term)
        head, args = elab.spine(term)
        if head == _constant("Succ") and len(args) == 1:
            pending.append(args[0])
        elif len(args) == 2 and head.kind == "const" and head.value in {"+", "*", "-", "Nat.SaturatingSub", "/", "%"}:
            pending.extend(reversed(args))
            if head.value in {"/", "%"}:
                operations["div", args[0], args[1]] = None
            elif head.value in {"-", "Nat.SaturatingSub"}:
                operations[str(head.value), args[0], args[1]] = None

    if not operations:
        return ()
    bounds = _bounds(elab, facts)

    def bound(a: _Term, b: _Term) -> _Term | None:
        if a == b:
            return _apps(_constant("holdfast_nat_leb_refl"), a)
        if (proof := bounds.get((a, b))) is not None:
            return proof
        if elab.whnf(_apps(_constant("<="), a, b)) == _TRUE:
            return _apps(_constant("Refl"), _BOOL, _TRUE)
        return None

    result: list[_Binding] = []
    for kind, a, b in operations:
        if kind == "div":
            positive = bound(_ONE, b)
            if positive is None:
                continue
            quotient = _apps(_constant("/"), a, b)
            remainder = _apps(_constant("%"), a, b)
            total = _apps(_constant("+"), _apps(_constant("*"), b, quotient), remainder)
            result.extend((
                _Binding(_apps(_constant("holdfast_nat_div_mod"), a, b, positive), _apps(_constant("Eq"), _NAT, a, total)),
                _Binding(_apps(_constant("holdfast_nat_mod_bound"), a, b, positive), _test("<", remainder, b)),
                _Binding(_apps(_constant("holdfast_nat_div_bound"), a, b, positive), _test("<=", quotient, a)),
            ))
        else:
            diff = _apps(_constant(kind), a, b)
            result.append(_Binding(_apps(_constant("holdfast_nat_sub_bound"), a, b), _test("<=", diff, a)))
            if (guard := bound(b, a)) is not None:
                total = _apps(_constant("+"), diff, b)
                proof = _apps(_constant("holdfast_nat_sub_add"), a, b, guard)
                result.append(_Binding(proof, _apps(_constant("Eq"), _NAT, total, a)))
            elif (guard := bound(a, b)) is not None:
                proof = _apps(_constant("holdfast_nat_sub_zero"), a, b, guard)
                result.append(_Binding(proof, _apps(_constant("Eq"), _NAT, diff, _ZERO)))
    return tuple(result)
