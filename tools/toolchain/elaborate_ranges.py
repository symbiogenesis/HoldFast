# SPDX-License-Identifier: Apache-2.0
"""Reconstruct bounded universal proofs using only the focused index and known endpoints."""

from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain.elaborate_types import (
    _BOOL,
    _NAT,
    _USIZE,
    _app,
    _apps,
    _Binding,
    _constant,
    _int_term,
    _Term,
    _term,
)
from toolchain.proof_certificates import FixedWidthIntOrderProver, NatDifferenceLogicProver

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


_TRUE = _term("bool", value=1)
_FALSE = _term("bool", value=0)

# The unsigned sum bound suffices even for wrapping addition. Well-formedness
# of the source addition remains a separate, located word obligation.
_LAST_POINT = """
Lemma holdfast_usize_lt_succ (i h : holdfast_int 4) :
  holdfast_int_lt 4 i (holdfast_int_add 4 h (holdfast_nat_to_usize 1)) = true ->
  holdfast_int_le 4 i h = true.
Proof.
  intro H. apply HoldFastUnsigned.order.
  pose proof (HoldFastUnsigned.sum_bound h (holdfast_nat_to_usize 1)) as S.
  assert (HoldFastUnsigned.value (holdfast_nat_to_usize 1) = 1%Z) as V by reflexivity.
  rewrite V in S.
  destruct (holdfast_int_le 4 (holdfast_int_add 4 h (holdfast_nat_to_usize 1)) i) eqn:E.
  - exact (holdfast_int_lt_le_contra _ 4 _ _ H E).
  - assert (~ (HoldFastUnsigned.value (holdfast_int_add 4 h (holdfast_nat_to_usize 1))
                <= HoldFastUnsigned.value i)%Z) by (rewrite <- HoldFastUnsigned.order, E; discriminate).
    lia.
Qed."""


def _truth(test: _Term) -> _Term:
    return _apps(_constant("Eq"), _BOOL, test, _TRUE)


@dataclass(frozen=True, slots=True)
class _Range:
    domain: _Term
    indices: tuple[int, ...]
    lo: _Term
    hi: _Term
    body: _Term
    le: _Term
    lt: _Term


def _range(elab: _Elaborator, prop: _Term) -> _Range | None:
    """Read a half-open range or the triangular guard of a sortedness premise."""
    if prop.kind != "pi" or prop.args[0].kind != "const":
        return None
    ty, rest = prop.args
    spec = elab._int_spec(ty)
    if spec is None and ty != _NAT:
        return None
    indices = (cast("int", prop.value),)
    if rest.kind == "pi" and rest.args[0] == ty:
        indices += (cast("int", rest.value),)
        rest = rest.args[1]
    if rest.kind != "pi" or cast("int", rest.value) in elab.free(rest.args[1]):
        return None
    guard = elab._extract_equality(rest.args[0])
    if guard is None or guard[0] != _BOOL or guard[2] != _TRUE:
        return None
    head, bounds = elab.spine(guard[1])
    if head != _constant("&&") or len(bounds) != 2:
        return None
    le, lower = elab.spine(bounds[0])
    lt, upper = elab.spine(bounds[1])
    if (le != _constant(f"int_le_{spec.name}" if spec else "<=")
            or lt != _constant(f"int_lt_{spec.name}" if spec else "<")
            or len(lower) != 2 or len(upper) != 2):
        return None
    index = _term("var", value=indices[-1])
    if lower[1] != index or upper[0] != index or elab.free(upper[1]).intersection(indices):
        return None
    if len(indices) == 2:
        if lower[0] != _term("var", value=indices[0]):
            return None
    elif indices[0] in elab.free(lower[0]):
        return None
    return _Range(ty, indices, lower[0], upper[1], rest.args[1], le, lt)


def _order(elab: _Elaborator, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
    for fact in facts:
        if fact.type == goal:
            return fact.term
    return (FixedWidthIntOrderProver(elab).prove(goal, {}, facts)
            or NatDifferenceLogicProver(elab).prove(goal, {}, facts, 256))


def _instance(elab: _Elaborator, rule: _Range, proof: _Term, args: tuple[_Term, ...],
              facts: tuple[_Binding, ...]) -> _Binding | None:
    elab.tick()
    left = _apps(rule.le, rule.lo if len(args) == 1 else args[0], args[-1])
    right = _apps(rule.lt, args[-1], rule.hi)
    a = _order(elab, _truth(left), facts)
    if a is None or (b := _order(elab, _truth(right), facts)) is None:
        return None
    body = rule.body
    for binder, term in zip(rule.indices, args, strict=True):
        body = elab.substitute(body, binder, term)
    guard = _apps(_constant("holdfast_and_intro"), left, right, a, b)
    return _Binding(_apps(proof, *args, guard), body)


def _partition(elab: _Elaborator, target: _Range, index: _Term, cut: _Term,
               rules: list[tuple[_Range, _Term]], facts: tuple[_Binding, ...]) -> _Term | None:
    """Join adjacent segments or transport a separately proved final point."""
    cond = _apps(target.lt, index, cut)
    before_cut = _truth(cond)
    at_or_after_cut = _apps(_constant("Eq"), _BOOL, cond, _FALSE)
    before_proof, at_or_after_proof = elab.fresh(before_cut), elab.fresh(at_or_after_cut)

    def branch(assumption: _Binding) -> _Term | None:
        for rule, proof in rules:
            if len(rule.indices) == 1 and cut in (rule.lo, rule.hi):
                point = _instance(elab, rule, proof, (index,), (*facts, assumption))
                if point is not None and point.type == target.body:
                    return point.term
        return None

    left = branch(_Binding(before_proof, before_cut))
    if left is None:
        return None
    right = branch(_Binding(at_or_after_proof, at_or_after_cut))
    if right is None:
        spec = elab._int_spec(target.domain)
        if spec is None:
            return None
        final = elab.substitute(target.body, target.indices[0], cut)
        evidence = next((f.term for f in facts if f.type == final), None)
        bound = _order(elab, _truth(_apps(target.le, index, cut)), facts)
        if evidence is None or bound is None:
            return None
        tag = _term("nat", value=spec.tag)
        ge = _apps(_constant("holdfast_int_le_of_lt_false"), tag, index, cut, at_or_after_proof)
        eq = _apps(_constant("holdfast_int_le_antisym"), tag, cut, index, ge, bound)
        predicate = _term("lam", target.domain, target.body, value=index.value)
        right = _apps(_constant("holdfast_range_transport"), target.domain, cut, predicate, evidence, index, eq)
    test = elab.fresh(_BOOL)
    case = _apps(_constant("Eq"), _BOOL, cond, test)
    motive = _term("lam", _BOOL, elab.pi(case, target.body), value=test.value)
    branches = _term("bool_match", motive, cond, _term("lam", before_cut, left, value=before_proof.value),
                     _term("lam", at_or_after_cut, right, value=at_or_after_proof.value))
    return _app(branches, _apps(_constant("Refl"), _BOOL, cond))


def prove_range(elab: _Elaborator, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
    """Specialize guarded premises once. No generated point becomes a new trigger."""
    target = _range(elab, goal)
    if target is None or len(target.indices) != 1:
        return None
    index = _term("var", value=target.indices[0])
    premise = goal.args[1].args[0]
    guard = elab.fresh(premise)
    scoped = (*facts, *elab._expand_fact_bindings((_Binding(guard, premise),)))

    def close(result: _Term) -> _Term:
        return _term("lam", target.domain, _term("lam", premise, result, value=guard.value), value=index.value)

    if target.lo == target.hi:
        empty = elab._inline_order_contradiction(target.body, {}, scoped)
        if empty is not None:
            return close(empty)
    rules = [(rule, f.term) for f in facts if (rule := _range(elab, f.type)) and rule.domain == target.domain]
    if not rules:
        return None
    anchors = [target.lo, target.hi]
    add, terms = elab.spine(target.hi)
    spec = elab._int_spec(target.domain)
    if (target.domain == _USIZE and spec and add == _constant("int_add_usize")
            and len(terms) == 2 and terms[1] == _int_term(spec, 1)):
        anchors.append(terms[0])
        upper = _truth(_apps(target.lt, index, target.hi))
        lt = next(f.term for f in scoped if f.type == upper)
        le = _apps(_constant("holdfast_usize_lt_succ"), index, terms[0], lt)
        scoped = (*scoped, _Binding(le, _truth(_apps(target.le, index, terms[0]))))
        elab.uses_extent_bound = True
        if _LAST_POINT not in elab.output:
            elab.output.append(_LAST_POINT)
    points: list[_Binding] = []
    for rule, proof in rules:
        arguments = [(index,)] if len(rule.indices) == 1 else [
            pair for endpoint in anchors for pair in ((endpoint, index), (index, endpoint))
        ]
        for args in arguments:
            point = _instance(elab, rule, proof, args, scoped)
            if point is not None:
                if point.type == target.body:
                    return close(point.term)
                points.append(point)
    if points and (result := _order(elab, target.body, (*scoped, *points))) is not None:
        return close(result)
    for cut in dict.fromkeys(rule.hi for rule, _ in rules if len(rule.indices) == 1 and rule.hi != target.hi):
        if (joined := _partition(elab, target, index, cut, rules, scoped)) is not None:
            return close(joined)
    return None
