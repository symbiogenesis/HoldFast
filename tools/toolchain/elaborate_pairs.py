# SPDX-License-Identifier: Apache-2.0
"""Recognize the [bounded sort](../../docs/language/first-release.md#bounded-paired-sort) on typed terms."""

from pathlib import Path
from typing import TYPE_CHECKING

from toolchain.elaborate_ranges import _range, _truth
from toolchain.elaborate_types import (
    _BOOL,
    _INT_SPECS,
    _U8,
    _USIZE,
    _app,
    _apps,
    _constant,
    _int_term,
    _Term,
    _term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


def pair_prelude() -> str:
    root = Path(__file__).parent
    return ((root.parent / "rocq/paired_sort.v").read_text(encoding="utf-8")
            + (root / "paired_network.v").read_text(encoding="utf-8"))


def _index(n: int) -> _Term:
    return _int_term(_INT_SPECS["usize"], n)


def _length(s: _Term) -> _Term:
    return _apps(_constant("Span_Length"), _U8, s)


def _read(s: _Term, i: _Term) -> _Term:
    return _apps(_constant("Span_Read"), _U8, s, i)


def _exchanges(elab: _Elaborator, fn: _Term, k: _Term, v: _Term, target: _Term) -> bool:
    """Require a strict key comparison and the exact two writes, including their read origins."""
    for offset in (_index(0), _index(1)):
        window = _apps(_constant("Span_Slice"), _U8, k, offset, _index(2))
        test = _apps(_constant("int_gt_u8"), _read(window, _index(0)), _read(window, _index(1)))
        choice = elab.whnf(_apps(fn, k, v, offset))
        if choice.kind != "if" or choice.args[1] != test or choice.args[3] != target:
            return False
        op, args = elab.spine(choice.args[2])
        if op != _constant("Span_Restore") or len(args) != 3 or args[:2] != [_U8, target]:
            return False
        part = _apps(_constant("Span_Slice"), _U8, target, offset, _index(2))
        first = _apps(_constant("Span_Write"), _U8, part, _index(0), _read(part, _index(1)))
        second = _apps(_constant("Span_Write"), _U8, first, _index(1), _read(part, _index(0)))
        if elab.whnf(args[2]) != second:
            return False
    return True


def _network(
    elab: _Elaborator, keys: _Term, values: _Term, body: _Term, post: _Term, data: _Term,
) -> bool | None:
    """Match the returned Boolean and both state projections, including all comparison sites."""
    if post.kind != "if" or post.args[2].kind != "if" or post.args[2].args[3].kind != "if":
        return None
    inner = post.args[2].args[3]
    step, args = elab.spine(inner.args[2])
    if step.kind != "const" or args != [keys, values, _index(0)]:
        return None
    for _, updates in elab.callable_ref_updates.values():
        if set(updates) == {0, 1} and elab.spine(updates[0])[0] == step:
            other = elab.spine(updates[1])[0]
            break
    else:
        return None
    if not _exchanges(elab, step, keys, values, keys) or not _exchanges(elab, other, keys, values, values):
        return None
    span = _app(_constant("Span"), _U8)

    def swap(pair: tuple[_Term, _Term], pos: int) -> tuple[_Term, _Term]:
        return _apps(step, *pair, _index(pos)), _apps(other, *pair, _index(pos))

    # The pair operation must preserve ties and exchange both fields. The
    # [kernel lemma](paired_network.v) checks the exact post-state computations.
    pair = keys, values
    two = swap(pair, 0)
    valid = _apps(_constant("&&"), _apps(_constant("int_eq_usize"), _length(keys), _length(values)),
                  _apps(_constant("int_le_usize"), _length(keys), _index(3)))

    def short(p: tuple[_Term, _Term], n: int) -> _Term:
        return _apps(_constant("||"), *(_apps(_constant("int_lt_usize"), _length(s), _index(n)) for s in p))

    rtl = inner.args[1] == short(pair, 3)
    mid = short(pair if rtl else two, 3)
    triple = swap(swap(swap(pair, 1), 0), 1) if rtl else swap(swap(two, 1), 0)

    def project(ty: _Term, empty: _Term, small: _Term, full: _Term, failure: _Term) -> _Term:
        return _term("if", ty, valid,
                     _term("if", ty, short(pair, 2), empty, _term("if", ty, mid, small, full)), failure)

    true_term = _term("bool", value=1)
    if (body != project(_BOOL, true_term, true_term, true_term, _term("bool", value=0))
            or post != project(span, keys, two[0], triple[0], keys)
            or data != project(span, values, two[1], triple[1], values)):
        return None
    return rtl


def pair_proof(
    elab: _Elaborator, goal: _Term, result: _Term, body: _Term, images: list[tuple[_Term, _Term]],
) -> _Term | None:
    _, inputs = elab.spine(result)
    if len(inputs) != 2 or len(images) != 2 or goal.args[0] != _truth(result):
        return None
    k, v = inputs
    post, data = images[0][0], images[1][0]
    conclusion = goal.args[1]
    if conclusion == _apps(_constant("Span_StablePairs"), k, v, post, data):
        proof = "pairs_stability"
    else:
        rule = _range(elab, conclusion)
        if rule is None or rule.domain != _USIZE or len(rule.indices) != 2 or rule.hi != _length(post):
            return None
        points = [_read(post, _term("var", value=i)) for i in rule.indices]
        if rule.body != _truth(_apps(_constant("int_le_u8"), *points)):
            return None
        proof = "pairs_sortedness"
    rtl = _network(elab, k, v, body, post, data)
    if rtl is None:
        return None
    elab.uses_pairs = True
    return _apps(_constant(proof), _term("bool", value=int(rtl)), k, v)
