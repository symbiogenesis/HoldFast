# SPDX-License-Identifier: Apache-2.0
"""Specialize scoped universal proofs at applications already present in the goal."""

from collections.abc import Iterator
from itertools import islice
from typing import TYPE_CHECKING, cast

from toolchain.ast import HoldFastError
from toolchain.elaborate_types import Node, _app, _Binding, _Term

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


_MAX_BINDERS = 4
_MAX_RULES = 16
_MAX_APPLICATIONS = 32
_MAX_CANDIDATES = 16
_MAX_PARTIALS = 32
_MAX_JOINS = 128


def _applications(elab: _Elaborator, root: _Term) -> Iterator[_Term]:
    """Visit full applications without traversing binders or their local scopes."""
    pending = [root]
    seen: set[_Term] = set()
    while pending and len(seen) < _MAX_APPLICATIONS:
        elab.tick()
        term = elab.resolve(pending.pop())
        if term.kind != "app" or term in seen:
            continue
        seen.add(term)
        yield term
        pending.extend(reversed(elab.spine(term)[1]))


def _match(
    elab: _Elaborator, pattern: _Term, target: _Term, binders: list[int],
) -> dict[int, _Term] | None:
    """Only quantified variables are flexible. Repeated occurrences must agree."""
    matches: dict[int, _Term] = {}
    pending = [(pattern, target)]
    while pending:
        elab.tick()
        left, right = pending.pop()
        left, right = elab.resolve(left), elab.resolve(right)
        if left.kind == "var" and left.value in binders:
            if matches.setdefault(left.value, right) != right:
                return None
        elif left.kind == right.kind == "app":
            fn, args = elab.spine(left)
            other, values = elab.spine(right)
            if fn != other or len(args) != len(values):
                return None
            pending.extend(zip(args, values, strict=True))
        elif left != right:
            return None
    return matches or None


def _join(
    elab: _Elaborator, binders: list[int], partials: list[dict[int, _Term]],
) -> Iterator[tuple[_Term, ...]]:
    """Cover the first missing binder, agreeing on all shared arguments."""
    remaining = _MAX_JOINS

    def extend(chosen: dict[int, _Term]) -> Iterator[tuple[_Term, ...]]:
        nonlocal remaining
        if len(chosen) == len(binders):
            yield tuple(chosen[b] for b in binders)
            return
        missing = next(b for b in binders if b not in chosen)
        for fragment in partials:
            if not remaining:
                return
            remaining -= 1
            elab.tick()
            if missing in fragment and all(chosen.get(b, arg) == arg for b, arg in fragment.items()):
                yield from extend(chosen | fragment)

    yield from extend({})


def _candidates(
    elab: _Elaborator, goal: _Term, rules: tuple[_Binding, ...],
) -> Iterator[tuple[_Binding, tuple[_Term, ...]]]:
    targets: dict[_Term, list[_Term]] = {}
    for target in _applications(elab, goal):
        targets.setdefault(elab.spine(target)[0], []).append(target)
    pending: list[tuple[_Binding, list[int], list[dict[int, _Term]], set[tuple[_Term, ...]]]] = []
    for rule in rules:
        body = rule.type
        binders: list[int] = []
        while body.kind == "pi" and len(binders) < _MAX_BINDERS:
            binder = cast("int", body.value)
            if (binder not in elab.parameter_names or binder in elab.constant_parameters
                    or elab._parameter_mode(binder) is not None or elab.whnf(body.args[0]).kind in {"pi", "sort"}
                    or elab._is_prop_type(body.args[0])):
                break
            binders.append(binder)
            body = body.args[1]
        if not binders:
            continue
        if (body.kind == "pi" and cast("int", body.value) not in elab.parameter_names
                and body.args[0].kind in {"var", "app"} and elab._is_prop_type(body.args[0])):
            body = body.args[1]
        if body.kind != "app":
            continue
        tried: set[tuple[_Term, ...]] = set()
        partials: list[dict[int, _Term]] = []
        for pattern in _applications(elab, body):
            for target in targets.get(elab.spine(pattern)[0], ()):
                match = _match(elab, pattern, target, binders)
                if match is None:
                    continue
                if len(match) < len(binders):
                    if len(partials) < _MAX_PARTIALS and match not in partials:
                        partials.append(match)
                    continue
                args = tuple(match[b] for b in binders)
                if args not in tried:
                    tried.add(args)
                    yield rule, args
        if len(partials) > 1:
            pending.append((rule, binders, partials, tried))

    # Preserve the priority and candidate budget of single-application matches.
    for rule, binders, partials, tried in pending:
        for args in _join(elab, binders, partials):
            if args not in tried:
                tried.add(args)
                yield rule, args


def universal_instances(
    elab: _Elaborator, goal: _Term, facts: tuple[_Binding, ...], node: Node,
) -> Iterator[_Binding]:
    """Reconstruct a guard directly or with one independent layer of instances."""
    if elab._unsolved_metas:
        return
    rules = tuple(islice((fact for fact in facts if fact.type.kind == "pi"), _MAX_RULES))
    ground = tuple(fact for fact in facts if fact.type.kind in {"var", "app"})
    yield from _instances(elab, goal, rules, ground, node, chain=True)


def _instances(
    elab: _Elaborator, goal: _Term, rules: tuple[_Binding, ...], ground: tuple[_Binding, ...],
    node: Node, *, chain: bool,
) -> Iterator[_Binding]:
    for rule, args in islice(_candidates(elab, goal, rules), _MAX_CANDIDATES):
        proof, prop = rule.term, rule.type
        saved = elab.snapshot_metas()
        try:
            for arg in args:
                elab.unify(elab.infer(arg), prop.args[0])
                proof = _app(proof, arg)
                prop = elab.substitute(prop.args[1], cast("int", prop.value), arg)
            if prop.kind == "pi":
                condition = prop.args[0]
                guard_snapshot = elab.snapshot_metas()
                try:
                    guard = elab._prove_proposition(condition, {}, ground, node, include_env=False)
                except HoldFastError as error:
                    if error.kind != "type" or not chain:
                        raise
                    elab.restore_metas(guard_snapshot)
                    others = tuple(other for other in rules if other != rule)
                    instances = tuple(_instances(elab, condition, others, ground, node, chain=False))
                    if not instances:
                        raise
                    guard = elab._prove_proposition(condition, {}, ground + instances, node, include_env=False)
                proof = _app(proof, guard)
                prop = elab.substitute(prop.args[1], cast("int", prop.value), guard)
        except HoldFastError as error:
            elab.restore_metas(saved)
            if error.kind != "type":
                raise
            continue
        yield _Binding(proof, prop)
