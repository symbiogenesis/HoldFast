# SPDX-License-Identifier: Apache-2.0
"""Scope, guard and kernel controls for natural-number laws."""

from unittest.mock import patch

from tests.harness import Case, ensure
from toolchain import nat_laws, rocq_cache
from toolchain.elaborate import _Elaborator
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import (
    _AFFINE_PRELUDE,
    _BOOL,
    _NAT,
    _PRELUDE,
    _apps,
    _Binding,
    _constant,
    _Term,
    _term,
)
from toolchain.nat_laws import natural_laws


def _op(name: str, a: _Term, b: _Term) -> _Term:
    return _apps(_constant(name), a, b)


def _guard(name: str, a: _Term, b: _Term, *, truth: bool = True) -> _Term:
    return _apps(_constant("Eq"), _BOOL, _op(name, a, b), _term("bool", value=int(truth)))


def _scoped_operations() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b"module NatLaws;"))
    n, d = elab.fresh(_NAT), elab.fresh(_NAT)
    zero = _term("nat", value=0)
    quotient = _op("/", n, d)
    remainder = _op("%", n, d)
    total = _op("+", _op("*", d, quotient), remainder)
    prop = _guard("ne_nat", d, zero)
    facts = (_Binding(elab.fresh(prop), prop),)
    laws = natural_laws(elab, [total, quotient, remainder], facts)
    ensure(tuple(law.type for law in laws) == (
        _apps(_constant("Eq"), _NAT, n, total), _guard("<", remainder, d), _guard("<=", quotient, n),
    ), "division and remainder did not share one set of laws")
    for guard in (_guard("ne_nat", n, zero), _guard("eq_nat", d, zero), _guard("<=", zero, d)):
        ensure(not natural_laws(elab, [total], (_Binding(elab.fresh(guard), guard),)), "unrelated guard proved d > 0")
    ensure(not natural_laws(elab, [total], ()), "divisor guard leaked from another scope")
    ensure(not natural_laws(elab, [_op("/", n, zero)], facts), "issued a division law with divisor zero")
    opaque = _apps(_constant("opaque"), remainder)
    binder = _term("lam", _NAT, quotient, value=n.value)
    ensure(not natural_laws(elab, [opaque, binder], facts), "inspected a binder or opaque application")
    diff = _op("Nat.SaturatingSub", n, d)
    ensure([law.type for law in natural_laws(elab, [diff], facts)] == [_guard("<=", diff, n)],
           "nonzero divisor treated as a subtraction bound")
    with patch.object(nat_laws, "_MAX_OPERATIONS", 1):
        ensure(natural_laws(elab, [total, diff], facts) == laws, "operation limit ignored")
    with patch.object(nat_laws, "_MAX_NODES", 1):
        ensure(not natural_laws(elab, [total], facts), "node limit ignored")


def _replay_witnesses() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b"module NatLaws;"))
    n, d = elab.fresh(_NAT), elab.fresh(_NAT)
    zero = _term("nat", value=0)
    unit = [f"Module NatLaws.\n{_PRELUDE}\n{_AFFINE_PRELUDE}"]
    audit: list[str] = []

    def replay(term: _Term, count: int, premise: _Term | None = None) -> None:
        parameters = f"({elab.render(n)} {elab.render(d)} : nat)"
        facts: tuple[_Binding, ...] = ()
        if premise is not None:
            witness = elab.fresh(premise)
            facts = (_Binding(witness, premise),)
            parameters += f" ({elab.render(witness)} : {elab.render(premise)})"
        laws = natural_laws(elab, [term], facts)
        ensure(len(laws) == count, f"missing law for {term!r} under {premise!r}")
        for law in laws:
            name = f"law_{len(audit)}"
            unit.append(f"Example {name} {parameters} : {elab.render(law.type)} := {elab.render(law.term)}.")
            audit.append(f"Print Assumptions NatLaws.{name}.")

    replay(_op("/", n, _term("nat", value=5)), 3)
    for guard in (
        _guard("ne_nat", d, zero), _guard("ne_nat", zero, d), _guard("eq_nat", d, zero, truth=False),
        _guard(">", d, zero), _guard("<", n, d), _guard("<=", d, zero, truth=False),
    ):
        replay(_op("%", n, d), 3, guard)
    for guard in (
        _guard("<=", d, n), _guard(">", n, d), _guard("<", n, d, truth=False),
        _guard("eq_nat", d, n), _apps(_constant("Eq"), _NAT, n, d),
    ):
        replay(_op("-", n, d), 2, guard)
    replay(_op("Nat.SaturatingSub", n, d), 2, _guard("<=", n, d))
    unit.append("End NatLaws.")
    rocq_cache.replay_gallina(
        "NaturalLaws", "\n".join(unit), "\n".join(audit), expected_reports=len(audit), audit_module="NatLaws",
    )


def cases() -> list[Case]:
    return [
        Case("natural laws respect guard identity, scope and search limits", _scoped_operations),
        Case("natural law witnesses replay without assumptions", _replay_witnesses, lane="toolchain"),
    ]
