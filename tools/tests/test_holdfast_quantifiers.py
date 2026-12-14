# SPDX-License-Identifier: Apache-2.0
"""Check that scoped universal applications become typed, guarded proof terms."""

from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.elaborate import _Elaborator, _SurfaceSyntaxDecoder
from toolchain.elaborate_quantifiers import universal_instances
from toolchain.elaborate_types import _NAT, Node, _app, _apps, _Binding, _constant, _term

_EXAMPLE = TOOLS.parent / "examples" / "quantifiers.hf"
_MORE = b"""
public lemma ApplyPredicate(Fn(Nat) -> Prop ready, Fn(Nat) -> Prop valid, Nat item)
    requires forall (Nat i) when ready(i) => valid(i)
    requires ready(item)
    ensures valid(item)
proof { assert valid(item); }
public lemma GenericIdentity<T>(Fn(T) -> T copy, T value)
    requires forall (T x) => copy(x) == x
    ensures copy(value) == value
proof { assert copy(value) == value; }
public lemma RepeatedArgument(Fn(Nat, Nat) -> Nat price, Nat x)
    requires forall (Nat i) => price(i, i) == i
    ensures price(x, x) == x
proof { assert price(x, x) == x; }
public lemma Measure(Nat n, Vec<Nat, n> values, Fn(Nat k, Vec<Nat, k> xs) -> Nat length)
    requires forall (Nat k, Vec<Nat, k> xs) => length(k, xs) == k
    ensures length(n, values) == n
proof { assert length(n, values) == n; }
"""


def _scope() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b"module Scope;"))
    fn = elab.fresh(elab.pi(_NAT, _NAT))
    i = elab.fresh(_NAT)
    index = int(i.value)
    elab.parameter_names[index] = "i"
    body = _apps(_constant("Eq"), _NAT, _app(fn, i), i)
    prop = _term("pi", _NAT, body, value=index)
    fact = _Binding(elab.fresh(prop), prop)
    x = elab.fresh(_NAT)
    node: Node = {"kind": "assert", "span": [0, 1]}
    goal = elab.substitute(body, index, x)
    [instance] = universal_instances(elab, goal, (fact,), node)
    ensure(instance.term == _app(fact.term, x) and elab.infer(instance.term) == goal, "wrong proof application")
    lam = _term("lam", _NAT, _app(fn, x), value=x.value)
    nested = _apps(_constant("Eq"), elab.infer(lam), lam, fn)
    ensure(not list(universal_instances(elab, nested, (fact,), node)), "lambda binder escaped into a proof")
    wrong = elab.substitute(body, index, _term("bool", value=1))
    ensure(not list(universal_instances(elab, wrong, (fact,), node)), "argument type went unchecked")
    unknown = elab.meta(_NAT, {})
    unresolved = elab.substitute(body, index, unknown)
    ensure(not list(universal_instances(elab, unresolved, (fact,), node)) and elab.resolve(unknown) == unknown,
           "proof search used or solved a pending inference variable")


def _replay() -> None:
    source = _EXAMPLE.read_bytes() + _MORE
    with parser.cached_build(TOOLS.parent) as compiled:
        checked = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
    module = elaborate.gallina_module_name(checked.module)
    names = solver_ledger.math_exports(checked.gallina)
    ensure(len(names) == 8, str(names))
    price = next(name for name in names if name.endswith("_PairBudget"))
    consumer = f"""
Import {module}.
Definition two_items : forall (price : nat -> nat) size limit first second,
  (forall i, Nat.ltb i size = true -> Nat.leb (price i) limit = true) ->
  Nat.ltb first size = true -> Nat.ltb second size = true ->
  Nat.leb (price first + price second) (2 * limit) = true := {price}.
Print Assumptions two_items.
"""
    audit = "\n".join(f"Print Assumptions {name}." for name in names)
    rocq_cache.replay_gallina("UniversalReplay", checked.gallina, consumer + audit,
                              expected_reports=len(names) + 1, audit_module="UniversalReplay")


def _refusals() -> None:
    source = _EXAMPLE.read_bytes() + _MORE
    with parser.cached_build(TOOLS.parent) as compiled:
        for before, after in (
            (b"requires second < size", b"requires second <= size"),
            (b"price(i) <= price(j)", b"price(j) <= price(i)"),
            (b"requires prefix <= size", b"requires prefix <= size + 1"),
            (b"requires ready(item)", b"requires ready(item + 1)"),
            (b"requires ready(item)", b"requires forall (Nat i) when valid(i) => ready(i)"),
            (b"price(x, x)", b"price(x, x + 1)"),
        ):
            changed = source.replace(before, after)
            parsed = parser.parse_source(compiled, changed, surface=True)
            with raises(HoldFastError, msg=f"accepted {after!r}") as failure:
                elaborate.elaborate(changed, parsed)
            ensure("assertion could not be established" in failure.exception.message, failure.exception.message)
        parsed = parser.parse_source(compiled, source, surface=True)
        with patch("toolchain.elaborate_quantifiers._MAX_CANDIDATES", 1):
            with raises(HoldFastError, msg="pair bound needs two price instances") as failure:
                elaborate.elaborate(source, parsed)
            ensure("assertion could not be established" in failure.exception.message, failure.exception.message)


def cases() -> list[Case]:
    return [
        Case("typed applications stay outside nested binders", _scope),
        Case("pointwise laws and combined budgets replay", _replay, lane="toolchain"),
        Case("guard, argument and search controls", _refusals, lane="toolchain"),
    ]
