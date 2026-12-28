# SPDX-License-Identifier: Apache-2.0
"""Check that scoped universal applications become typed, guarded proof terms."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import assurance_presets, elaborate, packages, parser, rocq_cache, solver_ledger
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
public lemma WithPremises(Fn(Nat) -> Nat f, Nat n)
    requires n == 0
    requires forall (Nat i) => f(i) == i
    ensures forall (Nat i) => f(f(i)) == i
proof { assert f(i) == i; assert f(f(i)) == f(i); }
public lemma Instantiate(Fn(Nat) -> Nat f, Nat n)
    requires forall (Nat i) => f(i) == i
    ensures f(f(n)) == n
proof {
    assert forall (Nat j) => f(f(j)) == j by WithPremises(f, 0);
    assert f(f(n)) == n;
}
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
    ensure(len(names) == 10, str(names))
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
        for after in (b"f(f(j)) == j by WithPremises(f, 1)", b"f(j) == j by WithPremises(f, 0)"):
            changed = source.replace(b"f(f(j)) == j by WithPremises(f, 0)", after)
            parsed = parser.parse_source(compiled, changed, surface=True)
            with raises(HoldFastError, msg=f"accepted {after!r}") as failure:
                elaborate.elaborate(changed, parsed)
            ensure("justification" in failure.exception.message, failure.exception.message)
        parsed = parser.parse_source(compiled, source, surface=True)
        with patch("toolchain.elaborate_quantifiers._MAX_CANDIDATES", 1):
            with raises(HoldFastError, msg="pair bound needs two price instances") as failure:
                elaborate.elaborate(source, parsed)
            ensure("assertion could not be established" in failure.exception.message, failure.exception.message)


def _partial_matches() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b"module Joined;"))
    f, g = (elab.fresh(elab.pi(_NAT, elab.pi(_NAT, _NAT))) for _ in range(2))
    r, i, j = (elab.fresh(_NAT) for _ in range(3))
    for name, var in zip("rij", (r, i, j), strict=True):
        elab.parameter_names[int(var.value)] = name
    body = _apps(_constant("Eq"), _NAT, _apps(f, r, i), _apps(g, r, j))
    prop = elab.wrap("pi", [r, i, j], body)
    fact = _Binding(elab.fresh(prop), prop)
    a, b, c, d = (elab.fresh(_NAT) for _ in range(4))
    node: Node = {"kind": "assert", "span": [0, 1]}
    left = _apps(_constant("+"), _apps(f, a, b), d)
    right = _apps(_constant("+"), _apps(g, a, c), d)
    goal = _apps(_constant("Eq"), _NAT, left, right)
    [joined] = universal_instances(elab, goal, (fact,), node)
    ensure(joined.term == _apps(fact.term, a, b, c) and elab.infer(joined.term) == joined.type,
           "a shared binder must have one typed instantiation")
    for bad in (_apps(g, b, c), _apps(g, a, _term("bool", value=1)), d):
        changed = _apps(_constant("Eq"), _NAT, left, bad)
        ensure(not list(universal_instances(elab, changed, (fact,), node)),
               "a conflicting, ill-typed or missing fragment reached proof search")
    with patch("toolchain.elaborate_quantifiers._MAX_JOINS", 0):
        ensure(not list(universal_instances(elab, goal, (fact,), node)), "join limit was ignored")
        direct = _apps(_constant("Eq"), _NAT, _apps(f, a, b), _apps(g, a, c))
        ensure(list(universal_instances(elab, direct, (fact,), node)) == [joined], "single match needs no join")


def _dispatch() -> None:
    root = TOOLS.parent
    workspace = root / "examples/math-packages"
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "schedule.lock"
        packages.lock_package(root, workspace, "schedule", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            root, workspace, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"dispatch replay failed: {report.violations}")
        checked = {(claim.module, claim.declaration) for claim in report.claims
                   if claim.establishing_outcome == "kernel-proof"}
        ensure(checked == {("Math.Dispatch", "Budget"), ("Math.Dispatch", "Transfer"),
                           ("Schedule.Pair", "PairBudget")}, str(checked))

    source = (workspace / "dispatch/v1/Dispatch.hf").read_bytes()
    with parser.cached_build(root) as compiled:
        for old, new in (
            (b"limit(round, worker)", b"limit(round + 1, worker)"),
            (b"transfer(job, link)", b"transfer(job + 1, link)"),
            (b"requires reserved(job, worker)", b"requires reserved(job, worker + 1)"),
            (b"requires route(job, link, worker)", b"requires route(job, link + 1, worker)"),
            (b"requires reserved(job, worker)", b"requires forall (Nat i, Nat j) when eligible(i, j) => reserved(i, j)"),
            (b"requires reserved(job, worker)", b"requires forall (Nat i, Nat j) => reserved(i, j)"),
        ):
            changed = source.replace(old, new)
            syntax = parser.parse_source(compiled, changed, surface=True)
            with raises(HoldFastError, msg=f"accepted {new!r}") as failure:
                elaborate.elaborate(changed, syntax)
            error = failure.exception
            ensure(error.kind == "type" and "assertion could not be established" in error.message, str(error))


def cases() -> list[Case]:
    return [
        Case("typed applications stay outside nested binders", _scope),
        Case("quantified argument joins check types, overlaps and budgets", _partial_matches),
        Case("linked dispatch proofs and guarded join controls", _dispatch, lane="toolchain"),
        Case("pointwise laws and combined budgets replay", _replay, lane="toolchain"),
        Case("guard, argument and search controls", _refusals, lane="toolchain"),
    ]
