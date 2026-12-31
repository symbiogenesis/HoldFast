# SPDX-License-Identifier: Apache-2.0
"""Exercise finite decision synthesis, typed proof terms and source rejection."""

from tests.harness import Case, ensure, raises
from toolchain import rocq_cache
from toolchain.finite_contracts import finite_contracts

_SOURCE = b"""module Finite;
public record Person(Nat age, List<Option<Nat>> codes);
public definition Prop allowed(Person p, List<Person> users) =>
  p.age + 2 <= 5 && Every(users, (Person x) => x.age == p.age);
public definition bool ok(Person p, List<Person> xs) => Decide(allowed(p, xs));
public theorem accepts(Person p, List<Person> xs)
    ensures ok(p, xs) == true <==> allowed(p, xs)
    proof by Decision(ok);
public theorem rejects(Person p, List<Person> xs)
    ensures ok(p, xs) == false <==> !allowed(p, xs)
    proof by Decision(ok);
"""
_CLIENT = b"""module Client;
import Finite;
public theorem bit_count(Nat n, List<bool> xs)
    ensures Contains(xs, BitVectors(n)) ==> Length(xs) == n
    proof by Steps(Given(h), By(Invoke(Left(BitLength(n, xs)), h)));
public definition Nat measure(Type A, Arrow<A, Nat> read, A item) => read(item);
public theorem works(Type A, Arrow<A, Nat> f, A x) ensures measure(A, f, x) == f(x) proof by Same();
public theorem add_total(List<Nat> xs, List<Nat> ys)
    ensures Sum(Append(xs, ys)) == Sum(xs) + Sum(ys)
    proof by InductList(xs, Same(), hd, tail, ih, Steps(Expand(Sum), Reduce(), Arithmetic()));
public theorem no_items(Nat n)
    ensures RepeatList(Tail(Items(1)), n) == Tail(Items(1))
    proof by InductNat(n, Same(), k, ih, Steps(Rewrite(RepeatStep(Tail(Items(1)), k)), By(ih)));
public theorem bit(bool b)
    ensures b == true || b == false
    proof by Branch(b, h, Logic(), Logic());
"""


def _replay() -> None:
    def run(source: bytes) -> None:
        unit = finite_contracts(source, _CLIENT)
        ensure(unit.theorems == ("accepts", "rejects", "bit_count", "works", "add_total", "no_items", "bit"), "wrong proof inventory")
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [(f"{unit.name}.v", unit.gallina.encode())],
            audit_imports=(unit.name,), theorem_refs=unit.theorems,
            module_name=unit.name, use_cache=False,
        )
        ensure(not axioms, "unexpected proof assumptions")

    run(_SOURCE)
    with raises(RuntimeError) as error:
        run(_SOURCE.replace(b"== true", b"== false"))
    ensure("Finite.v" in str(error.exception), "the kernel did not reject the false equivalence")


def _reject() -> None:
    for source in (
        _SOURCE.replace(b"age", b"fst"),
        _SOURCE.replace(b"x.age", b"x.missing"),
        _SOURCE.replace(b"allowed(p, xs)", b"unbound(p, xs)"),
        _SOURCE.replace(b"Decision(ok)", b"Decision(allowed)"),
        _SOURCE.replace(b"Decision(ok)", b"Unsafe()"),
        _SOURCE.replace(b"Person x", b"Person p"),
    ):
        with raises(ValueError):
            finite_contracts(source)
    with raises(ValueError):
        finite_contracts(_SOURCE, _CLIENT.replace(b"import Finite", b"import Other"))


def cases() -> list[Case]:
    return [
        Case("finite contracts replay and false decision", _replay, lane="toolchain"),
        Case("finite contracts reject missing evidence and unbound names", _reject, lane="toolchain"),
    ]
