# SPDX-License-Identifier: Apache-2.0
"""Compare [map shortcuts](../toolchain/minicic_arithmetic.py) with ordinary reduction."""

from dataclasses import replace
from itertools import product
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import minicic_arithmetic, minicic_witness
from toolchain import minicic_checker as cic

INDEPENDENT_CASES = True

_NAT = "MapKernel.mnat"
_BOOL = "MapKernel.mbool"


def _support() -> str:
    # Omit proofs of the comparison laws. An altered operation must still
    # typecheck so only the importing claim can cause the refusal.
    text = (TOOLS / "toolchain/MapKernel.v").read_text(encoding="utf-8")
    return text.split("Fixpoint meqb_refl", 1)[0]


def _environment(source: str, *, arithmetic: bool = True) -> cic.MiniCicEnv:
    env = cic.MiniCicEnv()
    env.arithmetic = arithmetic
    cic._GallinaKernelModuleParser(source, env, unit="MapKernel").parse_module()
    return env


def _numeral(n: int) -> cic.Term:
    term: cic.Term = cic.Ctor(_NAT, 0)
    for _ in range(n):
        term = cic.App(cic.Ctor(_NAT, 1), term)
    return term


def _call(op: str, a: cic.Term, b: cic.Term) -> cic.App:
    return cic.App(cic.App(cic.Const(f"MapKernel.{op}"), a), b)


def _closed_equivalence() -> None:
    fast = _environment(_support())
    slow = _environment(_support(), arithmetic=False)
    for a, b in (*product(range(5), repeat=2), (64, 0), (0, 64), (64, 64)):
        for op, expected in (
            ("madd", _numeral(a + b)),
            ("mleb", cic.Ctor(_BOOL, int(a > b))),
            ("mltb", cic.Ctor(_BOOL, int(a >= b))),
            ("meqb", cic.Ctor(_BOOL, int(a != b))),
        ):
            term = _call(op, _numeral(a), _numeral(b))
            hits = fast.arithmetic_hits
            actual = cic.whnf(fast, term)
            ensure(fast.arithmetic_hits == hits + 1, f"missed {op} {a} {b}")
            ensure(actual == expected, f"unexpected result for {op} {a} {b}")
            ensure(cic.convertible(slow, term, actual), f"reducer disagreement for {op} {a} {b}")
    ensure(slow.arithmetic_hits == 0, "reference mode used a shortcut")


def _changed_operations() -> None:
    source = _support()
    for site, edit, ty, expr, answer in (
        ("| mz => b |", "| mz => mz |", "mnat", "madd mz (ms mz)", "(ms mz)"),
        ("| mz => b |", "| mz => mz |", "mbool", "meqb (madd mz (ms mz)) (ms mz)", "yes"),
        ("| mz => yes\n", "| mz => no\n", "mbool", "mleb mz mz", "yes"),
        ("| mz => yes\n", "| mz => no\n", "mbool", "mltb mz (ms mz)", "yes"),
        ("mleb (ms a) b.", "mleb a b.", "mbool", "mltb mz mz", "no"),
        ("mz => yes | ms k => no", "mz => no | ms k => no", "mbool", "meqb mz mz", "yes"),
    ):
        ensure(source.count(site) == 1, f"mutation site changed for {expr}")
        consumer = (
            f"Require Import MapKernel. Definition claim : same {ty} ({expr}) {answer} := "
            f"same_refl {ty} {answer}."
        ).encode()
        units = {"MapKernel": source.encode(), "Client": consumer}
        valid = cic.check_gallina_package("Client", units)
        ensure(valid.accepted, valid.error)
        units["MapKernel"] = source.replace(site, edit).encode()
        invalid = cic.check_gallina_package("Client", units)
        ensure(invalid.status == "rejected" and invalid.error.startswith("Client: type mismatch"),
               f"changed operation or dependency passed for {expr}: {invalid}")


def _boundaries() -> None:
    source = _support() + """
Definition one : mnat := ms mz.
Definition two : mnat := ms one.
Lemma hidden : mnat. Proof. exact two. Qed.
"""
    fast = _environment(source)
    slow = _environment(source, arithmetic=False)
    one, two = cic.Const("MapKernel.one"), cic.Const("MapKernel.two")
    term = _call("mltb", one, _call("madd", one, two))
    with raises(cic.ExhaustedError):
        cic.whnf(fast, term, fuel=2)
    ensure(fast.arithmetic_hits == 0, "shortcut ignored the reduction budget")
    ensure(cic.whnf(fast, term) == cic.whnf(slow, term) == cic.Ctor(_BOOL, 0),
           "nested addition through aliases")
    ensure(fast.arithmetic_hits == 1, "nested comparison did not fold in one step")
    for other in (
        cic.App(cic.Const("MapKernel.madd"), one),
        _call("madd", cic.Rel(0), two),
        _call("meqb", cic.Const("MapKernel.hidden"), two),
        _call("mleb", _numeral(129), _numeral(0)),
        _call("madd", _numeral(65), _numeral(64)),
    ):
        ensure(cic.whnf(fast, other) == cic.whnf(slow, other), "fallback changed weak-head form")
    ensure(fast.arithmetic_hits == 1, "folded a partial, open, opaque or oversized operation")

    aliases = "Definition n0 : mnat := mz.\n" + "".join(
        f"Definition n{i + 1} : mnat := n{i}.\n" for i in range(255)
    )
    long_chain = _environment(source + aliases)
    answer = cic.whnf(long_chain, _call("meqb", cic.Const("MapKernel.n255"), _numeral(0)))
    ensure(answer == cic.Ctor(_BOOL, 0) and long_chain.arithmetic_hits == 0,
           "oversized aliases failed to resume ordinary reduction")

    for old, new in (
        ("yes : mbool | no : mbool", "no : mbool | yes : mbool"),
        ("mz : mnat | ms (n : mnat) : mnat", "ms (n : mnat) : mnat | mz : mnat"),
    ):
        swapped = source.replace(old, new)
        env = _environment(swapped)
        comparison = _call("mleb", one, two)
        expected = cic.whnf(_environment(swapped, arithmetic=False), comparison)
        ensure(cic.whnf(env, comparison) == expected, "constructor reordering changed the comparison")
        ensure(env.arithmetic_hits == 0, "shortcut trusted a changed constructor layout")


def _shadow() -> None:
    source = _support()
    env = _environment(source)
    env.shadow = True
    ordinary = _environment(source, arithmetic=False)
    term = _call("madd", _numeral(3), _numeral(1))
    normal = cic.whnf(ordinary, term)
    ensure(normal != _numeral(4) and cic.whnf(env, term) == normal and env.arithmetic_hits == 1,
           "shadow failed to return the ordinary suspended addition")
    with patch.object(minicic_arithmetic, "reduce_closed", return_value=_numeral(5)), raises(cic.ShadowError):
        cic.whnf(env, term)

    def leaking_decline(branch: cic.MiniCicEnv, *_args: object) -> None:
        branch.defs.clear()

    with patch.object(minicic_arithmetic, "reduce_closed", leaking_decline), raises(cic.ShadowError):
        cic.whnf(env, term)
    ensure(env.defs == ordinary.defs, "declined fold touched live declarations")
    with raises(cic.ExhaustedError):
        cic.whnf(env, term, fuel=1)
    with patch.object(minicic_arithmetic, "reduce_closed", return_value=_numeral(4)), raises(cic.ShadowError):
        cic.whnf(env, term, fuel=1)

    cache = cic._Memo()
    env._memo = cache
    zero = _numeral(0)
    ensure(not cic.convertible(env, term, zero), "bad negative decision")
    cache.conversions[id(term), id(zero), cic.MAX_CONV_FUEL] = (term, zero, True)
    with raises(cic.ShadowError):
        cic.convertible(env, term, zero)
    cache.reductions[id(term), cic.MAX_CONV_FUEL] = (term, zero)
    with raises(cic.ShadowError):
        cic.whnf(env, term)

    client = b"Require Import MapKernel. Definition right : same mbool (meqb mz mz) yes := same_refl mbool yes."
    units = {"MapKernel": source.encode(), "Client": client}
    checked = cic.check_gallina_package("Client", units, shadow=True)
    ensure(checked.accepted and checked.arithmetic_hits > 0
           and checked == cic.check_gallina_package("Client", units, reference=True), "lost the checked package")
    reduce = minicic_arithmetic.reduce_closed

    def wrong_equality(branch: cic.MiniCicEnv, op: str, a: cic.Term, b: cic.Term, fuel: int) -> cic.Term | None:
        answer = reduce(branch, op, a, b, fuel)
        return cic.Ctor(_BOOL, 1) if answer == cic.Ctor(_BOOL, 0) and op == "MapKernel.meqb" else answer

    with (patch.object(minicic_arithmetic, "reduce_closed", wrong_equality),
          raises(cic.ShadowError) as mismatch):
        cic.check_gallina_package("Client", units, shadow=True)
    ensure("Client.right" in str(mismatch.exception) and "MapKernel.meqb" in str(mismatch.exception),
           f"lost the first divergent site: {mismatch.exception}")


def _capture() -> None:
    kernel = (TOOLS / "toolchain/MapKernel.v").read_bytes()
    client = b"""Require Import MapKernel.
Definition one : mnat := ms mz.
Definition first : same mbool (mltb mz one) yes := same_refl mbool yes.
Definition later : mnat := madd one one.
Definition second : same mbool (mleb one later) yes := same_refl mbool yes.
"""
    units = {"MapKernel": kernel, "Client": client}
    log: list[cic.ArithmeticFold] = []
    checked = cic.check_gallina_package("Client", units, folds=log)
    ordinary = cic.check_gallina_package("Client", units)
    ensure(checked.accepted and checked == ordinary and checked.work == ordinary.work
           and checked.arithmetic_hits == len(log) == ordinary.arithmetic_hits,
           "recording folds changed checking or dropped a result")
    first = next(row for row in log if row.owner == "Client.first")
    last = next(row for row in log if row.owner == "Client.second")
    ensure("Client.later" not in first.prefix.defs and "Client.later" in last.prefix.defs
           and all(row.owner not in row.prefix.defs for row in log), "an earlier call saw a future declaration")
    for row in log:
        ensure(row.result == minicic_arithmetic.reduce_closed(
            row.prefix, row.operation, row.a, row.b, row.fuel,
        ), "detached prefix cannot reconstruct the recorded shortcut")
    with raises(ValueError):
        cic.check_gallina_package("Client", units, folds=log)
    with raises(ValueError):
        cic.check_gallina_package("Client", units, jobs=2, folds=[])
    with raises(ValueError):
        cic.check_gallina_package("Client", units, shadow=True, folds=[])
    with raises(ValueError):
        minicic_witness.arithmetic_runs(kernel, log, [*log[:-1], replace(last, fuel=last.fuel - 1), last])
    with raises(ValueError):
        minicic_witness.arithmetic_runs(kernel, log, log)
    first.prefix.defs.clear()
    ensure(bool(last.prefix.defs), "recorded prefixes share mutable definitions")


def cases() -> list[Case]:
    return [
        Case("serial arithmetic replay retains each exact checked prefix", _capture),
        Case("closed map arithmetic agrees with ordinary conversion", _closed_equivalence),
        Case("changed map arithmetic invalidates a dependent claim", _changed_operations),
        Case("map arithmetic checks scope, constructor layout and work bounds", _boundaries),
        Case("shadow catches corrupted memos, arithmetic and leaking declines", _shadow),
    ]
