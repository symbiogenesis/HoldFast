# SPDX-License-Identifier: Apache-2.0
"""Recognize the [map operations](MapKernel.v) covered by the [arithmetic laws](MapCore.v).

Compare the checked trees to closed templates before applying any shortcut.
All other inputs continue through [ordinary conversion](minicic_checker.py).
"""

from toolchain.minicic_checker import (
    App,
    Const,
    Ctor,
    CtorDecl,
    DefDecl,
    Fix,
    Ind,
    InductiveDecl,
    Lam,
    Match,
    MatchBranch,
    MiniCicEnv,
    Prod,
    Rel,
    Term,
    TypeSort,
)

_NAT = Ind("MapKernel.mnat")
_BOOL = Ind("MapKernel.mbool")
_ZERO, _SUCC = Ctor(_NAT.name, 0), Ctor(_NAT.name, 1)
_YES, _NO = Ctor(_BOOL.name, 0), Ctor(_BOOL.name, 1)
_NAT_DECL = InductiveDecl(_NAT.name, 0, TypeSort(0), (
    CtorDecl("MapKernel.mz", _NAT, 0),
    CtorDecl("MapKernel.ms", Prod("n", _NAT, _NAT), 1),
))
_BOOL_DECL = InductiveDecl(_BOOL.name, 0, TypeSort(0), (
    CtorDecl("MapKernel.yes", _BOOL, 0),
    CtorDecl("MapKernel.no", _BOOL, 0),
))


def _case(scrut: Term, result: Ind, zero: Term, step: Term) -> Match:
    return Match(_NAT.name, scrut, Lam("_", _NAT, result),
                 (MatchBranch(0, zero), MatchBranch(1, step)), motive_is_return_type=True)


def _binary(name: str, result: Ind, body: Term, *, recursive: bool = True) -> DefDecl:
    ty = Prod("a", _NAT, Prod("b", _NAT, result))
    fn = Lam("a", _NAT, Lam("b", _NAT, body))
    return DefDecl(name, ty, Fix(name, 0, ty, fn) if recursive else fn)


# Under both argument binders the de Bruijn order is b, a, self.
# The two successor branches introduce j, then k, ahead of that context.
_ADD = _binary("MapKernel.madd", _NAT, _case(
    Rel(1), _NAT, Rel(0), App(_SUCC, App(App(Rel(3), Rel(0)), Rel(1))),
))
_COMPARE_STEP = _case(Rel(1), _BOOL, _NO, App(App(Rel(4), Rel(1)), Rel(0)))
_LE = _binary("MapKernel.mleb", _BOOL, _case(Rel(1), _BOOL, _YES, _COMPARE_STEP))
_EQ = _binary("MapKernel.meqb", _BOOL, _case(
    Rel(1), _BOOL, _case(Rel(0), _BOOL, _YES, _NO), _COMPARE_STEP,
))
_LT = _binary("MapKernel.mltb", _BOOL,
              App(App(Const(_LE.name), App(_SUCC, Rel(1))), Rel(0)), recursive=False)
_OPERATIONS = {op.name: op for op in (_ADD, _LE, _LT, _EQ)}


def _layout(env: MiniCicEnv, expected: InductiveDecl) -> bool:
    return env.inductives.get(expected.name) == expected and all(
        env.ctor_to_ind.get(ctor.name) == (expected.name, index)
        for index, ctor in enumerate(expected.ctors)
    )


# Allow the sum of two [map literals](map_replay.py). Reserve the ordinary
# reduction budget for two argument matches, two beta steps, a fix unfold
# and a spare step per successor, including the final zero and the LT wrapper.
_LIMIT = 128
_RESERVE = 6 * (_LIMIT + 2) + 4


def _literal(env: MiniCicEnv, term: Term, budget: int) -> int | None:
    """Count successors in closed additions and transparent numeral aliases."""
    value = 0
    pending = [term]
    visits = 0
    while pending:
        item = pending.pop()
        budget -= 1
        visits += 1
        if budget < 0 or visits > 256:
            return None
        if item == _ZERO:
            continue
        if isinstance(item, Const):
            alias = env.defs.get(item.name)
            if alias is None or alias.name != item.name or alias.opaque or alias.ty != _NAT:
                return None
            pending.append(alias.body)
        elif isinstance(item, App) and item.fn == _SUCC:
            value += 1
            if value > _LIMIT:
                return None
            pending.append(item.arg)
        elif (isinstance(item, App) and isinstance(item.fn, App)
              and item.fn.fn == Const(_ADD.name) and env.defs.get(_ADD.name) == _ADD):
            budget -= _RESERVE
            pending.extend((item.arg, item.fn.arg))
        else:
            return None
    return value


def reduce_closed(env: MiniCicEnv, name: str, a: Term, b: Term, fuel: int) -> Term | None:
    """Return a constructor normal form or leave the redex to the ordinary reducer."""
    op = _OPERATIONS.get(name)
    if op is None or fuel < _RESERVE or env.defs.get(name) != op or not _layout(env, _NAT_DECL):
        return None
    if op is not _ADD and not _layout(env, _BOOL_DECL):
        return None
    if op is _LT and env.defs.get(_LE.name) != _LE:
        return None
    budget = (fuel - _RESERVE) // 2
    x = _literal(env, a, budget)
    if x is None:
        return None
    y = _literal(env, b, budget)
    if y is None:
        return None
    if op is _ADD:
        if x + y > _LIMIT:
            return None
        result: Term = _ZERO
        for _ in range(x + y):
            result = App(_SUCC, result)
        return result
    if op is _LE:
        return _YES if x <= y else _NO
    if op is _LT:
        return _YES if x < y else _NO
    if op is _EQ:
        return _YES if x == y else _NO
    return None
