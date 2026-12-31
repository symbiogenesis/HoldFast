# SPDX-License-Identifier: Apache-2.0
"""Independently check minimal CIC (Q25ew) with no shared OCaml/Rocq code.
Check predicativity, strict positivity, structural fixpoint termination,
alpha/beta/delta/iota/zeta/eta conversion and bidirectional dependent typing.
"""

from __future__ import annotations

import hashlib
import multiprocessing
import re
from collections.abc import Generator, Mapping, Sequence
from concurrent.futures import BrokenExecutor, CancelledError, ProcessPoolExecutor
from contextlib import contextmanager
from copy import copy
from dataclasses import dataclass, field
from itertools import count, pairwise, repeat
from typing import Literal

MAX_CONV_FUEL = 20_000
MAX_CHECK_JOBS = 8
MAX_MEMO_ENTRIES = 4096
_GROUP_IDS = count()


class MiniCicError(ValueError):
    """Raised when minimal-CIC parsing, profile gating, or kernel checking fails."""


class UnsupportedError(MiniCicError):
    """The input requires a feature outside the checker profile."""


class ExhaustedError(MiniCicError):
    """A bounded check did not reach a decision."""


class ShadowError(RuntimeError):
    """A shortcut disagreed with ordinary reduction. Never a source refusal."""


_BANNED_PROFILE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("SProp", re.compile(r"\bSProp\b")),
    ("universe/sort polymorphism", re.compile(r"\b(?:Polymorphic|Cumulative|NonCumulative)\b")),
    ("coinduction", re.compile(r"\b(?:CoInductive|CoFixpoint|cofix)\b")),
    ("Module Type functor", re.compile(r"\bModule\s+Type\b")),
    ("primitive register", re.compile(r"\b(?:Primitive|Register)\b")),
    ("VM/native cast bypass", re.compile(r"\b(?:vm_cast_no_check|native_cast_no_check|native_compute)\b")),
    ("admitted proof", re.compile(r"\b(?:Admitted|admit)\b")),
    ("unledgered assumption", re.compile(r"\b(?:Axiom|Parameter|Conjecture)\b")),
    ("kernel flag bypass", re.compile(r"\b(?:Type\s+in\s+Type|Unset\s+Guard|Unset\s+Positivity)\b")),
)


def check_profile_restrictions(source: str) -> None:
    """Enforce HoldFast's minimal CIC fragment before parsing or checking."""
    _profile_source(source)


def _profile_source(source: str) -> str:
    stripped = _strip_comments(source)
    for label, pattern in _BANNED_PROFILE_PATTERNS:
        if pattern.search(stripped):
            raise UnsupportedError(f"minimal CIC profile forbids {label}")
    return stripped


_COMMENT_TOKEN_RE = re.compile(r"\(\*|\*\)")


def _strip_comments(text: str) -> str:
    out: list[str] = []
    pos = 0
    depth = 0
    for match in _COMMENT_TOKEN_RE.finditer(text):
        if depth == 0 and match.start() > pos:
            out.append(text[pos:match.start()])
        if match.group(0) == "(*":
            if depth == 0:
                out.append(" ")
            depth += 1
        elif depth > 0:
            depth -= 1
        else:
            raise MiniCicError("unexpected closing comment delimiter")
        pos = match.end()
    if depth:
        raise MiniCicError("unterminated comment")
    if pos < len(text):
        out.append(text[pos:])
    return "".join(out)


# ================================================================= #
# Minimal CIC Kernel AST (de Bruijn indexed)                        #
# ================================================================= #


@dataclass(frozen=True)
class PropSort:
    kind: Literal["prop"] = "prop"


@dataclass(frozen=True)
class TypeSort:
    level: int
    kind: Literal["type"] = "type"


@dataclass(frozen=True)
class Rel:
    idx: int


@dataclass(frozen=True)
class Const:
    name: str


@dataclass(frozen=True)
class Ind:
    name: str


@dataclass(frozen=True)
class Ctor:
    ind: str
    index: int


@dataclass(frozen=True)
class Prod:
    binder: str
    dom: Term
    body: Term


@dataclass(frozen=True)
class Lam:
    binder: str
    dom: Term
    body: Term


@dataclass(frozen=True)
class App:
    fn: Term
    arg: Term


@dataclass(frozen=True)
class LetIn:
    binder: str
    val: Term
    ty: Term
    body: Term


@dataclass(frozen=True)
class MatchBranch:
    arity: int
    body: Term


@dataclass(frozen=True)
class Match:
    ind: str
    scrut: Term
    motive: Term
    branches: tuple[MatchBranch, ...]
    motive_is_return_type: bool = False


@dataclass(frozen=True)
class Fix:
    name: str
    rec_arg: int
    ty: Term
    body: Term


type Sort = PropSort | TypeSort
type Term = PropSort | TypeSort | Rel | Const | Ind | Ctor | Prod | Lam | App | LetIn | Match | Fix


@dataclass(frozen=True)
class CtorDecl:
    name: str
    ty: Term  # Closed under environment + the Inductive itself as Rel? No: uses Ind(ind_name)!
    arg_count: int


@dataclass(frozen=True)
class InductiveDecl:
    name: str
    param_count: int
    arity: Term
    ctors: tuple[CtorDecl, ...]


@dataclass(frozen=True)
class DefDecl:
    name: str
    ty: Term
    body: Term
    opaque: bool = False


@dataclass
class MiniCicWork:
    """Count reduction loop iterations and nontrivial, uncached comparisons.

    Detached shadow rechecks are excluded. Peaks are per table and definition.
    The other counts accumulate through the first observed failure.
    """

    reduction_steps: int = 0
    conversion_steps: int = 0
    beta_fusions: int = 0
    reduction_peak: int = 0
    conversion_peak: int = 0
    reduction_resets: int = 0
    conversion_resets: int = 0
    reduction_bypasses: int = 0
    conversion_bypasses: int = 0

    def include(self, other: MiniCicWork) -> None:
        self.reduction_steps += other.reduction_steps
        self.conversion_steps += other.conversion_steps
        self.beta_fusions += other.beta_fusions
        self.reduction_peak = max(self.reduction_peak, other.reduction_peak)
        self.conversion_peak = max(self.conversion_peak, other.conversion_peak)
        self.reduction_resets += other.reduction_resets
        self.conversion_resets += other.conversion_resets
        self.reduction_bypasses += other.reduction_bypasses
        self.conversion_bypasses += other.conversion_bypasses


@dataclass(frozen=True)
class MiniCicVerdict:
    status: Literal["accepted", "rejected", "unsupported", "exhausted"]
    checked_declarations: tuple[str, ...]
    assumptions: tuple[str, ...]
    digest_sha256: str
    error: str = ""
    checked_units: tuple[str, ...] = ()
    # Execution counts are observations, outside the semantic verdict.
    memo_hits: int = field(default=0, compare=False)
    arithmetic_hits: int = field(default=0, compare=False)
    parallel_bodies: int = field(default=0, compare=False)
    parallel_prefixes: int = field(default=0, compare=False)
    work: MiniCicWork = field(default_factory=MiniCicWork, compare=False)

    @property
    def accepted(self) -> bool:
        return self.status == "accepted"

    @classmethod
    def failure(cls, error: MiniCicError | RecursionError, env: MiniCicEnv) -> MiniCicVerdict:
        status: Literal["rejected", "unsupported", "exhausted"] = "rejected"
        if isinstance(error, (ExhaustedError, RecursionError)):
            status = "exhausted"
        elif isinstance(error, UnsupportedError):
            status = "unsupported"
        return cls(status, (), (), "", str(error), memo_hits=env.memo_hits, arithmetic_hits=env.arithmetic_hits,
                   parallel_bodies=env.parallel_bodies, parallel_prefixes=env.parallel_prefixes, work=env.work)


# ================================================================= #
# Shifting and Substitution                                         #
# ================================================================= #


def shift(d: int, cutoff: int, term: Term) -> Term:
    if d == 0 or isinstance(term, (PropSort, TypeSort, Const, Ind, Ctor)):
        return term
    if isinstance(term, Rel):
        return Rel(term.idx + d) if term.idx >= cutoff else term
    if isinstance(term, Prod):
        return Prod(term.binder, shift(d, cutoff, term.dom), shift(d, cutoff + 1, term.body))
    if isinstance(term, Lam):
        return Lam(term.binder, shift(d, cutoff, term.dom), shift(d, cutoff + 1, term.body))
    if isinstance(term, App):
        return App(shift(d, cutoff, term.fn), shift(d, cutoff, term.arg))
    if isinstance(term, LetIn):
        return LetIn(
            term.binder,
            shift(d, cutoff, term.val),
            shift(d, cutoff, term.ty),
            shift(d, cutoff + 1, term.body),
        )
    if isinstance(term, Match):
        return Match(
            term.ind,
            shift(d, cutoff, term.scrut),
            shift(d, cutoff, term.motive),
            tuple(MatchBranch(b.arity, shift(d, cutoff + b.arity, b.body)) for b in term.branches),
            term.motive_is_return_type,
        )
    # Fix binds recursive function name at index 0
    return Fix(term.name, term.rec_arg, shift(d, cutoff, term.ty), shift(d, cutoff + 1, term.body))


def subst(j: int, val: Term, term: Term) -> Term:
    if isinstance(term, (PropSort, TypeSort, Const, Ind, Ctor)):
        return term
    if isinstance(term, Rel):
        if term.idx == j:
            return val
        if term.idx > j:
            return Rel(term.idx - 1)
        return term
    if isinstance(term, Prod):
        return Prod(term.binder, subst(j, val, term.dom), subst(j + 1, shift(1, 0, val), term.body))
    if isinstance(term, Lam):
        return Lam(term.binder, subst(j, val, term.dom), subst(j + 1, shift(1, 0, val), term.body))
    if isinstance(term, App):
        return App(subst(j, val, term.fn), subst(j, val, term.arg))
    if isinstance(term, LetIn):
        return LetIn(
            term.binder,
            subst(j, val, term.val),
            subst(j, val, term.ty),
            subst(j + 1, shift(1, 0, val), term.body),
        )
    if isinstance(term, Match):
        return Match(
            term.ind,
            subst(j, val, term.scrut),
            subst(j, val, term.motive),
            tuple(MatchBranch(b.arity, subst(j + b.arity, shift(b.arity, 0, val), b.body)) for b in term.branches),
            term.motive_is_return_type,
        )
    return Fix(term.name, term.rec_arg, subst(j, val, term.ty), subst(j + 1, shift(1, 0, val), term.body))


def subst_many(vals: tuple[Term, ...], body: Term) -> Term:
    """Simultaneous substitution where vals[0] is outermost-applied (Rel(len(vals)-1)) and vals[-1] is Rel(0)."""
    res = body
    for i in range(len(vals) - 1, -1, -1):
        res = subst(0, shift(i, 0, vals[i]), res)
    return res


def _instantiate(body: Term, values: tuple[Term, ...], lifted: dict[int, tuple[int, Term]], depth: int = 0) -> Term:
    """Substitute consecutive lambda arguments, outermost first, in one pass.

    Preserve local binders. Lift a substituted argument only across the
    binders remaining at its occurrence. Lower more distant free indices
    by the number of removed lambdas. Share the latest lift of each slot
    within this substitution, checking the depth at every occurrence.
    """
    if isinstance(body, Rel):
        if body.idx < depth:
            return body
        slot = body.idx - depth
        if slot >= len(values):
            return Rel(body.idx - len(values))
        if not depth:
            return values[-1 - slot]
        previous = lifted.get(slot)
        if previous is not None and previous[0] == depth:
            return previous[1]
        value = shift(depth, 0, values[-1 - slot])
        lifted[slot] = (depth, value)
        return value
    if isinstance(body, App):
        return App(_instantiate(body.fn, values, lifted, depth), _instantiate(body.arg, values, lifted, depth))
    if isinstance(body, (Prod, Lam)):
        return type(body)(body.binder, _instantiate(body.dom, values, lifted, depth),
                          _instantiate(body.body, values, lifted, depth + 1))
    if isinstance(body, LetIn):
        return LetIn(body.binder, _instantiate(body.val, values, lifted, depth), _instantiate(body.ty, values, lifted, depth),
                     _instantiate(body.body, values, lifted, depth + 1))
    if isinstance(body, Match):
        return Match(body.ind, _instantiate(body.scrut, values, lifted, depth),
                     _instantiate(body.motive, values, lifted, depth),
                     tuple(MatchBranch(b.arity, _instantiate(b.body, values, lifted, depth + b.arity)) for b in body.branches),
                     body.motive_is_return_type)
    if isinstance(body, Fix):
        return Fix(body.name, body.rec_arg, _instantiate(body.ty, values, lifted, depth),
                   _instantiate(body.body, values, lifted, depth + 1))
    return body


def _decompose_app(term: Term) -> tuple[Term, list[Term]]:
    args: list[Term] = []
    cur = term
    while isinstance(cur, App):
        args.append(cur.arg)
        cur = cur.fn
    args.reverse()
    return cur, args


def _rebuild_app(head: Term, args: list[Term]) -> Term:
    cur = head
    for a in args:
        cur = App(cur, a)
    return cur


# ================================================================= #
# Environment and Kernel Normalization / Conversion                 #
# ================================================================= #


def _decompose_arity(env: MiniCicEnv, arity: Term) -> tuple[list[tuple[str, Term]], Sort]:
    params: list[tuple[str, Term]] = []
    cur = whnf(env, arity)
    while isinstance(cur, Prod):
        params.append((cur.binder, cur.dom))
        cur = whnf(env, cur.body)
    if not isinstance(cur, (PropSort, TypeSort)):
        raise MiniCicError(f"inductive arity must end in a Sort, got {cur}")
    return params, cur


def _peel_ctor_args(env: MiniCicEnv, ctor_ty: Term, param_count: int) -> tuple[list[tuple[str, Term]], list[tuple[str, Term]], Term]:
    cur = ctor_ty
    params: list[tuple[str, Term]] = []
    for _ in range(param_count):
        cur = whnf(env, cur)
        if not isinstance(cur, Prod):
            raise MiniCicError("constructor has fewer binders than inductive param_count")
        params.append((cur.binder, cur.dom))
        cur = cur.body
    args: list[tuple[str, Term]] = []
    while True:
        cur_nf = whnf(env, cur)
        if not isinstance(cur_nf, Prod):
            return params, args, cur_nf
        args.append((cur_nf.binder, cur_nf.dom))
        cur = cur_nf.body


@dataclass
class _Memo:
    """Completed computations within one fixed declaration environment.

    Retain the input nodes so object identities cannot be recycled. Neither
    operation consults a local context (open indices remain neutral). Fuel
    is part of the question, and an exception never populates either table.
    """

    reductions: dict[tuple[int, int], tuple[Term, Term]] = field(default_factory=dict)
    conversions: dict[tuple[int, int, int], tuple[Term, Term, bool]] = field(default_factory=dict)
    hits: int = 0
    reduction_reset: bool = False
    conversion_reset: bool = False


@dataclass(frozen=True)
class ArithmeticFold:
    """A completed shortcut and its detached checked prefix, for serial replay."""

    prefix: MiniCicEnv
    owner: str
    operation: str
    a: Term
    b: Term
    fuel: int
    result: Term


class MiniCicEnv:
    def __init__(self, *, reference: bool = False, shadow: bool = False, memo_limit: int = MAX_MEMO_ENTRIES) -> None:
        if reference and shadow:
            raise ValueError("shadow checking requires the shortcuts to be enabled")
        if not isinstance(memo_limit, int) or isinstance(memo_limit, bool) or not 0 <= memo_limit <= MAX_MEMO_ENTRIES:
            raise ValueError(f"expected an integer memo limit between 0 and {MAX_MEMO_ENTRIES}")
        self.memo_limit = memo_limit
        self.work = MiniCicWork()
        self.shadow = shadow
        self._checking = ""
        self.inductives: dict[str, InductiveDecl] = {}
        self.ctor_to_ind: dict[str, tuple[str, int]] = {}
        self.defs: dict[str, DefDecl] = {}
        self.order: list[str] = []
        self.fuse_beta = not reference
        self.memoize = not reference
        self.memo_hits = 0
        self.arithmetic = not reference
        self.arithmetic_hits = 0
        self.folds: list[ArithmeticFold] | None = None
        self.parallel_bodies = 0
        self.parallel_prefixes = 0
        self._memo: _Memo | None = None

    def add_inductive(self, decl: InductiveDecl) -> None:
        if self.contains(decl.name):
            raise MiniCicError(f"duplicate declaration {decl.name!r}")
        check_well_formed_type(self, (), decl.arity)
        arity_binders, ind_sort = _decompose_arity(self, decl.arity)
        if decl.param_count < 0 or decl.param_count > len(arity_binders):
            raise MiniCicError(
                f"inductive {decl.name!r} param_count={decl.param_count} exceeds arity binders {len(arity_binders)}"
            )
        temp_env = self._clone_with_ind(decl)
        for ctor in decl.ctors:
            s = infer(temp_env, (), ctor.ty)
            if not isinstance(s, (PropSort, TypeSort)):
                raise MiniCicError(f"constructor {ctor.name!r} type is not a sort: {s}")
            check_strict_positivity(temp_env, decl.name, ctor.ty, decl.param_count)
            ctor_params, ctor_args, ctor_ret = _peel_ctor_args(temp_env, ctor.ty, decl.param_count)
            if len(ctor_args) != ctor.arg_count:
                raise MiniCicError(
                    f"constructor {ctor.name!r} arg_count={ctor.arg_count} does not match {len(ctor_args)} non-param args"
                )
            ctx_list: list[Term] = []
            for p_idx, ((_, p_dom), (_, a_dom)) in enumerate(zip(ctor_params, arity_binders[: decl.param_count], strict=True)):
                if not convertible(temp_env, p_dom, a_dom):
                    raise MiniCicError(
                        f"constructor {ctor.name!r} param {p_idx} domain does not match inductive parameter"
                    )
                ctx_list.insert(0, p_dom)
            for _, arg_dom in ctor_args:
                arg_sort = check_sort(temp_env, tuple(ctx_list), arg_dom)
                if isinstance(ind_sort, TypeSort) and isinstance(arg_sort, TypeSort) and arg_sort.level > ind_sort.level:
                    raise MiniCicError(
                        f"constructor {ctor.name!r} argument universe {arg_sort} exceeds inductive universe {ind_sort}"
                    )
                ctx_list.insert(0, arg_dom)
            ret_head, ret_args = _decompose_app(ctor_ret)
            if not (isinstance(ret_head, Ind) and ret_head.name == decl.name):
                raise MiniCicError(f"constructor {ctor.name!r} return type must head with {decl.name!r}")
            if len(ret_args) < decl.param_count:
                raise MiniCicError(f"constructor {ctor.name!r} return type missing uniform parameters")
            n_args = len(ctor_args)
            for p_idx in range(decl.param_count):
                expected_rel = Rel(n_args + decl.param_count - 1 - p_idx)
                if not convertible(temp_env, ret_args[p_idx], expected_rel):
                    raise MiniCicError(
                        f"constructor {ctor.name!r} return parameter {p_idx} is not uniform"
                    )
        names = {decl.name}
        for ctor in decl.ctors:
            if ctor.name in names or self.contains(ctor.name):
                raise MiniCicError(f"duplicate constructor {ctor.name!r}")
            names.add(ctor.name)
        self.inductives[decl.name] = decl
        for idx, ctor in enumerate(decl.ctors):
            self.ctor_to_ind[ctor.name] = (decl.name, idx)
        self.order.append(f"Inductive:{decl.name}")

    def add_definition(self, decl: DefDecl) -> None:
        if self.contains(decl.name):
            raise MiniCicError(f"duplicate declaration {decl.name!r}")
        self._check_definition(decl)
        self._publish(decl)

    def _check_definition(self, decl: DefDecl) -> None:
        self._checking = decl.name
        self._memo = _Memo() if self.memoize else None
        try:
            check_well_formed_type(self, (), decl.ty)
            check(self, (), decl.body, decl.ty)
        finally:
            if self._memo is not None:
                self.memo_hits += self._memo.hits
            self._memo = None
            self._checking = ""

    def _publish(self, decl: DefDecl) -> None:
        self.defs[decl.name] = decl
        self.order.append(f"Definition:{decl.name}")

    def contains(self, name: str) -> bool:
        return name in self.inductives or name in self.ctor_to_ind or name in self.defs

    def _reference(self) -> MiniCicEnv:
        """The checked prefix is immutable. Detach every mutable table."""
        clone = MiniCicEnv(reference=True)
        clone.inductives = dict(self.inductives)
        clone.ctor_to_ind = dict(self.ctor_to_ind)
        clone.defs = dict(self.defs)
        clone.order = list(self.order)
        return clone

    def _copy_prefix(self) -> MiniCicEnv:
        """Share frozen syntax only. Give each check private tables and counters."""
        clone = self._reference()
        clone.shadow = self.shadow
        clone.memo_limit = self.memo_limit
        clone.fuse_beta = self.fuse_beta
        clone.memoize = self.memoize
        clone.arithmetic = self.arithmetic
        clone.folds = self.folds
        return clone

    def _clone_with_ind(self, decl: InductiveDecl) -> MiniCicEnv:
        clone = self._copy_prefix()
        clone._checking = decl.name
        clone.work = self.work
        clone.inductives[decl.name] = decl
        return clone

    def _disagreement(self, site: str, fuel: int, reason: str) -> ShadowError:
        return ShadowError(f"MiniCIC shadow mismatch in {self._checking or '<term>'} at {site} "
                           f"with fuel {fuel}: {reason}")


def _occurs_ind(ind_name: str, term: Term) -> bool:
    if isinstance(term, (PropSort, TypeSort, Rel, Const, Ctor)):
        return False
    if isinstance(term, Ind):
        return term.name == ind_name
    if isinstance(term, (Prod, Lam)):
        return _occurs_ind(ind_name, term.dom) or _occurs_ind(ind_name, term.body)
    if isinstance(term, App):
        return _occurs_ind(ind_name, term.fn) or _occurs_ind(ind_name, term.arg)
    if isinstance(term, LetIn):
        return (
            _occurs_ind(ind_name, term.val)
            or _occurs_ind(ind_name, term.ty)
            or _occurs_ind(ind_name, term.body)
        )
    if isinstance(term, Match):
        return (
            term.ind == ind_name
            or _occurs_ind(ind_name, term.scrut)
            or _occurs_ind(ind_name, term.motive)
            or any(_occurs_ind(ind_name, b.body) for b in term.branches)
        )
    return _occurs_ind(ind_name, term.ty) or _occurs_ind(ind_name, term.body)


def _positive_arg(env: MiniCicEnv, ind_name: str, term: Term, fuel: int = 256) -> bool:
    """Inductive type may only appear strictly positively after delta/beta reduction."""
    if fuel <= 0:
        raise ExhaustedError("positivity fuel exhausted")
    nf = whnf(env, term)
    if isinstance(nf, Prod):
        if _occurs_ind(ind_name, whnf(env, nf.dom)):
            return False
        return _positive_arg(env, ind_name, nf.body, fuel - 1)
    head, args = _decompose_app(nf)
    if isinstance(head, Ind) and head.name == ind_name:
        return not any(_occurs_ind(ind_name, whnf(env, a)) for a in args)
    return not _occurs_ind(ind_name, nf)


def check_strict_positivity(env: MiniCicEnv, ind_name: str, ctor_ty: Term, param_count: int = 0) -> None:
    cur = whnf(env, ctor_ty)
    for _ in range(param_count):
        if not isinstance(cur, Prod):
            raise MiniCicError(f"constructor for {ind_name!r} has fewer binders than params")
        cur = whnf(env, cur.body)
    while isinstance(cur, Prod):
        if not _positive_arg(env, ind_name, cur.dom):
            raise MiniCicError(
                f"inductive {ind_name!r} fails strict positivity in constructor domain"
            )
        cur = whnf(env, cur.body)
    head, args = _decompose_app(cur)
    if not (isinstance(head, Ind) and head.name == ind_name) or any(
        _occurs_ind(ind_name, whnf(env, a)) for a in args[param_count:]
    ):
        raise MiniCicError(
            f"constructor return type for {ind_name!r} must apply {ind_name!r} cleanly"
        )


def _shift_subterms(subterms: set[int], delta: int) -> set[int]:
    return {idx + delta for idx in subterms}


def _ctor_recursive_positions(env: MiniCicEnv, ind_name: str, ctor_idx: int) -> tuple[bool, ...]:
    decl = env.inductives[ind_name]
    ctor = decl.ctors[ctor_idx]
    _, args, _ = _peel_ctor_args(env, ctor.ty, decl.param_count)
    flags: list[bool] = []
    for _, dom in args:
        cur = whnf(env, dom)
        while isinstance(cur, Prod):
            cur = whnf(env, cur.body)
        head, _ = _decompose_app(cur)
        flags.append(isinstance(head, Ind) and head.name == ind_name)
    return tuple(flags)


def check_fix_guard(
    env: MiniCicEnv,
    term: Term,
    *,
    fix_rel: int,
    rec_arg: int,
    rec_ind: str,
    rec_roots: set[int],
    strict_subterms: set[int],
) -> None:
    """Verify every recursive call to `fix_rel` passes a strict structural subterm in `args[rec_arg]`."""
    if isinstance(term, Rel):
        if term.idx == fix_rel:
            raise MiniCicError("bare unapplied recursive reference violates fixpoint guard")
        return
    if isinstance(term, (PropSort, TypeSort, Const, Ind, Ctor)):
        return
    if isinstance(term, (Prod, Lam, LetIn, Fix)):
        if isinstance(term, LetIn):
            check_fix_guard(
                env, term.val, fix_rel=fix_rel, rec_arg=rec_arg, rec_ind=rec_ind,
                rec_roots=rec_roots, strict_subterms=strict_subterms,
            )
        domain = term.dom if isinstance(term, (Prod, Lam)) else term.ty
        check_fix_guard(
            env, domain, fix_rel=fix_rel, rec_arg=rec_arg, rec_ind=rec_ind,
            rec_roots=rec_roots, strict_subterms=strict_subterms,
        )
        check_fix_guard(
            env, term.body, fix_rel=fix_rel + 1, rec_arg=rec_arg, rec_ind=rec_ind,
            rec_roots=_shift_subterms(rec_roots, 1), strict_subterms=_shift_subterms(strict_subterms, 1),
        )
        return
    if isinstance(term, Match):
        for part in (term.scrut, term.motive):
            check_fix_guard(
                env, part, fix_rel=fix_rel, rec_arg=rec_arg, rec_ind=rec_ind,
                rec_roots=rec_roots, strict_subterms=strict_subterms,
            )
        scrut_is_decreasing = (
            term.ind == rec_ind
            and isinstance(term.scrut, Rel)
            and (term.scrut.idx in rec_roots or term.scrut.idx in strict_subterms)
        )
        for c_idx, b in enumerate(term.branches):
            next_roots = _shift_subterms(rec_roots, b.arity)
            next_strict = _shift_subterms(strict_subterms, b.arity)
            if scrut_is_decreasing and term.ind in env.inductives and c_idx < len(env.inductives[term.ind].ctors):
                rec_flags = _ctor_recursive_positions(env, term.ind, c_idx)
                for pos, is_rec in enumerate(rec_flags):
                    if is_rec and pos < b.arity:
                        next_strict.add(b.arity - 1 - pos)
            check_fix_guard(
                env, b.body, fix_rel=fix_rel + b.arity, rec_arg=rec_arg, rec_ind=rec_ind,
                rec_roots=next_roots, strict_subterms=next_strict,
            )
        return

    # Inspect the whole application once. Only a guarded call may use the recursive head.
    head, args = _decompose_app(term)
    if isinstance(head, Rel) and head.idx == fix_rel:
        if len(args) <= rec_arg:
            raise MiniCicError("recursive call has fewer arguments than rec_arg")
        rec_val = args[rec_arg]
        if not (isinstance(rec_val, Rel) and rec_val.idx in strict_subterms):
            raise MiniCicError(
                f"recursive call arg {rec_arg} does not apply to a strict structural subterm of {rec_ind!r}"
            )
    else:
        check_fix_guard(
            env, head, fix_rel=fix_rel, rec_arg=rec_arg, rec_ind=rec_ind,
            rec_roots=rec_roots, strict_subterms=strict_subterms,
        )
    for arg in args:
        check_fix_guard(
            env, arg, fix_rel=fix_rel, rec_arg=rec_arg, rec_ind=rec_ind,
            rec_roots=rec_roots, strict_subterms=strict_subterms,
        )


def whnf(env: MiniCicEnv, term: Term, fuel: int = MAX_CONV_FUEL) -> Term:
    cache = env._memo
    if cache is None or not isinstance(term, (Const, App, LetIn, Match)):
        return _reduce(env, term, fuel)
    key = (id(term), fuel)
    found = cache.reductions.get(key)
    if found is not None:
        cache.hits += 1
        if env.shadow:
            try:
                ordinary = whnf(env._reference(), term, fuel)
            except (MiniCicError, RecursionError) as error:
                raise env._disagreement("reduction memo", fuel, str(error)) from error
            if found[0] is not term or found[1] != ordinary:
                raise env._disagreement("reduction memo", fuel, "input identity or weak head changed")
            return ordinary
        return found[1]
    result = _reduce(env, term, fuel)
    # Admit one new working set per definition, then keep the second table
    # and answer further misses directly. No reduction restarts or new fuel.
    if len(cache.reductions) == env.memo_limit:
        if cache.reduction_reset or not env.memo_limit:
            env.work.reduction_bypasses += 1
            return result
        cache.reductions.clear()
        cache.reduction_reset = True
        env.work.reduction_resets += 1
    cache.reductions[key] = (term, result)
    env.work.reduction_peak = max(env.work.reduction_peak, len(cache.reductions))
    return result


def _shadow_arithmetic(env: MiniCicEnv, name: str, args: list[Term], term: Term, fuel: int) -> Term | None:
    """Try the shortcut on a detached prefix and continue with the ordinary weak head."""
    from toolchain.minicic_arithmetic import reduce_closed

    branch = copy(env)
    branch.work = copy(env.work)
    branch.defs = env.defs.copy()
    branch.ctor_to_ind = env.ctor_to_ind.copy()
    branch.inductives = env.inductives.copy()
    branch.order = env.order.copy()
    memo = env._memo
    if memo is not None:
        branch._memo = copy(memo)
        branch._memo.reductions = memo.reductions.copy()
        branch._memo.conversions = memo.conversions.copy()
    try:
        folded = reduce_closed(branch, name, args[0], args[1], fuel)
    except (MiniCicError, RecursionError) as error:
        raise env._disagreement(name, fuel, f"shortcut raised {error}") from error
    if vars(branch) != vars(env):
        raise env._disagreement(name, fuel, "shortcut mutated the checked prefix or execution state")
    if folded is None:
        return None
    ordinary = env._reference()
    try:
        result = whnf(ordinary, term, fuel)
        # Addition leaves a suspended tail at weak head. Demand the complete
        # constructor spine; a convertible expression alone is not a literal.
        expected = result
        successor = Ctor("MapKernel.mnat", 1)
        if name == "MapKernel.madd":
            size = 0
            while isinstance(expected, App) and expected.fn == successor and size < 128:
                expected = whnf(ordinary, expected.arg, fuel)
                size += 1
            if expected != Ctor("MapKernel.mnat", 0):
                raise env._disagreement(name, fuel, "reference sum is not a bounded numeral")
            for _ in range(size):
                expected = App(successor, expected)
        elif name not in {"MapKernel.mleb", "MapKernel.mltb", "MapKernel.meqb"} or expected not in (
            Ctor("MapKernel.mbool", 0), Ctor("MapKernel.mbool", 1),
        ):
            raise env._disagreement(name, fuel, "unrecognized shortcut or non-Boolean comparison")
    except (MiniCicError, RecursionError) as error:
        raise env._disagreement(name, fuel, f"ordinary reduction failed: {error}") from error
    if folded != expected:
        raise env._disagreement(name, fuel, "constructor value changed")
    return result


def _fused_beta(env: MiniCicEnv, head: Lam, args: list[Term], remaining: int) -> tuple[Term, int]:
    """Each intermediate head is already a lambda and requires no unfolding."""
    count = 1
    body = head.body
    while isinstance(body, Lam) and count < len(args) and count < remaining:
        count += 1
        body = body.body
    values = tuple(args[:count])
    env.work.beta_fusions += 1
    if not env.shadow:
        return _instantiate(body, values, {}), count
    ordinary: Term = head
    try:
        result = _instantiate(body, values, {})
        for arg in values:
            if not isinstance(ordinary, Lam):
                raise env._disagreement("beta fusion", remaining, "lost a lambda")
            ordinary = subst(0, arg, ordinary.body)
        if result != ordinary:
            raise env._disagreement("beta fusion", remaining, "changed the substituted body")
    except (MiniCicError, RecursionError) as error:
        raise env._disagreement("beta fusion", remaining, str(error)) from error
    return ordinary, count


def _reduce(env: MiniCicEnv, term: Term, fuel: int) -> Term:
    cur = term
    budget = fuel
    while budget > 0:
        remaining = budget
        budget -= 1
        env.work.reduction_steps += 1
        if isinstance(cur, Const) and cur.name in env.defs and not env.defs[cur.name].opaque:
            cur = env.defs[cur.name].body
            continue
        if isinstance(cur, LetIn):
            cur = subst(0, cur.val, cur.body)
            continue
        if isinstance(cur, Match):
            scrut_nf = whnf(env, cur.scrut, fuel - 1)
            head, s_args = _decompose_app(scrut_nf)
            if isinstance(head, Ctor) and head.ind == cur.ind and 0 <= head.index < len(cur.branches):
                branch = cur.branches[head.index]
                binders = tuple(s_args[-branch.arity :]) if branch.arity > 0 else ()
                if len(binders) == branch.arity:
                    cur = subst_many(binders, branch.body)
                    continue
            return Match(cur.ind, scrut_nf, cur.motive, cur.branches, cur.motive_is_return_type)
        if isinstance(cur, App):
            head, args = _decompose_app(cur)
            if isinstance(head, Const) and head.name in env.defs and not env.defs[head.name].opaque:
                if env.arithmetic and len(args) == 2 and head.name.startswith("MapKernel."):
                    from toolchain.minicic_arithmetic import reduce_closed

                    folded = (_shadow_arithmetic(env, head.name, args, cur, remaining) if env.shadow
                              else reduce_closed(env, head.name, args[0], args[1], remaining))
                    if folded is not None:
                        if env.folds is not None:
                            env.folds.append(ArithmeticFold(
                                env._reference(), env._checking, head.name, args[0], args[1], remaining, folded,
                            ))
                        env.arithmetic_hits += 1
                        return folded
                cur = _rebuild_app(env.defs[head.name].body, args)
                continue
            head_nf = whnf(env, head, fuel - 1)
            if isinstance(head_nf, App):
                head_nf, partial_args = _decompose_app(head_nf)
                args = partial_args + args
            if isinstance(head_nf, Lam) and args:
                if env.fuse_beta and budget and len(args) > 1 and isinstance(head_nf.body, Lam):
                    value, count = _fused_beta(env, head_nf, args, remaining)
                    # Charge each removed lambda exactly as in ordinary reduction.
                    budget -= count - 1
                    cur = _rebuild_app(value, args[count:])
                else:
                    cur = _rebuild_app(subst(0, args[0], head_nf.body), args[1:])
                continue
            if isinstance(head_nf, Fix) and len(args) > head_nf.rec_arg:
                rec_nf = whnf(env, args[head_nf.rec_arg], fuel - 1)
                rec_head, _ = _decompose_app(rec_nf)
                if isinstance(rec_head, Ctor):
                    args_copy = list(args)
                    args_copy[head_nf.rec_arg] = rec_nf
                    unfolded = subst(0, head_nf, head_nf.body)
                    cur = _rebuild_app(unfolded, args_copy)
                    continue
            if head_nf is not head:
                return _rebuild_app(head_nf, args)
        return cur
    raise ExhaustedError("normalization fuel exhausted")


def convertible(env: MiniCicEnv, a: Term, b: Term, fuel: int = MAX_CONV_FUEL) -> bool:
    if fuel <= 0:
        raise ExhaustedError("conversion fuel exhausted")
    if a == b:
        return True
    cache = env._memo
    if cache is None:
        return _compare(env, a, b, fuel)
    key = (id(a), id(b), fuel)
    found = cache.conversions.get(key)
    if found is not None:
        cache.hits += 1
        if env.shadow:
            try:
                decision = convertible(env._reference(), a, b, fuel)
            except (MiniCicError, RecursionError) as error:
                raise env._disagreement("conversion memo", fuel, str(error)) from error
            if found[0] is not a or found[1] is not b or found[2] is not decision:
                raise env._disagreement("conversion memo", fuel, f"expected {decision}, got {found[2]}")
            return decision
        return found[2]
    result = _compare(env, a, b, fuel)
    if len(cache.conversions) == env.memo_limit:
        if cache.conversion_reset or not env.memo_limit:
            env.work.conversion_bypasses += 1
            return result
        cache.conversions.clear()
        cache.conversion_reset = True
        env.work.conversion_resets += 1
    cache.conversions[key] = (a, b, result)
    env.work.conversion_peak = max(env.work.conversion_peak, len(cache.conversions))
    return result


def _compare(env: MiniCicEnv, a: Term, b: Term, fuel: int) -> bool:
    env.work.conversion_steps += 1
    na = whnf(env, a, fuel)
    nb = whnf(env, b, fuel)
    if na == nb:
        return True
    if isinstance(na, TypeSort) and isinstance(nb, TypeSort):
        return na.level == nb.level
    if isinstance(na, Prod) and isinstance(nb, Prod):
        return convertible(env, na.dom, nb.dom, fuel - 1) and convertible(
            env, na.body, nb.body, fuel - 1
        )
    if isinstance(na, Lam) and isinstance(nb, Lam):
        return convertible(env, na.dom, nb.dom, fuel - 1) and convertible(
            env, na.body, nb.body, fuel - 1
        )
    # Eta-conversion
    if isinstance(na, Lam) and not isinstance(nb, Lam):
        return convertible(env, na.body, App(shift(1, 0, nb), Rel(0)), fuel - 1)
    if isinstance(nb, Lam) and not isinstance(na, Lam):
        return convertible(env, App(shift(1, 0, na), Rel(0)), nb.body, fuel - 1)
    if isinstance(na, App) and isinstance(nb, App):
        return convertible(env, na.fn, nb.fn, fuel - 1) and convertible(
            env, na.arg, nb.arg, fuel - 1
        )
    if isinstance(na, Match) and isinstance(nb, Match):
        return (
            na.ind == nb.ind
            and na.motive_is_return_type == nb.motive_is_return_type
            and len(na.branches) == len(nb.branches)
            and convertible(env, na.scrut, nb.scrut, fuel - 1)
            and convertible(env, na.motive, nb.motive, fuel - 1)
            and all(
                ba.arity == bb.arity and convertible(env, ba.body, bb.body, fuel - 1)
                for ba, bb in zip(na.branches, nb.branches, strict=True)
            )
        )
    if isinstance(na, Fix) and isinstance(nb, Fix):
        return (
            na.rec_arg == nb.rec_arg
            and convertible(env, na.ty, nb.ty, fuel - 1)
            and convertible(env, na.body, nb.body, fuel - 1)
        )
    return False


# ================================================================= #
# Predicative Universe Checking & Bidirectional Type Inference      #
# ================================================================= #


def _prod_sort(dom: Sort, cod: Sort) -> Sort:
    if isinstance(cod, PropSort):
        return PropSort()
    if isinstance(dom, PropSort):
        return cod
    return TypeSort(max(dom.level, cod.level))


def check_sort(env: MiniCicEnv, ctx: tuple[Term, ...], term: Term) -> Sort:
    ty = whnf(env, infer(env, ctx, term))
    if isinstance(ty, (PropSort, TypeSort)):
        return ty
    raise MiniCicError(f"expected Sort (Prop or Type), got {ty}")


def check_well_formed_type(env: MiniCicEnv, ctx: tuple[Term, ...], ty: Term) -> Sort:
    return check_sort(env, ctx, ty)


def infer(env: MiniCicEnv, ctx: tuple[Term, ...], term: Term) -> Term:
    if isinstance(term, PropSort):
        return TypeSort(0)
    if isinstance(term, TypeSort):
        if term.level < 0:
            raise MiniCicError(f"negative universe level {term.level}")
        return TypeSort(term.level + 1)
    if isinstance(term, Rel):
        if term.idx < 0 or term.idx >= len(ctx):
            raise MiniCicError(f"unbound de Bruijn index {term.idx} in ctx len {len(ctx)}")
        return shift(term.idx + 1, 0, ctx[term.idx])
    if isinstance(term, Const):
        if term.name not in env.defs:
            raise MiniCicError(f"unbound constant {term.name!r}")
        return env.defs[term.name].ty
    if isinstance(term, Ind):
        if term.name not in env.inductives:
            raise MiniCicError(f"unbound inductive {term.name!r}")
        return env.inductives[term.name].arity
    if isinstance(term, Ctor):
        if term.ind not in env.inductives:
            raise MiniCicError(f"unbound inductive {term.ind!r}")
        ctors = env.inductives[term.ind].ctors
        if term.index < 0 or term.index >= len(ctors):
            raise MiniCicError(f"invalid constructor index {term.index} for {term.ind!r}")
        return ctors[term.index].ty
    if isinstance(term, Prod):
        s_dom = check_sort(env, ctx, term.dom)
        s_cod = check_sort(env, (term.dom, *ctx), term.body)
        return _prod_sort(s_dom, s_cod)
    if isinstance(term, Lam):
        check_sort(env, ctx, term.dom)
        body_ty = infer(env, (term.dom, *ctx), term.body)
        return Prod(term.binder, term.dom, body_ty)
    if isinstance(term, App):
        fn_ty = whnf(env, infer(env, ctx, term.fn))
        if not isinstance(fn_ty, Prod):
            raise MiniCicError(f"expected product type in application, got {fn_ty}")
        check(env, ctx, term.arg, fn_ty.dom)
        return subst(0, term.arg, fn_ty.body)
    if isinstance(term, LetIn):
        check_sort(env, ctx, term.ty)
        check(env, ctx, term.val, term.ty)
        body_ty = infer(env, (term.ty, *ctx), term.body)
        return subst(0, term.val, body_ty)
    if isinstance(term, Fix):
        check_sort(env, ctx, term.ty)
        # Peel rec_arg binders to identify initial decreasing parameter and its inductive type
        cur_ty = whnf(env, term.ty)
        arg_count = 0
        rec_dom: Term | None = None
        while isinstance(cur_ty, Prod) and arg_count <= term.rec_arg:
            if arg_count == term.rec_arg:
                rec_dom = cur_ty.dom
            cur_ty = whnf(env, cur_ty.body)
            arg_count += 1
        if arg_count <= term.rec_arg or rec_dom is None:
            raise MiniCicError(f"Fix {term.name!r} rec_arg={term.rec_arg} exceeds arity")
        rec_head, _ = _decompose_app(whnf(env, rec_dom))
        if not isinstance(rec_head, Ind):
            raise MiniCicError(f"Fix {term.name!r} decreasing argument {term.rec_arg} must have inductive type, got {rec_dom}")
        # Check body under `(term.ty, *ctx)`
        check(env, (term.ty, *ctx), term.body, shift(1, 0, term.ty))
        # Structural guard checking starting after rec_arg lambdas
        b_term = term.body
        depth = 0
        while isinstance(b_term, Lam) and depth <= term.rec_arg:
            b_term = b_term.body
            depth += 1
        if depth <= term.rec_arg:
            raise MiniCicError(f"Fix {term.name!r} body does not bind rec_arg={term.rec_arg} lambda")
        fix_idx = depth
        rec_idx = depth - 1 - term.rec_arg
        check_fix_guard(
            env,
            b_term,
            fix_rel=fix_idx,
            rec_arg=term.rec_arg,
            rec_ind=rec_head.name,
            rec_roots={rec_idx},
            strict_subterms=set(),
        )
        return term.ty
    # Match checking
    scrut_ty = whnf(env, infer(env, ctx, term.scrut))
    s_head, s_args = _decompose_app(scrut_ty)
    match_ind = term.ind or (s_head.name if isinstance(s_head, Ind) else "")
    if match_ind not in env.inductives:
        raise MiniCicError(f"match on unknown inductive {match_ind!r}")
    ind_decl = env.inductives[match_ind]
    if not isinstance(s_head, Ind) or s_head.name != match_ind:
        raise MiniCicError(f"match scrutinee has type {scrut_ty}, expected {match_ind!r}")
    if len(term.branches) != len(ind_decl.ctors):
        raise MiniCicError(f"match on {match_ind!r} expected {len(ind_decl.ctors)} branches")

    params = s_args[: ind_decl.param_count]
    indices = s_args[ind_decl.param_count :]
    arity_binders, ind_sort = _decompose_arity(env, ind_decl.arity)
    index_binders = arity_binders[ind_decl.param_count :]

    if term.motive_is_return_type:
        # Reconstruct the domain with the actual parameters for both named and anonymous scrutinees.
        if not isinstance(term.motive, Lam):
            raise MiniCicError("internal match return-type wrapper must be Lam")
        ret_body = term.motive.body
        ret_body_under_indices = shift(len(index_binders), 1, ret_body)
        scrut_dom = _rebuild_app(
            Ind(match_ind),
            [
                *[shift(len(index_binders), 0, p) for p in params],
                *[Rel(len(index_binders) - 1 - k) for k in range(len(index_binders))],
            ],
        )
        motive: Term = Lam("_", scrut_dom, ret_body_under_indices)
        # Instantiate index binders with concrete params in reversed telescope
        inst_idx_doms: list[tuple[str, Term]] = []
        for idx_pos, (b_name, b_dom) in enumerate(index_binders):
            inst_dom = b_dom
            # Substitute parameters into index binder domain
            for p_pos, p_val in enumerate(params):
                inst_dom = subst(idx_pos + (ind_decl.param_count - 1 - p_pos), shift(idx_pos, 0, p_val), inst_dom)
            inst_idx_doms.append((b_name, inst_dom))
        for b_name, inst_dom in reversed(inst_idx_doms):
            motive = Lam(b_name, inst_dom, motive)
    else:
        motive = term.motive

    res_ty = _rebuild_app(motive, [*indices, term.scrut])
    res_sort = check_sort(env, ctx, res_ty)

    # Prop elimination guard: disallow large elimination of informative or multi-ctor Prop into Type
    if isinstance(ind_sort, PropSort) and isinstance(res_sort, TypeSort):
        if len(ind_decl.ctors) > 1:
            raise MiniCicError(
                f"large elimination of multi-constructor Prop inductive {term.ind!r} into {res_sort} is forbidden"
            )
        if len(ind_decl.ctors) == 1:
            c_params, c_args, _ = _peel_ctor_args(env, ind_decl.ctors[0].ty, ind_decl.param_count)
            arg_ctx = ctx
            for p_val in params:
                _ = p_val
            c_ctx_list: list[Term] = list(reversed([d for _, d in c_params]))
            for _, arg_dom in c_args:
                arg_s = check_sort(env, tuple(c_ctx_list), arg_dom)
                if not isinstance(arg_s, PropSort):
                    raise MiniCicError(
                        f"large elimination of informative Prop inductive {term.ind!r} into {res_sort} is forbidden"
                    )
                c_ctx_list.insert(0, arg_dom)
            _ = arg_ctx

    for ctor, branch in zip(ind_decl.ctors, term.branches, strict=True):
        if branch.arity != ctor.arg_count:
            raise MiniCicError(
                f"branch arity {branch.arity} does not match constructor {ctor.name!r} arity {ctor.arg_count}"
            )
        c_ty = ctor.ty
        for p in params:
            c_ty = whnf(env, c_ty)
            if not isinstance(c_ty, Prod):
                raise MiniCicError(f"constructor {ctor.name!r} arity mismatch on params")
            c_ty = subst(0, p, c_ty.body)

        b_ctx = ctx
        shifted_params = list(params)
        for _ in range(branch.arity):
            c_ty = whnf(env, c_ty)
            if not isinstance(c_ty, Prod):
                raise MiniCicError(f"branch arity mismatch for constructor {ctor.name!r}")
            b_ctx = (c_ty.dom, *b_ctx)
            shifted_params = [shift(1, 0, sp) for sp in shifted_params]
            c_ty = c_ty.body

        c_ret_head, c_ret_args = _decompose_app(whnf(env, c_ty))
        _ = c_ret_head
        ctor_indices = c_ret_args[ind_decl.param_count :]
        ctor_val = _rebuild_app(
            Ctor(match_ind, env.ctor_to_ind[ctor.name][1]),
            [*shifted_params, *[Rel(branch.arity - 1 - k) for k in range(branch.arity)]],
        )
        motive_shifted = shift(branch.arity, 0, motive)
        expected_b_ty = _rebuild_app(motive_shifted, [*ctor_indices, ctor_val])
        check(env, b_ctx, branch.body, expected_b_ty)

    return res_ty


def check(env: MiniCicEnv, ctx: tuple[Term, ...], term: Term, expected: Term) -> None:
    actual = infer(env, ctx, term)
    if not convertible(env, actual, expected):
        raise MiniCicError(f"type mismatch: inferred {actual}, expected {expected}")


# ================================================================= #
# Clean Minimal-CIC Surface Parser (Recursive Descent)              #
# ================================================================= #

_IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_']*"
_TOKEN_RE = re.compile(rf"\s*(->|:=|\|:|=>|[():.|,{{}};]|{_IDENTIFIER}(?:\.{_IDENTIFIER})*|[0-9]+)")


def _tokenize(source: str) -> list[str]:
    clean = source.strip()
    tokens: list[str] = []
    pos = 0
    while pos < len(clean):
        m = _TOKEN_RE.match(clean, pos)
        if m is None:
            raise UnsupportedError(f"unexpected character in minimal-CIC source at {pos}: {clean[pos : pos + 16]!r}")
        tokens.append(m[1])
        pos = m.end()
    return tokens


@contextmanager
def _workers(jobs: int) -> Generator[ProcessPoolExecutor | None]:
    if not 1 <= jobs <= MAX_CHECK_JOBS:
        raise ValueError(f"expected between 1 and {MAX_CHECK_JOBS} checker jobs")
    if jobs == 1:
        yield None
        return
    try:
        with ProcessPoolExecutor(jobs, mp_context=multiprocessing.get_context("spawn")) as pool:
            try:
                yield pool
            except (MiniCicError, RecursionError, CancelledError, TimeoutError, ShadowError):
                # Never wait on a later speculative body after an earlier failure.
                pool.terminate_workers()
                raise
    except (BrokenExecutor, CancelledError, OSError) as exc:
        raise ExhaustedError(f"definition worker unavailable: {exc}") from exc


@dataclass(frozen=True)
class _BodyResult:
    decl: DefDecl
    memo_hits: int
    arithmetic_hits: int
    work: MiniCicWork
    error: MiniCicError | RecursionError | None = None


def _check_bundle(
    group: int, prefix: MiniCicEnv, declarations: tuple[DefDecl, ...],
) -> tuple[int, list[_BodyResult]]:
    """Deserialize one checked prefix per task. Never publish a sibling to another body."""
    results: list[_BodyResult] = []
    for decl in declarations:
        env = prefix._copy_prefix()
        try:
            env._check_definition(decl)
        except (MiniCicError, RecursionError) as exc:
            results.append(_BodyResult(decl, env.memo_hits, env.arithmetic_hits, env.work, exc))
            break
        results.append(_BodyResult(decl, env.memo_hits, env.arithmetic_hits, env.work))
    return group, results


def parse_and_check_gallina(
    source: str, *, jobs: int = 1, reference: bool = False, shadow: bool = False,
    memo_limit: int = MAX_MEMO_ENTRIES,
) -> MiniCicVerdict:
    """Independently check a minimal-CIC Gallina module with `minicic_checker`."""
    env = MiniCicEnv(reference=reference, shadow=shadow, memo_limit=memo_limit)
    try:
        with _workers(jobs) as pool:
            _GallinaKernelModuleParser(source, env, pool=pool, jobs=jobs).parse_module()
        return MiniCicVerdict(
            status="accepted",
            checked_declarations=tuple(f"{kind}:{name.rsplit('.', 1)[-1]}"
                                       for kind, name in (row.split(":", 1) for row in env.order)),
            assumptions=(),
            digest_sha256=hashlib.sha256(source.encode("utf-8")).hexdigest(),
            memo_hits=env.memo_hits, arithmetic_hits=env.arithmetic_hits, parallel_bodies=env.parallel_bodies,
            parallel_prefixes=env.parallel_prefixes, work=env.work,
        )
    except (MiniCicError, RecursionError) as exc:
        return MiniCicVerdict.failure(exc, env)


def package_digest(order: Sequence[str], source_sha256: Mapping[str, str]) -> str:
    """Bind each unit name and exact byte digest in dependency order."""
    digest = hashlib.sha256()
    for unit in order:
        digest.update(unit.encode("ascii") + b"\0" + bytes.fromhex(source_sha256[unit]))
    return digest.hexdigest()


def check_gallina_package(
    root: str, units: Mapping[str, bytes], *, jobs: int = 1, reference: bool = False, shadow: bool = False,
    memo_limit: int = MAX_MEMO_ENTRIES, folds: list[ArithmeticFold] | None = None,
) -> MiniCicVerdict:
    """Check a closed package of named Gallina compilation units, without Rocq."""
    if folds is not None and (jobs != 1 or reference or shadow or folds):
        raise ValueError("fold capture requires an empty log and optimized serial checking")
    env = MiniCicEnv(reference=reference, shadow=shadow, memo_limit=memo_limit)
    env.folds = folds
    units = dict(units)
    if any(re.fullmatch(_IDENTIFIER, unit) is None for unit in units):
        return MiniCicVerdict("rejected", (), (), "", "Gallina unit names must be unqualified identifiers")

    checked: dict[str, None] = {}
    active: set[str] = set()

    def visit(unit: str) -> None:
        if unit in checked:
            return
        if unit in active:
            raise MiniCicError(f"cyclic Gallina dependency on {unit!r}")
        if unit not in units:
            raise MiniCicError(f"missing Gallina unit {unit!r}")
        active.add(unit)
        try:
            parser = _GallinaKernelModuleParser(units[unit].decode("utf-8"), env, unit=unit, pool=pool, jobs=jobs)
            for dependency in parser.parse_requires():
                visit(dependency)
            parser.parse_module()
        except MiniCicError as exc:
            raise type(exc)(f"{unit}: {exc}") from exc
        except UnicodeDecodeError as exc:
            raise MiniCicError(f"{unit}: {exc}") from exc
        active.remove(unit)
        checked[unit] = None

    try:
        with _workers(jobs) as pool:
            visit(root)
    except (MiniCicError, RecursionError) as exc:
        return MiniCicVerdict.failure(exc, env)
    if unused := units.keys() - checked.keys():
        return MiniCicVerdict.failure(MiniCicError(f"unreachable Gallina units: {', '.join(sorted(unused))}"), env)

    order = tuple(checked)
    digest = package_digest(order, {unit: hashlib.sha256(units[unit]).hexdigest() for unit in order})
    return MiniCicVerdict("accepted", tuple(env.order), (), digest, checked_units=order, work=env.work,
                          memo_hits=env.memo_hits, arithmetic_hits=env.arithmetic_hits,
                          parallel_bodies=env.parallel_bodies, parallel_prefixes=env.parallel_prefixes)


class _GallinaKernelModuleParser:
    """Clean recursive-descent parser for minimal-CIC Gallina declarations."""

    def __init__(
        self, source: str, env: MiniCicEnv, *, unit: str = "", pool: ProcessPoolExecutor | None = None,
        jobs: int = MAX_CHECK_JOBS,
    ) -> None:
        self.tokens = _tokenize(_profile_source(source))
        self.pos = 0
        self.env = env
        self.temp_ind: str | None = None
        self.unit = unit
        self.scope = [unit] if unit else []
        self.modules: set[str] = set()
        self.required: set[str] = set()
        self.imported: list[str] = []
        self.pool = pool
        self.jobs = jobs
        self.pending: dict[str, DefDecl] = {}

    def _define(self, decl: DefDecl) -> None:
        if self.pool is None:
            self.env.add_definition(decl)
            return
        self.pending[decl.name] = decl
        if len(self.pending) == MAX_CHECK_JOBS:
            self._settle()

    def _settle(self) -> None:
        """Check independent declarations against one prefix, joining in source order."""
        if not self.pending:
            return
        batch, self.pending = self.pending, {}
        if self.pool is None or len(batch) == 1:
            for decl in batch.values():
                self.env.add_definition(decl)
            return
        # Keep contiguous ranges so a worker can stop at its first refusal.
        # Only the parent owns this group number. It never enters a receipt.
        requested = tuple(batch.values())
        width = min(len(requested), self.jobs)
        bounds = (i * len(requested) // width for i in range(width + 1))
        bundles = tuple(requested[lo:hi] for lo, hi in pairwise(bounds))
        group = next(_GROUP_IDS)
        # Serialization runs asynchronously as the parent charges completed work.
        prefix = self.env._copy_prefix()
        self.env.parallel_prefixes += width
        received = 0
        for token, results in self.pool.map(_check_bundle, repeat(group), repeat(prefix), bundles, timeout=180):
            if token != group or received == width:
                raise ExhaustedError("stale or extra definition worker result")
            expected = bundles[received]
            for i, result in enumerate(results):
                if i >= len(expected) or result.decl != expected[i]:
                    raise ExhaustedError("mismatched definition worker result")
                self.env.parallel_bodies += 1
                self.env.memo_hits += result.memo_hits
                self.env.arithmetic_hits += result.arithmetic_hits
                self.env.work.include(result.work)
                if result.error is not None:
                    raise result.error
            if len(results) != len(expected):
                raise ExhaustedError("incomplete definition worker result")
            received += 1
        if received != width:
            raise ExhaustedError("incomplete or mismatched definition worker results")
        for decl in requested:
            self.env._publish(decl)

    def _defined(self, name: str) -> bool:
        if name in self.pending:
            self._settle()
        return self.env.contains(name)

    def peek(self, offset: int = 0) -> str | None:
        idx = self.pos + offset
        return self.tokens[idx] if 0 <= idx < len(self.tokens) else None

    def next(self) -> str:
        if self.pos >= len(self.tokens):
            raise MiniCicError("unexpected end of Gallina module")
        tok = self.tokens[self.pos]
        self.pos += 1
        return tok

    def expect(self, expected: str) -> None:
        got = self.next()
        if got != expected:
            raise MiniCicError(f"expected {expected!r}, got {got!r}")

    def identifier(self) -> str:
        name = self.next()
        if re.fullmatch(_IDENTIFIER, name) is None:
            raise MiniCicError(f"expected unqualified identifier, got {name!r}")
        return name

    def parse_requires(self) -> tuple[str, ...]:
        dependencies: list[str] = []
        while self.peek() == "Require":
            self.next()
            imported = self.peek() == "Import"
            if imported:
                self.next()
            while True:
                name = self.identifier()
                if name in self.required:
                    raise MiniCicError(f"duplicate Gallina dependency {name!r}")
                dependencies.append(name)
                self.required.add(name)
                if imported:
                    self.imported.append(name)
                if self.peek() == ".":
                    self.next()
                    break
        return tuple(dependencies)

    def parse_module(self) -> None:
        try:
            self._parse_scope("")
        finally:
            # An earlier body failure takes precedence over a later parse error.
            self._settle()

    def _parse_scope(self, closing: str) -> None:
        while (head := self.peek()) is not None and head != "End":
            if head == "Module":
                self.next()
                name = self.identifier()
                self.expect(".")
                full_name = self._declaration_name(name)
                self.modules.add(full_name)
                self.scope.append(name)
                self._parse_scope(name)
                self.scope.pop()
                continue
            if head == "Inductive":
                self._settle()
                self._parse_inductive()
                continue
            if head == "Definition":
                self._parse_definition()
                continue
            if head == "Fixpoint":
                self._parse_fixpoint()
                continue
            if head in ("Lemma", "Theorem"):
                self._parse_theorem()
                continue
            raise UnsupportedError(f"unsupported top-level declaration {head!r}")
        if closing:
            self.expect("End")
            self.expect(closing)
            self.expect(".")
        elif self.peek() is not None:
            raise MiniCicError("End has no matching Module")

    def _declaration_name(self, name: str) -> str:
        full_name = ".".join((*self.scope, name))
        if full_name in self.modules or self._defined(full_name):
            raise MiniCicError(f"duplicate declaration {full_name!r}")
        return full_name

    def _global_name(self, symbol: str) -> str:
        for depth in range(len(self.scope), int(bool(self.unit)) - 1, -1):
            name = ".".join((*self.scope[:depth], symbol))
            if name == self.temp_ind or self._defined(name):
                return name
        qualifier = symbol.partition(".")[0]
        if (qualifier in self.required or qualifier == self.unit) and self._defined(symbol):
            return symbol
        for unit in reversed(self.imported):
            name = f"{unit}.{symbol}"
            if self._defined(name):
                return name
        raise MiniCicError(f"unbound identifier {symbol!r}")

    def _lookup(self, sym: str, names: list[str]) -> Term:
        for idx, name in enumerate(names):
            if name == sym:
                return Rel(idx)
        sym = self._global_name(sym)
        if self.temp_ind == sym or sym in self.env.inductives:
            return Ind(sym)
        if sym in self.env.ctor_to_ind:
            ind_n, c_idx = self.env.ctor_to_ind[sym]
            return Ctor(ind_n, c_idx)
        if sym in self.env.defs:
            return Const(sym)
        raise MiniCicError(f"unbound identifier {sym!r}")

    def _parse_binder_groups(self, names: list[str], stop_tokens: tuple[str, ...]) -> tuple[list[tuple[str, Term]], list[str]]:
        binders: list[tuple[str, Term]] = []
        cur: list[str] = list(names)
        while self.peek() not in (*stop_tokens, None):
            if self.peek() == "(":
                self.next()
                ids: list[str] = []
                while self.peek() not in (":", None):
                    ids.append(self.next())
                self.expect(":")
                dom = self._parse_term(cur)
                self.expect(")")
                for idx, gid in enumerate(ids):
                    shifted = shift(idx, 0, dom) if idx > 0 else dom
                    binders.append((gid, shifted))
                    cur.insert(0, gid)
            else:
                gid = self.next()
                binders.append((gid, TypeSort(0)))
                cur.insert(0, gid)
        return binders, cur

    def _parse_term(self, names: list[str]) -> Term:
        tok = self.peek()
        if tok == "forall":
            self.next()
            binders, cur = self._parse_binder_groups(names, (",",))
            self.expect(",")
            body = self._parse_term(cur)
            res: Term = body
            for b_name, dom in reversed(binders):
                res = Prod(b_name, dom, res)
            return res
        if tok == "fun":
            self.next()
            binders, cur = self._parse_binder_groups(names, ("=>",))
            self.expect("=>")
            body = self._parse_term(cur)
            res = body
            for b_name, dom in reversed(binders):
                res = Lam(b_name, dom, res)
            return res
        if tok == "let":
            self.next()
            name = self.next()
            self.expect(":")
            ty = self._parse_term(names)
            self.expect(":=")
            val = self._parse_term(names)
            self.expect("in")
            body = self._parse_term([name, *names])
            return LetIn(name, val, ty, body)
        if tok == "match":
            return self._parse_match(names)

        lhs = self._parse_app(names)
        if self.peek() == "->":
            self.next()
            rhs = self._parse_term(["_", *names])
            return Prod("_", lhs, rhs)
        return lhs

    def _parse_match(self, names: list[str]) -> Match:
        self.expect("match")
        scrut = self._parse_term(names)
        as_var = "_"
        if self.peek() == "as":
            self.next()
            as_var = self.identifier()
        self.expect("return")
        motive_raw = self._parse_term([as_var, *names])
        self.expect("with")
        if self.peek() == "|":
            self.next()
        ind_name: str | None = None
        branches_by_idx: dict[int, MatchBranch] = {}
        while self.peek() not in ("end", None):
            ctor_name = self._global_name(self.next())
            if ctor_name not in self.env.ctor_to_ind:
                raise MiniCicError(f"unknown constructor in match: {ctor_name!r}")
            c_ind, c_idx = self.env.ctor_to_ind[ctor_name]
            if ind_name is None:
                ind_name = c_ind
            elif ind_name != c_ind:
                raise MiniCicError(f"mixed inductive constructors in match: {ind_name!r} vs {c_ind!r}")
            if c_idx in branches_by_idx:
                raise MiniCicError(f"duplicate match branch for constructor {ctor_name!r}")
            pat_vars: list[str] = []
            while self.peek() not in ("=>", None):
                name = self.identifier()
                if name != "_":
                    if name in pat_vars:
                        raise MiniCicError(f"duplicate pattern variable {name!r}")
                    try:
                        resolved = self._global_name(name)
                    except MiniCicError:
                        resolved = None
                    if resolved in self.env.ctor_to_ind:
                        raise UnsupportedError(f"nested constructor pattern {name!r} is unsupported")
                pat_vars.append(name)
            self.expect("=>")
            param_count = self.env.inductives[c_ind].param_count
            expected_arity = self.env.inductives[c_ind].ctors[c_idx].arg_count
            if len(pat_vars) == param_count + expected_arity and param_count > 0:
                # Rocq permits wildcard parameters, e.g. mkpair _ _ a b or myinl _.
                if any(name != "_" for name in pat_vars[:param_count]):
                    raise MiniCicError("constructor parameters must be wildcards")
                pat_vars = pat_vars[param_count:]
            elif len(pat_vars) != expected_arity:
                raise MiniCicError(
                    f"constructor {ctor_name!r} expects {expected_arity} pattern variable(s), got {len(pat_vars)}"
                )
            branch_names = list(reversed(pat_vars)) + list(names)
            body = self._parse_term(branch_names)
            branches_by_idx[c_idx] = MatchBranch(arity=len(pat_vars), body=body)
            if self.peek() == "|":
                self.next()
        self.expect("end")
        if ind_name is None:
            # Empty match (e.g., on `False`/`mybot`): empty match resolves against
            # the zero-constructor inductive during type inference.
            ind_name = ""
        if ind_name:
            ind_decl = self.env.inductives[ind_name]
            if len(branches_by_idx) != len(ind_decl.ctors):
                missing = [c.name for i, c in enumerate(ind_decl.ctors) if i not in branches_by_idx]
                raise MiniCicError(f"non-exhaustive match on {ind_name!r}; missing: {missing}")
            ordered_branches = tuple(branches_by_idx[i] for i in range(len(ind_decl.ctors)))
            motive = Lam(as_var, Ind(ind_name), motive_raw)
        else:
            ordered_branches = ()
            motive = Lam(as_var, PropSort(), motive_raw)
        return Match(
            ind_name,
            scrut,
            motive,
            ordered_branches,
            motive_is_return_type=True,
        )

    def _parse_app(self, names: list[str]) -> Term:
        cur = self._parse_atom(names)
        stop = (None, "->", ")", ",", ".", "|", ":=", "end", "with", "return", "as", "in", "=>")
        while self.peek() not in stop:
            arg = self._parse_atom(names)
            cur = App(cur, arg)
        return cur

    def _parse_atom(self, names: list[str]) -> Term:
        tok = self.next()
        if tok == "(":
            inner = self._parse_term(names)
            self.expect(")")
            return inner
        if tok == "Prop":
            return PropSort()
        if tok == "Type0":
            return TypeSort(0)
        if tok == "Type1":
            return TypeSort(1)
        if tok == "Type2":
            return TypeSort(2)
        if tok == "Type":
            if self.peek() in ("0", "1", "2"):
                lvl = int(self.next())
                return TypeSort(lvl)
            return TypeSort(0)
        return self._lookup(tok, names)

    def _parse_inductive(self) -> None:
        self.expect("Inductive")
        name = self._declaration_name(self.identifier())
        params, cur = self._parse_binder_groups([], (":", ":="))
        self.expect(":")
        arity_body = self._parse_term(cur)
        full_arity: Term = arity_body
        for b_name, dom in reversed(params):
            full_arity = Prod(b_name, dom, full_arity)
        self.expect(":=")
        self.temp_ind = name
        if self.peek() == "|":
            self.next()
        ctors: list[CtorDecl] = []
        while self.peek() not in (".", None):
            c_name = self._declaration_name(self.identifier())
            c_binders, c_cur = self._parse_binder_groups(cur, (":",))
            self.expect(":")
            c_ty_body = self._parse_term(c_cur)
            full_c_ty: Term = c_ty_body
            for b_name, dom in reversed(c_binders):
                full_c_ty = Prod(b_name, dom, full_c_ty)
            for b_name, dom in reversed(params):
                full_c_ty = Prod(b_name, dom, full_c_ty)
            # Count non-parameter Prod binders, including named binders and arrows.
            total_prods = 0
            probe = full_c_ty
            while isinstance(probe, Prod):
                total_prods += 1
                probe = probe.body
            ctors.append(CtorDecl(c_name, full_c_ty, max(0, total_prods - len(params))))
            if self.peek() == "|":
                self.next()
        self.expect(".")
        self.temp_ind = None
        self.env.add_inductive(InductiveDecl(name, len(params), full_arity, tuple(ctors)))

    def _parse_definition(self) -> None:
        self.expect("Definition")
        name = self._declaration_name(self.identifier())
        binders, cur = self._parse_binder_groups([], (":", ":="))
        self.expect(":")
        ret_ty = self._parse_term(cur)
        self.expect(":=")
        body = self._parse_term(cur)
        self.expect(".")
        full_ty: Term = ret_ty
        full_body: Term = body
        for b_name, dom in reversed(binders):
            full_ty = Prod(b_name, dom, full_ty)
            full_body = Lam(b_name, dom, full_body)
        self._define(DefDecl(name, full_ty, full_body))

    def _parse_fixpoint(self) -> None:
        self.expect("Fixpoint")
        local_name = self.identifier()
        name = self._declaration_name(local_name)
        binders, cur = self._parse_binder_groups([], (":", "{"))
        rec_arg = 0
        if self.peek() == "{":
            self.next()
            self.expect("struct")
            target_var = self.next()
            self.expect("}")
            for i, (b_name, _) in enumerate(binders):
                if b_name == target_var:
                    rec_arg = i
                    break
            else:
                raise MiniCicError(f"unknown structural argument {target_var!r}")
        self.expect(":")
        ret_ty = self._parse_term(cur)
        self.expect(":=")
        # Fix binders precede name in de Bruijn order, so use cur + [name].
        fix_names = [*cur, local_name]
        body = self._parse_term(fix_names)
        self.expect(".")
        full_ty: Term = ret_ty
        lam_body: Term = body
        for b_name, dom in reversed(binders):
            full_ty = Prod(b_name, dom, full_ty)
            # Earlier arguments remain nearer than the recursive definition.
            lam_body = Lam(b_name, dom, lam_body)
        fix_term = Fix(name, rec_arg, full_ty, lam_body)
        self._define(DefDecl(name, full_ty, fix_term))

    def _parse_theorem(self) -> None:
        self.next()  # Lemma or Theorem
        name = self._declaration_name(self.identifier())
        self.expect(":")
        stmt_ty = self._parse_term([])
        self.expect(".")
        self.expect("Proof")
        self.expect(".")
        if self.peek() != "exact":
            raise UnsupportedError("minimal-CIC proofs require exact")
        self.expect("exact")
        proof_term = self._parse_term([])
        self.expect(".")
        self.expect("Qed")
        self.expect(".")
        self._define(DefDecl(name, stmt_ty, proof_term, opaque=True))
