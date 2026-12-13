# SPDX-License-Identifier: Apache-2.0
"""Typed core IR nodes, substitution, demand analysis, and Rocq serialization."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, field, replace
from typing import cast

from toolchain import graded_inference as gi
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import Node
from toolchain.graded_domains import (
    CustomDomainSpec,
    GAdd,
    GExpr,
    GHole,
    GJoin,
    GLit,
    GMul,
    GradeDomain,
    GVar,
    _domain_spec,
    _eval_gexpr,
    _gexpr_add,
    _gexpr_join,
    _gexpr_mul,
    _gexpr_subst,
    _gone,
    _gzero,
    _is_gzero,
    _rocq_grade_sort_value,
)

# ---------------------------------------------------------------------------
# Section 3: Typed Python Core IR (Projecting 1-to-1 to GradedCore)
# ---------------------------------------------------------------------------


class IRIdx:
    """Natural index expression in the typed core IR."""


@dataclass(frozen=True)
class IRIdxVar(IRIdx):
    uid: int


@dataclass(frozen=True)
class IRIdxLit(IRIdx):
    value: int


@dataclass(frozen=True)
class IRIdxAdd(IRIdx):
    lhs: IRIdx
    rhs: IRIdx


@dataclass(frozen=True)
class IRIdxProm(IRIdx):
    grade: GExpr
    inner: IRIdx


@dataclass(frozen=True)
class IRIdxUnbox(IRIdx):
    uid: int


@dataclass(frozen=True)
class IRIdxFst(IRIdx):
    uid: int


@dataclass(frozen=True)
class IRIdxSnd(IRIdx):
    uid: int


@dataclass(frozen=True)
class IRIdxCase(IRIdx):
    uid: int
    left_uid: int
    right_uid: int
    left: IRIdx
    right: IRIdx


class IRTy:
    """Graded dependent type expression in the typed core IR."""


@dataclass(frozen=True)
class IRNat(IRTy):
    pass


@dataclass(frozen=True)
class IRBool(IRTy):
    pass


@dataclass(frozen=True)
class IRVec(IRTy):
    elem: IRTy
    length: IRIdx


@dataclass(frozen=True)
class IRUniv(IRTy):
    level: int = 0


@dataclass(frozen=True)
class IRTVar(IRTy):
    uid: int


@dataclass(frozen=True)
class IRTProm(IRTy):
    grade: GExpr
    inner: IRTy


@dataclass(frozen=True)
class IRTUnbox(IRTy):
    uid: int


@dataclass(frozen=True)
class IRPi(IRTy):
    uid: int
    s: GExpr
    r: GExpr | None
    dom: IRTy
    cod: IRTy
    label: str | None = field(default=None, compare=False)


@dataclass(frozen=True)
class IRSigma(IRTy):
    uid: int
    r: GExpr
    fst_ty: IRTy
    snd_ty: IRTy
    nominal_name: str | None = None


@dataclass(frozen=True)
class IRBox(IRTy):
    grade: GExpr
    inner: IRTy


@dataclass(frozen=True)
class IRSum(IRTy):
    lhs: IRTy
    rhs: IRTy
    nominal_name: str | None = None


@dataclass(frozen=True)
class IRRecord(IRTy):
    rec_id: int
    fields: tuple[tuple[int, GExpr, IRTy], ...]
    nominal_name: str | None = None


@dataclass(frozen=True)
class IRInd(IRTy):
    ind_id: int
    indices: tuple[IRIdx, ...]
    nominal_name: str | None = None


class IRTerm:
    """Graded dependent term expression in the typed core IR."""


@dataclass(frozen=True)
class IRVar(IRTerm):
    uid: int


@dataclass(frozen=True)
class IRNatVal(IRTerm):
    idx: IRIdx


@dataclass(frozen=True)
class IRBoolVal(IRTerm):
    value: bool


@dataclass(frozen=True)
class IRTypeVal(IRTerm):
    ty: IRTy


@dataclass(frozen=True)
class IRLam(IRTerm):
    uid: int
    name: str
    span: tuple[int, ...]
    s: GExpr
    r: GExpr | None
    dom: IRTy
    body: IRTerm
    explicit_r: bool = False


@dataclass(frozen=True)
class IRApp(IRTerm):
    fn: IRTerm
    arg: IRTerm


@dataclass(frozen=True)
class IRLet(IRTerm):
    uid: int
    name: str
    span: tuple[int, ...]
    s: GExpr
    r: GExpr | None
    ann: IRTy
    rhs: IRTerm
    body: IRTerm
    explicit_r: bool = False


@dataclass(frozen=True)
class IRPair(IRTerm):
    uid: int
    r: GExpr
    fst_ty: IRTy
    snd_ty: IRTy
    fst_val: IRTerm
    snd_val: IRTerm
    nominal_name: str | None = None


@dataclass(frozen=True)
class IRLetPair(IRTerm):
    x_uid: int
    y_uid: int
    x_name: str
    y_name: str
    x_span: tuple[int, ...]
    y_span: tuple[int, ...]
    s: GExpr
    kappa: GExpr
    motive_uid: int
    motive: IRTy
    pair: IRTerm
    body: IRTerm


@dataclass(frozen=True)
class IRPromote(IRTerm):
    grade: GExpr
    val: IRTerm


@dataclass(frozen=True)
class IRLetBox(IRTerm):
    x_uid: int
    x_name: str
    x_span: tuple[int, ...]
    kappa: GExpr
    motive_uid: int
    motive: IRTy
    box_term: IRTerm
    body: IRTerm


@dataclass(frozen=True)
class IRInl(IRTerm):
    rhs_ty: IRTy
    val: IRTerm
    nominal_name: str | None = None


@dataclass(frozen=True)
class IRInr(IRTerm):
    lhs_ty: IRTy
    val: IRTerm
    nominal_name: str | None = None


@dataclass(frozen=True)
class IRMatchSum(IRTerm):
    x_uid: int
    y_uid: int
    x_name: str
    y_name: str
    x_span: tuple[int, ...]
    y_span: tuple[int, ...]
    s: GExpr
    kappa: GExpr
    motive_uid: int
    motive: IRTy
    scrut: IRTerm
    lbranch: IRTerm
    rbranch: IRTerm
    span: tuple[int, ...]


@dataclass(frozen=True)
class IRIf(IRTerm):
    cond: IRTerm
    then_br: IRTerm
    else_br: IRTerm


@dataclass(frozen=True)
class IRRecordMk(IRTerm):
    rec_id: int
    fields: tuple[tuple[int, GExpr, IRTy, IRTerm], ...]
    nominal_name: str | None = None


@dataclass(frozen=True)
class IRMatchRecord(IRTerm):
    rec_id: int
    s: GExpr
    motive_uid: int
    motive: IRTy
    scrut: IRTerm
    binders: tuple[tuple[int, str, tuple[int, ...]], ...]
    body: IRTerm


@dataclass(frozen=True)
class IRSubgrade(IRTerm):
    target: IRTy
    body: IRTerm


@dataclass(frozen=True)
class IRFix(IRTerm):
    n_uid: int
    rec_uid: int
    n_name: str
    rec_name: str
    n_span: tuple[int, ...]
    rec_span: tuple[int, ...]
    s_rec: GExpr
    motive_uid: int
    motive: IRTy
    scrut: IRTerm
    base: IRTerm
    step: IRTerm


def _term_as_idx(term: IRTerm) -> IRIdx | None:
    if isinstance(term, IRNatVal):
        return term.idx
    if isinstance(term, IRVar):
        return IRIdxVar(term.uid)
    return None


def _db_idx(env_uids: list[int], uid: int) -> int:
    # env_uids stores binders innermost-first (index 0 = innermost).
    try:
        return env_uids.index(uid)
    except ValueError as err:
        raise ValueError(f"internal IR scoping error: binder uid {uid} not in scope {env_uids}") from err


def _subst_gexpr_idx(
    idx: IRIdx,
    mapping: Mapping[str, GExpr],
    *,
    var_mapping: Mapping[str, GExpr] | None = None,
) -> IRIdx:
    if isinstance(idx, (IRIdxVar, IRIdxLit, IRIdxUnbox, IRIdxFst, IRIdxSnd)):
        return idx
    if isinstance(idx, IRIdxAdd):
        return IRIdxAdd(
            _subst_gexpr_idx(idx.lhs, mapping, var_mapping=var_mapping),
            _subst_gexpr_idx(idx.rhs, mapping, var_mapping=var_mapping),
        )
    if isinstance(idx, IRIdxProm):
        return IRIdxProm(
            _gexpr_subst(idx.grade, mapping, var_mapping=var_mapping),
            _subst_gexpr_idx(idx.inner, mapping, var_mapping=var_mapping),
        )
    if isinstance(idx, IRIdxCase):
        return IRIdxCase(
            idx.uid,
            idx.left_uid,
            idx.right_uid,
            _subst_gexpr_idx(idx.left, mapping, var_mapping=var_mapping),
            _subst_gexpr_idx(idx.right, mapping, var_mapping=var_mapping),
        )
    return idx


def _subst_gexpr_ty(
    ty: IRTy,
    mapping: Mapping[str, GExpr],
    *,
    var_mapping: Mapping[str, GExpr] | None = None,
) -> IRTy:
    if isinstance(ty, (IRNat, IRBool, IRUniv, IRTVar, IRTUnbox)):
        return ty
    if isinstance(ty, IRVec):
        return IRVec(
            _subst_gexpr_ty(ty.elem, mapping, var_mapping=var_mapping),
            _subst_gexpr_idx(ty.length, mapping, var_mapping=var_mapping),
        )
    if isinstance(ty, IRTProm):
        return IRTProm(
            _gexpr_subst(ty.grade, mapping, var_mapping=var_mapping),
            _subst_gexpr_ty(ty.inner, mapping, var_mapping=var_mapping),
        )
    if isinstance(ty, IRPi):
        return replace(
            ty,
            s=_gexpr_subst(ty.s, mapping, var_mapping=var_mapping),
            r=None if ty.r is None else _gexpr_subst(ty.r, mapping, var_mapping=var_mapping),
            dom=_subst_gexpr_ty(ty.dom, mapping, var_mapping=var_mapping),
            cod=_subst_gexpr_ty(ty.cod, mapping, var_mapping=var_mapping),
        )
    if isinstance(ty, IRSigma):
        return IRSigma(
            ty.uid,
            _gexpr_subst(ty.r, mapping, var_mapping=var_mapping),
            _subst_gexpr_ty(ty.fst_ty, mapping, var_mapping=var_mapping),
            _subst_gexpr_ty(ty.snd_ty, mapping, var_mapping=var_mapping),
            ty.nominal_name,
        )
    if isinstance(ty, IRBox):
        return IRBox(
            _gexpr_subst(ty.grade, mapping, var_mapping=var_mapping),
            _subst_gexpr_ty(ty.inner, mapping, var_mapping=var_mapping),
        )
    if isinstance(ty, IRSum):
        return IRSum(
            _subst_gexpr_ty(ty.lhs, mapping, var_mapping=var_mapping),
            _subst_gexpr_ty(ty.rhs, mapping, var_mapping=var_mapping),
            ty.nominal_name,
        )
    if isinstance(ty, IRRecord):
        return IRRecord(
            ty.rec_id,
            tuple(
                (
                    fn,
                    _gexpr_subst(fg, mapping, var_mapping=var_mapping),
                    _subst_gexpr_ty(ft, mapping, var_mapping=var_mapping),
                )
                for fn, fg, ft in ty.fields
            ),
            ty.nominal_name,
        )
    if isinstance(ty, IRInd):
        return IRInd(
            ty.ind_id,
            tuple(_subst_gexpr_idx(i, mapping, var_mapping=var_mapping) for i in ty.indices),
            ty.nominal_name,
        )
    return ty


def _subst_gexpr_term(term: IRTerm, mapping: Mapping[str, GExpr]) -> IRTerm:
    if isinstance(term, (IRVar, IRBoolVal)):
        return term
    if isinstance(term, IRNatVal):
        return IRNatVal(_subst_gexpr_idx(term.idx, mapping))
    if isinstance(term, IRTypeVal):
        return IRTypeVal(_subst_gexpr_ty(term.ty, mapping))
    if isinstance(term, IRLam):
        return IRLam(term.uid, term.name, term.span,
                     _gexpr_subst(term.s, mapping),
                     None if term.r is None else _gexpr_subst(term.r, mapping),
                     _subst_gexpr_ty(term.dom, mapping),
                     _subst_gexpr_term(term.body, mapping),
                     term.explicit_r)
    if isinstance(term, IRApp):
        return IRApp(_subst_gexpr_term(term.fn, mapping), _subst_gexpr_term(term.arg, mapping))
    if isinstance(term, IRLet):
        return IRLet(term.uid, term.name, term.span,
                     _gexpr_subst(term.s, mapping),
                     None if term.r is None else _gexpr_subst(term.r, mapping),
                     _subst_gexpr_ty(term.ann, mapping),
                     _subst_gexpr_term(term.rhs, mapping),
                     _subst_gexpr_term(term.body, mapping),
                     term.explicit_r)
    if isinstance(term, IRPair):
        return IRPair(term.uid, _gexpr_subst(term.r, mapping),
                      _subst_gexpr_ty(term.fst_ty, mapping), _subst_gexpr_ty(term.snd_ty, mapping),
                      _subst_gexpr_term(term.fst_val, mapping), _subst_gexpr_term(term.snd_val, mapping),
                      term.nominal_name)
    if isinstance(term, IRLetPair):
        return IRLetPair(term.x_uid, term.y_uid, term.x_name, term.y_name, term.x_span, term.y_span,
                         _gexpr_subst(term.s, mapping), _gexpr_subst(term.kappa, mapping),
                         term.motive_uid, _subst_gexpr_ty(term.motive, mapping),
                         _subst_gexpr_term(term.pair, mapping), _subst_gexpr_term(term.body, mapping))
    if isinstance(term, IRPromote):
        return IRPromote(_gexpr_subst(term.grade, mapping), _subst_gexpr_term(term.val, mapping))
    if isinstance(term, IRLetBox):
        return IRLetBox(term.x_uid, term.x_name, term.x_span, _gexpr_subst(term.kappa, mapping),
                        term.motive_uid, _subst_gexpr_ty(term.motive, mapping),
                        _subst_gexpr_term(term.box_term, mapping), _subst_gexpr_term(term.body, mapping))
    if isinstance(term, IRInl):
        return IRInl(_subst_gexpr_ty(term.rhs_ty, mapping), _subst_gexpr_term(term.val, mapping), term.nominal_name)
    if isinstance(term, IRInr):
        return IRInr(_subst_gexpr_ty(term.lhs_ty, mapping), _subst_gexpr_term(term.val, mapping), term.nominal_name)
    if isinstance(term, IRMatchSum):
        return IRMatchSum(term.x_uid, term.y_uid, term.x_name, term.y_name, term.x_span, term.y_span,
                          _gexpr_subst(term.s, mapping), _gexpr_subst(term.kappa, mapping),
                          term.motive_uid, _subst_gexpr_ty(term.motive, mapping),
                          _subst_gexpr_term(term.scrut, mapping),
                          _subst_gexpr_term(term.lbranch, mapping),
                          _subst_gexpr_term(term.rbranch, mapping), term.span)
    if isinstance(term, IRIf):
        return IRIf(_subst_gexpr_term(term.cond, mapping),
                    _subst_gexpr_term(term.then_br, mapping),
                    _subst_gexpr_term(term.else_br, mapping))
    if isinstance(term, IRRecordMk):
        return IRRecordMk(
            term.rec_id,
            tuple((fn, _gexpr_subst(fg, mapping), _subst_gexpr_ty(ft, mapping), _subst_gexpr_term(fv, mapping))
                  for fn, fg, ft, fv in term.fields),
            term.nominal_name,
        )
    if isinstance(term, IRMatchRecord):
        return IRMatchRecord(term.rec_id, _gexpr_subst(term.s, mapping),
                             term.motive_uid, _subst_gexpr_ty(term.motive, mapping),
                             _subst_gexpr_term(term.scrut, mapping), term.binders,
                             _subst_gexpr_term(term.body, mapping))
    if isinstance(term, IRSubgrade):
        return IRSubgrade(_subst_gexpr_ty(term.target, mapping), _subst_gexpr_term(term.body, mapping))
    if isinstance(term, IRFix):
        return IRFix(term.n_uid, term.rec_uid, term.n_name, term.rec_name, term.n_span, term.rec_span,
                     _gexpr_subst(term.s_rec, mapping), term.motive_uid, _subst_gexpr_ty(term.motive, mapping),
                     _subst_gexpr_term(term.scrut, mapping),
                     _subst_gexpr_term(term.base, mapping),
                     _subst_gexpr_term(term.step, mapping))
    return term


def _subst_uid_idx(idx: IRIdx, target_uid: int, rep_idx: IRIdx) -> IRIdx:
    if isinstance(idx, IRIdxVar):
        return rep_idx if idx.uid == target_uid else idx
    if isinstance(idx, IRIdxLit):
        return idx
    if isinstance(idx, IRIdxAdd):
        return IRIdxAdd(_subst_uid_idx(idx.lhs, target_uid, rep_idx), _subst_uid_idx(idx.rhs, target_uid, rep_idx))
    if isinstance(idx, IRIdxProm):
        return IRIdxProm(idx.grade, _subst_uid_idx(idx.inner, target_uid, rep_idx))
    if isinstance(idx, (IRIdxUnbox, IRIdxFst, IRIdxSnd)):
        if idx.uid == target_uid and isinstance(rep_idx, IRIdxVar):
            return type(idx)(rep_idx.uid)
        return idx
    if isinstance(idx, IRIdxCase):
        scrut_uid = rep_idx.uid if idx.uid == target_uid and isinstance(rep_idx, IRIdxVar) else idx.uid
        return IRIdxCase(
            scrut_uid,
            idx.left_uid,
            idx.right_uid,
            _subst_uid_idx(idx.left, target_uid, rep_idx),
            _subst_uid_idx(idx.right, target_uid, rep_idx),
        )
    return idx


def _subst_uid_ty(ty: IRTy, target_uid: int, rep_ty: IRTy | None = None, rep_idx: IRIdx | None = None) -> IRTy:
    if isinstance(ty, (IRNat, IRBool, IRUniv)):
        return ty
    if isinstance(ty, IRVec):
        new_len = _subst_uid_idx(ty.length, target_uid, rep_idx) if rep_idx is not None else ty.length
        return IRVec(_subst_uid_ty(ty.elem, target_uid, rep_ty, rep_idx), new_len)
    if isinstance(ty, IRTVar):
        return rep_ty if (ty.uid == target_uid and rep_ty is not None) else ty
    if isinstance(ty, IRTProm):
        return IRTProm(ty.grade, _subst_uid_ty(ty.inner, target_uid, rep_ty, rep_idx))
    if isinstance(ty, IRTUnbox):
        return IRTUnbox(rep_ty.uid) if ty.uid == target_uid and isinstance(rep_ty, IRTVar) else ty
    if isinstance(ty, IRPi):
        return replace(
            ty,
            dom=_subst_uid_ty(ty.dom, target_uid, rep_ty, rep_idx),
            cod=ty.cod if ty.uid == target_uid else _subst_uid_ty(ty.cod, target_uid, rep_ty, rep_idx),
        )
    if isinstance(ty, IRSigma):
        return IRSigma(
            ty.uid,
            ty.r,
            _subst_uid_ty(ty.fst_ty, target_uid, rep_ty, rep_idx),
            ty.snd_ty if ty.uid == target_uid else _subst_uid_ty(ty.snd_ty, target_uid, rep_ty, rep_idx),
            ty.nominal_name,
        )
    if isinstance(ty, IRBox):
        return IRBox(ty.grade, _subst_uid_ty(ty.inner, target_uid, rep_ty, rep_idx))
    if isinstance(ty, IRSum):
        return IRSum(
            _subst_uid_ty(ty.lhs, target_uid, rep_ty, rep_idx),
            _subst_uid_ty(ty.rhs, target_uid, rep_ty, rep_idx),
            ty.nominal_name,
        )
    if isinstance(ty, IRRecord):
        return IRRecord(
            ty.rec_id,
            tuple((fn, fg, _subst_uid_ty(ft, target_uid, rep_ty, rep_idx)) for fn, fg, ft in ty.fields),
            ty.nominal_name,
        )
    if isinstance(ty, IRInd):
        return IRInd(
            ty.ind_id,
            tuple(_subst_uid_idx(i, target_uid, rep_idx) if rep_idx is not None else i for i in ty.indices),
            ty.nominal_name,
        )
    return ty


def _collect_symbolic_type_obligations(
    actual_ty: IRTy,
    expected_ty: IRTy,
    *,
    subgraded: bool,
    uid: int = 0,
    name: str = "",
    demand_kind: str = "type",
) -> list[tuple[GExpr, GExpr, str, int, str, bool]]:
    """Collect symbolic grade equality or subtyping obligations between two IR types."""
    out: list[tuple[GExpr, GExpr, str, int, str, bool]] = []

    def emit(lhs: GExpr, rhs: GExpr, *, exact_only: bool) -> None:
        if lhs != rhs and (lhs.has_var() or rhs.has_var()):
            out.append((lhs, rhs, name, uid, demand_kind, exact_only))

    def walk_idx(i1: IRIdx, i2: IRIdx) -> None:
        if isinstance(i1, IRIdxAdd) and isinstance(i2, IRIdxAdd):
            walk_idx(i1.lhs, i2.lhs)
            walk_idx(i1.rhs, i2.rhs)
        elif isinstance(i1, IRIdxProm) and isinstance(i2, IRIdxProm):
            emit(i1.grade, i2.grade, exact_only=True)
            walk_idx(i1.inner, i2.inner)
        elif isinstance(i1, IRIdxCase) and isinstance(i2, IRIdxCase):
            walk_idx(i1.left, i2.left)
            walk_idx(i1.right, i2.right)

    def walk_ty(t1: IRTy, t2: IRTy, *, sub: bool) -> None:
        if isinstance(t1, IRBox) and isinstance(t2, IRBox):
            if sub:
                # SubBox: CBox q A <: CBox q' B requires allows q' q (expected <= inferred).
                emit(t2.grade, t1.grade, exact_only=False)
            else:
                emit(t1.grade, t2.grade, exact_only=True)
            walk_ty(t1.inner, t2.inner, sub=sub)
        elif isinstance(t1, IRTProm) and isinstance(t2, IRTProm):
            emit(t1.grade, t2.grade, exact_only=True)
            walk_ty(t1.inner, t2.inner, sub=False)
        elif isinstance(t1, IRPi) and isinstance(t2, IRPi):
            emit(t1.s, t2.s, exact_only=not sub)
            if t1.r is not None and t2.r is not None:
                emit(t1.r, t2.r, exact_only=not sub)
            if sub:
                walk_ty(t2.dom, t1.dom, sub=True)
            else:
                walk_ty(t1.dom, t2.dom, sub=False)
            c2 = _subst_uid_ty(t2.cod, t2.uid, rep_idx=IRIdxVar(t1.uid), rep_ty=IRTVar(t1.uid)) if t1.uid != t2.uid else t2.cod
            walk_ty(t1.cod, c2, sub=sub)
        elif isinstance(t1, IRSigma) and isinstance(t2, IRSigma):
            emit(t1.r, t2.r, exact_only=not sub)
            walk_ty(t1.fst_ty, t2.fst_ty, sub=sub)
            s2 = _subst_uid_ty(t2.snd_ty, t2.uid, rep_idx=IRIdxVar(t1.uid), rep_ty=IRTVar(t1.uid)) if t1.uid != t2.uid else t2.snd_ty
            walk_ty(t1.snd_ty, s2, sub=sub)
        elif isinstance(t1, IRSum) and isinstance(t2, IRSum):
            walk_ty(t1.lhs, t2.lhs, sub=sub)
            walk_ty(t1.rhs, t2.rhs, sub=sub)
        elif isinstance(t1, IRVec) and isinstance(t2, IRVec):
            walk_ty(t1.elem, t2.elem, sub=sub)
            walk_idx(t1.length, t2.length)
        elif isinstance(t1, IRRecord) and isinstance(t2, IRRecord):
            if t1.rec_id == t2.rec_id and len(t1.fields) == len(t2.fields):
                for (fn1, fg1, ft1), (fn2, fg2, ft2) in zip(t1.fields, t2.fields, strict=True):
                    if fn1 == fn2:
                        emit(fg1, fg2, exact_only=True)
                        walk_ty(ft1, ft2, sub=False)
        elif isinstance(t1, IRInd) and isinstance(t2, IRInd) and t1.ind_id == t2.ind_id and len(t1.indices) == len(t2.indices):
            for i1, i2 in zip(t1.indices, t2.indices, strict=True):
                walk_idx(i1, i2)

    walk_ty(actual_ty, expected_ty, sub=subgraded)
    return out


@dataclass
class _IRAnalyzer:
    """Computes computation and type-use demands mirroring `GradedCore.core_infer`."""

    domain: GradeDomain | CustomDomainSpec
    gvar_env: Mapping[int, str] | None = None
    env_types: dict[int, IRTy] = field(default_factory=dict)
    infer_holes: bool = False
    constraints: list[gi.GradeConstraint] = field(default_factory=list)
    exact_branch_checks: dict[tuple[int, GExpr, GExpr, str], None] | None = None
    observe_grade: Callable[[int, GExpr, GExpr, str], None] | None = None
    observe_type: Callable[[IRTy, IRTy, bool, int, str], None] | None = None
    symbolic_sum_demands: dict[tuple[GExpr, tuple[int, ...]], None] | None = None

    def zero(self) -> GExpr:
        return _gzero(self.domain)

    def one(self) -> GExpr:
        return _gone(self.domain)

    def add(self, a: GExpr, b: GExpr) -> GExpr:
        return _gexpr_add(a, b, self.domain)

    def mul(self, a: GExpr, b: GExpr) -> GExpr:
        return _gexpr_mul(a, b, self.domain)

    def add_maps(self, a: dict[int, GExpr], b: dict[int, GExpr]) -> dict[int, GExpr]:
        out = dict(a)
        for uid, val in b.items():
            out[uid] = self.add(out[uid], val) if uid in out else val
        return out

    def scale_map(self, q: GExpr, a: dict[int, GExpr]) -> dict[int, GExpr]:
        if _is_gzero(q, self.domain):
            return {}
        return {uid: self.mul(q, val) for uid, val in a.items()}

    def require_exact_branch_agreement(self, uid: int, lhs: GExpr, rhs: GExpr, demand_kind: str) -> None:
        if self.exact_branch_checks is not None and lhs != rhs and (lhs.has_var() or rhs.has_var()):
            self.exact_branch_checks[uid, lhs, rhs, demand_kind] = None

    def branch_map(self, a: dict[int, GExpr], b: dict[int, GExpr], demand_kind: str) -> dict[int, GExpr]:
        keys = set(a) | set(b)
        out: dict[int, GExpr] = {}
        for uid in keys:
            va = a.get(uid, self.zero())
            vb = b.get(uid, self.zero())
            self.require_exact_branch_agreement(uid, va, vb, demand_kind)
            out[uid] = _gexpr_join(va, vb, self.domain)
        return out

    def idx_demand(self, idx: IRIdx) -> dict[int, GExpr]:
        if isinstance(idx, (IRIdxVar, IRIdxUnbox, IRIdxFst, IRIdxSnd)):
            return {idx.uid: self.one()}
        if isinstance(idx, IRIdxLit):
            return {}
        if isinstance(idx, IRIdxAdd):
            return self.add_maps(self.idx_demand(idx.lhs), self.idx_demand(idx.rhs))
        if isinstance(idx, IRIdxProm):
            return self.scale_map(idx.grade, self.idx_demand(idx.inner))
        if isinstance(idx, IRIdxCase):
            dl = self.idx_demand(idx.left)
            dr = self.idx_demand(idx.right)
            ul = dl.pop(idx.left_uid, self.zero())
            ur = dr.pop(idx.right_uid, self.zero())
            s = _gexpr_join(ul, ur, self.domain)
            if _is_gzero(s, self.domain):
                s = self.one()
            return self.add_maps({idx.uid: s}, self.branch_map(dl, dr, "index"))
        return {}

    def ty_demand(self, ty: IRTy) -> dict[int, GExpr]:
        if isinstance(ty, (IRNat, IRBool, IRUniv)):
            return {}
        if isinstance(ty, IRVec):
            return self.add_maps(self.ty_demand(ty.elem), self.idx_demand(ty.length))
        if isinstance(ty, (IRTVar, IRTUnbox)):
            return {ty.uid: self.one()}
        if isinstance(ty, IRTProm):
            return self.scale_map(ty.grade, self.ty_demand(ty.inner))
        if isinstance(ty, IRPi):
            da = self.ty_demand(ty.dom)
            old = self.env_types.get(ty.uid)
            self.env_types[ty.uid] = ty.dom
            db = self.ty_demand(ty.cod)
            if old is None:
                self.env_types.pop(ty.uid, None)
            else:
                self.env_types[ty.uid] = old
            db.pop(ty.uid, None)
            return self.add_maps(da, db)
        if isinstance(ty, IRSigma):
            da = self.ty_demand(ty.fst_ty)
            old = self.env_types.get(ty.uid)
            self.env_types[ty.uid] = ty.fst_ty
            db = self.ty_demand(ty.snd_ty)
            if old is None:
                self.env_types.pop(ty.uid, None)
            else:
                self.env_types[ty.uid] = old
            db.pop(ty.uid, None)
            return self.add_maps(da, db)
        if isinstance(ty, IRBox):
            return self.ty_demand(ty.inner)
        if isinstance(ty, IRSum):
            return self.add_maps(self.ty_demand(ty.lhs), self.ty_demand(ty.rhs))
        if isinstance(ty, IRRecord):
            out: dict[int, GExpr] = {}
            for _, _, ft in ty.fields:
                out = self.add_maps(out, self.ty_demand(ft))
            return out
        if isinstance(ty, IRInd):
            out = {}
            for i in ty.indices:
                out = self.add_maps(out, self.idx_demand(i))
            return out
        return {}

    def _app_ty(self, dom: IRTy, cod: IRTy, arg: IRTerm, binder_uid: int) -> IRTy:
        if isinstance(dom, IRNat):
            if isinstance(arg, IRNatVal):
                return _subst_uid_ty(cod, binder_uid, rep_idx=arg.idx)
            if isinstance(arg, IRVar):
                return _subst_uid_ty(cod, binder_uid, rep_idx=IRIdxVar(arg.uid))
        elif isinstance(dom, IRUniv):
            if isinstance(arg, IRTypeVal):
                return _subst_uid_ty(cod, binder_uid, rep_ty=arg.ty)
            if isinstance(arg, IRVar):
                return _subst_uid_ty(cod, binder_uid, rep_ty=IRTVar(arg.uid))
        elif isinstance(arg, IRVar):
            return _subst_uid_ty(cod, binder_uid, rep_idx=IRIdxVar(arg.uid), rep_ty=IRTVar(arg.uid))
        return _subst_uid_ty(cod, binder_uid)

    @staticmethod
    def _ty_uses_uid(ty: IRTy, uid: int) -> bool:
        # [Zero-use irrelevance](../rocq/graded_core_meta_irrelevance.v#core_zero_type_use_irrelevance)
        # excludes zero-grade promotions, which can hide a free index from the demand row.
        return _subst_uid_ty(ty, uid, rep_ty=IRTVar(-1), rep_idx=IRIdxVar(-1)) != ty

    def infer(self, term: IRTerm) -> tuple[IRTy, dict[int, GExpr], dict[int, GExpr]]:
        """Return `(result_type, comp_demand_by_uid, type_demand_by_uid)`."""
        if isinstance(term, IRVar):
            ann = self.env_types.get(term.uid)
            if ann is None:
                return IRNat(), {term.uid: self.one()}, {}
            return ann, {term.uid: self.one()}, self.ty_demand(ann)
        if isinstance(term, IRNatVal):
            return IRNat(), self.idx_demand(term.idx), {}
        if isinstance(term, IRBoolVal):
            return IRBool(), {}, {}
        if isinstance(term, IRTypeVal):
            lvl = term.ty.level + 1 if isinstance(term.ty, IRUniv) else 0
            return IRUniv(lvl), {}, self.ty_demand(term.ty)
        if isinstance(term, IRLam):
            a_dem = self.ty_demand(term.dom)
            old = self.env_types.get(term.uid)
            self.env_types[term.uid] = term.dom
            res_ty, u_b, v_b = self.infer(term.body)
            if old is None:
                self.env_types.pop(term.uid, None)
            else:
                self.env_types[term.uid] = old
            actual_s = u_b.pop(term.uid, self.zero())
            actual_r = v_b.pop(term.uid, self.zero())
            if self.observe_grade is not None:
                self.observe_grade(term.uid, actual_s, term.s, "computation")
                if term.r is not None:
                    self.observe_grade(term.uid, actual_r, term.r, "type")
            r_eff = actual_r if term.r is None else term.r
            return (
                IRPi(term.uid, term.s, r_eff, term.dom, res_ty, label=term.name),
                u_b,
                self.add_maps(a_dem, v_b),
            )
        if isinstance(term, IRApp):
            fn_ty, u_fn, v_fn = self.infer(term.fn)
            arg_ty, u_arg, v_arg = self.infer(term.arg)
            if isinstance(fn_ty, IRPi):
                if self.observe_type is not None:
                    self.observe_type(arg_ty, fn_ty.dom, False, 0, "type")
                b_dem = self.ty_demand(fn_ty.cod)
                b_dem.pop(fn_ty.uid, None)
                res_ty = self._app_ty(fn_ty.dom, fn_ty.cod, term.arg, fn_ty.uid)
                r_eff = fn_ty.r if fn_ty.r is not None else self.zero()
                z_ty = v_arg if isinstance(fn_ty.dom, IRUniv) and isinstance(term.arg, IRTypeVal) else u_arg
                return (
                    res_ty,
                    self.add_maps(u_fn, self.scale_map(fn_ty.s, u_arg)),
                    self.add_maps(b_dem, self.scale_map(r_eff, z_ty)),
                )
            return arg_ty, self.add_maps(u_fn, u_arg), self.add_maps(v_fn, v_arg)
        if isinstance(term, IRLet):
            rhs_ty, u_rhs, v_rhs = self.infer(term.rhs)
            if self.observe_type is not None:
                self.observe_type(rhs_ty, term.ann, False, term.uid, "type")
            old = self.env_types.get(term.uid)
            self.env_types[term.uid] = term.ann
            bod_ty, u_bod, v_bod = self.infer(term.body)
            if old is None:
                self.env_types.pop(term.uid, None)
            else:
                self.env_types[term.uid] = old
            actual_s = u_bod.pop(term.uid, self.zero())
            actual_r = v_bod.pop(term.uid, self.zero())
            if self.observe_grade is not None:
                self.observe_grade(term.uid, actual_s, term.s, "computation")
                if term.r is not None:
                    self.observe_grade(term.uid, actual_r, term.r, "type")
            r_eff = actual_r if term.r is None else term.r
            z_ty = v_rhs if isinstance(term.ann, IRUniv) and isinstance(term.rhs, IRTypeVal) else u_rhs
            out_ty = self._app_ty(term.ann, bod_ty, term.rhs, term.uid) if self._ty_uses_uid(bod_ty, term.uid) else bod_ty
            return (
                out_ty,
                self.add_maps(u_bod, self.scale_map(term.s, u_rhs)),
                self.add_maps(v_bod, self.scale_map(r_eff, z_ty)),
            )
        if isinstance(term, IRPair):
            fst_act, u_l, _ = self.infer(term.fst_val)
            snd_act, u_r, _ = self.infer(term.snd_val)
            if self.observe_type is not None:
                self.observe_type(fst_act, term.fst_ty, False, 0, "type")
                exp_snd = self._app_ty(term.fst_ty, term.snd_ty, term.fst_val, term.uid)
                self.observe_type(snd_act, exp_snd, False, 0, "type")
            da = self.ty_demand(term.fst_ty)
            old = self.env_types.get(term.uid)
            self.env_types[term.uid] = term.fst_ty
            db = self.ty_demand(term.snd_ty)
            if old is None:
                self.env_types.pop(term.uid, None)
            else:
                self.env_types[term.uid] = old
            db.pop(term.uid, None)
            return (
                IRSigma(term.uid, term.r, term.fst_ty, term.snd_ty, term.nominal_name),
                self.add_maps(u_l, u_r),
                self.add_maps(da, db),
            )
        if isinstance(term, IRLetPair):
            p_ty, u_p, _ = self.infer(term.pair)
            v_mot = self.ty_demand(term.motive)
            v_mot.pop(term.motive_uid, None)
            fst_ty = p_ty.fst_ty if isinstance(p_ty, IRSigma) else IRNat()
            snd_ty = p_ty.snd_ty if isinstance(p_ty, IRSigma) else IRNat()
            if isinstance(p_ty, IRSigma):
                snd_ty = _subst_uid_ty(snd_ty, p_ty.uid, rep_idx=IRIdxVar(term.x_uid), rep_ty=IRTVar(term.x_uid))
            old_x, old_y = self.env_types.get(term.x_uid), self.env_types.get(term.y_uid)
            self.env_types[term.x_uid] = fst_ty
            self.env_types[term.y_uid] = snd_ty
            bod_ty, u_b, _ = self.infer(term.body)
            for uid, prev in ((term.x_uid, old_x), (term.y_uid, old_y)):
                if prev is None:
                    self.env_types.pop(uid, None)
                else:
                    self.env_types[uid] = prev
            actual_x = u_b.pop(term.x_uid, self.zero())
            actual_y = u_b.pop(term.y_uid, self.zero())
            if self.observe_grade is not None:
                self.observe_grade(term.x_uid, actual_x, term.s, "computation")
                self.observe_grade(term.y_uid, actual_y, term.s, "computation")
            if self.observe_type is not None:
                exp_mot = self._subst_pair_ty(term.motive, term.motive_uid, IRIdxVar(term.x_uid), IRIdxVar(term.y_uid))
                self.observe_type(bod_ty, exp_mot, False, term.x_uid, "type")
            res_ty = self._spec_pair_subj(term.pair, term.motive, term.motive_uid)
            return (
                res_ty,
                self.add_maps(u_b, self.scale_map(term.s, u_p)),
                self.add_maps(v_mot, self.scale_map(term.kappa, u_p)),
            )
        if isinstance(term, IRPromote):
            t_v, u_v, v_v = self.infer(term.val)
            return IRBox(term.grade, t_v), self.scale_map(term.grade, u_v), v_v
        if isinstance(term, IRLetBox):
            bx_ty, u_bx, v_bx = self.infer(term.box_term)
            v_mot = self.ty_demand(term.motive)
            v_mot.pop(term.motive_uid, None)
            inner_ty = bx_ty.inner if isinstance(bx_ty, IRBox) else IRNat()
            q = bx_ty.grade if isinstance(bx_ty, IRBox) else self.one()
            old = self.env_types.get(term.x_uid)
            self.env_types[term.x_uid] = inner_ty
            bod_ty, u_b, v_b = self.infer(term.body)
            if old is None:
                self.env_types.pop(term.x_uid, None)
            else:
                self.env_types[term.x_uid] = old
            actual_s = u_b.pop(term.x_uid, self.zero())
            if self.observe_grade is not None:
                self.observe_grade(term.x_uid, actual_s, q, "computation")
                self.observe_grade(term.x_uid, v_b.get(term.x_uid, self.zero()), self.mul(q, term.kappa), "type")
            if self.observe_type is not None:
                exp_mot = self._subst_box_nat_ty(
                    self._subst_box_ty_ty(term.motive, term.motive_uid, q, IRTVar(term.x_uid)),
                    term.motive_uid, q, IRIdxVar(term.x_uid),
                )
                self.observe_type(bod_ty, exp_mot, False, term.x_uid, "type")
            res_ty = self._spec_box_subj(term.box_term, term.motive, term.motive_uid)
            z_ty = self.scale_map(q, v_bx) if isinstance(term.box_term, IRPromote) and isinstance(term.box_term.val, IRTypeVal) else u_bx
            return (
                res_ty,
                self.add_maps(u_b, u_bx),
                self.add_maps(v_mot, self.scale_map(term.kappa, z_ty)),
            )
        if isinstance(term, IRInl):
            lhs_ty, u_v, v_v = self.infer(term.val)
            return IRSum(lhs_ty, term.rhs_ty, term.nominal_name), u_v, self.add_maps(v_v, self.ty_demand(term.rhs_ty))
        if isinstance(term, IRInr):
            rhs_ty, u_v, v_v = self.infer(term.val)
            return IRSum(term.lhs_ty, rhs_ty, term.nominal_name), u_v, self.add_maps(self.ty_demand(term.lhs_ty), v_v)
        if isinstance(term, IRMatchSum):
            if self.symbolic_sum_demands is not None and term.s.has_var():
                self.symbolic_sum_demands[term.s, term.span] = None
            s_ty, u_s, _ = self.infer(term.scrut)
            v_mot = self.ty_demand(term.motive)
            v_mot.pop(term.motive_uid, None)
            a_ty = s_ty.lhs if isinstance(s_ty, IRSum) else IRNat()
            b_ty = s_ty.rhs if isinstance(s_ty, IRSum) else IRNat()
            old_x, old_y = self.env_types.get(term.x_uid), self.env_types.get(term.y_uid)
            self.env_types[term.x_uid] = a_ty
            l_ty, u_l, _ = self.infer(term.lbranch)
            self.env_types[term.y_uid] = b_ty
            r_ty, u_r, _ = self.infer(term.rbranch)
            for uid, prev in ((term.x_uid, old_x), (term.y_uid, old_y)):
                if prev is None:
                    self.env_types.pop(uid, None)
                else:
                    self.env_types[uid] = prev
            self.require_exact_branch_agreement(term.x_uid, u_l.pop(term.x_uid, self.zero()), term.s, "computation")
            self.require_exact_branch_agreement(term.y_uid, u_r.pop(term.y_uid, self.zero()), term.s, "computation")
            if self.observe_type is not None:
                l_exp = self._spec_sum_subj(IRInl(b_ty, IRVar(term.x_uid)), term.motive, term.motive_uid)
                r_exp = self._spec_sum_subj(IRInr(a_ty, IRVar(term.y_uid)), term.motive, term.motive_uid)
                self.observe_type(l_ty, l_exp, False, term.x_uid, "type")
                self.observe_type(r_ty, r_exp, False, term.y_uid, "type")
            return (
                self._spec_sum_subj(term.scrut, term.motive, term.motive_uid),
                self.add_maps(self.scale_map(term.s, u_s), self.branch_map(u_l, u_r, "computation")),
                self.add_maps(v_mot, self.scale_map(term.kappa, u_s)),
            )
        if isinstance(term, IRIf):
            _, u_c, _ = self.infer(term.cond)
            t_t, u_t, v_t = self.infer(term.then_br)
            t_e, u_e, v_e = self.infer(term.else_br)
            if self.observe_type is not None:
                self.observe_type(t_t, t_e, False, 0, "type")
            return t_t, self.add_maps(u_c, self.branch_map(u_t, u_e, "computation")), self.branch_map(v_t, v_e, "type")
        if isinstance(term, IRRecordMk):
            u_all: dict[int, GExpr] = {}
            v_all: dict[int, GExpr] = {}
            fields_ty: list[tuple[int, GExpr, IRTy]] = []
            for fn, fg, ft, fv in term.fields:
                fv_ty, u_v, _ = self.infer(fv)
                if self.observe_type is not None:
                    self.observe_type(fv_ty, ft, False, 0, "type")
                u_all = self.add_maps(u_all, self.scale_map(fg, u_v))
                v_all = self.add_maps(v_all, self.ty_demand(ft))
                fields_ty.append((fn, fg, ft))
            return IRRecord(term.rec_id, tuple(fields_ty), term.nominal_name), u_all, v_all
        if isinstance(term, IRMatchRecord):
            r_ty, u_s, _ = self.infer(term.scrut)
            v_mot = self.ty_demand(term.motive)
            saved: dict[int, tuple[IRTy | None, GExpr]] = {}
            fields = r_ty.fields if isinstance(r_ty, IRRecord) else ()
            for (b_uid, _, _), (_, fg, ft) in zip(term.binders, fields, strict=False):
                saved[b_uid] = self.env_types.get(b_uid), fg
                self.env_types[b_uid] = ft
            bod_ty, u_b, _ = self.infer(term.body)
            for b_uid, (prev, fg) in saved.items():
                if prev is None:
                    self.env_types.pop(b_uid, None)
                else:
                    self.env_types[b_uid] = prev
                actual = u_b.pop(b_uid, self.zero())
                if self.observe_grade is not None:
                    self.observe_grade(b_uid, actual, self.mul(term.s, fg), "computation")
            if self.observe_type is not None:
                self.observe_type(bod_ty, term.motive, False, 0, "type")
            return term.motive, self.add_maps(self.scale_map(term.s, u_s), u_b), v_mot
        if isinstance(term, IRSubgrade):
            bod_ty, u_b, _ = self.infer(term.body)
            if self.observe_type is not None:
                is_sub = isinstance(self.domain, CustomDomainSpec) or _domain_spec(self.domain).subgraded
                self.observe_type(bod_ty, term.target, is_sub, 0, "type")
            return term.target, u_b, self.ty_demand(term.target)
        if isinstance(term, IRFix):
            _, u_s, _ = self.infer(term.scrut)
            old_n = self.env_types.get(term.n_uid)
            self.env_types[term.n_uid] = IRNat()
            v_mot = self.ty_demand(term.motive)
            n_r = v_mot.pop(term.n_uid, self.zero())
            _, u_b, _ = self.infer(term.base)
            old_rec = self.env_types.get(term.rec_uid)
            self.env_types[term.rec_uid] = term.motive
            _, u_st, _ = self.infer(term.step)
            for uid, prev in ((term.n_uid, old_n), (term.rec_uid, old_rec)):
                if prev is None:
                    self.env_types.pop(uid, None)
                else:
                    self.env_types[uid] = prev
            u_st.pop(term.n_uid, None)
            u_st.pop(term.rec_uid, None)
            return (
                self._spec_fix_subj(term.scrut, term.motive, term.motive_uid),
                self.add_maps(u_s, self.add_maps(u_b, self.scale_map(term.s_rec, u_st))),
                self.add_maps(v_mot, self.scale_map(n_r, u_s)),
            )
        return IRNat(), {}, {}

    def _spec_pair_subj(self, pair: IRTerm, motive: IRTy, mot_uid: int) -> IRTy:
        if isinstance(pair, IRPair):
            fv = _term_as_idx(pair.fst_val)
            sv = _term_as_idx(pair.snd_val)
            if fv is not None and sv is not None:
                return self._subst_pair_ty(motive, mot_uid, fv, sv)
        elif isinstance(pair, IRVar):
            return _subst_uid_ty(motive, mot_uid, rep_idx=IRIdxVar(pair.uid), rep_ty=IRTVar(pair.uid))
        return motive

    def _subst_pair_ty(self, ty: IRTy, mot_uid: int, fst_i: IRIdx, snd_i: IRIdx) -> IRTy:
        # Replace Fst/Snd of mot_uid cleanly without string substitution.
        def subst_idx(i: IRIdx) -> IRIdx:
            if isinstance(i, IRIdxFst) and i.uid == mot_uid:
                return fst_i
            if isinstance(i, IRIdxSnd) and i.uid == mot_uid:
                return snd_i
            if isinstance(i, IRIdxAdd):
                return IRIdxAdd(subst_idx(i.lhs), subst_idx(i.rhs))
            if isinstance(i, IRIdxProm):
                return IRIdxProm(i.grade, subst_idx(i.inner))
            if isinstance(i, IRIdxCase):
                return IRIdxCase(i.uid, i.left_uid, i.right_uid, subst_idx(i.left), subst_idx(i.right))
            return i

        if isinstance(ty, IRVec):
            return IRVec(self._subst_pair_ty(ty.elem, mot_uid, fst_i, snd_i), subst_idx(ty.length))
        if isinstance(ty, IRPi):
            return replace(ty, dom=self._subst_pair_ty(ty.dom, mot_uid, fst_i, snd_i),
                           cod=self._subst_pair_ty(ty.cod, mot_uid, fst_i, snd_i))
        if isinstance(ty, IRSigma):
            return IRSigma(ty.uid, ty.r,
                           self._subst_pair_ty(ty.fst_ty, mot_uid, fst_i, snd_i),
                           self._subst_pair_ty(ty.snd_ty, mot_uid, fst_i, snd_i),
                           ty.nominal_name)
        if isinstance(ty, (IRBox, IRTProm)):
            return type(ty)(ty.grade, self._subst_pair_ty(ty.inner, mot_uid, fst_i, snd_i))
        if isinstance(ty, IRSum):
            return IRSum(self._subst_pair_ty(ty.lhs, mot_uid, fst_i, snd_i),
                         self._subst_pair_ty(ty.rhs, mot_uid, fst_i, snd_i), ty.nominal_name)
        if isinstance(ty, IRInd):
            return IRInd(ty.ind_id, tuple(subst_idx(i) for i in ty.indices), ty.nominal_name)
        return ty

    def _spec_box_subj(self, box_term: IRTerm, motive: IRTy, mot_uid: int) -> IRTy:
        if isinstance(box_term, IRPromote):
            if isinstance(box_term.val, IRNatVal):
                return self._subst_box_nat_ty(motive, mot_uid, box_term.grade, box_term.val.idx)
            if isinstance(box_term.val, IRTypeVal):
                return self._subst_box_ty_ty(motive, mot_uid, box_term.grade, box_term.val.ty)
            if isinstance(box_term.val, IRVar):
                return self._subst_box_nat_ty(motive, mot_uid, box_term.grade, IRIdxVar(box_term.val.uid))
        elif isinstance(box_term, IRVar):
            return _subst_uid_ty(motive, mot_uid, rep_idx=IRIdxVar(box_term.uid), rep_ty=IRTVar(box_term.uid))
        return motive

    def _subst_box_nat_ty(self, ty: IRTy, mot_uid: int, q: GExpr, val: IRIdx) -> IRTy:
        def subst_idx(i: IRIdx) -> IRIdx:
            if isinstance(i, IRIdxUnbox) and i.uid == mot_uid:
                return IRIdxProm(q, val)
            if isinstance(i, IRIdxAdd):
                return IRIdxAdd(subst_idx(i.lhs), subst_idx(i.rhs))
            if isinstance(i, IRIdxProm):
                return IRIdxProm(i.grade, subst_idx(i.inner))
            if isinstance(i, IRIdxCase):
                return IRIdxCase(i.uid, i.left_uid, i.right_uid, subst_idx(i.left), subst_idx(i.right))
            return i

        if isinstance(ty, IRVec):
            return IRVec(self._subst_box_nat_ty(ty.elem, mot_uid, q, val), subst_idx(ty.length))
        if isinstance(ty, IRPi):
            return replace(ty, dom=self._subst_box_nat_ty(ty.dom, mot_uid, q, val),
                           cod=self._subst_box_nat_ty(ty.cod, mot_uid, q, val))
        if isinstance(ty, IRSigma):
            return IRSigma(ty.uid, ty.r,
                           self._subst_box_nat_ty(ty.fst_ty, mot_uid, q, val),
                           self._subst_box_nat_ty(ty.snd_ty, mot_uid, q, val),
                           ty.nominal_name)
        if isinstance(ty, (IRBox, IRTProm)):
            return type(ty)(ty.grade, self._subst_box_nat_ty(ty.inner, mot_uid, q, val))
        if isinstance(ty, IRSum):
            return IRSum(self._subst_box_nat_ty(ty.lhs, mot_uid, q, val),
                         self._subst_box_nat_ty(ty.rhs, mot_uid, q, val), ty.nominal_name)
        if isinstance(ty, IRInd):
            return IRInd(ty.ind_id, tuple(subst_idx(i) for i in ty.indices), ty.nominal_name)
        return ty

    def _subst_box_ty_ty(self, ty: IRTy, mot_uid: int, q: GExpr, rep: IRTy) -> IRTy:
        if isinstance(ty, IRTUnbox) and ty.uid == mot_uid:
            return IRTProm(q, rep)
        if isinstance(ty, IRVec):
            return IRVec(self._subst_box_ty_ty(ty.elem, mot_uid, q, rep), ty.length)
        if isinstance(ty, IRPi):
            return replace(ty, dom=self._subst_box_ty_ty(ty.dom, mot_uid, q, rep),
                           cod=self._subst_box_ty_ty(ty.cod, mot_uid, q, rep))
        if isinstance(ty, IRSigma):
            return IRSigma(ty.uid, ty.r,
                           self._subst_box_ty_ty(ty.fst_ty, mot_uid, q, rep),
                           self._subst_box_ty_ty(ty.snd_ty, mot_uid, q, rep),
                           ty.nominal_name)
        if isinstance(ty, (IRBox, IRTProm)):
            return type(ty)(ty.grade, self._subst_box_ty_ty(ty.inner, mot_uid, q, rep))
        if isinstance(ty, IRSum):
            return IRSum(self._subst_box_ty_ty(ty.lhs, mot_uid, q, rep),
                         self._subst_box_ty_ty(ty.rhs, mot_uid, q, rep), ty.nominal_name)
        return ty

    def _spec_sum_subj(self, scrut: IRTerm, motive: IRTy, mot_uid: int) -> IRTy:
        if isinstance(scrut, IRVar):
            return _subst_uid_ty(motive, mot_uid, rep_idx=IRIdxVar(scrut.uid), rep_ty=IRTVar(scrut.uid))

        def subst_idx(i: IRIdx) -> IRIdx:
            if isinstance(i, IRIdxAdd):
                return IRIdxAdd(subst_idx(i.lhs), subst_idx(i.rhs))
            if isinstance(i, IRIdxProm):
                return IRIdxProm(i.grade, subst_idx(i.inner))
            if isinstance(i, IRIdxCase):
                if (i.uid == mot_uid and isinstance(scrut, (IRInl, IRInr))
                        and (payload := _term_as_idx(scrut.val)) is not None):
                    branch, binder = (i.left, i.left_uid) if isinstance(scrut, IRInl) else (i.right, i.right_uid)
                    return _subst_uid_idx(subst_idx(branch), binder, payload)
                return IRIdxCase(i.uid, i.left_uid, i.right_uid, subst_idx(i.left), subst_idx(i.right))
            return i

        if isinstance(ty := motive, IRVec):
            return IRVec(self._spec_sum_subj(scrut, ty.elem, mot_uid), subst_idx(ty.length))
        if isinstance(ty, IRPi):
            return replace(ty, dom=self._spec_sum_subj(scrut, ty.dom, mot_uid),
                           cod=self._spec_sum_subj(scrut, ty.cod, mot_uid))
        if isinstance(ty, IRSigma):
            return replace(ty, fst_ty=self._spec_sum_subj(scrut, ty.fst_ty, mot_uid),
                           snd_ty=self._spec_sum_subj(scrut, ty.snd_ty, mot_uid))
        if isinstance(ty, (IRBox, IRTProm)):
            return replace(ty, inner=self._spec_sum_subj(scrut, ty.inner, mot_uid))
        if isinstance(ty, IRSum):
            return IRSum(self._spec_sum_subj(scrut, ty.lhs, mot_uid),
                         self._spec_sum_subj(scrut, ty.rhs, mot_uid), ty.nominal_name)
        if isinstance(ty, IRRecord):
            return replace(ty, fields=tuple(
                (name, grade, self._spec_sum_subj(scrut, field_ty, mot_uid))
                for name, grade, field_ty in ty.fields
            ))
        if isinstance(ty, IRInd):
            return IRInd(ty.ind_id, tuple(subst_idx(i) for i in ty.indices), ty.nominal_name)
        return motive

    def _spec_fix_subj(self, scrut: IRTerm, motive: IRTy, mot_uid: int) -> IRTy:
        if isinstance(scrut, IRNatVal):
            return _subst_uid_ty(motive, mot_uid, rep_idx=scrut.idx)
        if isinstance(scrut, IRVar):
            return _subst_uid_ty(motive, mot_uid, rep_idx=IRIdxVar(scrut.uid))
        return motive


def _fill_omitted_r_and_pi(
    term: IRTerm,
    expected: IRTy,
    domain: GradeDomain | CustomDomainSpec,
) -> tuple[IRTerm, IRTy, dict[int, int]]:
    """Compute exact `r` for binders whose type-use grade `r` was omitted (`None`)."""
    analyzer = _IRAnalyzer(domain)
    uid_aliases: dict[int, int] = {}

    def walk_ty(ty: IRTy) -> IRTy:
        if isinstance(ty, (IRNat, IRBool, IRUniv, IRTVar, IRTUnbox)):
            return ty
        if isinstance(ty, IRVec):
            return IRVec(walk_ty(ty.elem), ty.length)
        if isinstance(ty, IRTProm):
            return IRTProm(ty.grade, walk_ty(ty.inner))
        if isinstance(ty, IRPi):
            dom_f = walk_ty(ty.dom)
            old = analyzer.env_types.get(ty.uid)
            analyzer.env_types[ty.uid] = dom_f
            cod_f = walk_ty(ty.cod)
            if ty.r is not None:
                r_val = ty.r
            else:
                dem = analyzer.ty_demand(cod_f)
                r_val = dem.get(ty.uid, _gzero(domain))
            if old is None:
                analyzer.env_types.pop(ty.uid, None)
            else:
                analyzer.env_types[ty.uid] = old
            return replace(ty, r=r_val, dom=dom_f, cod=cod_f)
        if isinstance(ty, IRSigma):
            fst_f = walk_ty(ty.fst_ty)
            old = analyzer.env_types.get(ty.uid)
            analyzer.env_types[ty.uid] = fst_f
            snd_f = walk_ty(ty.snd_ty)
            if old is None:
                analyzer.env_types.pop(ty.uid, None)
            else:
                analyzer.env_types[ty.uid] = old
            return IRSigma(ty.uid, ty.r, fst_f, snd_f, ty.nominal_name)
        if isinstance(ty, IRBox):
            return IRBox(ty.grade, walk_ty(ty.inner))
        if isinstance(ty, IRSum):
            return IRSum(walk_ty(ty.lhs), walk_ty(ty.rhs), ty.nominal_name)
        if isinstance(ty, IRRecord):
            return IRRecord(ty.rec_id, tuple((fn, fg, walk_ty(ft)) for fn, fg, ft in ty.fields), ty.nominal_name)
        return ty

    def walk_term(t: IRTerm) -> IRTerm:
        if isinstance(t, (IRVar, IRNatVal, IRBoolVal)):
            return t
        if isinstance(t, IRTypeVal):
            return IRTypeVal(walk_ty(t.ty))
        if isinstance(t, IRLam):
            dom_f = walk_ty(t.dom)
            old = analyzer.env_types.get(t.uid)
            analyzer.env_types[t.uid] = dom_f
            bod_f = walk_term(t.body)
            if t.r is not None:
                r_val = t.r
            else:
                _, _, v_b = analyzer.infer(bod_f)
                r_val = v_b.get(t.uid, _gzero(domain))
            if old is None:
                analyzer.env_types.pop(t.uid, None)
            else:
                analyzer.env_types[t.uid] = old
            return IRLam(t.uid, t.name, t.span, t.s, r_val, dom_f, bod_f, t.explicit_r)
        if isinstance(t, IRApp):
            return IRApp(walk_term(t.fn), walk_term(t.arg))
        if isinstance(t, IRLet):
            ann_f = walk_ty(t.ann)
            rhs_f = walk_term(t.rhs)
            old = analyzer.env_types.get(t.uid)
            analyzer.env_types[t.uid] = ann_f
            bod_f = walk_term(t.body)
            if t.r is not None:
                r_val = t.r
            else:
                _, _, v_b = analyzer.infer(bod_f)
                r_val = v_b.get(t.uid, _gzero(domain))
            if old is None:
                analyzer.env_types.pop(t.uid, None)
            else:
                analyzer.env_types[t.uid] = old
            return IRLet(t.uid, t.name, t.span, t.s, r_val, ann_f, rhs_f, bod_f, t.explicit_r)
        if isinstance(t, IRPair):
            return IRPair(t.uid, t.r, walk_ty(t.fst_ty), walk_ty(t.snd_ty),
                          walk_term(t.fst_val), walk_term(t.snd_val), t.nominal_name)
        if isinstance(t, IRLetPair):
            return IRLetPair(t.x_uid, t.y_uid, t.x_name, t.y_name, t.x_span, t.y_span,
                             t.s, t.kappa, t.motive_uid, walk_ty(t.motive),
                             walk_term(t.pair), walk_term(t.body))
        if isinstance(t, IRPromote):
            return IRPromote(t.grade, walk_term(t.val))
        if isinstance(t, IRLetBox):
            return IRLetBox(t.x_uid, t.x_name, t.x_span, t.kappa, t.motive_uid,
                            walk_ty(t.motive), walk_term(t.box_term), walk_term(t.body))
        if isinstance(t, IRInl):
            return IRInl(walk_ty(t.rhs_ty), walk_term(t.val), t.nominal_name)
        if isinstance(t, IRInr):
            return IRInr(walk_ty(t.lhs_ty), walk_term(t.val), t.nominal_name)
        if isinstance(t, IRMatchSum):
            return IRMatchSum(t.x_uid, t.y_uid, t.x_name, t.y_name, t.x_span, t.y_span,
                              t.s, t.kappa, t.motive_uid, walk_ty(t.motive),
                              walk_term(t.scrut), walk_term(t.lbranch), walk_term(t.rbranch), t.span)
        if isinstance(t, IRIf):
            return IRIf(walk_term(t.cond), walk_term(t.then_br), walk_term(t.else_br))
        if isinstance(t, IRRecordMk):
            return IRRecordMk(
                t.rec_id,
                tuple((fn, fg, walk_ty(ft), walk_term(fv)) for fn, fg, ft, fv in t.fields),
                t.nominal_name,
            )
        if isinstance(t, IRMatchRecord):
            return IRMatchRecord(t.rec_id, t.s, t.motive_uid, walk_ty(t.motive),
                                 walk_term(t.scrut), t.binders, walk_term(t.body))
        if isinstance(t, IRSubgrade):
            return IRSubgrade(walk_ty(t.target), walk_term(t.body))
        if isinstance(t, IRFix):
            return IRFix(t.n_uid, t.rec_uid, t.n_name, t.rec_name, t.n_span, t.rec_span,
                         t.s_rec, t.motive_uid, walk_ty(t.motive),
                         walk_term(t.scrut), walk_term(t.base), walk_term(t.step))
        return t

    def sync_lambda_r_to_expected(t: IRTerm, exp: IRTy) -> tuple[IRTerm, IRTy]:
        # If the expected Pi omits r, use the lambda's inferred r for the exact closed check.
        if isinstance(t, IRLam) and isinstance(exp, IRPi):
            dom_f = t.dom
            old = analyzer.env_types.get(t.uid)
            analyzer.env_types[t.uid] = dom_f
            bod_s, cod_s = sync_lambda_r_to_expected(t.body, _subst_uid_ty(exp.cod, exp.uid, rep_idx=IRIdxVar(t.uid), rep_ty=IRTVar(t.uid)) if exp.uid != t.uid else exp.cod)
            if old is None:
                analyzer.env_types.pop(t.uid, None)
            else:
                analyzer.env_types[t.uid] = old
            if exp.uid != t.uid:
                uid_aliases[t.uid] = exp.uid
            if not t.explicit_r:
                # r was inferred from body + cod; keep t.uid so cod_s stays well-scoped!
                if t.r is None:
                    raise RuntimeError("expected filled type-use grade on IRLam")
                return (
                    IRLam(t.uid, t.name, t.span, t.s, t.r, dom_f, bod_s, t.explicit_r),
                    replace(exp, uid=t.uid, r=t.r, dom=dom_f, cod=cod_s),
                )
            return (
                IRLam(t.uid, t.name, t.span, t.s, t.r, dom_f, bod_s, t.explicit_r),
                replace(exp, uid=t.uid, r=exp.r if exp.r is not None else t.r, dom=dom_f, cod=cod_s),
            )
        return t, exp

    filled_term = walk_term(term)
    filled_exp = walk_ty(expected)
    synced_term, synced_exp = sync_lambda_r_to_expected(filled_term, filled_exp)
    return synced_term, synced_exp, uid_aliases


# ---------------------------------------------------------------------------
# Serializer from Typed IR -> GradedCore Gallina strings
# ---------------------------------------------------------------------------


def _serialize_gexpr_rocq(expr: GExpr, domain: GradeDomain | CustomDomainSpec,
                          gvar_env: Mapping[int, str] | None) -> str:
    return _eval_gexpr(expr, domain, gvar_env)


def _to_rocq_cidx(idx: IRIdx, env_uids: list[int], domain: GradeDomain | CustomDomainSpec,
                  gvar_env: Mapping[int, str] | None) -> str:
    if isinstance(idx, IRIdxVar):
        return f"(@CIdxVar _D {_db_idx(env_uids, idx.uid)})"
    if isinstance(idx, IRIdxLit):
        return f"(@CIdxLit _D {idx.value})"
    if isinstance(idx, IRIdxAdd):
        return f"(@CIdxAdd _D {_to_rocq_cidx(idx.lhs, env_uids, domain, gvar_env)} {_to_rocq_cidx(idx.rhs, env_uids, domain, gvar_env)})"
    if isinstance(idx, IRIdxProm):
        q = _serialize_gexpr_rocq(idx.grade, domain, gvar_env)
        return f"(@CIdxProm _D {q} {_to_rocq_cidx(idx.inner, env_uids, domain, gvar_env)})"
    if isinstance(idx, IRIdxUnbox):
        return f"(@CIdxUnbox _D {_db_idx(env_uids, idx.uid)})"
    if isinstance(idx, IRIdxFst):
        return f"(@CIdxFst _D {_db_idx(env_uids, idx.uid)})"
    if isinstance(idx, IRIdxSnd):
        return f"(@CIdxSnd _D {_db_idx(env_uids, idx.uid)})"
    if isinstance(idx, IRIdxCase):
        s_idx = _db_idx(env_uids, idx.uid)
        l_str = _to_rocq_cidx(idx.left, [idx.left_uid, *env_uids], domain, gvar_env)
        r_str = _to_rocq_cidx(idx.right, [idx.right_uid, *env_uids], domain, gvar_env)
        return f"(@CIdxCase _D {s_idx} {l_str} {r_str})"
    raise TypeError(f"unknown IRIdx {idx!r}")


def _to_rocq_cty(ty: IRTy, env_uids: list[int], domain: GradeDomain | CustomDomainSpec,
                 gvar_env: Mapping[int, str] | None) -> str:
    if isinstance(ty, IRNat):
        return "(@CNat _D)"
    if isinstance(ty, IRBool):
        return "(@CBool _D)"
    if isinstance(ty, IRVec):
        return f"(@CVec _D {_to_rocq_cty(ty.elem, env_uids, domain, gvar_env)} {_to_rocq_cidx(ty.length, env_uids, domain, gvar_env)})"
    if isinstance(ty, IRUniv):
        return f"(@CUniv _D {ty.level})"
    if isinstance(ty, IRTVar):
        return f"(@CTVar _D {_db_idx(env_uids, ty.uid)})"
    if isinstance(ty, IRTProm):
        q = _serialize_gexpr_rocq(ty.grade, domain, gvar_env)
        return f"(@CTProm _D {q} {_to_rocq_cty(ty.inner, env_uids, domain, gvar_env)})"
    if isinstance(ty, IRTUnbox):
        return f"(@CTUnbox _D {_db_idx(env_uids, ty.uid)})"
    if isinstance(ty, IRPi):
        s = _serialize_gexpr_rocq(ty.s, domain, gvar_env)
        r = _serialize_gexpr_rocq(ty.r if ty.r is not None else _gzero(domain), domain, gvar_env)
        dom_s = _to_rocq_cty(ty.dom, env_uids, domain, gvar_env)
        cod_s = _to_rocq_cty(ty.cod, [ty.uid, *env_uids], domain, gvar_env)
        return f"(@CPi _D {ty.uid} {s} {r} {dom_s} {cod_s})"
    if isinstance(ty, IRSigma):
        r = _serialize_gexpr_rocq(ty.r, domain, gvar_env)
        fst_s = _to_rocq_cty(ty.fst_ty, env_uids, domain, gvar_env)
        snd_s = _to_rocq_cty(ty.snd_ty, [ty.uid, *env_uids], domain, gvar_env)
        return f"(@CSigma _D {ty.uid} {r} {fst_s} {snd_s})"
    if isinstance(ty, IRBox):
        q = _serialize_gexpr_rocq(ty.grade, domain, gvar_env)
        return f"(@CBox _D {q} {_to_rocq_cty(ty.inner, env_uids, domain, gvar_env)})"
    if isinstance(ty, IRSum):
        return f"(@CSum _D {_to_rocq_cty(ty.lhs, env_uids, domain, gvar_env)} {_to_rocq_cty(ty.rhs, env_uids, domain, gvar_env)})"
    if isinstance(ty, IRRecord):
        f_strs = [
            f"({fn}, {_serialize_gexpr_rocq(fg, domain, gvar_env)}, {_to_rocq_cty(ft, env_uids, domain, gvar_env)})"
            for fn, fg, ft in ty.fields
        ]
        return f"(@CRecord _D {ty.rec_id} [{'; '.join(f_strs)}])"
    if isinstance(ty, IRInd):
        i_strs = [_to_rocq_cidx(i, env_uids, domain, gvar_env) for i in ty.indices]
        return f"(@CInd _D {ty.ind_id} [{'; '.join(i_strs)}])"
    raise TypeError(f"unknown IRTy {ty!r}")


def _to_rocq_cterm(term: IRTerm, env_uids: list[int], domain: GradeDomain | CustomDomainSpec,
                   gvar_env: Mapping[int, str] | None) -> str:
    if isinstance(term, IRVar):
        return f"(@CVar _D {_db_idx(env_uids, term.uid)})"
    if isinstance(term, IRNatVal):
        return f"(@CNatVal _D {_to_rocq_cidx(term.idx, env_uids, domain, gvar_env)})"
    if isinstance(term, IRBoolVal):
        return f"(@CBoolVal _D {'true' if term.value else 'false'})"
    if isinstance(term, IRTypeVal):
        return f"(@CTypeVal _D {_to_rocq_cty(term.ty, env_uids, domain, gvar_env)})"
    if isinstance(term, IRLam):
        s = _serialize_gexpr_rocq(term.s, domain, gvar_env)
        r = _serialize_gexpr_rocq(term.r if term.r is not None else _gzero(domain), domain, gvar_env)
        dom_s = _to_rocq_cty(term.dom, env_uids, domain, gvar_env)
        bod_s = _to_rocq_cterm(term.body, [term.uid, *env_uids], domain, gvar_env)
        return f"(@CLam _D {term.uid} {s} {r} {dom_s} {bod_s})"
    if isinstance(term, IRApp):
        return f"(@CApp _D {_to_rocq_cterm(term.fn, env_uids, domain, gvar_env)} {_to_rocq_cterm(term.arg, env_uids, domain, gvar_env)})"
    if isinstance(term, IRLet):
        s = _serialize_gexpr_rocq(term.s, domain, gvar_env)
        r = _serialize_gexpr_rocq(term.r if term.r is not None else _gzero(domain), domain, gvar_env)
        ann_s = _to_rocq_cty(term.ann, env_uids, domain, gvar_env)
        rhs_s = _to_rocq_cterm(term.rhs, env_uids, domain, gvar_env)
        bod_s = _to_rocq_cterm(term.body, [term.uid, *env_uids], domain, gvar_env)
        an = _IRAnalyzer(domain)
        bod_ty, _, _ = an.infer(term.body)
        if an._ty_uses_uid(bod_ty, term.uid):
            return f"(@CApp _D (@CLam _D {term.uid} {s} {r} {ann_s} {bod_s}) {rhs_s})"
        return f"(@CLet _D {term.uid} {s} {r} {ann_s} {rhs_s} {bod_s})"
    if isinstance(term, IRPair):
        r = _serialize_gexpr_rocq(term.r, domain, gvar_env)
        f_ty = _to_rocq_cty(term.fst_ty, env_uids, domain, gvar_env)
        s_ty = _to_rocq_cty(term.snd_ty, [term.uid, *env_uids], domain, gvar_env)
        fv = _to_rocq_cterm(term.fst_val, env_uids, domain, gvar_env)
        sv = _to_rocq_cterm(term.snd_val, env_uids, domain, gvar_env)
        return f"(@CPair _D {term.uid} {r} {f_ty} {s_ty} {fv} {sv})"
    if isinstance(term, IRLetPair):
        s = _serialize_gexpr_rocq(term.s, domain, gvar_env)
        k = _serialize_gexpr_rocq(term.kappa, domain, gvar_env)
        mot = _to_rocq_cty(term.motive, [term.motive_uid, *env_uids], domain, gvar_env)
        pr = _to_rocq_cterm(term.pair, env_uids, domain, gvar_env)
        # GradedCore extends env with y :: x :: env (so y at 0, x at 1).
        bod = _to_rocq_cterm(term.body, [term.y_uid, term.x_uid, *env_uids], domain, gvar_env)
        return f"(@CLetPair _D {term.x_uid} {term.y_uid} {s} {k} {mot} {pr} {bod})"
    if isinstance(term, IRPromote):
        q = _serialize_gexpr_rocq(term.grade, domain, gvar_env)
        return f"(@CPromote _D {q} {_to_rocq_cterm(term.val, env_uids, domain, gvar_env)})"
    if isinstance(term, IRLetBox):
        k = _serialize_gexpr_rocq(term.kappa, domain, gvar_env)
        mot = _to_rocq_cty(term.motive, [term.motive_uid, *env_uids], domain, gvar_env)
        bx = _to_rocq_cterm(term.box_term, env_uids, domain, gvar_env)
        bod = _to_rocq_cterm(term.body, [term.x_uid, *env_uids], domain, gvar_env)
        return f"(@CLetBox _D {term.x_uid} {k} {mot} {bx} {bod})"
    if isinstance(term, IRInl):
        return f"(@CInl _D {_to_rocq_cty(term.rhs_ty, env_uids, domain, gvar_env)} {_to_rocq_cterm(term.val, env_uids, domain, gvar_env)})"
    if isinstance(term, IRInr):
        return f"(@CInr _D {_to_rocq_cty(term.lhs_ty, env_uids, domain, gvar_env)} {_to_rocq_cterm(term.val, env_uids, domain, gvar_env)})"
    if isinstance(term, IRMatchSum):
        s = _serialize_gexpr_rocq(term.s, domain, gvar_env)
        k = _serialize_gexpr_rocq(term.kappa, domain, gvar_env)
        mot = _to_rocq_cty(term.motive, [term.motive_uid, *env_uids], domain, gvar_env)
        sc = _to_rocq_cterm(term.scrut, env_uids, domain, gvar_env)
        lb = _to_rocq_cterm(term.lbranch, [term.x_uid, *env_uids], domain, gvar_env)
        rb = _to_rocq_cterm(term.rbranch, [term.y_uid, *env_uids], domain, gvar_env)
        return f"(@CMatchSum _D {term.x_uid} {term.y_uid} {s} {k} {mot} {sc} {lb} {rb})"
    if isinstance(term, IRIf):
        return (
            f"(@CIf _D {_to_rocq_cterm(term.cond, env_uids, domain, gvar_env)} "
            f"{_to_rocq_cterm(term.then_br, env_uids, domain, gvar_env)} "
            f"{_to_rocq_cterm(term.else_br, env_uids, domain, gvar_env)})"
        )
    if isinstance(term, IRRecordMk):
        f_strs = [
            f"({fn}, {_serialize_gexpr_rocq(fg, domain, gvar_env)}, "
            f"{_to_rocq_cty(ft, env_uids, domain, gvar_env)}, "
            f"{_to_rocq_cterm(fv, env_uids, domain, gvar_env)})"
            for fn, fg, ft, fv in term.fields
        ]
        return f"(@CRecordMk _D {term.rec_id} [{'; '.join(f_strs)}])"
    if isinstance(term, IRMatchRecord):
        s = _serialize_gexpr_rocq(term.s, domain, gvar_env)
        mot = _to_rocq_cty(term.motive, env_uids, domain, gvar_env)
        sc = _to_rocq_cterm(term.scrut, env_uids, domain, gvar_env)
        bs = [b_uid for b_uid, _, _ in term.binders]
        ext_uids = [*reversed(bs), *env_uids]
        bod = _to_rocq_cterm(term.body, ext_uids, domain, gvar_env)
        bs_str = "[" + "; ".join(str(b) for b in bs) + "]"
        return f"(@CMatchRecord _D {term.rec_id} {s} {mot} {sc} {bs_str} {bod})"
    if isinstance(term, IRSubgrade):
        return f"(@CSubgrade _D {_to_rocq_cty(term.target, env_uids, domain, gvar_env)} {_to_rocq_cterm(term.body, env_uids, domain, gvar_env)})"
    if isinstance(term, IRFix):
        sr = _serialize_gexpr_rocq(term.s_rec, domain, gvar_env)
        mot = _to_rocq_cty(term.motive, [term.motive_uid, *env_uids], domain, gvar_env)
        sc = _to_rocq_cterm(term.scrut, env_uids, domain, gvar_env)
        bs = _to_rocq_cterm(term.base, env_uids, domain, gvar_env)
        st = _to_rocq_cterm(term.step, [term.rec_uid, term.n_uid, *env_uids], domain, gvar_env)
        return f"(@CFix _D {term.n_uid} {term.rec_uid} {sr} {mot} {sc} {bs} {st})"
    raise TypeError(f"unknown IRTerm {term!r}")


# ---------------------------------------------------------------------------
# Section 4: Local Grade Inference Integration (Q25bz / graded_inference.py)
# ---------------------------------------------------------------------------


def _to_gi_expr(g: GExpr, domain: GradeDomain | CustomDomainSpec, sec_is_presence: bool = False) -> gi.GradeExpr:
    if isinstance(g, GLit):
        val = g.value
        if isinstance(val, bool):
            return gi.GradeLit(1 if val else 0)
        if isinstance(val, int):
            return gi.GradeLit(val)
        s = val.lower()
        if s in {"0", "zero", "lzero", "azero", "lo", "false"}:
            return gi.GradeLit(0)
        if s in {"1", "one", "lone", "aone", "hi", "true"}:
            return gi.GradeLit(1)
        if s in {"many", "lmany", "amany"}:
            return gi.GradeLit(2)
        if val.isdigit():
            return gi.GradeLit(int(val))
        return gi.GradeLit(1)
    if isinstance(g, GVar):
        return gi.GradeVar(g.name)
    if isinstance(g, GAdd):
        return gi.GradeAdd(_to_gi_expr(g.lhs, domain, sec_is_presence),
                           _to_gi_expr(g.rhs, domain, sec_is_presence))
    if isinstance(g, GMul):
        return gi.GradeMul(_to_gi_expr(g.lhs, domain, sec_is_presence),
                           _to_gi_expr(g.rhs, domain, sec_is_presence))
    if isinstance(g, GJoin):
        return gi.GradeJoin(_to_gi_expr(g.lhs, domain, sec_is_presence),
                            _to_gi_expr(g.rhs, domain, sec_is_presence))
    if isinstance(g, GHole):
        inf_dom = _to_inference_domain(domain)
        return gi.GradeVar(gi.GradeMeta(id=g.hole_id, domain=inf_dom, span=g.span))
    raise TypeError(f"cannot lower grade {g!r} to inference")


def _to_inference_domain(domain: GradeDomain | CustomDomainSpec) -> gi.InferenceDomain:
    if isinstance(domain, CustomDomainSpec):
        return gi.InferenceDomain.NAT_BOUND if domain.subgraded else gi.InferenceDomain.NAT_EXACT
    if domain == GradeDomain.SECURITY:
        return gi.InferenceDomain.PRESENCE
    return gi.coerce_domain(domain)


def _int_to_domain_lit(val: int, domain: GradeDomain | CustomDomainSpec) -> GLit:
    if isinstance(domain, CustomDomainSpec):
        return GLit(val)
    if domain == GradeDomain.PRESENCE:
        return GLit(val > 0)
    if domain == GradeDomain.LINEAR:
        return GLit("LZero" if val == 0 else ("LOne" if val == 1 else "LMany"))
    if domain == GradeDomain.AFFINE:
        return GLit("AZero" if val == 0 else ("AOne" if val == 1 else "AMany"))
    if domain == GradeDomain.SECURITY:
        return GLit("Lo" if val == 0 else "Hi")
    return GLit(val)


def _solve_ir_grade_holes(
    protocol: _SurfaceSyntaxDecoder,
    term: IRTerm,
    expected: IRTy,
    domain: GradeDomain | CustomDomainSpec,
) -> tuple[IRTerm, IRTy, dict[str, object]]:
    """Solve any `GHole` annotations in `(term, expected)` via `graded_inference`."""
    analyzer = _IRAnalyzer(domain)
    inf_dom = _to_inference_domain(domain)
    is_sub = isinstance(domain, CustomDomainSpec) or _domain_spec(domain).subgraded
    op_str: gi.ConstraintOp = "le" if is_sub else "eq"
    metas: dict[str, gi.GradeMeta] = {}
    constraints: list[gi.GradeConstraint] = []

    def reg_hole(g: GExpr | None) -> None:
        if isinstance(g, GHole):
            metas[g.hole_id] = gi.GradeMeta(id=g.hole_id, domain=inf_dom, span=g.span)
        elif isinstance(g, (GAdd, GMul, GJoin)):
            reg_hole(g.lhs)
            reg_hole(g.rhs)

    def collect_ty(ty: IRTy) -> None:
        if isinstance(ty, IRPi):
            reg_hole(ty.s)
            reg_hole(ty.r)
            collect_ty(ty.dom)
            old = analyzer.env_types.get(ty.uid)
            analyzer.env_types[ty.uid] = ty.dom
            collect_ty(ty.cod)
            if ty.r is not None and isinstance(ty.r, GHole):
                dem = analyzer.ty_demand(ty.cod).get(ty.uid, _gzero(domain))
                constraints.append(gi.GradeConstraint(
                    lhs=_to_gi_expr(dem, domain),
                    op=op_str,
                    rhs=_to_gi_expr(ty.r, domain),
                    origin_span=ty.r.span,
                    reason=f"type-use binder {ty.uid}",
                ))
            if old is None:
                analyzer.env_types.pop(ty.uid, None)
            else:
                analyzer.env_types[ty.uid] = old
        elif isinstance(ty, IRSigma):
            reg_hole(ty.r)
            collect_ty(ty.fst_ty)
            collect_ty(ty.snd_ty)
        elif isinstance(ty, (IRBox, IRTProm)):
            reg_hole(ty.grade)
            collect_ty(ty.inner)
        elif isinstance(ty, IRSum):
            collect_ty(ty.lhs)
            collect_ty(ty.rhs)
        elif isinstance(ty, IRVec):
            collect_ty(ty.elem)

    def collect_term(t: IRTerm) -> tuple[dict[int, GExpr], dict[int, GExpr]]:
        if isinstance(t, IRLam):
            reg_hole(t.s)
            reg_hole(t.r)
            collect_ty(t.dom)
            old = analyzer.env_types.get(t.uid)
            analyzer.env_types[t.uid] = t.dom
            u_b, v_b = collect_term(t.body)
            if old is None:
                analyzer.env_types.pop(t.uid, None)
            else:
                analyzer.env_types[t.uid] = old
            u_actual = u_b.pop(t.uid, _gzero(domain))
            v_actual = v_b.pop(t.uid, _gzero(domain))
            if t.s.has_hole():
                constraints.append(gi.GradeConstraint(
                    lhs=_to_gi_expr(u_actual, domain),
                    op=op_str,
                    rhs=_to_gi_expr(t.s, domain),
                    origin_span=tuple(t.span),
                    reason=f"binder {t.name} computation",
                ))
            if t.r is not None and t.r.has_hole():
                constraints.append(gi.GradeConstraint(
                    lhs=_to_gi_expr(v_actual, domain),
                    op=op_str,
                    rhs=_to_gi_expr(t.r, domain),
                    origin_span=tuple(t.span),
                    reason=f"binder {t.name} type-use",
                ))
            return u_b, analyzer.add_maps(analyzer.ty_demand(t.dom), v_b)
        if isinstance(t, IRLet):
            reg_hole(t.s)
            reg_hole(t.r)
            collect_ty(t.ann)
            u_rhs, v_rhs = collect_term(t.rhs)
            old = analyzer.env_types.get(t.uid)
            analyzer.env_types[t.uid] = t.ann
            u_bod, v_bod = collect_term(t.body)
            if old is None:
                analyzer.env_types.pop(t.uid, None)
            else:
                analyzer.env_types[t.uid] = old
            u_actual = u_bod.pop(t.uid, _gzero(domain))
            v_actual = v_bod.pop(t.uid, _gzero(domain))
            if t.s.has_hole():
                constraints.append(gi.GradeConstraint(
                    lhs=_to_gi_expr(u_actual, domain),
                    op=op_str,
                    rhs=_to_gi_expr(t.s, domain),
                    origin_span=tuple(t.span),
                    reason=f"let {t.name} computation",
                ))
            if t.r is not None and t.r.has_hole():
                constraints.append(gi.GradeConstraint(
                    lhs=_to_gi_expr(v_actual, domain),
                    op=op_str,
                    rhs=_to_gi_expr(t.r, domain),
                    origin_span=tuple(t.span),
                    reason=f"let {t.name} type-use",
                ))
            z_ty = v_rhs if isinstance(t.ann, IRUniv) and isinstance(t.rhs, IRTypeVal) else u_rhs
            r_eff = t.r if t.r is not None else v_actual
            return (
                analyzer.add_maps(u_bod, analyzer.scale_map(t.s, u_rhs)),
                analyzer.add_maps(v_bod, analyzer.scale_map(r_eff, z_ty)),
            )
        u_res, v_res = analyzer.infer(t)[1:]
        return u_res, v_res

    collect_ty(expected)
    collect_term(term)
    if not metas:
        return term, expected, {}

    result = gi.solve_constraints(constraints, domain=inf_dom, metas=tuple(metas.values()), verify_rocq=True)
    if result.status != "solved":
        first = result.residuals[0] if result.residuals else None
        span_node: Node = {"span": list(first.origin_span) if first and first.origin_span else [0, 0]}
        reason = first.message if first else "grade inference left unsolved residual constraints"
        raise protocol.error("grade", f"grade inference failed: {reason}", span_node)

    mapping: dict[str, GExpr] = {
        str(meta_id): _int_to_domain_lit(val, domain)
        for meta_id, val in result.assignments.items()
    }
    solved_term = _subst_gexpr_term(term, mapping)
    solved_exp = _subst_gexpr_ty(expected, mapping)
    return solved_term, solved_exp, {
        "solution": {k: _rocq_grade_sort_value(domain, cast("GLit", v).value) for k, v in mapping.items()},
        "certificate_sha256": result.certificate.source_sha256 if result.certificate is not None else None,
        "certificate_gallina": result.certificate.gallina if result.certificate is not None else None,
    }
