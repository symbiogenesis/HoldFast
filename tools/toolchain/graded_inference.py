# SPDX-License-Identifier: Apache-2.0
"""Solve NatExact, NatBound, Presence, Linear and Affine constraints and emit Rocq certificates.
Normalize polynomials, propagate bounds/equalities and minimize bounded assignments.
Report residuals for ambiguity, nonlinearity, underconstraint, inconsistency and exhaustion.
[Solver ledger](solver_ledger.py) audits zero-axiom replay.
"""

from __future__ import annotations

import hashlib
import heapq
import re
import tempfile
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from enum import StrEnum
from pathlib import Path
from typing import Literal

from toolchain import graded_source, proofenv, rocq_cache, solver_ledger

_ROCQ_SUPPORT = ("graded_pure.v", "graded_domains.v", "graded_semiring.v")
_DEFAULT_SPAN: tuple[int, ...] = ()


class InferenceDomain(StrEnum):
    """Supported grade domains for symbolic inference and kernel certificates."""

    NAT_EXACT = "NatExact"
    NAT_BOUND = "NatBound"
    PRESENCE = "Presence"
    LINEAR = "Linear"
    AFFINE = "Affine"


def coerce_domain(domain: str | InferenceDomain | graded_source.GradeDomain) -> InferenceDomain:
    """Validate and normalize a grade domain name."""
    if isinstance(domain, InferenceDomain):
        return domain
    value = domain.value if isinstance(domain, graded_source.GradeDomain) else str(domain)
    try:
        return InferenceDomain(value)
    except ValueError as err:
        supported = ", ".join(item.value for item in InferenceDomain)
        raise ValueError(f"unsupported grade domain {value!r}; expected one of {supported}") from err


def domain_is_exact(domain: InferenceDomain) -> bool:
    """Return True when admission requires exact equality (never weakening to <=)."""
    return domain in {InferenceDomain.NAT_EXACT, InferenceDomain.LINEAR}


@dataclass(frozen=True)
class GradeMeta:
    """Grade metavariable bound to a domain and optional source span."""

    id: int | str
    domain: InferenceDomain | str = InferenceDomain.NAT_EXACT
    span: tuple[int, ...] = _DEFAULT_SPAN

    def __post_init__(self) -> None:
        object.__setattr__(self, "domain", coerce_domain(self.domain))
        if not isinstance(self.span, tuple):
            object.__setattr__(self, "span", tuple(self.span))


@dataclass(frozen=True)
class GradeLit:
    """Concrete grade literal."""

    value: int

    def __init__(self, value: int | bool) -> None:
        normalized = (1 if value else 0) if isinstance(value, bool) else int(value)
        if normalized < 0:
            raise ValueError(f"grade literals must be non-negative naturals, got {value!r}")
        object.__setattr__(self, "value", normalized)


@dataclass(frozen=True)
class GradeVar:
    """Symbolic grade variable referencing a :class:`GradeMeta` or variable identifier."""

    meta: GradeMeta | int | str

    @property
    def var_id(self) -> int | str:
        """Return the underlying variable identifier."""
        return self.meta.id if isinstance(self.meta, GradeMeta) else self.meta


@dataclass(frozen=True)
class GradeAdd:
    """Semiring addition of two grade expressions."""

    lhs: GradeExpr
    rhs: GradeExpr


@dataclass(frozen=True)
class GradeMul:
    """Semiring multiplication of two grade expressions."""

    lhs: GradeExpr
    rhs: GradeExpr


@dataclass(frozen=True)
class GradeJoin:
    """Branch join / least-upper-bound of two grade expressions."""

    lhs: GradeExpr
    rhs: GradeExpr


type GradeExpr = GradeLit | GradeVar | GradeAdd | GradeMul | GradeJoin
type ConstraintOp = Literal["eq", "le"]


@dataclass(frozen=True)
class GradeConstraint:
    """Grade equality or admission constraint with origin metadata."""

    lhs: GradeExpr
    op: ConstraintOp
    rhs: GradeExpr
    origin_span: tuple[int, ...] = _DEFAULT_SPAN
    reason: str = ""

    def __post_init__(self) -> None:
        if self.op not in {"eq", "le"}:
            raise ValueError(f"unsupported constraint operator {self.op!r}; expected 'eq' or 'le'")
        if not isinstance(self.origin_span, tuple):
            object.__setattr__(self, "origin_span", tuple(self.origin_span))


type ResidualKind = Literal[
    "ambiguous",
    "non_linear",
    "underconstrained",
    "inconsistent",
    "budget_exhausted",
    "unsupported",
]


@dataclass(frozen=True)
class ResidualGoal:
    """Unresolved constraint with its primary and supporting source obligations."""

    constraint: GradeConstraint | None
    kind: ResidualKind
    message: str
    remaining_variables: tuple[int | str, ...] = ()
    origin_span: tuple[int, ...] = _DEFAULT_SPAN
    related_constraints: tuple[GradeConstraint, ...] = ()


@dataclass(frozen=True)
class GradeCertificate:
    """Replayable Rocq proof certificate for solved grade constraints."""

    domain: InferenceDomain
    assignments: Mapping[int | str, int]
    constraints: tuple[GradeConstraint, ...]
    gallina: str
    module_name: str
    theorem_names: tuple[str, ...]
    source_sha256: str


@dataclass(frozen=True)
class InferenceResult:
    """Outcome of bounded deterministic grade constraint inference."""

    status: Literal["solved", "residual", "inconsistent", "budget_exhausted"]
    domain: InferenceDomain
    assignments: dict[int | str, int]
    residuals: tuple[ResidualGoal, ...]
    certificate: GradeCertificate | None
    steps_used: int

    @property
    def ok(self) -> bool:
        """Return True iff every constraint was proved with zero residuals."""
        return self.status == "solved" and not self.residuals and self.certificate is not None


type Monomial = tuple[int | str, ...]
type Poly = dict[Monomial, int]


def _var_sort_key(var_id: int | str) -> tuple[int, int | str]:
    return (0, var_id) if isinstance(var_id, int) else (1, var_id)


def _mono_sort_key(mono: Monomial) -> tuple[int, tuple[tuple[int, int | str], ...]]:
    return (len(mono), tuple(_var_sort_key(v) for v in mono))


def _poly_clean(poly: Mapping[Monomial, int]) -> Poly:
    return {m: c for m, c in poly.items() if c > 0}


def _poly_lit(value: int) -> Poly:
    return {(): value} if value > 0 else {}


def _poly_var(var_id: int | str) -> Poly:
    return {(var_id,): 1}


def _poly_add(lhs: Poly, rhs: Poly) -> Poly:
    out = dict(lhs)
    for mono, coeff in rhs.items():
        out[mono] = out.get(mono, 0) + coeff
    return _poly_clean(out)


def _poly_mul(lhs: Poly, rhs: Poly) -> Poly:
    out: Poly = {}
    for lhs_monomial, lhs_coeff in lhs.items():
        for rhs_monomial, rhs_coeff in rhs.items():
            merged = tuple(sorted((*lhs_monomial, *rhs_monomial), key=_var_sort_key))
            out[merged] = out.get(merged, 0) + lhs_coeff * rhs_coeff
    return _poly_clean(out)


def _poly_vars(poly: Poly) -> set[int | str]:
    return {v for mono in poly for v in mono}


def _constant_value(poly: Poly) -> int | None:
    if not poly:
        return 0
    if list(poly.keys()) == [()]:
        return poly[()]
    return None


def _linear_components(poly: Poly) -> tuple[int, dict[int | str, int]] | None:
    const = poly.get((), 0)
    coeffs: dict[int | str, int] = {}
    for mono, coeff in poly.items():
        if len(mono) == 0:
            continue
        if len(mono) > 1:
            return None
        coeffs[mono[0]] = coeff
    return const, coeffs


def _poly_eq(lhs: Poly, rhs: Poly) -> bool:
    return lhs == rhs


def _coefficientwise_le(lhs: Poly, rhs: Poly) -> bool:
    return all(coeff <= rhs.get(mono, 0) for mono, coeff in lhs.items())


def _poly_to_expr(poly: Poly) -> GradeExpr:
    if not poly:
        return GradeLit(0)
    terms: list[GradeExpr] = []
    for mono in sorted(poly, key=_mono_sort_key):
        coeff = poly[mono]
        if not mono:
            terms.append(GradeLit(coeff))
            continue
        factors: list[GradeExpr] = [GradeVar(v) for v in mono]
        prod = factors[0]
        for factor in factors[1:]:
            prod = GradeMul(prod, factor)
        if coeff != 1:
            prod = GradeMul(GradeLit(coeff), prod)
        terms.append(prod)
    acc = terms[0]
    for term in terms[1:]:
        acc = GradeAdd(acc, term)
    return acc


def expr_vars(expr: GradeExpr) -> set[int | str]:
    """Collect all variable or meta IDs occurring in ``expr``."""
    if isinstance(expr, GradeLit):
        return set()
    if isinstance(expr, GradeVar):
        return {expr.var_id}
    return expr_vars(expr.lhs) | expr_vars(expr.rhs)


def _expr_to_poly(expr: GradeExpr, domain: InferenceDomain) -> Poly | None:
    """Convert a join-free expression into canonical polynomial form, or None if join remains."""
    if isinstance(expr, GradeLit):
        val = (1 if expr.value > 0 else 0) if domain == InferenceDomain.PRESENCE else expr.value
        return _poly_lit(val)
    if isinstance(expr, GradeVar):
        return _poly_var(expr.var_id)
    if isinstance(expr, GradeAdd):
        lhs_poly = _expr_to_poly(expr.lhs, domain)
        rhs_poly = _expr_to_poly(expr.rhs, domain)
        if lhs_poly is None or rhs_poly is None:
            return None
        polynomial_sum = _poly_add(lhs_poly, rhs_poly)
        return _presence_poly(polynomial_sum) if domain == InferenceDomain.PRESENCE else polynomial_sum
    if isinstance(expr, GradeMul):
        lhs_poly = _expr_to_poly(expr.lhs, domain)
        rhs_poly = _expr_to_poly(expr.rhs, domain)
        if lhs_poly is None or rhs_poly is None:
            return None
        product = _poly_mul(lhs_poly, rhs_poly)
        return _presence_poly(product) if domain == InferenceDomain.PRESENCE else product
    return None


def _presence_poly(poly: Poly) -> Poly:
    """Normalize a polynomial over Boolean Presence ({0, 1}, idempotent + and *)."""
    out: Poly = {}
    for mono in poly:
        dedup = tuple(sorted(set(mono), key=_var_sort_key))
        out[dedup] = 1
    # Absorption: if constant 1 is present, whole sum is 1.
    if () in out:
        return {(): 1}
    return out


def _eval_concrete(expr: GradeExpr, env: Mapping[int | str, int], domain: InferenceDomain) -> int | None:
    if isinstance(expr, GradeLit):
        return (1 if expr.value > 0 else 0) if domain == InferenceDomain.PRESENCE else expr.value
    if isinstance(expr, GradeVar):
        return env.get(expr.var_id)
    lhs = _eval_concrete(expr.lhs, env, domain)
    rhs = _eval_concrete(expr.rhs, env, domain)
    if lhs is None or rhs is None:
        return None
    if isinstance(expr, GradeAdd):
        return (1 if (lhs > 0 or rhs > 0) else 0) if domain == InferenceDomain.PRESENCE else (lhs + rhs)
    if isinstance(expr, GradeMul):
        return (1 if (lhs > 0 and rhs > 0) else 0) if domain == InferenceDomain.PRESENCE else (lhs * rhs)
    # GradeJoin
    if domain == InferenceDomain.PRESENCE:
        return 1 if (lhs > 0 or rhs > 0) else 0
    if domain in {InferenceDomain.NAT_BOUND, InferenceDomain.AFFINE}:
        return max(lhs, rhs)
    # Exact domains require equal branches for a join.
    return lhs if lhs == rhs else None


def _allows_concrete(domain: InferenceDomain, op: ConstraintOp, lhs: int, rhs: int) -> bool:
    if domain == InferenceDomain.NAT_EXACT:
        return lhs == rhs
    if domain == InferenceDomain.LINEAR:
        return lhs == rhs
    if domain == InferenceDomain.NAT_BOUND:
        return lhs == rhs if op == "eq" else lhs <= rhs
    if domain == InferenceDomain.AFFINE:
        if lhs > 1 or rhs > 1:
            return False
        return lhs == rhs if op == "eq" else lhs <= rhs
    # Presence
    lhs_present, rhs_present = (lhs > 0), (rhs > 0)
    return (lhs_present == rhs_present) if op == "eq" else ((not lhs_present) or rhs_present)


def _simplify_joins(
    expr: GradeExpr,
    domain: InferenceDomain,
) -> tuple[GradeExpr, str | None]:
    """Simplify GradeJoin nodes when branches agree or order is decidable."""
    if isinstance(expr, (GradeLit, GradeVar)):
        return expr, None
    if isinstance(expr, GradeAdd):
        lhs, lhs_error = _simplify_joins(expr.lhs, domain)
        if lhs_error is not None:
            return expr, lhs_error
        rhs, rhs_error = _simplify_joins(expr.rhs, domain)
        if rhs_error is not None:
            return expr, rhs_error
        return GradeAdd(lhs, rhs), None
    if isinstance(expr, GradeMul):
        lhs, lhs_error = _simplify_joins(expr.lhs, domain)
        if lhs_error is not None:
            return expr, lhs_error
        rhs, rhs_error = _simplify_joins(expr.rhs, domain)
        if rhs_error is not None:
            return expr, rhs_error
        return GradeMul(lhs, rhs), None

    lhs, lhs_error = _simplify_joins(expr.lhs, domain)
    if lhs_error is not None:
        return expr, lhs_error
    rhs, rhs_error = _simplify_joins(expr.rhs, domain)
    if rhs_error is not None:
        return expr, rhs_error
    lhs_poly = _expr_to_poly(lhs, domain)
    rhs_poly = _expr_to_poly(rhs, domain)
    if lhs_poly is not None and rhs_poly is not None:
        lhs_const = _constant_value(lhs_poly)
        rhs_const = _constant_value(rhs_poly)
        if lhs_const is not None and rhs_const is not None:
            if domain_is_exact(domain):
                if lhs_const != rhs_const:
                    return expr, f"exact domain {domain.value} forbids joining {lhs_const} and {rhs_const}"
                return GradeLit(lhs_const), None
            if domain == InferenceDomain.PRESENCE:
                return GradeLit(1 if (lhs_const > 0 or rhs_const > 0) else 0), None
            return GradeLit(max(lhs_const, rhs_const)), None
        if _poly_eq(lhs_poly, rhs_poly):
            return lhs, None
        if not domain_is_exact(domain):
            if _coefficientwise_le(lhs_poly, rhs_poly):
                return rhs, None
            if _coefficientwise_le(rhs_poly, lhs_poly):
                return lhs, None
    return GradeJoin(lhs, rhs), None


def _constraint_domain_check(
    constraints: Sequence[GradeConstraint],
    metas: Sequence[GradeMeta],
    domain: InferenceDomain,
) -> ResidualGoal | None:
    for meta in metas:
        meta_domain = coerce_domain(meta.domain)
        if meta_domain != domain:
            return ResidualGoal(
                constraint=None,
                kind="inconsistent",
                message=f"metavariable {meta.id!r} belongs to domain {meta_domain.value}, expected {domain.value}",
                remaining_variables=(meta.id,),
                origin_span=meta.span,
            )
    for c in constraints:
        for expr in (c.lhs, c.rhs):
            stack: list[GradeExpr] = [expr]
            while stack:
                node = stack.pop()
                if isinstance(node, GradeVar) and isinstance(node.meta, GradeMeta):
                    node_domain = coerce_domain(node.meta.domain)
                    if node_domain != domain:
                        return ResidualGoal(
                            constraint=c,
                            kind="inconsistent",
                            message=(
                                f"metavariable {node.meta.id!r} belongs to domain "
                                f"{node_domain.value}, expected {domain.value}"
                            ),
                            remaining_variables=(node.meta.id,),
                            origin_span=c.origin_span or node.meta.span,
                        )
                elif isinstance(node, (GradeAdd, GradeMul, GradeJoin)):
                    stack.extend((node.lhs, node.rhs))
    return None


@dataclass
class _ActiveConstraint:
    original: GradeConstraint
    lhs: GradeExpr
    op: ConstraintOp
    rhs: GradeExpr


@dataclass(frozen=True)
class _BoundPropagation:
    source: int | str
    constraint: GradeConstraint
    previous: _BoundPropagation | None


def _effective_op(op: ConstraintOp, domain: InferenceDomain) -> ConstraintOp:
    """Enforce exact equality for NatExact and Linear (never weaken exact into bound)."""
    return "eq" if domain_is_exact(domain) else op


def _resolve_linear_equality(
    lhs_poly: Poly,
    rhs_poly: Poly,
    domain: InferenceDomain,
) -> tuple[bool, dict[int | str, int], tuple[int | str, GradeExpr] | None, str | None]:
    """Solve a linear equality and return its status, assignments, optional substitution and error."""
    lhs_linear = _linear_components(lhs_poly)
    rhs_linear = _linear_components(rhs_poly)
    if lhs_linear is None or rhs_linear is None:
        return False, {}, None, None
    lhs_const, lhs_coeffs = lhs_linear
    rhs_const, rhs_coeffs = rhs_linear
    # Cancel common terms on both sides.
    common_const = min(lhs_const, rhs_const)
    lhs_offset = lhs_const - common_const
    rhs_offset = rhs_const - common_const
    lhs_terms: dict[int | str, int] = {}
    rhs_terms: dict[int | str, int] = {}
    for v in set(lhs_coeffs) | set(rhs_coeffs):
        lhs_coeff = lhs_coeffs.get(v, 0)
        rhs_coeff = rhs_coeffs.get(v, 0)
        if lhs_coeff > rhs_coeff:
            lhs_terms[v] = lhs_coeff - rhs_coeff
        elif rhs_coeff > lhs_coeff:
            rhs_terms[v] = rhs_coeff - lhs_coeff

    if not lhs_terms and not rhs_terms:
        if lhs_offset != rhs_offset:
            return False, {}, None, f"unsatisfiable equality {lhs_const} == {rhs_const}"
        return True, {}, None, None

    # All variables on one side equal a constant on the other side.
    if lhs_terms and not rhs_terms:
        if lhs_offset > rhs_offset:
            return False, {}, None, f"unsatisfiable equality: left side >= {lhs_offset} > {rhs_offset}"
        target = rhs_offset - lhs_offset
        if target == 0:
            # Sum of positive-coefficient naturals == 0 -> all 0.
            return True, dict.fromkeys(lhs_terms, 0), None, None
        if len(lhs_terms) == 1:
            (v, coeff) = next(iter(lhs_terms.items()))
            if target % coeff != 0:
                return False, {}, None, f"unsatisfiable divisibility: {coeff} * {v} == {target}"
            val = target // coeff
            if domain == InferenceDomain.AFFINE and val > 1:
                return False, {}, None, f"affine variable {v!r} cannot take value {val} > 1"
            return True, {v: val}, None, None
        return False, {}, None, None

    if rhs_terms and not lhs_terms:
        if rhs_offset > lhs_offset:
            return False, {}, None, f"unsatisfiable equality: right side >= {rhs_offset} > {lhs_offset}"
        target = lhs_offset - rhs_offset
        if target == 0:
            return True, dict.fromkeys(rhs_terms, 0), None, None
        if len(rhs_terms) == 1:
            (v, coeff) = next(iter(rhs_terms.items()))
            if target % coeff != 0:
                return False, {}, None, f"unsatisfiable divisibility: {coeff} * {v} == {target}"
            val = target // coeff
            if domain == InferenceDomain.AFFINE and val > 1:
                return False, {}, None, f"affine variable {v!r} cannot take value {val} > 1"
            return True, {v: val}, None, None
        return False, {}, None, None

    # Variable isolation: 1*x == expr (with x not in expr).
    if lhs_offset == 0 and len(lhs_terms) == 1:
        (v, coeff) = next(iter(lhs_terms.items()))
        if coeff == 1 and v not in rhs_terms:
            isolated_rhs: Poly = {
                **({(): rhs_offset} if rhs_offset > 0 else {}),
                **{(k,): c for k, c in rhs_terms.items()},
            }
            return True, {}, (v, _poly_to_expr(isolated_rhs)), None
    if rhs_offset == 0 and len(rhs_terms) == 1:
        (v, coeff) = next(iter(rhs_terms.items()))
        if coeff == 1 and v not in lhs_terms:
            isolated_lhs: Poly = {
                **({(): lhs_offset} if lhs_offset > 0 else {}),
                **{(k,): c for k, c in lhs_terms.items()},
            }
            return True, {}, (v, _poly_to_expr(isolated_lhs)), None

    return False, {}, None, None


def _propagate_presence(
    active: list[_ActiveConstraint],
) -> tuple[list[_ActiveConstraint], dict[int | str, int], str | None]:
    """Propagate unit constraints for Boolean Presence."""
    assignments: dict[int | str, int] = {}
    remaining: list[_ActiveConstraint] = []
    for item in active:
        lhs_poly = _expr_to_poly(item.lhs, InferenceDomain.PRESENCE)
        rhs_poly = _expr_to_poly(item.rhs, InferenceDomain.PRESENCE)
        if lhs_poly is None or rhs_poly is None:
            remaining.append(item)
            continue
        lhs_const = _constant_value(lhs_poly)
        rhs_const = _constant_value(rhs_poly)
        if lhs_const is not None and rhs_const is not None:
            if not _allows_concrete(InferenceDomain.PRESENCE, item.op, lhs_const, rhs_const):
                return remaining, assignments, f"unsatisfiable Presence constraint {lhs_const} {item.op} {rhs_const}"
            continue
        if _poly_eq(lhs_poly, rhs_poly) or (item.op == "le" and _coefficientwise_le(lhs_poly, rhs_poly)):
            continue
        if item.op == "le":
            # lhs <= 0 -> every monomial of lhs must be 0; single-var monomials force var=0.
            if rhs_const == 0:
                forced = False
                for mono in lhs_poly:
                    if len(mono) == 1:
                        assignments[mono[0]] = 0
                        forced = True
                if forced:
                    continue
            # For a single Presence monomial, 1 <= v1 * ... * vk forces each vi = 1.
            if lhs_const == 1 and len(rhs_poly) == 1:
                mono = next(iter(rhs_poly))
                if mono:
                    for v in mono:
                        assignments[v] = 1
                    continue
        else:
            if rhs_const == 0:
                forced = False
                for mono in lhs_poly:
                    if len(mono) == 1:
                        assignments[mono[0]] = 0
                        forced = True
                if forced:
                    continue
            if lhs_const == 0:
                forced = False
                for mono in rhs_poly:
                    if len(mono) == 1:
                        assignments[mono[0]] = 0
                        forced = True
                if forced:
                    continue
            if rhs_const == 1 and len(lhs_poly) == 1:
                mono = next(iter(lhs_poly))
                if mono:
                    for v in mono:
                        assignments[v] = 1
                    continue
            if lhs_const == 1 and len(rhs_poly) == 1:
                mono = next(iter(rhs_poly))
                if mono:
                    for v in mono:
                        assignments[v] = 1
                    continue
        remaining.append(item)
    return remaining, assignments, None


def _solve_bounded_inequalities(
    active: list[_ActiveConstraint],
    domain: InferenceDomain,
    meta_ids: set[int | str],
    concrete: dict[int | str, int],
    steps: int,
    max_steps: int,
) -> tuple[dict[int | str, int] | None, ResidualGoal | None, int]:
    """Compute the least assignment for anchored NatBound and Affine constraints."""
    lower_bounds: dict[int | str, tuple[int, GradeConstraint]] = {}
    upper_bounds: dict[int | str, tuple[int, GradeConstraint | None]] = {}
    unhandled = False
    successors: dict[int | str, list[tuple[int | str, int, GradeConstraint]]] = {}
    neighbors: dict[int | str, dict[int | str, GradeConstraint]] = {}
    offset_seeds: set[int | str] = set()

    if domain == InferenceDomain.AFFINE:
        for v in meta_ids:
            if v not in concrete:
                upper_bounds[v] = (1, None)

    for item in active:
        lhs_poly = _expr_to_poly(item.lhs, domain)
        rhs_poly = _expr_to_poly(item.rhs, domain)
        if lhs_poly is None or rhs_poly is None or item.op != "le":
            unhandled = True
            continue
        lhs_linear = _linear_components(lhs_poly)
        rhs_linear = _linear_components(rhs_poly)
        if lhs_linear is None or rhs_linear is None:
            unhandled = True
            continue
        lhs_const, lhs_coeffs = lhs_linear
        rhs_const, rhs_coeffs = rhs_linear
        common_const = min(lhs_const, rhs_const)
        lhs_offset, rhs_offset = lhs_const - common_const, rhs_const - common_const
        lhs_terms: dict[int | str, int] = {}
        rhs_terms: dict[int | str, int] = {}
        for v in set(lhs_coeffs) | set(rhs_coeffs):
            lhs_coeff, rhs_coeff = lhs_coeffs.get(v, 0), rhs_coeffs.get(v, 0)
            if lhs_coeff > rhs_coeff:
                lhs_terms[v] = lhs_coeff - rhs_coeff
            elif rhs_coeff > lhs_coeff:
                rhs_terms[v] = rhs_coeff - lhs_coeff

        if not lhs_terms and not rhs_terms:
            if lhs_offset > rhs_offset:
                return None, ResidualGoal(
                    item.original,
                    "inconsistent",
                    f"unsatisfiable inequality {lhs_const} <= {rhs_const}",
                    (),
                    item.original.origin_span,
                ), steps
            continue

        # sum(c_i * x_i) + lhs_offset <= rhs_offset (upper bounds)
        if lhs_terms and not rhs_terms:
            if lhs_offset > rhs_offset:
                return None, ResidualGoal(
                    item.original,
                    "inconsistent",
                    f"unsatisfiable inequality: left side >= {lhs_offset} > {rhs_offset}",
                    tuple(sorted(lhs_terms, key=_var_sort_key)),
                    item.original.origin_span,
                ), steps
            slack = rhs_offset - lhs_offset
            for v, coeff in lhs_terms.items():
                upper_bound = slack // coeff
                old_upper = upper_bounds.get(v)
                if (old_upper is None or upper_bound < old_upper[0]
                        or (upper_bound == old_upper[0] and old_upper[1] is None)):
                    upper_bounds[v] = (upper_bound, item.original)
            continue

        # lhs_offset <= sum(c_i * x_i) + rhs_offset (lower bounds)
        if rhs_terms and not lhs_terms:
            if len(rhs_terms) == 1:
                (v, coeff) = next(iter(rhs_terms.items()))
                need = max(0, lhs_offset - rhs_offset)
                lower_bound = (need + coeff - 1) // coeff
                old_lower = lower_bounds.get(v)
                if old_lower is None or lower_bound > old_lower[0]:
                    lower_bounds[v] = (lower_bound, item.original)
                continue
            if lhs_offset <= rhs_offset:
                # 0 <= sum(c_i * x_i) + (rhs_offset - lhs_offset) always holds!
                continue
            unhandled = True
            continue

        # Single variable on each side: c1 * x + lhs_offset <= c2 * y + rhs_offset
        if len(lhs_terms) == 1 and len(rhs_terms) == 1:
            (vx, cx) = next(iter(lhs_terms.items()))
            (vy, cy) = next(iter(rhs_terms.items()))
            if cx == 1 and cy == 1:
                offset = lhs_offset - rhs_offset
                successors.setdefault(vx, []).append((vy, offset, item.original))
                neighbors.setdefault(vx, {})[vy] = item.original
                neighbors.setdefault(vy, {})[vx] = item.original
                if offset > 0:
                    offset_seeds.add(vx)
                continue
        unhandled = True

    if unhandled:
        return None, None, steps

    # A positive offset forces demand even from a zero starting grade.
    anchored = lower_bounds.keys() | upper_bounds.keys() | offset_seeds
    pending = list(anchored)
    while pending:
        for neighbor in neighbors.get(pending.pop(), {}):
            if neighbor not in anchored:
                anchored.add(neighbor)
                pending.append(neighbor)
    unanchored = neighbors.keys() - anchored
    if unanchored:
        v = min(unanchored, key=_var_sort_key)
        origin = next(iter(neighbors[v].values()))
        return None, ResidualGoal(
            origin,
            "underconstrained",
            f"bounded variable {v!r} has no concrete bound in its constraint component",
            (v,),
            origin.origin_span,
        ), steps

    solved = dict(concrete)
    for v in sorted(anchored - concrete.keys(), key=_var_sort_key):
        solved[v] = lower_bounds[v][0] if v in lower_bounds else 0

    worklist = [
        (-solved[v], _var_sort_key(v), v) for v in successors
        if solved[v] > 0 or v in offset_seeds
    ]
    heapq.heapify(worklist)
    predecessors: dict[int | str, _BoundPropagation] = {}
    while worklist:
        negative_bound, _, source = heapq.heappop(worklist)
        bound = -negative_bound
        if bound != solved[source]:
            continue
        for target, offset, reason in successors[source]:
            if steps == max_steps:
                return None, ResidualGoal(
                    reason,
                    "budget_exhausted",
                    f"solver exceeded max_steps={max_steps} while propagating bounds",
                    tuple(sorted((source, target), key=_var_sort_key)),
                    reason.origin_span,
                ), steps
            steps += 1
            candidate = bound + offset
            if candidate <= solved[target]:
                continue
            path = predecessors.get(source)
            if offset_seeds:
                # Revisiting an earlier grade with a strictly larger bound proves a positive cycle.
                cycle_trace: list[GradeConstraint] = []
                cursor = path
                while cursor is not None:
                    cycle_trace.append(cursor.constraint)
                    if cursor.source == target:
                        return None, ResidualGoal(
                            reason,
                            "inconsistent",
                            f"positive offset cycle forces grade {target!r} to exceed itself",
                            (target,),
                            reason.origin_span,
                            tuple(reversed(cycle_trace)),
                        ), steps
                    cursor = cursor.previous
            solved[target] = candidate
            predecessors[target] = _BoundPropagation(source, reason, path)
            if target in successors:
                heapq.heappush(worklist, (-candidate, _var_sort_key(target), target))

    def lower_sources(variable: int | str) -> tuple[GradeConstraint, ...]:
        trace: list[GradeConstraint] = []
        path = predecessors.get(variable)
        while path is not None:
            variable = path.source
            trace.append(path.constraint)
            path = path.previous
        if variable in lower_bounds:
            trace.append(lower_bounds[variable][1])
        return tuple(reversed(trace))

    # Validate all upper bounds and domain limits.
    for v in sorted(upper_bounds, key=_var_sort_key):
        val = solved[v]
        upper_bound, origin = upper_bounds[v]
        if val > upper_bound:
            trace = lower_sources(v)
            if origin is None and trace:
                origin = trace[-1]
                trace = trace[:-1]
            return None, ResidualGoal(
                origin,
                "inconsistent",
                f"variable {v!r} requires >= {val} but upper bound is {upper_bound}",
                (v,),
                origin.origin_span if origin is not None else _DEFAULT_SPAN,
                trace,
            ), steps
    # Fully cancelled variables still occur in the original certificate. They
    # impose no additional demand and take the least value unless already solved.
    for item in active:
        for var in expr_vars(item.lhs) | expr_vars(item.rhs):
            solved.setdefault(var, 0)
    # Re-verify every original active constraint concretely under `solved`.
    for item in active:
        lhs_value = _eval_concrete(item.lhs, solved, domain)
        rhs_value = _eval_concrete(item.rhs, solved, domain)
        if lhs_value is None or rhs_value is None or not _allows_concrete(domain, item.op, lhs_value, rhs_value):
            variables = tuple(sorted(expr_vars(item.lhs) | expr_vars(item.rhs), key=_var_sort_key))
            reasons = tuple(dict.fromkeys(
                reason for variable in variables for reason in lower_sources(variable)
                if reason != item.original
            ))
            return None, ResidualGoal(
                item.original,
                "inconsistent",
                f"bounded assignment violates constraint {item.original.reason or ''}".strip(),
                variables,
                item.original.origin_span,
                reasons,
            ), steps

    return solved, None, steps


def _classify_residual(
    item: _ActiveConstraint,
    domain: InferenceDomain,
) -> ResidualGoal:
    lhs_poly = _expr_to_poly(item.lhs, domain)
    rhs_poly = _expr_to_poly(item.rhs, domain)
    remaining_variables = sorted(expr_vars(item.lhs) | expr_vars(item.rhs), key=_var_sort_key)
    span = item.original.origin_span
    if lhs_poly is None or rhs_poly is None:
        return ResidualGoal(
            item.original,
            "ambiguous",
            f"unresolved branch join in {domain.value}",
            tuple(remaining_variables),
            span,
        )
    if _linear_components(lhs_poly) is None or _linear_components(rhs_poly) is None:
        return ResidualGoal(
            item.original,
            "non_linear",
            f"unresolved non-linear grade constraint in {domain.value}",
            tuple(remaining_variables),
            span,
        )
    if len(remaining_variables) > 1:
        return ResidualGoal(
            item.original,
            "ambiguous",
            f"ambiguous multi-variable grade constraint in {domain.value}",
            tuple(remaining_variables),
            span,
        )
    return ResidualGoal(
        item.original,
        "underconstrained",
        f"underconstrained grade constraint in {domain.value}",
        tuple(remaining_variables),
        span,
    )


def _var_index_map(
    constraints: Sequence[GradeConstraint],
    assignments: Mapping[int | str, int],
) -> dict[int | str, int]:
    all_vars = set(assignments)
    for c in constraints:
        all_vars |= expr_vars(c.lhs) | expr_vars(c.rhs)
    ordered = sorted(all_vars, key=_var_sort_key)
    return {v: idx for idx, v in enumerate(ordered)}


def emit_grade_gallina(expr: GradeExpr, variable_indices: Mapping[int | str, int]) -> str:
    """Serialize a join-free :data:`GradeExpr` as a Rocq ``GradedSemiring.grade_expr``."""
    if isinstance(expr, GradeLit):
        return f"(GLit {expr.value})"
    if isinstance(expr, GradeVar):
        return f"(GVar {variable_indices[expr.var_id]})"
    if isinstance(expr, GradeAdd):
        return f"(GAdd {emit_grade_gallina(expr.lhs, variable_indices)} {emit_grade_gallina(expr.rhs, variable_indices)})"
    if isinstance(expr, GradeMul):
        return f"(GMul {emit_grade_gallina(expr.lhs, variable_indices)} {emit_grade_gallina(expr.rhs, variable_indices)})"
    raise ValueError("GradeJoin cannot be emitted directly as GradedSemiring.grade_expr")


def _emit_nat_expr(
    expr: GradeExpr,
    variable_indices: Mapping[int | str, int],
    domain: InferenceDomain,
) -> str:
    if isinstance(expr, GradeLit):
        val = (1 if expr.value > 0 else 0) if domain == InferenceDomain.PRESENCE else expr.value
        return str(val)
    if isinstance(expr, GradeVar):
        return f"(rho_witness {variable_indices[expr.var_id]})"
    lhs = _emit_nat_expr(expr.lhs, variable_indices, domain)
    rhs = _emit_nat_expr(expr.rhs, variable_indices, domain)
    if isinstance(expr, GradeAdd):
        if domain == InferenceDomain.PRESENCE:
            return f"(if (Nat.ltb 0 ({lhs} + {rhs})) then 1 else 0)"
        return f"({lhs} + {rhs})"
    if isinstance(expr, GradeMul):
        if domain == InferenceDomain.PRESENCE:
            return f"(if (Nat.ltb 0 ({lhs} * {rhs})) then 1 else 0)"
        return f"({lhs} * {rhs})"
    # GradeJoin
    if domain in {InferenceDomain.NAT_BOUND, InferenceDomain.AFFINE}:
        return f"(Nat.max ({lhs}) ({rhs}))"
    if domain == InferenceDomain.PRESENCE:
        return f"(if (Nat.ltb 0 ({lhs} + {rhs})) then 1 else 0)"
    return f"({lhs})"


def _has_join(expr: GradeExpr) -> bool:
    if isinstance(expr, GradeJoin):
        return True
    if isinstance(expr, (GradeAdd, GradeMul)):
        return _has_join(expr.lhs) or _has_join(expr.rhs)
    return False


def _emit_certificate(
    domain: InferenceDomain,
    constraints: tuple[GradeConstraint, ...],
    assignments: Mapping[int | str, int],
) -> GradeCertificate:
    variable_indices = _var_index_map(constraints, assignments)
    ordered_assignments = tuple(sorted(assignments.items(), key=lambda item: _var_sort_key(item[0])))
    claims = (domain.value, constraints, ordered_assignments)
    claims_digest = hashlib.sha256(repr(claims).encode("utf-8")).hexdigest()
    module_name = "GradedInferenceCert"
    rho_arms = "".join(
        f"  | {idx} => {assignments[v]}\n"
        for v, idx in sorted(variable_indices.items(), key=lambda item: item[1])
        if v in assignments
    )
    lines = [
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        # REUSE-IgnoreEnd
        f"(* Grade inference claims SHA-256: {claims_digest} *)",
        "From Stdlib Require Import List Arith.PeanoNat Bool.Bool.",
        "Require Import graded_pure graded_domains graded_semiring.",
        "Import ListNotations GradedDomains GradedSemiring.",
        "",
        f"Module {module_name}.",
        "",
        "Definition rho_witness (x : nat) : nat :=",
        "  match x with",
        f"{rho_arms}  | _ => 0",
        "  end.",
        "",
    ]
    theorem_names: list[str] = []
    for idx, c in enumerate(constraints):
        effective_op = _effective_op(c.op, domain)
        theorem_name = f"constraint_{idx}"
        theorem_names.append(theorem_name)
        can_generalize = (
            not _has_join(c.lhs)
            and not _has_join(c.rhs)
            and domain in {InferenceDomain.NAT_EXACT, InferenceDomain.LINEAR, InferenceDomain.NAT_BOUND}
        )
        lhs_poly = _expr_to_poly(c.lhs, domain)
        rhs_poly = _expr_to_poly(c.rhs, domain)
        universal_eq = (
            can_generalize
            and lhs_poly is not None
            and rhs_poly is not None
            and _poly_eq(lhs_poly, rhs_poly)
        )
        universal_le = (
            can_generalize
            and effective_op == "le"
            and lhs_poly is not None
            and rhs_poly is not None
            and _coefficientwise_le(lhs_poly, rhs_poly)
        )
        if universal_eq:
            lhs_grade = emit_grade_gallina(c.lhs, variable_indices)
            rhs_grade = emit_grade_gallina(c.rhs, variable_indices)
            lines.extend([
                f"Theorem {theorem_name} : forall rho,",
                f"  eval_grade rho {lhs_grade} = eval_grade rho {rhs_grade}.",
                "Proof.",
                "  intro rho. apply grade_eqb_sound. vm_compute. reflexivity.",
                "Qed.",
                "",
            ])
        elif universal_le:
            lhs_grade = emit_grade_gallina(c.lhs, variable_indices)
            rhs_grade = emit_grade_gallina(c.rhs, variable_indices)
            lines.extend([
                f"Theorem {theorem_name} : forall rho,",
                f"  eval_grade rho {lhs_grade} <= eval_grade rho {rhs_grade}.",
                "Proof.",
                "  intro rho. apply grade_leb_sound. vm_compute. reflexivity.",
                "Qed.",
                "",
            ])
        else:
            lhs_nat = _emit_nat_expr(c.lhs, variable_indices, domain)
            rhs_nat = _emit_nat_expr(c.rhs, variable_indices, domain)
            if domain == InferenceDomain.NAT_EXACT:
                lines.extend([
                    f"Theorem {theorem_name} : @allows NatExact ({lhs_nat}) ({rhs_nat}).",
                    "Proof.",
                    "  cbn. vm_compute. reflexivity.",
                    "Qed.",
                    "",
                ])
            elif domain == InferenceDomain.LINEAR:
                lines.extend([
                    f"Theorem {theorem_name} : ({lhs_nat}) = ({rhs_nat}).",
                    "Proof.",
                    "  vm_compute. reflexivity.",
                    "Qed.",
                    "",
                ])
            elif domain == InferenceDomain.NAT_BOUND:
                if effective_op == "eq":
                    lines.extend([
                        f"Theorem {theorem_name} : ({lhs_nat}) = ({rhs_nat}).",
                        "Proof.",
                        "  vm_compute. reflexivity.",
                        "Qed.",
                        "",
                    ])
                else:
                    lines.extend([
                        f"Theorem {theorem_name} : @allows NatBound ({lhs_nat}) ({rhs_nat}).",
                        "Proof.",
                        "  cbn. apply Nat.leb_le. vm_compute. reflexivity.",
                        "Qed.",
                        "",
                    ])
            elif domain == InferenceDomain.AFFINE:
                if effective_op == "eq":
                    lines.extend([
                        f"Theorem {theorem_name} : ({lhs_nat}) = ({rhs_nat}) /\\ ({rhs_nat}) <= 1.",
                        "Proof.",
                        "  split; [vm_compute; reflexivity | apply Nat.leb_le; vm_compute; reflexivity].",
                        "Qed.",
                        "",
                    ])
                else:
                    lines.extend([
                        f"Theorem {theorem_name} : ({lhs_nat}) <= ({rhs_nat}) /\\ ({rhs_nat}) <= 1.",
                        "Proof.",
                        "  split; apply Nat.leb_le; vm_compute; reflexivity.",
                        "Qed.",
                        "",
                    ])
            else:
                # Presence
                lhs_presence = f"(negb (Nat.eqb ({lhs_nat}) 0))"
                rhs_presence = f"(negb (Nat.eqb ({rhs_nat}) 0))"
                if effective_op == "eq":
                    lines.extend([
                        f"Theorem {theorem_name} : ({lhs_presence}) = ({rhs_presence}).",
                        "Proof.",
                        "  vm_compute. reflexivity.",
                        "Qed.",
                        "",
                    ])
                else:
                    lines.extend([
                        f"Theorem {theorem_name} : @allows Presence ({lhs_presence}) ({rhs_presence}).",
                        "Proof.",
                        f"  apply (proj2 (reflect_iff _ _ (allows_reflect Presence ({lhs_presence}) ({rhs_presence})))).",
                        "  vm_compute. reflexivity.",
                        "Qed.",
                        "",
                    ])

    lines.append(f"End {module_name}.")
    gallina = "\n".join(lines) + "\n"
    digest = hashlib.sha256(gallina.encode("utf-8")).hexdigest()
    return GradeCertificate(
        domain=domain,
        assignments=dict(assignments),
        constraints=constraints,
        gallina=gallina,
        module_name=module_name,
        theorem_names=tuple(theorem_names),
        source_sha256=digest,
    )


def replay_semiring_proof(
    gallina: str,
    unit_name: str,
    theorem_count: int,
    module_name: str,
    error_context: str,
    *,
    theorem_names: Sequence[str] = (),
    prefix: str = "holdfast-semiring-",
    timeout: int = 60,
) -> list[str]:
    """Replay a semiring-based Rocq module and audit ``Print Assumptions`` for zero axioms."""
    root = Path(__file__).resolve().parents[2]
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix=prefix) as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_repo_units(root, directory, _ROCQ_SUPPORT, compiler=compiler)
        unit = directory / unit_name
        audit_lines = [f"Print Assumptions {module_name}.{name}." for name in theorem_names]
        unit.write_text(
            gallina + ("\n".join(audit_lines) + "\n" if audit_lines else ""),
            encoding="utf-8",
            newline="\n",
        )
        compiled = rocq_cache.compile_cached_unit(
            directory,
            unit.name,
            compiler=compiler,
            timeout=timeout,
        )
        if compiled.returncode != 0:
            raise ValueError(f"{error_context}: {compiled.stderr.strip()}")
        return solver_ledger.audit(compiled.stdout, theorem_count, module_name, ())


def verify_certificate(certificate: GradeCertificate) -> list[str]:
    """Replay a :class:`GradeCertificate` through Rocq and audit for zero axioms."""
    expected = _emit_certificate(certificate.domain, certificate.constraints, certificate.assignments)
    if certificate != expected:
        raise ValueError("grade inference certificate does not match its declared claims")
    if not certificate.theorem_names:
        return []
    return replay_semiring_proof(
        certificate.gallina,
        "InferenceCertificate.v",
        len(certificate.theorem_names),
        certificate.module_name,
        "Rocq rejected grade inference certificate",
        theorem_names=certificate.theorem_names,
        prefix="holdfast-grade-infer-",
    )


def solve_constraints(
    constraints: Sequence[GradeConstraint],
    domain: str | InferenceDomain | graded_source.GradeDomain,
    *,
    metas: Sequence[GradeMeta] = (),
    max_steps: int = 256,
    verify_rocq: bool = False,
) -> InferenceResult:
    """Deterministically solve grade constraints and emit a replayable Rocq certificate."""
    if max_steps < 1:
        raise ValueError(f"max_steps must be positive, got {max_steps}")
    resolved_domain = coerce_domain(domain)
    constraint_tuple = tuple(constraints)

    domain_err = _constraint_domain_check(constraint_tuple, metas, resolved_domain)
    if domain_err is not None:
        return InferenceResult(
            status="inconsistent",
            domain=resolved_domain,
            assignments={},
            residuals=(domain_err,),
            certificate=None,
            steps_used=0,
        )

    constrained_ids: set[int | str] = set()
    for c in constraint_tuple:
        constrained_ids |= expr_vars(c.lhs) | expr_vars(c.rhs)

    active = [
        _ActiveConstraint(c, c.lhs, _effective_op(c.op, resolved_domain), c.rhs)
        for c in constraint_tuple
    ]
    concrete: dict[int | str, int] = {}
    symbolic: dict[int | str, GradeExpr] = {}
    steps = 0

    def _apply_substitutions(expr: GradeExpr) -> GradeExpr:
        if isinstance(expr, GradeLit):
            return expr
        if isinstance(expr, GradeVar):
            key = expr.var_id
            return GradeLit(concrete[key]) if key in concrete else symbolic.get(key, expr)
        return type(expr)(_apply_substitutions(expr.lhs), _apply_substitutions(expr.rhs))

    while active:
        progress = False
        next_active: list[_ActiveConstraint] = []

        for idx, item in enumerate(active):
            steps += 1
            if steps > max_steps:
                remaining_items = active[idx:]
                residuals = tuple(
                    ResidualGoal(
                        rem.original,
                        "budget_exhausted",
                        f"solver exceeded max_steps={max_steps}",
                        tuple(sorted(expr_vars(rem.lhs) | expr_vars(rem.rhs), key=_var_sort_key)),
                        rem.original.origin_span,
                    )
                    for rem in remaining_items
                )
                return InferenceResult(
                    status="budget_exhausted",
                    domain=resolved_domain,
                    assignments=dict(concrete),
                    residuals=residuals,
                    certificate=None,
                    steps_used=steps - 1,
                )
            lhs = _apply_substitutions(item.lhs)
            rhs = _apply_substitutions(item.rhs)
            lhs, lhs_join_error = _simplify_joins(lhs, resolved_domain)
            rhs, rhs_join_error = _simplify_joins(rhs, resolved_domain)
            if lhs_join_error is not None or rhs_join_error is not None:
                return InferenceResult(
                    status="inconsistent",
                    domain=resolved_domain,
                    assignments=dict(concrete),
                    residuals=(
                        ResidualGoal(
                            item.original,
                            "inconsistent",
                            lhs_join_error or rhs_join_error or "inconsistent branch join",
                            tuple(sorted(expr_vars(lhs) | expr_vars(rhs), key=_var_sort_key)),
                            item.original.origin_span,
                        ),
                    ),
                    certificate=None,
                    steps_used=steps,
                )
            # Split GradeJoin(a, b) <= rhs into (a <= rhs) and (b <= rhs) for bounded domains.
            if (
                not domain_is_exact(resolved_domain)
                and item.op == "le"
                and isinstance(lhs, GradeJoin)
            ):
                next_active.append(_ActiveConstraint(item.original, lhs.lhs, "le", rhs))
                next_active.append(_ActiveConstraint(item.original, lhs.rhs, "le", rhs))
                progress = True
                continue

            if lhs != item.lhs or rhs != item.rhs:
                progress = True

            # Concrete evaluation check when all variables are resolved.
            lhs_value = _eval_concrete(lhs, concrete, resolved_domain)
            rhs_value = _eval_concrete(rhs, concrete, resolved_domain)
            if lhs_value is not None and rhs_value is not None:
                if not _allows_concrete(resolved_domain, item.op, lhs_value, rhs_value):
                    return InferenceResult(
                        status="inconsistent",
                        domain=resolved_domain,
                        assignments=dict(concrete),
                        residuals=(
                            ResidualGoal(
                                item.original,
                                "inconsistent",
                                f"constraint {lhs_value} {item.op} {rhs_value} fails in {resolved_domain.value}",
                                tuple(sorted(expr_vars(lhs) | expr_vars(rhs), key=_var_sort_key)),
                                item.original.origin_span,
                            ),
                        ),
                        certificate=None,
                        steps_used=steps,
                    )
                progress = True
                continue

            lhs_poly = _expr_to_poly(lhs, resolved_domain)
            rhs_poly = _expr_to_poly(rhs, resolved_domain)
            if lhs_poly is not None and rhs_poly is not None:
                if (item.op == "eq" and _poly_eq(lhs_poly, rhs_poly)) or (
                    item.op == "le"
                    and not domain_is_exact(resolved_domain)
                    and _coefficientwise_le(lhs_poly, rhs_poly)
                ):
                    progress = True
                    continue

                if item.op == "eq" and resolved_domain != InferenceDomain.PRESENCE:
                    resolved, new_assignments, substitution, err = _resolve_linear_equality(
                        lhs_poly, rhs_poly, resolved_domain,
                    )
                    if err is not None:
                        return InferenceResult(
                            status="inconsistent",
                            domain=resolved_domain,
                            assignments=dict(concrete),
                            residuals=(
                                ResidualGoal(
                                    item.original,
                                    "inconsistent",
                                    err,
                                    tuple(sorted(expr_vars(lhs) | expr_vars(rhs), key=_var_sort_key)),
                                    item.original.origin_span,
                                ),
                            ),
                            certificate=None,
                            steps_used=steps,
                        )
                    if resolved:
                        for v, val in new_assignments.items():
                            if v in concrete and concrete[v] != val:
                                return InferenceResult(
                                    status="inconsistent",
                                    domain=resolved_domain,
                                    assignments=dict(concrete),
                                    residuals=(
                                        ResidualGoal(
                                            item.original,
                                            "inconsistent",
                                            f"conflicting values for {v!r}: {concrete[v]} vs {val}",
                                            (v,),
                                            item.original.origin_span,
                                        ),
                                    ),
                                    certificate=None,
                                    steps_used=steps,
                                )
                            concrete[v] = val
                        if substitution is not None:
                            symbolic_id, replacement = substitution
                            if symbolic_id not in symbolic and symbolic_id not in concrete:
                                symbolic[symbolic_id] = replacement
                        progress = True
                        continue

                # Equal constants in sum(c_i * x_i) + const_l <= const_r force bounded x_i to zero.
                if (
                    item.op == "le"
                    and resolved_domain in {InferenceDomain.NAT_BOUND, InferenceDomain.AFFINE}
                ):
                    lhs_linear = _linear_components(lhs_poly)
                    rhs_linear = _linear_components(rhs_poly)
                    if lhs_linear is not None and rhs_linear is not None:
                        lhs_const, lhs_coeffs = lhs_linear
                        rhs_const, rhs_coeffs = rhs_linear
                        if lhs_coeffs and not rhs_coeffs:
                            if lhs_const > rhs_const:
                                return InferenceResult(
                                    status="inconsistent",
                                    domain=resolved_domain,
                                    assignments=dict(concrete),
                                    residuals=(
                                        ResidualGoal(
                                            item.original,
                                            "inconsistent",
                                            f"unsatisfiable inequality: left side >= {lhs_const} > {rhs_const}",
                                            tuple(sorted(lhs_coeffs, key=_var_sort_key)),
                                            item.original.origin_span,
                                        ),
                                    ),
                                    certificate=None,
                                    steps_used=steps,
                                )
                            if lhs_const == rhs_const:
                                for v in lhs_coeffs:
                                    if v in concrete and concrete[v] != 0:
                                        return InferenceResult(
                                            status="inconsistent",
                                            domain=resolved_domain,
                                            assignments=dict(concrete),
                                            residuals=(
                                                ResidualGoal(
                                                    item.original,
                                                    "inconsistent",
                                                    f"conflicting values for {v!r}: {concrete[v]} vs 0",
                                                    (v,),
                                                    item.original.origin_span,
                                                ),
                                            ),
                                            certificate=None,
                                            steps_used=steps,
                                        )
                                    concrete[v] = 0
                                progress = True
                                continue

            next_active.append(_ActiveConstraint(item.original, lhs, item.op, rhs))

        if resolved_domain == InferenceDomain.PRESENCE and next_active:
            next_active, presence_assignments, presence_error = _propagate_presence(next_active)
            if presence_error is not None:
                return InferenceResult(
                    status="inconsistent",
                    domain=resolved_domain,
                    assignments=dict(concrete),
                    residuals=(
                        ResidualGoal(None, "inconsistent", presence_error, (), ()),
                    ),
                    certificate=None,
                    steps_used=steps,
                )
            for v, val in presence_assignments.items():
                if v in concrete and concrete[v] != val:
                    return InferenceResult(
                        status="inconsistent",
                        domain=resolved_domain,
                        assignments=dict(concrete),
                        residuals=(
                            ResidualGoal(
                                None,
                                "inconsistent",
                                f"conflicting Presence values for {v!r}: {concrete[v]} vs {val}",
                                (v,),
                                (),
                            ),
                        ),
                        certificate=None,
                        steps_used=steps,
                    )
                if v not in concrete:
                    concrete[v] = val
                    progress = True

        # Resolve symbolic substitutions whose RHS variables became concrete.
        for symbolic_id in list(symbolic):
            rhs_value = _eval_concrete(symbolic[symbolic_id], concrete, resolved_domain)
            if rhs_value is not None:
                if resolved_domain == InferenceDomain.AFFINE and rhs_value > 1:
                    return InferenceResult(
                        status="inconsistent",
                        domain=resolved_domain,
                        assignments=dict(concrete),
                        residuals=(
                            ResidualGoal(
                                None,
                                "inconsistent",
                                f"affine variable {symbolic_id!r} resolved to {rhs_value} > 1",
                                (symbolic_id,),
                                (),
                            ),
                        ),
                        certificate=None,
                        steps_used=steps,
                    )
                concrete[symbolic_id] = rhs_value
                del symbolic[symbolic_id]
                progress = True

        active = next_active
        if not progress:
            break

    # Resolve any remaining bounded inequalities when domain admits minimal satisfying assignments.
    if active and not domain_is_exact(resolved_domain):
        all_meta_ids = constrained_ids | {m.id for m in metas}
        if resolved_domain == InferenceDomain.PRESENCE:
            # In Presence, remaining x <= y or x <= 1 permits zero.
            bounded_ok = True
            trial = dict(concrete)
            for v in sorted(all_meta_ids, key=_var_sort_key):
                if v not in trial and v not in symbolic:
                    trial[v] = 0
            # Assign zero only to variables outside unresolved equalities and lower bounds.
            if any(item.op == "eq" for item in active):
                bounded_ok = False
            else:
                for item in active:
                    lhs_value = _eval_concrete(item.lhs, trial, resolved_domain)
                    rhs_value = _eval_concrete(item.rhs, trial, resolved_domain)
                    if lhs_value is None or rhs_value is None or not _allows_concrete(
                        resolved_domain, item.op, lhs_value, rhs_value,
                    ):
                        bounded_ok = False
                        break
            if bounded_ok and not any(
                isinstance(item.lhs, GradeLit) and item.lhs.value > 0 for item in active
            ):
                # Variables in active x <= y need an explicit upper bound.
                has_free_var_pair = any(
                    isinstance(item.lhs, GradeVar) and isinstance(item.rhs, GradeVar)
                    for item in active
                )
                if not has_free_var_pair:
                    concrete = trial
                    active = []
        else:
            solved_bounds, bound_err, steps = _solve_bounded_inequalities(
                active, resolved_domain, all_meta_ids, concrete, steps, max_steps
            )
            if bound_err is not None:
                return InferenceResult(
                    status=bound_err.kind if bound_err.kind in {"inconsistent", "budget_exhausted"} else "residual",
                    domain=resolved_domain,
                    assignments=dict(concrete),
                    residuals=(bound_err,),
                    certificate=None,
                    steps_used=steps,
                )
            if solved_bounds is not None:
                concrete = solved_bounds
                active = []

    if active:
        residuals = tuple(_classify_residual(item, resolved_domain) for item in active)
        return InferenceResult(
            status="residual",
            domain=resolved_domain,
            assignments=dict(concrete),
            residuals=residuals,
            certificate=None,
            steps_used=steps,
        )

    # Check if declared metas remain completely unconstrained by any constraint.
    unconstrained = [
        m for m in metas
        if m.id not in concrete and m.id not in symbolic and m.id not in constrained_ids
    ]
    if unconstrained:
        residuals = tuple(
            ResidualGoal(
                None,
                "underconstrained",
                f"metavariable {m.id!r} has no constraints",
                (m.id,),
                m.span,
            )
            for m in unconstrained
        )
        return InferenceResult(
            status="residual",
            domain=resolved_domain,
            assignments=dict(concrete),
            residuals=residuals,
            certificate=None,
            steps_used=steps,
        )

    # Final check on symbolic substitutions whose RHS still contains unsolved metavariables.
    if symbolic:
        unresolved_vars = tuple(sorted(symbolic, key=_var_sort_key))
        return InferenceResult(
            status="residual",
            domain=resolved_domain,
            assignments=dict(concrete),
            residuals=(
                ResidualGoal(
                    None,
                    "underconstrained",
                    f"underconstrained metavariables: {unresolved_vars}",
                    unresolved_vars,
                    (),
                ),
            ),
            certificate=None,
            steps_used=steps,
        )

    # Assign 0 to bounded metas with universally satisfied constraints, e.g. 0 <= m.
    if not domain_is_exact(resolved_domain):
        for m in metas:
            if m.id not in concrete and m.id not in symbolic:
                concrete[m.id] = 0

    # Verify all constraints concretely when assignments exist, and universally otherwise.
    for c in constraint_tuple:
        lhs_value = _eval_concrete(c.lhs, concrete, resolved_domain)
        rhs_value = _eval_concrete(c.rhs, concrete, resolved_domain)
        effective_op = _effective_op(c.op, resolved_domain)
        if lhs_value is not None and rhs_value is not None and not _allows_concrete(
            resolved_domain, effective_op, lhs_value, rhs_value,
        ):
            return InferenceResult(
                status="inconsistent",
                domain=resolved_domain,
                assignments=dict(concrete),
                residuals=(
                    ResidualGoal(
                        c,
                        "inconsistent",
                        f"final verification failed: {lhs_value} {effective_op} {rhs_value} in {resolved_domain.value}",
                        tuple(sorted(expr_vars(c.lhs) | expr_vars(c.rhs), key=_var_sort_key)),
                        c.origin_span,
                    ),
                ),
                certificate=None,
                steps_used=steps,
            )

    certificate = _emit_certificate(resolved_domain, constraint_tuple, concrete)
    if verify_rocq:
        verify_certificate(certificate)

    return InferenceResult(
        status="solved",
        domain=resolved_domain,
        assignments=dict(concrete),
        residuals=(),
        certificate=certificate,
        steps_used=steps,
    )


def parse_rocq_assumptions_count(gallina: str) -> int:
    """Count declared axioms in emitted Gallina using :mod:`toolchain.solver_ledger`."""
    return len(solver_ledger.ledger(gallina))


_SANITY_IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
