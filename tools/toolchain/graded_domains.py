# SPDX-License-Identifier: Apache-2.0
"""Grade domain specifications and symbolic grade expressions."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from enum import StrEnum
from typing import TYPE_CHECKING, cast, override

from toolchain.elaborate_types import Node

if TYPE_CHECKING:
    from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder


class GradeDomain(StrEnum):
    """Built-in grade semiring domains verified in Rocq."""

    EXACT = "NatExact"
    BOUND = "NatBound"
    PRESENCE = "Presence"
    LINEAR = "Linear"
    AFFINE = "Affine"
    SECURITY = "SecurityLoHi"


@dataclass(frozen=True)
class _DomainSpec:
    domain: GradeDomain
    rocq_domain: str
    base_domain: str
    checker_name: str
    soundness_theorem: str
    label: str
    subgraded: bool
    grade_type: str
    zero: str
    one: str
    many: str | None = None
    sample_values: tuple[str, ...] = ()


_DOMAIN_SPECS: dict[GradeDomain, _DomainSpec] = {
    GradeDomain.EXACT: _DomainSpec(
        domain=GradeDomain.EXACT,
        rocq_domain="NatExactJoin",
        base_domain="NatExact",
        checker_name="source_check_core",
        soundness_theorem="source_check_core_sound",
        label="exact",
        subgraded=False,
        grade_type="nat",
        zero="0",
        one="1",
        sample_values=("0", "1", "2"),
    ),
    GradeDomain.BOUND: _DomainSpec(
        domain=GradeDomain.BOUND,
        rocq_domain="NatBoundJoin",
        base_domain="NatBound",
        checker_name="source_check_core_sub",
        soundness_theorem="source_check_core_sub_sound",
        label="bounded",
        subgraded=True,
        grade_type="nat",
        zero="0",
        one="1",
        sample_values=("0", "1", "2"),
    ),
    GradeDomain.PRESENCE: _DomainSpec(
        domain=GradeDomain.PRESENCE,
        rocq_domain="PresenceJoin",
        base_domain="Presence",
        checker_name="source_check_core_sub",
        soundness_theorem="source_check_core_sub_sound",
        label="presence",
        subgraded=True,
        grade_type="bool",
        zero="false",
        one="true",
        many="true",
        sample_values=("false", "true"),
    ),
    GradeDomain.LINEAR: _DomainSpec(
        domain=GradeDomain.LINEAR,
        rocq_domain="LinearDomain",
        base_domain="LinearBase",
        checker_name="source_check_core",
        soundness_theorem="source_check_core_sound",
        label="linear",
        subgraded=False,
        grade_type="lin_grade",
        zero="LZero",
        one="LOne",
        many="LMany",
        sample_values=("LZero", "LOne", "LMany"),
    ),
    GradeDomain.AFFINE: _DomainSpec(
        domain=GradeDomain.AFFINE,
        rocq_domain="AffineDomain",
        base_domain="AffineBase",
        checker_name="source_check_core_sub",
        soundness_theorem="source_check_core_sub_sound",
        label="affine",
        subgraded=True,
        grade_type="aff_grade",
        zero="AZero",
        one="AOne",
        many="AMany",
        sample_values=("AZero", "AOne", "AMany"),
    ),
    GradeDomain.SECURITY: _DomainSpec(
        domain=GradeDomain.SECURITY,
        rocq_domain="SecurityLoHi",
        base_domain="SecurityBase",
        checker_name="source_check_core_sub",
        soundness_theorem="source_check_core_sub_sound",
        label="security",
        subgraded=True,
        grade_type="sec_grade",
        zero="Lo",
        one="Hi",
        many="Hi",
        sample_values=("Lo", "Hi"),
    ),
}


@dataclass(frozen=True)
class CustomDomainSpec:
    """A declared name whose operations match a checked built-in domain."""

    name: str
    projection: GradeDomain

    @property
    def one_expr(self) -> str:
        return _DOMAIN_SPECS[self.projection].one


_PRIMITIVES = frozenset({"Nat", "bool", "Vec", "Type", *GradeDomain})

_BOUND_ZERO_VALUES = {"0", "false", "LZero", "AZero", "Lo"}


def _name(node: object) -> str:
    n = cast("Node", node)
    inner = n.get("name")
    if isinstance(inner, dict):
        return cast("str", inner["text"])
    return cast("str", n["text"])


def _nat_val(node: Node) -> int:
    raw = node["value"]
    if isinstance(raw, int):
        return raw
    if isinstance(raw, str):
        return int(raw)
    raise ValueError(f"invalid nat literal value {raw!r}")


def _type_arg(node: Node) -> Node:
    return cast("Node", node["type"]) if node["kind"] == "type_argument" else node


def _span(node: Node) -> list[int]:
    return cast("list[int]", node["span"])


def _domain_spec(domain: GradeDomain | CustomDomainSpec) -> _DomainSpec:
    return _DOMAIN_SPECS[domain.projection if isinstance(domain, CustomDomainSpec) else domain]


def _domain_expression(node: Node, parameters: tuple[str, ...]) -> object:
    """Compare primitive operations modulo parentheses and parameter names."""
    match node:
        case {"kind": "group", "value": value}:
            return _domain_expression(cast("Node", value), parameters)
        case {"kind": "nat", "suffix": "", "value": value}:
            return str(value)
        case {"kind": "bool", "value": value}:
            return "true" if value else "false"
        case {"kind": "name", "name": {"text": str(name)}} if name in parameters:
            return parameters.index(name)
        case {"kind": "unary", "operator": {"text": op}, "value": value}:
            return op, _domain_expression(cast("Node", value), parameters)
        case {"kind": "binary", "operator": {"text": op}, "left": left, "right": right}:
            return (op, _domain_expression(cast("Node", left), parameters),
                    _domain_expression(cast("Node", right), parameters))
        case _:
            return None


def _project_domain(protocol: _SurfaceSyntaxDecoder, declaration: Node) -> CustomDomainSpec:
    """Recognize only the [checked operations](../rocq/graded_domains.v) in source."""
    name = _name(declaration["name"])
    if name in GradeDomain or declaration["generics"] or declaration["contracts"]:
        raise protocol.error("unsupported", f"unsupported grade domain declaration '{name}'", declaration)
    entries: dict[str, Node] = {}
    for entry in cast("list[Node]", declaration["entries"]):
        role = cast("str", entry["role"])
        if role in entries:
            raise protocol.error("protocol", f"duplicate '{role}' entry in domain '{name}'", entry)
        entries[role] = cast("Node", entry["value"])

    carrier = entries.get("carrier")
    match carrier:
        case {"kind": "type", "arguments": [], "name": {"text": "Nat"}}:
            projection = GradeDomain.BOUND
            expected = {"add": ("+", 0, 1), "mul": ("*", 0, 1), "admits": ("<=", 0, 1), "interpret": 0}
        case {"kind": "type", "arguments": [], "name": {"text": "bool"}}:
            projection = GradeDomain.PRESENCE
            expected = {"add": ("||", 0, 1), "mul": ("&&", 0, 1),
                        "admits": ("||", ("!", 0), 1), "interpret": ("!=", 0, "0")}
        case _:
            raise protocol.error("unsupported", f"unsupported carrier for grade domain '{name}'", carrier or declaration)
    spec = _domain_spec(projection)
    for role, shape in {"zero": spec.zero, "one": spec.one, **expected, "laws": "true"}.items():
        value = entries.get(role)
        if value is None:
            if role in {"interpret", "laws"}:
                continue
            raise protocol.error("type", f"domain '{name}' requires a '{role}' entry", declaration)
        parameters: tuple[str, ...] = ()
        body = value
        if role in expected:
            params = cast("list[Node]", value["parameters"]) if value["kind"] == "lambda" else []
            parameters = tuple(_name(p["name"]) for p in params)
            arity = 1 if role == "interpret" else 2
            param_type = "Nat" if role == "interpret" else _name(carrier["name"])
            if (len(params) != arity or len(set(parameters)) != arity or "_" in parameters
                    or any(p["grade"] is not None or p.get("const") or not _domain_parameter(p, param_type) for p in params)):
                raise protocol.error("unsupported", f"unsupported '{role}' parameters in grade domain '{name}'", value)
            body = cast("Node", value["body"])
        if _domain_expression(body, parameters) != shape:
            raise protocol.error(
                "unsupported", f"grade domain '{name}' requires '{role}' to match {projection.value}", value,
            )
    return CustomDomainSpec(name, projection)


def _domain_parameter(node: Node, expected: str) -> bool:
    match node["type"]:
        case {"kind": "type", "arguments": [], "name": {"text": name}}:
            return name == expected
        case _:
            return False


def domain_carrier_key(domain: GradeDomain) -> str:
    """Return the Gallina carrier key (``nat``, ``bool``, ...) for built-in ``domain``."""
    return _DOMAIN_SPECS[domain].grade_type


def _rocq_grade_sort_value(domain: GradeDomain | CustomDomainSpec, raw_lit: int | bool | str) -> str:
    if isinstance(domain, CustomDomainSpec):
        domain = domain.projection
    spec = _domain_spec(domain)
    if domain in (GradeDomain.EXACT, GradeDomain.BOUND):
        if isinstance(raw_lit, bool):
            return "1" if raw_lit else "0"
        if isinstance(raw_lit, int):
            return str(raw_lit)
        if raw_lit in {"zero", "0"}:
            return "0"
        if raw_lit in {"one", "1"}:
            return "1"
        if raw_lit.isdigit():
            return raw_lit
        raise ValueError(f"invalid natural grade literal {raw_lit!r}")
    if domain == GradeDomain.PRESENCE:
        if isinstance(raw_lit, bool):
            return "true" if raw_lit else "false"
        if isinstance(raw_lit, int):
            return "true" if raw_lit > 0 else "false"
        low = raw_lit.lower()
        if low in {"0", "false", "zero"}:
            return "false"
        if low in {"1", "true", "one", "many"}:
            return "true"
        if raw_lit.isdigit():
            return "true" if int(raw_lit) > 0 else "false"
        raise ValueError(f"invalid presence grade literal {raw_lit!r}")
    if domain == GradeDomain.LINEAR:
        if isinstance(raw_lit, bool):
            return "LOne" if raw_lit else "LZero"
        if isinstance(raw_lit, int):
            return "LZero" if raw_lit == 0 else ("LOne" if raw_lit == 1 else "LMany")
        mapping = {"0": "LZero", "zero": "LZero", "lzero": "LZero",
                   "1": "LOne", "one": "LOne", "lone": "LOne",
                   "many": "LMany", "lmany": "LMany"}
        key = raw_lit.lower()
        if key in mapping:
            return mapping[key]
        if raw_lit.isdigit():
            return _rocq_grade_sort_value(domain, int(raw_lit))
        raise ValueError(f"invalid linear grade literal {raw_lit!r}")
    if domain == GradeDomain.AFFINE:
        if isinstance(raw_lit, bool):
            return "AOne" if raw_lit else "AZero"
        if isinstance(raw_lit, int):
            return "AZero" if raw_lit == 0 else ("AOne" if raw_lit == 1 else "AMany")
        mapping = {"0": "AZero", "zero": "AZero", "azero": "AZero",
                   "1": "AOne", "one": "AOne", "aone": "AOne",
                   "many": "AMany", "amany": "AMany"}
        key = raw_lit.lower()
        if key in mapping:
            return mapping[key]
        if raw_lit.isdigit():
            return _rocq_grade_sort_value(domain, int(raw_lit))
        raise ValueError(f"invalid affine grade literal {raw_lit!r}")
    if domain == GradeDomain.SECURITY:
        if isinstance(raw_lit, bool):
            return "Hi" if raw_lit else "Lo"
        if isinstance(raw_lit, int):
            return "Lo" if raw_lit == 0 else "Hi"
        mapping = {"0": "Lo", "zero": "Lo", "lo": "Lo", "low": "Lo", "false": "Lo",
                   "1": "Hi", "one": "Hi", "hi": "Hi", "high": "Hi", "many": "Hi", "true": "Hi"}
        key = raw_lit.lower()
        if key in mapping:
            return mapping[key]
        if raw_lit.isdigit():
            return _rocq_grade_sort_value(domain, int(raw_lit))
        raise ValueError(f"invalid security grade literal {raw_lit!r}")
    return spec.zero


def _add_grades(domain: GradeDomain | CustomDomainSpec, a: str, b: str) -> str:
    if isinstance(domain, CustomDomainSpec):
        domain = domain.projection
    if domain in (GradeDomain.EXACT, GradeDomain.BOUND):
        if a.isdigit() and b.isdigit():
            return str(int(a) + int(b))
        return f"({a} + {b})"
    if domain == GradeDomain.PRESENCE:
        return "true" if ("true" in (a, b)) else ("false" if a == "false" and b == "false" else f"({a} || {b})")
    if domain == GradeDomain.LINEAR:
        if a == "LZero":
            return b
        if b == "LZero":
            return a
        return "LMany"
    if domain == GradeDomain.AFFINE:
        if a == "AZero":
            return b
        if b == "AZero":
            return a
        return "AMany"
    return "Hi" if ("Hi" in (a, b)) else "Lo"


def _mul_grades(domain: GradeDomain | CustomDomainSpec, a: str, b: str) -> str:
    if isinstance(domain, CustomDomainSpec):
        domain = domain.projection
    if domain in (GradeDomain.EXACT, GradeDomain.BOUND):
        if a.isdigit() and b.isdigit():
            return str(int(a) * int(b))
        return f"({a} * {b})"
    if domain == GradeDomain.PRESENCE:
        return "false" if ("false" in (a, b)) else ("true" if a == "true" and b == "true" else f"({a} && {b})")
    if domain == GradeDomain.LINEAR:
        if "LZero" in (a, b):
            return "LZero"
        if a == "LOne":
            return b
        if b == "LOne":
            return a
        return "LMany"
    if domain == GradeDomain.AFFINE:
        if "AZero" in (a, b):
            return "AZero"
        if a == "AOne":
            return b
        if b == "AOne":
            return a
        return "AMany"
    return "Hi" if (a == "Hi" and b == "Hi") else "Lo"


def _join_grades(domain: GradeDomain | CustomDomainSpec, a: str, b: str) -> str:
    if a == b:
        return a
    if isinstance(domain, CustomDomainSpec):
        domain = domain.projection
    if domain == GradeDomain.BOUND and a.isdigit() and b.isdigit():
        return str(max(int(a), int(b)))
    if domain == GradeDomain.PRESENCE:
        return "true" if ("true" in (a, b)) else "false"
    if domain == GradeDomain.AFFINE:
        order = {"AZero": 0, "AOne": 1, "AMany": 2}
        if a in order and b in order:
            return a if order[a] >= order[b] else b
    if domain == GradeDomain.SECURITY:
        return "Hi" if ("Hi" in (a, b)) else "Lo"
    return a


def _allows_concrete(domain: GradeDomain | CustomDomainSpec, actual: str, expected: str) -> bool:
    if actual == expected:
        return True
    if isinstance(domain, CustomDomainSpec):
        domain = domain.projection
    if domain == GradeDomain.BOUND and actual.isdigit() and expected.isdigit():
        return int(actual) <= int(expected)
    if domain == GradeDomain.PRESENCE:
        return actual == "false" or expected == "true"
    if domain == GradeDomain.AFFINE:
        order = {"AZero": 0, "AOne": 1, "AMany": 2}
        if actual in order and expected in order:
            return order[actual] <= order[expected]
    if domain == GradeDomain.SECURITY:
        return actual == "Lo" or expected == "Hi"
    return False


# ---------------------------------------------------------------------------
# Section 2: Typed Grade Expressions (GExpr)
# ---------------------------------------------------------------------------


class GExpr:
    """Symbolic or concrete grade semiring expression."""

    def has_var(self) -> bool:
        return False

    def has_hole(self) -> bool:
        return False


@dataclass(frozen=True)
class GLit(GExpr):
    value: int | bool | str

    @override
    def has_var(self) -> bool:
        return False


@dataclass(frozen=True)
class GVar(GExpr):
    name: str
    index: int

    @override
    def has_var(self) -> bool:
        return True


@dataclass(frozen=True)
class GAdd(GExpr):
    lhs: GExpr
    rhs: GExpr

    @override
    def has_var(self) -> bool:
        return self.lhs.has_var() or self.rhs.has_var()

    @override
    def has_hole(self) -> bool:
        return self.lhs.has_hole() or self.rhs.has_hole()


@dataclass(frozen=True)
class GMul(GExpr):
    lhs: GExpr
    rhs: GExpr

    @override
    def has_var(self) -> bool:
        return self.lhs.has_var() or self.rhs.has_var()

    @override
    def has_hole(self) -> bool:
        return self.lhs.has_hole() or self.rhs.has_hole()


@dataclass(frozen=True)
class GJoin(GExpr):
    lhs: GExpr
    rhs: GExpr

    @override
    def has_var(self) -> bool:
        return self.lhs.has_var() or self.rhs.has_var()

    @override
    def has_hole(self) -> bool:
        return self.lhs.has_hole() or self.rhs.has_hole()


@dataclass(frozen=True)
class GHole(GExpr):
    hole_id: str
    name: str
    span: tuple[int, ...] = ()

    @override
    def has_hole(self) -> bool:
        return True


def _gzero(domain: GradeDomain | CustomDomainSpec) -> GExpr:
    return GLit(_domain_spec(domain).zero)


def _gone(domain: GradeDomain | CustomDomainSpec) -> GExpr:
    return GLit(_domain_spec(domain).one)


def _is_gzero(expr: GExpr, domain: GradeDomain | CustomDomainSpec) -> bool:
    if isinstance(expr, GLit):
        lit = _rocq_grade_sort_value(domain, expr.value)
        return lit == _domain_spec(domain).zero
    return False


def _gexpr_subst(
    expr: GExpr,
    mapping: Mapping[str, GExpr],
    *,
    var_mapping: Mapping[str, GExpr] | None = None,
) -> GExpr:
    if isinstance(expr, GHole) and expr.hole_id in mapping:
        return mapping[expr.hole_id]
    if isinstance(expr, GVar) and var_mapping is not None and expr.name in var_mapping:
        return var_mapping[expr.name]
    if isinstance(expr, GAdd):
        return GAdd(
            _gexpr_subst(expr.lhs, mapping, var_mapping=var_mapping),
            _gexpr_subst(expr.rhs, mapping, var_mapping=var_mapping),
        )
    if isinstance(expr, GMul):
        return GMul(
            _gexpr_subst(expr.lhs, mapping, var_mapping=var_mapping),
            _gexpr_subst(expr.rhs, mapping, var_mapping=var_mapping),
        )
    if isinstance(expr, GJoin):
        return GJoin(
            _gexpr_subst(expr.lhs, mapping, var_mapping=var_mapping),
            _gexpr_subst(expr.rhs, mapping, var_mapping=var_mapping),
        )
    return expr


def _eval_gexpr(expr: GExpr, domain: GradeDomain | CustomDomainSpec,
                gvar_env: Mapping[int, str] | None = None) -> str:
    if isinstance(expr, GLit):
        return _rocq_grade_sort_value(domain, expr.value)
    if isinstance(expr, GVar):
        if gvar_env is None or expr.index not in gvar_env:
            raise ValueError(f"unbound symbolic grade variable '{expr.name}'")
        return gvar_env[expr.index]
    if isinstance(expr, GAdd):
        return _add_grades(domain, _eval_gexpr(expr.lhs, domain, gvar_env),
                           _eval_gexpr(expr.rhs, domain, gvar_env))
    if isinstance(expr, GMul):
        return _mul_grades(domain, _eval_gexpr(expr.lhs, domain, gvar_env),
                           _eval_gexpr(expr.rhs, domain, gvar_env))
    if isinstance(expr, GJoin):
        return _join_grades(domain, _eval_gexpr(expr.lhs, domain, gvar_env),
                            _eval_gexpr(expr.rhs, domain, gvar_env))
    raise ValueError(f"unsolved grade hole {expr!r}")


def _to_rocq_gexpr(expr: GExpr, domain: GradeDomain | CustomDomainSpec, rocq_dom: str = "_D") -> str:
    if isinstance(expr, GLit):
        return f"(@GLit {rocq_dom} {_rocq_grade_sort_value(domain, expr.value)})"
    if isinstance(expr, GVar):
        return f"(@GVar {rocq_dom} {expr.index})"
    if isinstance(expr, GAdd):
        return f"(@GAdd {rocq_dom} {_to_rocq_gexpr(expr.lhs, domain, rocq_dom)} {_to_rocq_gexpr(expr.rhs, domain, rocq_dom)})"
    if isinstance(expr, GMul):
        return f"(@GMul {rocq_dom} {_to_rocq_gexpr(expr.lhs, domain, rocq_dom)} {_to_rocq_gexpr(expr.rhs, domain, rocq_dom)})"
    raise ValueError(f"cannot serialize unsolved hole {expr!r}")




_MAX_BOUND_COMPARISONS = 256


def _bound_alternative_count(expr: GExpr) -> int:
    """Count polynomial alternatives up to the point where replay would exceed its budget."""
    if isinstance(expr, (GAdd, GMul, GJoin)):
        lhs = _bound_alternative_count(expr.lhs)
        rhs = _bound_alternative_count(expr.rhs)
        count = lhs + rhs if isinstance(expr, GJoin) else lhs * rhs
        return min(count, _MAX_BOUND_COMPARISONS + 1)
    return 1


def _to_rocq_bound_expr(expr: GExpr) -> str:
    match expr:
        case GAdd(lhs, rhs):
            ctor = "BoundAdd"
        case GMul(lhs, rhs):
            ctor = "BoundMul"
        case GJoin(lhs, rhs):
            ctor = "BoundMax"
        case _:
            return f"(BoundPoly {_to_rocq_gexpr(expr, GradeDomain.BOUND, 'NatBound')})"
    return f"({ctor} {_to_rocq_bound_expr(lhs)} {_to_rocq_bound_expr(rhs)})"


def _gexpr_add(lhs: GExpr, rhs: GExpr, domain: GradeDomain | CustomDomainSpec) -> GExpr:
    if _is_gzero(lhs, domain):
        return rhs
    if _is_gzero(rhs, domain):
        return lhs
    if isinstance(lhs, GLit) and isinstance(rhs, GLit):
        return GLit(_add_grades(domain, _rocq_grade_sort_value(domain, lhs.value),
                                _rocq_grade_sort_value(domain, rhs.value)))
    return GAdd(lhs, rhs)


def _gexpr_mul(lhs: GExpr, rhs: GExpr, domain: GradeDomain | CustomDomainSpec) -> GExpr:
    if _is_gzero(lhs, domain) or _is_gzero(rhs, domain):
        return _gzero(domain)
    if isinstance(lhs, GLit) and isinstance(rhs, GLit):
        return GLit(_mul_grades(domain, _rocq_grade_sort_value(domain, lhs.value),
                                _rocq_grade_sort_value(domain, rhs.value)))
    return GMul(lhs, rhs)


def _gexpr_join(lhs: GExpr, rhs: GExpr, domain: GradeDomain | CustomDomainSpec) -> GExpr:
    if lhs == rhs:
        return lhs
    if isinstance(lhs, GLit) and isinstance(rhs, GLit):
        return GLit(_join_grades(domain, _rocq_grade_sort_value(domain, lhs.value),
                                 _rocq_grade_sort_value(domain, rhs.value)))
    if domain in (GradeDomain.BOUND, GradeDomain.PRESENCE, GradeDomain.AFFINE, GradeDomain.SECURITY):
        if _is_gzero(lhs, domain):
            return rhs
        if _is_gzero(rhs, domain):
            return lhs
        if domain == GradeDomain.BOUND:
            return GJoin(lhs, rhs)
        if domain in (GradeDomain.PRESENCE, GradeDomain.SECURITY):
            return GAdd(lhs, rhs)
    return lhs


def _format_grade_atom(val: object) -> object:
    if isinstance(val, bool):
        return 1 if val else 0
    if isinstance(val, int):
        return val
    s = str(val)
    if s.isdigit():
        return int(s)
    return s
