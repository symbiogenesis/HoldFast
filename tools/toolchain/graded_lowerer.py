# SPDX-License-Identifier: Apache-2.0
"""HoldFast surface AST to graded typed core IR lowering."""

from __future__ import annotations

import contextlib
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from typing import cast

from toolchain import graded_demand_graph
from toolchain.elaborate_intrinsics import _IntrinsicsMixin
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import Node, definition_expression
from toolchain.graded_domains import (
    _BOUND_ZERO_VALUES,
    _PRIMITIVES,
    CustomDomainSpec,
    GAdd,
    GExpr,
    GHole,
    GLit,
    GMul,
    GradeDomain,
    GVar,
    _domain_spec,
    _eval_gexpr,
    _format_grade_atom,
    _gexpr_join,
    _gexpr_subst,
    _gone,
    _gzero,
    _is_gzero,
    _name,
    _nat_val,
    _project_domain,
    _rocq_grade_sort_value,
    _span,
    _type_arg,
)
from toolchain.graded_ir import (
    IRApp,
    IRBool,
    IRBoolVal,
    IRBox,
    IRIdx,
    IRIdxAdd,
    IRIdxCase,
    IRIdxFst,
    IRIdxLit,
    IRIdxProm,
    IRIdxSnd,
    IRIdxUnbox,
    IRIdxVar,
    IRIf,
    IRInd,
    IRInl,
    IRInr,
    IRLam,
    IRLet,
    IRLetBox,
    IRLetPair,
    IRMatchRecord,
    IRMatchSum,
    IRNat,
    IRNatVal,
    IRPair,
    IRPi,
    IRPromote,
    IRRecord,
    IRRecordMk,
    IRSigma,
    IRSum,
    IRTerm,
    IRTUnbox,
    IRTVar,
    IRTy,
    IRTypeVal,
    IRUniv,
    IRVar,
    IRVec,
    _collect_symbolic_type_obligations,
    _fill_omitted_r_and_pi,
    _IRAnalyzer,
    _serialize_gexpr_rocq,
    _solve_ir_grade_holes,
    _subst_gexpr_ty,
    _subst_uid_ty,
    _term_as_idx,
    _to_rocq_cterm,
    _to_rocq_cty,
)
from toolchain.surface_syntax import expanded_cases, pattern_grade

# ---------------------------------------------------------------------------
# Section 5: HoldFast Surface AST -> Typed Core IR Lowering
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _IRBinderMeta:
    uid: int
    name: str
    span: list[int]
    domain: GradeDomain | CustomDomainSpec
    s: GExpr
    r: GExpr | None
    explicit_r: bool
    role: str = "binder"


@dataclass(frozen=True)
class _Parameter:
    index: int
    uid: int
    name: str
    span: list[int]
    domain: str
    allowance: str
    expected_type_uses: str | None = None


@dataclass(frozen=True)
class _RecordSpec:
    identity: str
    name: str
    rec_id: int
    fields: tuple[tuple[str, str, str | None, GExpr, IRTy], ...]
    # (field_name, param_name, binder_type_name, grade, ir_type)
    first_uid: int | None = None
    is_dependent_pair: bool = False
    is_box: bool = False
    box_domain: GradeDomain | CustomDomainSpec | None = None
    element_uid: int | None = None
    generics: tuple[tuple[str, str, int | None], ...] = ()


@dataclass(frozen=True)
class _UnionSpec:
    name: str
    generics: tuple[str, ...]
    ctors: tuple[tuple[str, tuple[tuple[str, Node], ...]], ...]


@dataclass(frozen=True)
class _InductiveSpec:
    name: str
    ind_id: int
    generics: tuple[tuple[str, str, str | None], ...]  # (mode, name, domain_or_type)
    ctors: tuple[tuple[str, list[Node], Node | None], ...]


@dataclass(frozen=True)
class _Definition:
    index: int
    name: str
    source: Node
    domain: GradeDomain | CustomDomainSpec
    ir_term: IRTerm
    ir_expected: IRTy
    closed_term_gallina: str
    closed_expected_gallina: str
    open_env_gallina: str
    open_body_gallina: str
    open_ret_gallina: str
    top_params: tuple[_Parameter, ...]
    binders: dict[int, _IRBinderMeta]
    zero_type_use_binders: tuple[tuple[int, str, list[int]], ...]
    records: tuple[str, ...] = ()
    symbolic_gvars: tuple[tuple[str, int], ...] = ()
    symbolic_obligations: tuple[tuple[GExpr, GExpr, str, int, str, bool], ...] = ()
    symbolic_sum_demands: tuple[tuple[GExpr, tuple[int, ...]], ...] = ()
    inferred_grades: dict[str, object] = field(default_factory=dict)
    context: str | None = None
    open_expected_s: tuple[str, ...] = ()
    open_expected_r: tuple[str | None, ...] = ()
    trailing_pi_params: tuple[tuple[_Parameter, tuple[int, object, list[int], object]], ...] = ()


@dataclass(frozen=True)
class _CaptureGraph:
    bindings: tuple[tuple[str, list[int], int], ...]
    captures: tuple[dict[int, int], ...]
    result: dict[int, int]
    parameter_count: int

    def report(self, checked_row: list[object]) -> dict[str, object]:
        allowances = {
            index: allowance
            for index, (_, _, allowance) in enumerate(self.bindings)
            if index >= self.parameter_count
        }
        totals = graded_demand_graph.transitive_demand(self.captures, self.result, allowances=allowances)
        if [totals.get(i, 0) for i in range(self.parameter_count)] != checked_row:
            raise RuntimeError("graded capture propagation disagrees with the Rocq computation row")

        def sparse_row(row: dict[int, int]) -> list[dict[str, int]]:
            return [{"binding": index, "uses": uses} for index, uses in sorted(row.items())]

        return {
            "bindings": [
                {"name": name, "span": span, "allowance": allowance,
                 "demand": totals.get(index, 0), "captures": sparse_row(self.captures[index])}
                for index, (name, span, allowance) in enumerate(self.bindings)
            ],
            "result": sparse_row(self.result),
        }


def _stable_capture_graph(definition: _Definition) -> _CaptureGraph | None:
    domain = definition.domain
    if domain not in (GradeDomain.EXACT, GradeDomain.BOUND) or definition.symbolic_gvars:
        return None
    analyzer = _IRAnalyzer(domain)
    positions: dict[int, int] = {}
    bindings: list[tuple[str, list[int], int]] = []

    def row(term: IRTerm) -> dict[int, int]:
        _, demand, _ = analyzer.infer(term)
        return {positions[uid]: int(_eval_gexpr(uses, domain))
                for uid, uses in demand.items() if not _is_gzero(uses, domain)}

    body = definition.ir_term
    for param in definition.top_params:
        if not isinstance(body, IRLam) or body.uid != param.uid:
            raise RuntimeError("graded capture graph has a different parameter telescope")
        positions[body.uid] = len(bindings)
        bindings.append((param.name, param.span, int(param.allowance)))
        analyzer.env_types[body.uid] = body.dom
        body = body.body
    parameter_count = len(bindings)
    captures: list[dict[int, int]] = [{} for _ in bindings]
    while isinstance(body, IRLet) and isinstance(body.rhs, IRLam):
        captures.append(row(body.rhs))
        positions[body.uid] = len(bindings)
        bindings.append((body.name, list(body.span), int(_eval_gexpr(body.s, domain))))
        analyzer.env_types[body.uid] = body.ann
        body = body.body
    if len(bindings) == parameter_count:
        return None
    return _CaptureGraph(tuple(bindings), tuple(captures), row(body), parameter_count)


@dataclass(frozen=True)
class BoxExport:
    identity: str
    source_sha256: str
    domain: GradeDomain


@dataclass(frozen=True)
class RecordExport:
    identity: str
    source_sha256: str
    declaration: Node


@dataclass(frozen=True)
class GradeExport:
    protocol: _SurfaceSyntaxDecoder
    syntax: Node
    name: str
    domain: GradeDomain
    receipt: str
    imports: Mapping[str, tuple[str, GradeExport]]
    modal: bool = False
    box_imports: Mapping[str, BoxExport] = frozendict()
    record_imports: Mapping[str, RecordExport] = frozendict()
    custom_domains: Mapping[str, CustomDomainSpec] = frozendict()


type GradeResolver = Callable[[str], tuple[str, GradeExport] | None]
type BoxResolver = Callable[[str], BoxExport | None]
type RecordResolver = Callable[[str], RecordExport | None]


def _record_extent(node: Node, field: str) -> bool:
    match node["kind"]:
        case "group" | "computed_type":
            return _record_extent(cast("Node", node["value"]), field)
        case "group_type":
            return _record_extent(cast("Node", node["type"]), field)
        case "name" | "type":
            return _name(node) == field and not node.get("arguments")
        case "nat":
            return True
        case "binary":
            return _name(node["operator"]) == "+" and all(
                _record_extent(cast("Node", node[side]), field) for side in ("left", "right")
            )
        case _:
            return False


def _indexed_record_element(declaration: Node) -> str | None:
    params = cast("list[Node]", declaration["parameters"])
    generics = cast("list[Node]", declaration["generics"])
    if declaration["contracts"] or len(params) != 2:
        return None
    if not generics:
        element_name = "Nat"
    elif len(generics) == 1 and generics[0]["mode"] == "type" and generics[0]["type"] is None:
        element_name = _name(generics[0]["name"])
    else:
        return None
    length, vector = (cast("Node", param["type"]) for param in params)
    if (any(param.get("grade") is not None for param in params)
            or length["kind"] != "type" or _name(length["name"]) != "Nat" or length["arguments"]
            or vector["kind"] != "type" or _name(vector["name"]) != "Vec"):
        return None
    args = cast("list[Node]", vector["arguments"])
    if len(args) != 2:
        return None
    element = _type_arg(args[0])
    if element["kind"] != "type" or _name(element["name"]) != element_name or element["arguments"]:
        return None
    length_name = _name(params[0]["name"])
    return element_name if _record_extent(_type_arg(args[1]), length_name) else None


def indexed_record_export(identity: str, source_sha256: str, declaration: Node) -> RecordExport | None:
    """Export a natural-indexed record with a fixed or type-parametric vector."""
    if _indexed_record_element(declaration) is None:
        return None
    return RecordExport(identity, source_sha256, declaration)


def _grade_parameter_domain(
    protocol: _SurfaceSyntaxDecoder, parameter: Node, custom_domains: Mapping[str, CustomDomainSpec],
) -> GradeDomain | CustomDomainSpec:
    domain = cast("Node | None", parameter["type"])
    if domain is None or domain["kind"] != "type" or domain["arguments"]:
        raise protocol.error("unsupported", "grade parameters require a named grade domain", parameter)
    name = _name(domain["name"])
    if name in GradeDomain:
        return GradeDomain(name)
    if name in custom_domains:
        return custom_domains[name]
    raise protocol.error("unsupported", f"unknown grade domain '{name}'", domain)


def _valid_box_record(declaration: Node, domain: GradeDomain) -> bool:
    generics = cast("list[Node]", declaration["generics"])
    parameters = cast("list[Node]", declaration["parameters"])
    if len(generics) != 2 or len(parameters) != 1 or declaration["declarations"] or declaration["contracts"]:
        return False
    first_generic, second_generic = generics
    field = parameters[0]
    if (first_generic["mode"] != "type" or first_generic["type"] is not None
            or second_generic["mode"] != "grade" or second_generic["type"] is None):
        return False
    grade_domain = cast("Node", second_generic["type"])
    field_type = cast("Node | None", field["type"])
    field_grade = cast("Node | None", field["grade"])
    qname = _name(second_generic["name"])
    grade_ok = False
    if field_grade is not None:
        if field_grade["kind"] == "name" and _name(field_grade["name"]) == qname:
            grade_ok = True
        elif field_grade["kind"] == "call":
            callee = cast("Node", field_grade["callee"])
            cargs = cast("list[Node]", field_grade["arguments"])
            arg0_val = cast("Node", cargs[0]["value"]) if len(cargs) == 1 else None
            if (callee["kind"] == "name" and _name(callee["name"]) == domain.value
                    and arg0_val is not None and arg0_val["kind"] == "name"
                    and _name(arg0_val["name"]) == qname):
                grade_ok = True
    return (
        grade_domain["kind"] == "type" and not grade_domain["arguments"] and _name(grade_domain["name"]) == domain.value
        and field_type is not None and field_type["kind"] == "type"
        and _name(field_type["name"]) == _name(first_generic["name"])
        and grade_ok
    )



def _local_box(protocol: _SurfaceSyntaxDecoder, declarations: list[Node]) -> tuple[Node, GradeDomain] | None:
    for declaration in declarations:
        if declaration["kind"] != "record" or _name(declaration["name"]) != "Box":
            continue
        generics = cast("list[Node]", declaration["generics"])
        if not any(node["mode"] == "grade" for node in generics):
            continue
        for domain in GradeDomain:
            if _valid_box_record(declaration, domain):
                return declaration, domain
        raise protocol.error("unsupported", "graded Box requires a canonical declaration", declaration)
    return None



class _CoreLowerer:
    """Unified HoldFast-to-GradedCore typed IR lowerer."""

    reserved = _PRIMITIVES

    def __init__(
        self,
        protocol: _SurfaceSyntaxDecoder,
        syntax: Node,
        domain: GradeDomain | CustomDomainSpec,
        *,
        resolve_box: BoxResolver | None = None,
        resolve_record: RecordResolver | None = None,
        infer_grades: bool = False,
        custom_domains: Mapping[str, CustomDomainSpec] | None = None,
        uid_counter: list[int] | None = None,
        record_specs: dict[str, _RecordSpec] | None = None,
    ) -> None:
        self.protocol = protocol
        self.syntax = syntax
        self.domain = domain
        self.resolve_box = resolve_box
        self.resolve_record = resolve_record
        self.infer_grades = infer_grades
        self.custom_domains = dict(custom_domains or {})
        self.declarations: dict[str, Node] = {}
        self.records: dict[str, Node] = {}
        self.unions: dict[str, Node] = {}
        self.inductives: dict[str, Node] = {}
        self.record_specs = record_specs if record_specs is not None else {}
        self.record_names: set[str] = set()
        self.union_specs: dict[str, _UnionSpec] = {}
        self.inductive_specs: dict[str, _InductiveSpec] = {}
        self.ctor_to_union: dict[str, tuple[str, int]] = {}
        self.ctor_to_inductive: dict[str, str] = {}
        box_info = _local_box(protocol, cast("list[Node]", syntax["declarations"]))
        self.box_domain = None if box_info is None else box_info[1]
        self.used_box_names: set[str] = set()
        self.annotations: set[int] = set()
        self.binders: dict[int, _IRBinderMeta] = {}
        self.definitions: list[_Definition] = []
        self.capture_graph: _CaptureGraph | None = None
        self.compiled_defs: dict[str, tuple[IRTerm, IRTy]] = {}
        self.seen_definitions: set[str] = set()
        self.imports: dict[str, tuple[str, GradeExport]] = {}
        self.box_imports: dict[str, BoxExport] = {}
        self.record_imports: dict[str, RecordExport] = {}
        self.provider_receipts: list[str] = []
        self.resolve_import: GradeResolver | None = None
        self._uid_counter = uid_counter if uid_counter is not None else [1]
        self._next_ind_id = 1
        self._hole_count = 0

        for decl in cast("list[Node]", syntax["declarations"]):
            kind = decl["kind"]
            if kind in {"definition", "function", "theorem", "lemma"}:
                self.declarations[_name(decl["name"])] = decl
            elif kind == "record":
                rname = _name(decl["name"])
                self.records[rname] = decl
            elif kind == "union":
                self.unions[_name(decl["name"])] = decl
            elif kind == "inductive":
                self.inductives[_name(decl["name"])] = decl
            elif kind == "domain":
                projected = _project_domain(protocol, decl)
                self.custom_domains[projected.name] = projected

    def _fresh_uid(self) -> int:
        uid = self._uid_counter[0]
        self._uid_counter[0] += 1
        return uid

    def _fresh_hole(self, name: str, span: list[int]) -> GHole:
        self._hole_count += 1
        return GHole(f"g_{self._hole_count}", name, tuple(span))

    def _register_binder(self, name: str, span: list[int], s: GExpr, r: GExpr | None,
                         explicit_r: bool, role: str = "binder", uid: int | None = None) -> int:
        actual_uid = self._fresh_uid() if uid is None else uid
        self.binders[actual_uid] = _IRBinderMeta(
            uid=actual_uid,
            name=name,
            span=list(span),
            domain=self.domain,
            s=s,
            r=r,
            explicit_r=explicit_r,
            role=role,
        )
        return actual_uid

    def _check_grade_parameter(self, parameter: Node) -> None:
        domain = _grade_parameter_domain(self.protocol, parameter, self.custom_domains)
        if domain != self.domain:
            expected = self.domain.name if isinstance(self.domain, CustomDomainSpec) else self.domain.value
            raise self.protocol.error("unsupported", f"grade parameter requires the {expected} grade domain", parameter)

    def _parse_gexpr(self, node: Node, gvars: Mapping[str, int]) -> GExpr:
        kind = node["kind"]
        if kind == "hole":
            return self._fresh_hole("_", _span(node))
        if kind == "name":
            text = _name(node)
            if text == "_":
                return self._fresh_hole("_", _span(node))
            if text in gvars:
                return GVar(text, gvars[text])
            try:
                lit = _rocq_grade_sort_value(self.domain, text)
                return GLit(lit)
            except ValueError as err:
                raise self.protocol.error("grade", f"unknown grade expression '{text}'", node) from err
        if kind == "type" and not node["arguments"]:
            return self._parse_gexpr({"kind": "name", "span": node["span"], "name": node["name"]}, gvars)
        if kind == "nat":
            val = _nat_val(node)
            try:
                return GLit(_rocq_grade_sort_value(self.domain, val))
            except ValueError as err:
                raise self.protocol.error("grade", str(err), node) from err
        if kind == "bool":
            val = cast("bool", node["value"])
            return GLit(_rocq_grade_sort_value(self.domain, val))
        if kind in {"group", "computed_type"}:
            return self._parse_gexpr(cast("Node", node["value"]), gvars)
        if kind in {"group_type", "type_argument"}:
            return self._parse_gexpr(cast("Node", node["type"]), gvars)
        if kind == "binary":
            op = _name(node["operator"])
            lhs = self._parse_gexpr(cast("Node", node["left"]), gvars)
            rhs = self._parse_gexpr(cast("Node", node["right"]), gvars)
            if op == "+":
                return GAdd(lhs, rhs)
            if op == "*":
                return GMul(lhs, rhs)
            raise self.protocol.error("unsupported", f"unsupported grade operator '{op}'", node)
        raise self.protocol.error("grade", "unsupported grade expression form", node)

    def _parse_grade_ann(
        self,
        ann: Node | None,
        owner: Node,
        gvars: Mapping[str, int],
        *,
        allow_omitted: bool = False,
    ) -> tuple[GExpr, GExpr | None, bool]:
        """Parse `@ ...` annotation into `(s, r_or_none, explicit_r)`."""
        if ann is None:
            if self.infer_grades or allow_omitted:
                return self._fresh_hole(f"s_{_name(owner['name']) if owner.get('name') else 'local'}", _span(owner)), None, False
            raise self.protocol.error("grade", "graded definition requires grade annotations on all parameters", owner)
        self.annotations.add(id(owner))
        if ann["kind"] == "hole" or (ann["kind"] == "name" and _name(ann) == "_"):
            return self._fresh_hole("s_hole", _span(ann)), None, False
        if ann["kind"] == "tuple":
            vals = cast("list[Node]", ann["values"])
            if len(vals) != 2:
                raise self.protocol.error("grade", "grade pair requires exactly two components (computation, type)", ann)
            s = self._parse_gexpr(vals[0], gvars)
            r = self._parse_gexpr(vals[1], gvars)
            return s, r, True
        if ann["kind"] == "call":
            callee = cast("Node", ann["callee"])
            args = cast("list[Node]", ann["arguments"])
            if callee["kind"] != "name":
                raise self.protocol.error("grade", "grade annotation expects a domain name", ann)
            dname = _name(callee["name"])
            expected_name = self.domain.name if isinstance(self.domain, CustomDomainSpec) else self.domain.value
            if dname != expected_name and dname not in GradeDomain and dname not in self.custom_domains:
                raise self.protocol.error("unsupported", f"unknown grade domain '{dname}'", ann)
            if dname != expected_name:
                raise self.protocol.error(
                    "unsupported",
                    f"a graded definition requires a single grade domain (expected explicit @ {expected_name}(n) allowance)",
                    owner,
                )
            if not (1 <= len(args) <= 2):
                raise self.protocol.error("grade", "domain grade expects 1 or 2 arguments", ann)
            s = self._parse_gexpr(cast("Node", args[0]["value"]), gvars)
            if len(args) == 2:
                r = self._parse_gexpr(cast("Node", args[1]["value"]), gvars)
                return s, r, True
            return s, None, False
        if not gvars:
            raise self.protocol.error("unsupported", "graded checking requires a grade domain allowance", ann)
        # Symbolic bare expression such as `@ q` or `@ q + r`
        s = self._parse_gexpr(ann, gvars)
        return s, None, False

    def _callee_path(self, node: Node) -> str | None:
        if node["kind"] == "name":
            return _name(node)
        if node["kind"] == "member":
            return _IntrinsicsMixin._dotted_member_path(node)
        return None

    def _is_box_name(self, name: str, node: Node) -> bool:
        imported = None
        if name == "Box" and self.box_domain is not None:
            domain = self.box_domain
        elif self.resolve_box is not None and (imported := self.resolve_box(name)) is not None:
            domain = imported.domain
        else:
            return False
        if domain != self.domain:
            dom_label = self.domain.name if isinstance(self.domain, CustomDomainSpec) else self.domain.value
            raise self.protocol.error("unsupported", f"Box domain {domain.value} disagrees with {dom_label}", node)
        if imported is not None:
            if imported not in self.box_imports.values():
                self.provider_receipts.append(f"(* Import {imported.identity}: Source SHA256 {imported.source_sha256} *)")
            self.box_imports[name] = imported
        self.used_box_names.add(name)
        return True

    def _resolve_record_spec(self, rname: str, site: Node) -> _RecordSpec | None:
        export = self.resolve_record(rname) if self.resolve_record is not None else None
        local = self.records.get(rname)
        if export is not None:
            identity = export.identity
            decl = export.declaration
            if local is None and export not in self.record_imports.values():
                self.provider_receipts.append(f"(* Import {identity}: Source SHA256 {export.source_sha256} *)")
            self.record_imports[rname] = export
        elif local is not None:
            identity = f"{self.protocol.source_sha256}.{rname}"
            decl = local
        else:
            return None
        self.record_names.add(rname)
        if identity in self.record_specs:
            return self.record_specs[identity]
        params = cast("list[Node]", decl["parameters"])
        fields: list[tuple[str, str, str | None, GExpr, IRTy]] = []
        param_env: dict[str, tuple[int, str, IRTy]] = {}
        rec_gvars: dict[str, int] = {}
        rec_generics: list[tuple[str, str, int | None]] = []
        generics = cast("list[Node]", decl["generics"])
        for gnode in generics:
            gname = _name(gnode["name"])
            if gnode["mode"] == "grade":
                self._check_grade_parameter(gnode)
                rec_gvars[gname] = len(rec_gvars)
                rec_generics.append(("grade", gname, None))
            elif gnode["mode"] == "type":
                tuid = self._fresh_uid()
                param_env[gname] = (tuid, "val", IRUniv(0))
                rec_generics.append(("type", gname, tuid))
        element = _indexed_record_element(decl) if generics else None
        element_uid = param_env[element][0] if element is not None else None
        prior_fields: dict[int, IRTy] = {}
        is_dep = False
        analyzer = _IRAnalyzer(self.domain)
        for param in params:
            pname = _name(param["name"])
            ptype_node = cast("Node | None", param["type"])
            if ptype_node is None:
                raise self.protocol.error("unsupported", f"record '{rname}' field '{pname}' requires a type", param)
            if param.get("grade") is not None:
                s_g, _, explicit_r = self._parse_grade_ann(cast("Node", param["grade"]), param, rec_gvars)
                if explicit_r:
                    raise self.protocol.error("unsupported", "record fields support only computation grades", param)
            else:
                s_g = _gone(self.domain)
            # Check dependency on prior record fields
            try:
                ir_ft = self._lower_type(ptype_node, param_env, rec_gvars)
            except Exception as err:
                raise self.protocol.error(
                    "unsupported", f"record '{rname}' field '{pname}' has unsupported type: {err}",
                    param if local is not None else site,
                ) from err
            for prior_uid, prior_ty in prior_fields.items():
                if analyzer._ty_uses_uid(ir_ft, prior_uid):
                    if not isinstance(prior_ty, (IRNat, IRUniv)):
                        raise self.protocol.error("unsupported", f"record '{rname}' depends on non-index field", param)
                    is_dep = True
            fuid = self._fresh_uid()
            prior_fields[fuid] = ir_ft
            param_env[pname] = (fuid, "val", ir_ft)
            fields.append((pname, pname, None, s_g, ir_ft))
        if is_dep:
            for param in params:
                if param.get("grade") is not None:
                    raise self.protocol.error(
                        "unsupported", "dependent records require a shared computation grade for both fields", param,
                    )
        spec = _RecordSpec(
            identity=identity,
            name=_name(decl["name"]),
            rec_id=len(self.record_specs) + 1,
            fields=tuple(fields),
            first_uid=param_env[fields[0][0]][0] if fields else None,
            is_dependent_pair=(len(fields) == 2 and is_dep),
            is_box=(rname == "Box" and self.box_domain is not None),
            element_uid=element_uid,
            generics=tuple(rec_generics),
        )
        self.record_specs[identity] = spec
        return spec

    def _instantiate_record_fields(
        self,
        spec: _RecordSpec,
        arguments: list[Node],
        site: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> tuple[tuple[int, GExpr, IRTy], ...]:
        if not spec.generics:
            if arguments:
                raise self.protocol.error("grade", f"record '{spec.name}' takes no generic arguments", site)
            return tuple((idx, fg, ft) for idx, (_, _, _, fg, ft) in enumerate(spec.fields))
        if len(arguments) != len(spec.generics):
            raise self.protocol.error(
                "grade", f"record '{spec.name}' expects {len(spec.generics)} generic arguments", site,
            )
        grade_map: dict[str, GExpr] = {}
        type_map: list[tuple[int, IRTy]] = []
        for (gmode, gname, t_uid), arg in zip(spec.generics, arguments, strict=True):
            arg_node = _type_arg(arg)
            if gmode == "grade":
                grade_map[gname] = self._parse_gexpr(arg_node, gvars)
            elif gmode == "type" and t_uid is not None:
                type_map.append((t_uid, self._lower_type(arg_node, env, gvars)))
        inst: list[tuple[int, GExpr, IRTy]] = []
        for idx, (_, _, _, fg, ft) in enumerate(spec.fields):
            fg_sub = _gexpr_subst(fg, {}, var_mapping=grade_map) if grade_map else fg
            ft_sub = _subst_gexpr_ty(ft, {}, var_mapping=grade_map) if grade_map else ft
            for t_uid, rep_ty in type_map:
                ft_sub = _subst_uid_ty(ft_sub, t_uid, rep_ty=rep_ty)
            inst.append((idx, fg_sub, ft_sub))
        return tuple(inst)

    def _dependent_record_type(
        self,
        spec: _RecordSpec,
        arguments: list[Node],
        site: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> IRSigma:
        if spec.first_uid is None:
            raise RuntimeError("dependent record has no index field")
        uid = self._fresh_uid()
        if spec.element_uid is not None and len(spec.generics) == 1 and spec.generics[0][0] == "type":
            if len(arguments) != 1:
                raise self.protocol.error("grade", f"record '{spec.name}' requires one explicit element type", site)
            fst_ty = spec.fields[0][4]
            snd_ty = _subst_uid_ty(spec.fields[1][4], spec.first_uid, rep_idx=IRIdxVar(uid), rep_ty=IRTVar(uid))
            element_ty = self._lower_type(_type_arg(arguments[0]), env, gvars)
            snd_ty = _subst_uid_ty(snd_ty, spec.element_uid, rep_ty=element_ty)
        else:
            inst_fields = self._instantiate_record_fields(spec, arguments, site, env, gvars)
            fst_ty = inst_fields[0][2]
            snd_ty = _subst_uid_ty(inst_fields[1][2], spec.first_uid, rep_idx=IRIdxVar(uid), rep_ty=IRTVar(uid))
        demand = _IRAnalyzer(self.domain).ty_demand(snd_ty).get(uid, _gzero(self.domain))
        return IRSigma(uid, demand, fst_ty, snd_ty, nominal_name=spec.identity)

    def _ensure_union(self, uname: str) -> _UnionSpec:
        if uname in self.union_specs:
            return self.union_specs[uname]
        decl = self.unions[uname]
        generics = tuple(_name(g["name"]) for g in cast("list[Node]", decl["generics"]) if g["mode"] == "type")
        ctors: list[tuple[str, tuple[tuple[str, Node], ...]]] = []
        for idx, cnode in enumerate(cast("list[Node]", decl["constructors"])):
            cname = _name(cnode["name"])
            cparams = [(_name(p["name"]), cast("Node", p["type"])) for p in cast("list[Node]", cnode["parameters"])]
            if len(cparams) > 1:
                raise self.protocol.error("unsupported", "graded sums support at most one payload per constructor", cnode)
            if cname in self.ctor_to_union:
                raise self.protocol.error("grade", f"ambiguous sum constructor '{cname}'", cnode)
            ctors.append((cname, tuple(cparams)))
            self.ctor_to_union[cname] = (uname, idx)
        spec = _UnionSpec(uname, generics, tuple(ctors))
        self.union_specs[uname] = spec
        return spec

    def _sum_constructor(self, name: str) -> tuple[str, int] | None:
        qualifier, _, short = name.rpartition(".")
        found = self.ctor_to_union.get(short)
        if found is None or (qualifier and qualifier != found[0]):
            return None
        return found

    def _ordered_sum_cases(self, ty: IRSum, cases: list[Node]) -> tuple[Node, Node]:
        spec = self.union_specs.get(ty.nominal_name or "")
        if spec is None:
            raise self.protocol.error("unsupported", "graded sum match requires a known union", cases[0])
        arities = {name: len(fields) for name, fields in spec.ctors}
        ordered: dict[str, Node] = {}
        for case in cases:
            pattern = cast("Node", case["pattern"])
            while pattern["kind"] == "group_pattern":
                pattern = cast("Node", pattern["pattern"])
            if pattern["kind"] != "constructor_pattern":
                raise self.protocol.error("unsupported", "graded sum match requires constructor patterns", pattern)
            name = _name(pattern["name"])
            if name.startswith(spec.name + "."):
                name = name[len(spec.name) + 1:]
            if name not in arities or name in ordered:
                raise self.protocol.error("grade", f"expected distinct constructors of '{spec.name}'", pattern)
            args = cast("list[Node]", pattern["arguments"])
            if len(args) != arities[name]:
                raise self.protocol.error("grade", f"wrong pattern arity for '{name}'", pattern)
            if args and args[0]["kind"] not in {"binding_pattern", "wildcard_pattern"}:
                raise self.protocol.error("unsupported", "graded sum payload requires a binder or wildcard", pattern)
            ordered[name] = {**case, "pattern": pattern}
        return ordered[spec.ctors[0][0]], ordered[spec.ctors[1][0]]

    def _closed_pattern_key(self, ty: IRTy, pattern: Node) -> bool:
        """Identify one of the two values represented by a graded Boolean or enum."""
        if pattern["kind"] == "group_pattern":
            return self._closed_pattern_key(ty, cast("Node", pattern["pattern"]))
        if isinstance(ty, IRBool) and pattern["kind"] == "bool_pattern":
            return cast("bool", pattern["value"])
        if isinstance(ty, IRSum) and pattern["kind"] == "constructor_pattern":
            spec = self.union_specs.get(ty.nominal_name or "")
            if spec is not None and not any(fields for _, fields in spec.ctors) and not pattern["arguments"]:
                name = _name(pattern["name"])
                for index, (constructor, _) in enumerate(spec.ctors):
                    if constructor == name:
                        return index == 0
        raise self.protocol.error("unsupported", "graded closed patterns require a Boolean literal or a two-tag enum constructor", pattern)

    def _graded_match_cases(self, ty: IRTy, node: Node) -> list[Node]:
        cases = cast("list[Node]", node["cases"])
        for case in cases:
            if case.get("guard") is not None:
                raise self.protocol.error("unsupported", "guarded matches are outside graded replay", case)
        if not any(cast("Node", case["pattern"])["kind"] in {"or_pattern", "grouped_pattern"} for case in cases):
            return cases
        # [Alternatives](../../docs/language/surface-grammar.md#concise-syntax-refinements)
        # share a branch only when each constituent is independently reachable.
        seen: set[bool] = set()
        expanded: list[Node] = []
        for case in expanded_cases(cases):
            alternative = cast("Node", case["pattern"])
            while alternative["kind"] == "group_pattern":
                alternative = cast("Node", alternative["pattern"])
            if isinstance(ty, IRSum) and alternative["kind"] == "constructor_pattern":
                target = self._sum_constructor(_name(alternative["name"]))
                if target is None or target[0] != ty.nominal_name:
                    raise self.protocol.error("grade", "alternative belongs to a different sum", alternative)
                key = target[1] == 0
            else:
                key = self._closed_pattern_key(ty, alternative)
            if key in seen:
                raise self.protocol.error("grade", "unreachable graded pattern alternative", alternative)
            seen.add(key)
            expanded.append({**case, "pattern": alternative})
        if isinstance(ty, IRSum) and len(expanded) == 2:
            left, right = self._ordered_sum_cases(ty, expanded)
            arguments = [cast("list[Node]", cast("Node", case["pattern"])["arguments"]) for case in (left, right)]
            binders = [args[0] if args and args[0]["kind"] == "binding_pattern" else None for args in arguments]
            lhs, rhs = binders
            if lhs is not None or rhs is not None:
                if lhs is None or rhs is None or _name(lhs["name"]) != _name(rhs["name"]):
                    raise self.protocol.error("grade", "alternative patterns must bind the same names", node)
                if ty.lhs != ty.rhs:
                    raise self.protocol.error("grade", "alternative payload types must agree", rhs)
                constructors = cast("list[Node]", self.unions[cast("str", ty.nominal_name)]["constructors"])
                fields = [cast("list[Node]", ctor["parameters"])[0] for ctor in constructors]
                if pattern_grade(lhs) != pattern_grade(rhs) or pattern_grade(fields[0]) != pattern_grade(fields[1]):
                    raise self.protocol.error("grade", "alternative payload grades must agree", rhs)
        return expanded

    def _ensure_inductive(self, iname: str) -> _InductiveSpec:
        if iname in self.inductive_specs:
            return self.inductive_specs[iname]
        decl = self.inductives[iname]
        ind_id = self._next_ind_id
        self._next_ind_id += 1
        gens: list[tuple[str, str, str | None]] = []
        for g in cast("list[Node]", decl["generics"]):
            gtype = cast("Node | None", g.get("type"))
            tname = _name(gtype["name"]) if gtype is not None and isinstance(gtype.get("name"), dict) else None
            gens.append((cast("str", g["mode"]), _name(g["name"]), tname))
        ctors: list[tuple[str, list[Node], Node | None]] = []
        for cnode in cast("list[Node]", decl["constructors"]):
            cname = _name(cnode["name"])
            ctors.append((cname, cast("list[Node]", cnode["parameters"]), cast("Node | None", cnode.get("result"))))
            self.ctor_to_inductive[cname] = iname
        spec = _InductiveSpec(iname, ind_id, tuple(gens), tuple(ctors))
        self.inductive_specs[iname] = spec
        return spec

    def _lower_idx(self, node: Node, env: Mapping[str, tuple[int, str, IRTy]], gvars: Mapping[str, int]) -> IRIdx:
        kind = node["kind"]
        if kind == "nat":
            return IRIdxLit(_nat_val(node))
        if kind == "name":
            text = _name(node)
            if text not in env:
                raise self.protocol.error("grade", f"unknown index variable '{text}'", node)
            uid, role, _ = env[text]
            if role == "unbox":
                return IRIdxUnbox(uid)
            if role == "fst":
                return IRIdxFst(uid)
            if role == "snd":
                return IRIdxSnd(uid)
            return IRIdxVar(uid)
        if kind == "type":
            if node["arguments"]:
                raise self.protocol.error("grade", "type application cannot appear as a natural index", node)
            text = _name(node["name"])
            if text not in env:
                raise self.protocol.error("grade", f"unknown index variable '{text}'", node)
            uid, role, _ = env[text]
            return IRIdxUnbox(uid) if role == "unbox" else (
                IRIdxFst(uid) if role == "fst" else (IRIdxSnd(uid) if role == "snd" else IRIdxVar(uid))
            )
        if kind in {"group", "computed_type"}:
            return self._lower_idx(cast("Node", node["value"]), env, gvars)
        if kind == "group_type":
            return self._lower_idx(cast("Node", node["type"]), env, gvars)
        if kind == "binary":
            op = _name(node["operator"])
            if op != "+":
                raise self.protocol.error("unsupported", f"natural index operator '{op}' is outside GradedCore", node)
            return IRIdxAdd(
                self._lower_idx(cast("Node", node["left"]), env, gvars),
                self._lower_idx(cast("Node", node["right"]), env, gvars),
            )
        if kind == "member":
            target = cast("Node", node["value"])
            field = _name(node["name"])
            # Case: Box<Nat, q>(x).Value
            if target["kind"] == "call":
                callee = cast("Node", target["callee"])
                if callee["kind"] == "generic_application":
                    base = cast("Node", callee["value"])
                    box_name = self._callee_path(base)
                    if field == "Value" and box_name is not None and self._is_box_name(box_name, base):
                        inner_t, q_g, arg_val = self._box_constructor(target, callee, env, gvars)
                        if not isinstance(inner_t, IRNat):
                            raise self.protocol.error("grade", "Box index projection requires a Nat payload", target)
                        return IRIdxProm(q_g, self._lower_idx(arg_val, env, gvars))
                elif ((path := self._callee_path(callee)) is not None
                      and (spec := self._resolve_record_spec(path, callee)) is not None):
                    fnames = [f[0] for f in spec.fields]
                    if field in fnames:
                        values = self._record_constructor_values(spec, cast("list[Node]", target["arguments"]), target)
                        return self._lower_idx(values[fnames.index(field)], env, gvars)
            # Case: var.Field
            if target["kind"] == "name":
                vname = _name(target)
                if vname in env:
                    uid, _, ty = env[vname]
                    if isinstance(ty, IRBox) and field == "Value":
                        return IRIdxUnbox(uid)
                    if (isinstance(ty, IRSigma) and ty.nominal_name is not None
                            and (spec := self.record_specs.get(ty.nominal_name)) is not None):
                        if spec.fields[0][0] == field:
                            return IRIdxFst(uid)
                        if spec.fields[1][0] == field:
                            return IRIdxSnd(uid)
                        raise self.protocol.error("grade", f"unknown field '{field}' on '{spec.name}'", node)
                    if field == "Length":
                        return IRIdxFst(uid)
                    if field == "Ticks":
                        return IRIdxFst(uid)
                    if field in {"Samples", "Values"}:
                        return IRIdxSnd(uid)
            raise self.protocol.error("grade", f"unsupported index member '{field}'", node)
        if kind == "match_expression":
            scrut_node = cast("Node", node["value"])
            if scrut_node["kind"] != "name" or _name(scrut_node) not in env:
                raise self.protocol.error("grade", "sum index case expects a scrutinee variable", node)
            uid, _, scrut_ty = env[_name(scrut_node)]
            if not isinstance(scrut_ty, IRSum):
                raise self.protocol.error("grade", "sum index case expects a sum type", scrut_node)
            cases = self._graded_match_cases(scrut_ty, node)
            if len(cases) != 2:
                raise self.protocol.error("grade", "sum index case expects 2 branches", node)
            l_case, r_case = self._ordered_sum_cases(scrut_ty, cases)
            l_uid = self._fresh_uid()
            r_uid = self._fresh_uid()
            l_env = dict(env)
            r_env = dict(env)
            l_pat = cast("Node", l_case["pattern"])
            r_pat = cast("Node", r_case["pattern"])
            l_args = cast("list[Node]", l_pat["arguments"]) if l_pat["kind"] == "constructor_pattern" else []
            if l_args and l_args[0]["kind"] == "binding_pattern":
                l_arg = l_args[0]
                l_name = _name(l_arg["name"]) if l_arg.get("name") else "l"
                l_env[l_name] = (l_uid, "val", scrut_ty.lhs)
            r_args = cast("list[Node]", r_pat["arguments"]) if r_pat["kind"] == "constructor_pattern" else []
            if r_args and r_args[0]["kind"] == "binding_pattern":
                r_arg = r_args[0]
                r_name = _name(r_arg["name"]) if r_arg.get("name") else "r"
                r_env[r_name] = (r_uid, "val", scrut_ty.rhs)
            return IRIdxCase(
                uid,
                l_uid,
                r_uid,
                self._lower_idx(cast("Node", l_case["value"]), l_env, gvars),
                self._lower_idx(cast("Node", r_case["value"]), r_env, gvars),
            )
        raise self.protocol.error("grade", f"unsupported index expression kind '{kind}'", node)

    def _lower_type(
        self,
        node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> IRTy:
        kind = node["kind"]
        if kind == "group_type":
            return self._lower_type(cast("Node", node["type"]), env, gvars)
        if kind == "tuple_type":
            types = cast("list[Node]", node["types"])
            if len(types) < 2:
                raise self.protocol.error("unsupported", "tuple type requires at least 2 fields", node)
            cur = self._lower_type(types[-1], env, gvars)
            for item in reversed(types[:-1]):
                uid = self._fresh_uid()
                cur = IRSigma(uid, _gzero(self.domain), self._lower_type(item, env, gvars), cur)
            return cur
        if kind == "function_type":
            params = cast("list[Node]", node["parameters"])
            if not params:
                raise self.protocol.error("unsupported", "nullary function types are outside GradedCore", node)
            ret_node = cast("Node", node["result"])
            local_env = dict(env)
            binders: list[tuple[int, GExpr, GExpr | None, IRTy, str | None]] = []
            for p in params:
                label = _name(p["name"]) if p.get("name") is not None else None
                pname = label if label is not None else f"_arg{self._fresh_uid()}"
                ptype = cast("Node", p["type"])
                dom_ty = self._lower_type(ptype, local_env, gvars)
                s_g, r_g, explicit_r = self._parse_grade_ann(cast("Node | None", p.get("grade")), p, gvars)
                puid = self._register_binder(pname, _span(p), s_g, r_g, explicit_r, role="fn_param")
                local_env[pname] = (puid, "val", dom_ty)
                binders.append((puid, s_g, r_g, dom_ty, label))
            cur = self._lower_type(ret_node, local_env, gvars)
            for puid, s_g, r_g, dom_ty, label in reversed(binders):
                cur = IRPi(puid, s_g, r_g, dom_ty, cur, label=label)
            return cur
        if kind != "type":
            raise self.protocol.error("unsupported", f"type '{kind}' is outside GradedCore", node)
        tname = _name(node["name"])
        args = cast("list[Node]", node["arguments"])
        if tname == "Nat":
            if args:
                raise self.protocol.error("unsupported", "Nat takes no type arguments", node)
            return IRNat()
        if tname == "bool":
            if args:
                raise self.protocol.error("unsupported", "bool takes no type arguments", node)
            return IRBool()
        if tname == "Type":
            if not args:
                return IRUniv(0)
            if len(args) == 1:
                lvl_node = _type_arg(args[0])
                if lvl_node["kind"] == "nat":
                    return IRUniv(_nat_val(lvl_node))
            raise self.protocol.error("unsupported", "Type<n> requires a literal natural universe level", node)
        if tname == "Vec":
            if len(args) != 2:
                raise self.protocol.error("unsupported", "Vec requires element type and length index", node)
            elem = self._lower_type(_type_arg(args[0]), env, gvars)
            length = self._lower_idx(_type_arg(args[1]), env, gvars)
            return IRVec(elem, length)
        if self._is_box_name(tname, node):
            if len(args) != 2:
                raise self.protocol.error("unsupported", "Box requires payload type and grade", node)
            inner = self._lower_type(_type_arg(args[0]), env, gvars)
            q = self._parse_gexpr(_type_arg(args[1]), gvars)
            return IRBox(q, inner)
        if tname in env:
            uid, role, _ = env[tname]
            if role == "unbox":
                return IRTUnbox(uid)
            return IRTVar(uid)
        if (spec := self._resolve_record_spec(tname, node)) is not None:
            if spec.is_dependent_pair:
                return self._dependent_record_type(spec, args, node, env, gvars)
            return IRRecord(
                spec.rec_id,
                self._instantiate_record_fields(spec, args, node, env, gvars),
                nominal_name=spec.identity,
            )
        if tname in self.unions:
            uspec = self._ensure_union(tname)
            if len(uspec.ctors) != 2:
                raise self.protocol.error("unsupported", f"union '{tname}' must have 2 constructors for Sum projection", node)
            if len(args) != len(uspec.generics):
                raise self.protocol.error("grade", f"wrong type argument count for '{tname}'", node)
            subst_map = {gname: _type_arg(arg) for gname, arg in zip(uspec.generics, args, strict=True)}
            c0 = uspec.ctors[0][1]
            c1 = uspec.ctors[1][1]
            t0 = self._lower_type_subst(c0[0][1], subst_map, env, gvars) if c0 else IRNat()
            t1 = self._lower_type_subst(c1[0][1], subst_map, env, gvars) if c1 else IRNat()
            return IRSum(t0, t1, nominal_name=tname)
        if tname in self.inductives:
            ispec = self._ensure_inductive(tname)
            idx_vals: list[IRIdx] = []
            for (gmode, _, _), arg in zip(ispec.generics, args, strict=False):
                arg_node = _type_arg(arg)
                if ((gmode in ("value", "ghost") or arg_node["kind"] in ("nat", "name", "binary"))
                        and (arg_node["kind"] != "type" or _name(arg_node["name"]) in env)):
                    with contextlib.suppress(Exception):
                        idx_vals.append(self._lower_idx(arg_node, env, gvars))
            return IRInd(ispec.ind_id, tuple(idx_vals), nominal_name=tname)
        raise self.protocol.error("unsupported", f"unknown type '{tname}' in graded declaration", node)

    def _lower_type_subst(
        self,
        node: Node,
        subst_map: Mapping[str, Node],
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> IRTy:
        if node["kind"] == "type" and not node["arguments"] and _name(node["name"]) in subst_map:
            return self._lower_type(subst_map[_name(node["name"])], env, gvars)
        return self._lower_type(node, env, gvars)

    def _resolve_callable_import(self, name: str, node: Node) -> tuple[IRTerm, IRTy] | None:
        if name in self.compiled_defs:
            return self.compiled_defs[name]
        if name in self.declarations:
            self.definition(name)
            return self.compiled_defs[name]
        if self.resolve_import is not None:
            resolved = self.resolve_import(name)
            if resolved is not None:
                mod_name, exp = resolved
                if exp.domain != self.domain:
                    raise self.protocol.error(
                        "unsupported",
                        f"imported declaration '{name}' requires the {exp.domain.value} grade domain",
                        node,
                    )
                self.imports[name] = (mod_name, exp)
                self.provider_receipts.append(f"(* Import {mod_name}.{exp.name}: SHA256 {exp.receipt} *)")
                imp_lower = _CoreLowerer(
                    exp.protocol,
                    exp.syntax,
                    self.domain,
                    resolve_box=exp.box_imports.get,
                    resolve_record=exp.record_imports.get,
                    infer_grades=self.infer_grades,
                    custom_domains={**self.custom_domains, **exp.custom_domains},
                    uid_counter=self._uid_counter,
                    record_specs=self.record_specs,
                )
                imp_lower.resolve_import = lambda dep_name, exp_imps=exp.imports: exp_imps.get(dep_name)
                imp_lower.definition(exp.name)
                return imp_lower.compiled_defs[exp.name]
        return None

    def _lower_expr(
        self,
        node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
        *,
        expected_ty: IRTy | None = None,
    ) -> IRTerm:
        kind = node["kind"]
        if kind == "group":
            return self._lower_expr(cast("Node", node["value"]), env, gvars, expected_ty=expected_ty)
        if kind == "nat":
            return IRNatVal(IRIdxLit(_nat_val(node)))
        if kind == "bool":
            return IRBoolVal(cast("bool", node["value"]))
        if kind == "unary" and _name(node["operator"]) == "!":
            operand = self._lower_expr(cast("Node", node["value"]), env, gvars)
            return IRIf(operand, IRBoolVal(False), IRBoolVal(True))
        if kind == "is":
            operand = self._lower_expr(cast("Node", node["value"]), env, gvars)
            analyzer = _IRAnalyzer(self.domain)
            analyzer.env_types.update((uid, ty) for uid, _, ty in env.values())
            ty, _, _ = analyzer.infer(operand)
            pattern = cast("Node", node["pattern"])
            negated = pattern["kind"] == "not_pattern"
            inner = cast("Node", pattern["pattern"]) if negated else pattern
            first = self._closed_pattern_key(ty, inner)
            on_first, on_second = IRBoolVal(first), IRBoolVal(not first)
            if isinstance(ty, IRBool):
                test: IRTerm = IRIf(operand, on_first, on_second)
            else:
                span = tuple(_span(inner))
                test = IRMatchSum(self._fresh_uid(), self._fresh_uid(), "_", "_", span, span,
                                  _gone(self.domain), _gzero(self.domain), self._fresh_uid(), IRBool(),
                                  operand, on_first, on_second, tuple(_span(node)))
            return IRIf(test, IRBoolVal(False), IRBoolVal(True)) if negated else test
        if kind == "type_expression":
            return IRTypeVal(self._lower_type(cast("Node", node["type"]), env, gvars))
        if kind == "name":
            vname = _name(node)
            if vname in env:
                uid, _, _ = env[vname]
                return IRVar(uid)
            resolved = self._resolve_callable_import(vname, node)
            if resolved is not None:
                if self._declared_nullary(vname):
                    raise self.protocol.error("grade", "nullary declaration requires an explicit call", node)
                return resolved[0]
            raise self.protocol.error("grade", f"unknown variable '{vname}' in graded expression", node)
        if kind == "binary":
            op = _name(node["operator"])
            if op != "+":
                raise self.protocol.error("unsupported", f"operator '{op}' is outside GradedCore", node)
            return self._lower_addition(cast("Node", node["left"]), cast("Node", node["right"]), env, gvars)
        if kind == "tuple":
            return self._lower_tuple_expr(node, env, gvars, expected_ty)
        if kind == "if_expression":
            return IRIf(
                self._lower_expr(cast("Node", node["condition"]), env, gvars),
                self._lower_expr(cast("Node", node["then"]), env, gvars, expected_ty=expected_ty),
                self._lower_expr(cast("Node", node["else"]), env, gvars, expected_ty=expected_ty),
            )
        if kind == "let_expression":
            binding = cast("Node", node["binding"])
            body_node = cast("Node", node["body"])
            bname = None if binding["kind"] == "let_pattern" else _name(binding["name"])
            if bname is not None and (bname == "_" or bname in env):
                raise self.protocol.error("grade", f"duplicate or invalid graded binder '{bname}'", binding)
            analyzer = _IRAnalyzer(self.domain)
            analyzer.env_types.update((uid, ty) for uid, _, ty in env.values())
            ann_ty = (
                self._lower_type(cast("Node", binding["type"]), env, gvars)
                if binding.get("type") is not None else None
            )
            rhs_term = self._lower_expr(cast("Node", binding["value"]), env, gvars, expected_ty=ann_ty)
            rhs_ty, _, _ = analyzer.infer(rhs_term)
            if bname is None:
                pat = cast("Node", binding["pattern"])
                if isinstance(rhs_ty, IRSigma) and (
                    pat["kind"] == "tuple_pattern"
                    or (pat["kind"] == "constructor_pattern" and rhs_ty.nominal_name is not None)
                ):
                    return self._lower_pair_elimination(
                        pat, rhs_term, rhs_ty, body_node, env, gvars,
                        motive_uid=self._fresh_uid(), expected_ty=expected_ty,
                    )
                if pat["kind"] == "constructor_pattern" and isinstance(rhs_ty, IRRecord):
                    return self._lower_record_elimination(
                        pat, rhs_term, rhs_ty, body_node, env, gvars,
                        motive_uid=self._fresh_uid(), expected_ty=expected_ty,
                    )
                if pat["kind"] == "constructor_pattern":
                    if not isinstance(rhs_ty, IRBox):
                        raise self.protocol.error("unsupported", "graded constructor let requires an indexed record or Box", pat)
                    return self._lower_box_elimination(
                        pat, rhs_term, rhs_ty, body_node, env, gvars,
                        motive_uid=self._fresh_uid(), expected_ty=expected_ty,
                    )
                if pat["kind"] == "tuple_pattern":
                    raise self.protocol.error("unsupported", "tuple unpack requires a binary dependent or product pair", pat)
                raise self.protocol.error("unsupported", f"unsupported let pattern '{pat['kind']}'", pat)
            ann_ty = rhs_ty if ann_ty is None else ann_ty
            s_g, r_g, explicit_r = self._parse_grade_ann(
                cast("Node | None", binding.get("grade")), binding, gvars, allow_omitted=False,
            )
            luid = self._register_binder(bname, _span(binding), s_g, r_g, explicit_r, role="let")
            local_env = dict(env)
            local_env[bname] = (luid, "val", ann_ty)
            bod_term = self._lower_expr(body_node, local_env, gvars, expected_ty=expected_ty)
            return IRLet(luid, bname, tuple(_span(binding)), s_g, r_g, ann_ty, rhs_term, bod_term, explicit_r)
        if kind == "lambda":
            params = cast("list[Node]", node["parameters"])
            if not params:
                raise self.protocol.error("unsupported", "nullary lambdas are outside GradedCore", node)
            body_node = cast("Node", node["body"])
            return self._lower_lambda_chain(params, body_node, env, gvars, expected_ty=expected_ty)
        if kind == "typed_lambda":
            sig = cast("Node", node["signature"])
            params = cast("list[Node]", sig["parameters"])
            if not params:
                raise self.protocol.error("unsupported", "nullary lambdas are outside GradedCore", node)
            body_node = cast("Node", node["body"])
            return self._lower_lambda_chain(params, body_node, env, gvars, expected_ty=expected_ty)
        if kind == "member":
            return self._lower_member_expr(node, env, gvars)
        if kind == "match_expression":
            return self._lower_match_expr(node, env, gvars, expected_ty=expected_ty)
        if kind == "call":
            term, _ = self._lower_call_expr(node, env, gvars, expected_ty=expected_ty)
            return term
        raise self.protocol.error("unsupported", f"expression '{kind}' is outside GradedCore", node)

    def _lower_addition(
        self,
        left: Node,
        right: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> IRTerm:
        nat = IRNat()
        lhs = self._lower_expr(left, env, gvars, expected_ty=nat)
        rhs = self._lower_expr(right, env, gvars, expected_ty=nat)
        left_index = _term_as_idx(lhs)
        right_index = _term_as_idx(rhs)
        if left_index is not None and right_index is not None:
            return IRNatVal(IRIdxAdd(left_index, right_index))

        left_uid = self._fresh_uid()
        right_uid = self._fresh_uid()
        one, zero = _gone(self.domain), _gzero(self.domain)
        result = IRNatVal(IRIdxAdd(IRIdxVar(left_uid), IRIdxVar(right_uid)))
        right_let = IRLet(right_uid, f"_add_r{right_uid}", tuple(_span(right)), one, zero, nat, rhs, result)
        return IRLet(left_uid, f"_add_l{left_uid}", tuple(_span(left)), one, zero, nat, lhs, right_let)

    def _lower_member_expr(
        self,
        node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> IRTerm:
        target = cast("Node", node["value"])
        fname = _name(node["name"])
        dotted = _IntrinsicsMixin._dotted_member_path(node)
        if dotted is not None and dotted.split(".", 1)[0] not in env:
            resolved = self._resolve_callable_import(dotted, node)
            if resolved is not None:
                if self._declared_nullary(dotted):
                    raise self.protocol.error("grade", "nullary declaration requires an explicit call", node)
                return resolved[0]

        receiver = self._lower_expr(target, env, gvars)
        analyzer = _IRAnalyzer(self.domain)
        analyzer.env_types.update((uid, ty) for uid, _, ty in env.values())
        receiver_ty, _, _ = analyzer.infer(receiver)
        span = _span(node)
        zero = _gzero(self.domain)
        if isinstance(receiver_ty, IRBox) and fname == "Value":
            uid = self._register_binder(fname, span, receiver_ty.grade, None, False, role="projection")
            return IRLetBox(uid, fname, tuple(span), zero, self._fresh_uid(), receiver_ty.inner, receiver, IRVar(uid))
        if isinstance(receiver_ty, IRRecord) and receiver_ty.nominal_name is not None:
            spec = self.record_specs[receiver_ty.nominal_name]
            # Project by matching the entire receiver. The selected field is used once and all others zero times.
            binders = tuple(
                (self._register_binder(name, span, grade, None, False, role="projection"), name, tuple(span))
                for (name, *_), (_, grade, _) in zip(spec.fields, receiver_ty.fields, strict=True)
            )
            for (uid, name, _), (_, _, field_ty) in zip(binders, receiver_ty.fields, strict=True):
                if fname == name:
                    return IRMatchRecord(receiver_ty.rec_id, _gone(self.domain), self._fresh_uid(), field_ty,
                                         receiver, binders, IRVar(uid))
            raise self.protocol.error("grade", f"unknown field '{fname}' on '{spec.name}'", node)
        if (isinstance(receiver_ty, IRSigma) and receiver_ty.nominal_name is not None
                and (spec := self.record_specs.get(receiver_ty.nominal_name)) is not None):
            if fname == spec.fields[0][0] and isinstance(receiver_ty.fst_ty, IRNat):
                if isinstance(receiver, IRVar):
                    return IRNatVal(IRIdxFst(receiver.uid))
                uid = self._fresh_uid()
                return IRLet(uid, f"_projection_receiver{uid}", tuple(span), _gone(self.domain), zero,
                             receiver_ty, receiver, IRNatVal(IRIdxFst(uid)), False)
            if all(field[0] != fname for field in spec.fields):
                raise self.protocol.error("grade", f"unknown field '{fname}' on '{spec.name}'", node)
        raise self.protocol.error("grade", f"unsupported member projection '.{fname}'", node)

    def _lower_tuple_expr(
        self,
        node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
        expected_ty: IRTy | None,
    ) -> IRTerm:
        values = cast("list[Node]", node["values"])
        if len(values) < 2:
            raise self.protocol.error("unsupported", "tuple requires at least 2 elements", node)
        analyzer = _IRAnalyzer(self.domain)
        analyzer.env_types.update((uid, ty) for uid, _, ty in env.values())
        fields: list[tuple[IRTerm, IRTy]] = []
        # Products use a right-associated telescope of independent fields.
        for value in values[:-1]:
            product = expected_ty if isinstance(expected_ty, IRSigma) and expected_ty.nominal_name is None else None
            field = self._lower_expr(value, env, gvars, expected_ty=product.fst_ty if product else None)
            field_ty, _, _ = analyzer.infer(field)
            fields.append((field, field_ty))
            expected_ty = product.snd_ty if product else None
        tail = self._lower_expr(values[-1], env, gvars, expected_ty=expected_ty)
        tail_ty, _, _ = analyzer.infer(tail)
        zero = _gzero(self.domain)
        for head, head_ty in reversed(fields):
            uid = self._fresh_uid()
            tail = IRPair(uid, zero, head_ty, tail_ty, head, tail)
            tail_ty = IRSigma(uid, zero, head_ty, tail_ty)
        return tail

    def _lower_lambda_chain(
        self,
        params: list[Node],
        body_node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
        *,
        expected_ty: IRTy | None,
    ) -> IRTerm:
        if not params:
            return self._lower_expr(body_node, env, gvars, expected_ty=expected_ty)
        p = params[0]
        pname = _name(p["name"])
        if pname == "_" or pname in env:
            raise self.protocol.error("grade", f"duplicate or invalid graded binder '{pname}'", p)
        dom_ty = self._lower_type(cast("Node", p["type"]), env, gvars) if p.get("type") is not None else (
            expected_ty.dom if isinstance(expected_ty, IRPi) else IRNat()
        )
        s_g, r_g, explicit_r = self._parse_grade_ann(cast("Node | None", p.get("grade")), p, gvars)
        puid = self._register_binder(pname, _span(p), s_g, r_g, explicit_r, role="lambda")
        local_env = dict(env)
        local_env[pname] = (puid, "val", dom_ty)
        next_exp = expected_ty.cod if isinstance(expected_ty, IRPi) else None
        if isinstance(expected_ty, IRPi) and expected_ty.uid != puid:
            next_exp = _subst_uid_ty(expected_ty.cod, expected_ty.uid, rep_idx=IRIdxVar(puid), rep_ty=IRTVar(puid))
        bod = self._lower_lambda_chain(params[1:], body_node, local_env, gvars, expected_ty=next_exp)
        return IRLam(puid, pname, tuple(_span(p)), s_g, r_g, dom_ty, bod, explicit_r)

    def _declared_nullary(self, name: str) -> bool:
        decl = self.declarations.get(name)
        if decl is None and name in self.imports:
            _, export = self.imports[name]
            decl = next((item for item in cast("list[Node]", export.syntax["declarations"])
                         if item["kind"] in {"definition", "function", "theorem", "lemma"}
                         and _name(item["name"]) == export.name), None)
        return decl is not None and not decl["parameters"]

    def _check_nullary_call(self, name: str, arguments: list[Node], node: Node) -> None:
        if self._declared_nullary(name):
            if arguments:
                raise self.protocol.error("grade", f"nullary declaration '{name}' takes no arguments", node)
        elif not arguments:
            raise self.protocol.error("grade", "empty call requires a nullary declaration", node)

    def _lower_call_arguments(
        self,
        function: IRTerm,
        function_type: IRTy,
        arguments: list[Node],
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> tuple[IRTerm, IRTy]:
        analyzer = _IRAnalyzer(self.domain)
        labeled = False
        for argument in arguments:
            label = function_type.label if isinstance(function_type, IRPi) else None
            labeled = self._check_argument_label(argument, label, labeled)
            expected = function_type.dom if isinstance(function_type, IRPi) else None
            value = self._lower_expr(cast("Node", argument["value"]), env, gvars, expected_ty=expected)
            if isinstance(expected, IRSigma) and expected.nominal_name is not None:
                analyzer.env_types.update((uid, ty) for uid, _, ty in env.values())
                actual, _, _ = analyzer.infer(value)
                if isinstance(actual, IRSigma) and actual.nominal_name != expected.nominal_name:
                    raise self.protocol.error("grade", "argument differs from the declared dependent record type", argument)
            function = IRApp(function, value)
            if isinstance(function_type, IRPi):
                function_type = analyzer._app_ty(function_type.dom, function_type.cod, value, function_type.uid)
        return function, function_type

    def _check_argument_label(self, argument: Node, expected: str | None, labeled: bool) -> bool:
        label = argument.get("label")
        if label is None:
            if labeled:
                raise self.protocol.error("name", "positional arguments cannot follow a named argument", argument)
            return False
        if expected is None:
            raise self.protocol.error("name", "unnamed callable parameters do not accept argument labels", argument)
        if (spelling := _name(label)) != expected:
            raise self.protocol.error("name", f"expected argument label '{expected}', got '{spelling}'", argument)
        return True

    def _positional_constructor_values(self, arguments: list[Node]) -> list[Node]:
        for argument in arguments:
            if argument.get("label") is not None:
                raise self.protocol.error("unsupported", "labeled constructor arguments are not supported in graded checking", argument)
        return [cast("Node", argument["value"]) for argument in arguments]

    def _box_constructor(
        self,
        call: Node,
        callee: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> tuple[IRTy, GExpr, Node]:
        targs = cast("list[Node]", callee["arguments"])
        if len(targs) != 2:
            raise self.protocol.error("grade", "Box requires payload type and grade", callee)
        args = self._positional_constructor_values(cast("list[Node]", call["arguments"]))
        if len(args) != 1:
            raise self.protocol.error("grade", "Box requires one payload argument", call)
        inner = self._lower_type(_type_arg(targs[0]), env, gvars)
        return inner, self._parse_gexpr(_type_arg(targs[1]), gvars), args[0]

    def _record_constructor_values(self, spec: _RecordSpec, arguments: list[Node], site: Node) -> list[Node]:
        if len(arguments) != len(spec.fields):
            raise self.protocol.error("grade", f"record '{spec.name}' expects {len(spec.fields)} arguments", site)
        labeled = False
        for argument, (field_name, _, _, _, _) in zip(arguments, spec.fields, strict=True):
            labeled = self._check_argument_label(argument, field_name, labeled)
        return [cast("Node", argument["value"]) for argument in arguments]

    def _lower_dependent_record_constructor(
        self,
        spec: _RecordSpec,
        type_args: list[Node],
        args: list[Node],
        site: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
    ) -> IRPair:
        ty = self._dependent_record_type(spec, type_args, site, env, gvars)
        fst = self._lower_expr(args[0], env, gvars, expected_ty=ty.fst_ty)
        snd_expected = _IRAnalyzer(self.domain)._app_ty(ty.fst_ty, ty.snd_ty, fst, ty.uid)
        snd = self._lower_expr(args[1], env, gvars, expected_ty=snd_expected)
        return IRPair(ty.uid, ty.r, ty.fst_ty, ty.snd_ty, fst, snd, nominal_name=ty.nominal_name)

    def _lower_call_expr(
        self,
        node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
        *,
        expected_ty: IRTy | None,
    ) -> tuple[IRTerm, IRTy | None]:
        callee = cast("Node", node["callee"])
        while callee["kind"] == "group":
            callee = cast("Node", callee["value"])
        arguments = cast("list[Node]", node["arguments"])
        if callee["kind"] == "generic_application":
            base = cast("Node", callee["value"])
            bname = self._callee_path(base)
            if bname is not None and self._is_box_name(bname, base):
                inner_t, q_g, payload = self._box_constructor(node, callee, env, gvars)
                return IRPromote(q_g, self._lower_expr(payload, env, gvars, expected_ty=inner_t)), None
            if bname is not None and (spec := self._resolve_record_spec(bname, base)) is not None:
                targs = cast("list[Node]", callee["arguments"])
                args = self._record_constructor_values(spec, arguments, node)
                if spec.is_dependent_pair:
                    return self._lower_dependent_record_constructor(spec, targs, args, node, env, gvars), None
                inst_fields = self._instantiate_record_fields(spec, targs, node, env, gvars)
                rec_fields = tuple(
                    (idx, fg, ft, self._lower_expr(arg, env, gvars, expected_ty=ft))
                    for (idx, fg, ft), arg in zip(inst_fields, args, strict=True)
                )
                return IRRecordMk(spec.rec_id, rec_fields, nominal_name=spec.identity), None
            if bname is not None and (constructor := self._sum_constructor(bname)) is not None:
                args = self._positional_constructor_values(arguments)
                targs = cast("list[Node]", callee["arguments"])
                uname, cidx = constructor
                uspec = self._ensure_union(uname)
                if len(args) != 1 or not uspec.ctors[cidx][1]:
                    raise self.protocol.error("grade", "graded sum construction requires one declared payload", node)
                if len(targs) != len(uspec.generics):
                    raise self.protocol.error("grade", f"wrong type argument count for '{uname}'", node)
                subst_map = {gn: _type_arg(ta) for gn, ta in zip(uspec.generics, targs, strict=True)}
                lhs_t = self._lower_type_subst(uspec.ctors[0][1][0][1], subst_map, env, gvars) if uspec.ctors[0][1] else IRNat()
                rhs_t = self._lower_type_subst(uspec.ctors[1][1][0][1], subst_map, env, gvars) if uspec.ctors[1][1] else IRNat()
                val = self._lower_expr(args[0], env, gvars, expected_ty=lhs_t if cidx == 0 else rhs_t)
                return (IRInl(rhs_t, val, uname) if cidx == 0 else IRInr(lhs_t, val, uname)), None
            if bname is not None and (
                bname in self.declarations or bname in self.compiled_defs
                or (self.resolve_import is not None and self.resolve_import(bname) is not None)
            ):
                targs = cast("list[Node]", callee["arguments"])
                resolved = self._resolve_callable_import(bname, node)
                if resolved is None:
                    raise self.protocol.error("grade", f"unknown callable '{bname}'", node)
                fn_term, fn_ty = resolved
                cur_term = fn_term
                cur_ty = fn_ty
                for ta in targs:
                    ta_ty = self._lower_type(_type_arg(ta), env, gvars)
                    cur_term = IRApp(cur_term, IRTypeVal(ta_ty))
                    if isinstance(cur_ty, IRPi):
                        cur_ty = _subst_uid_ty(cur_ty.cod, cur_ty.uid, rep_ty=ta_ty)
                self._check_nullary_call(bname, arguments, node)
                return self._lower_call_arguments(cur_term, cur_ty, arguments, env, gvars)
        cname = self._callee_path(callee)
        if cname is not None:
            if (spec := self._resolve_record_spec(cname, callee)) is not None:
                args = self._record_constructor_values(spec, arguments, node)
                if spec.is_dependent_pair:
                    return self._lower_dependent_record_constructor(spec, [], args, node, env, gvars), None
                if spec.generics and isinstance(expected_ty, IRRecord) and expected_ty.nominal_name == spec.identity:
                    inst_fields = expected_ty.fields
                else:
                    inst_fields = self._instantiate_record_fields(spec, [], node, env, gvars)
                rec_fields = tuple(
                    (idx, fg, ft, self._lower_expr(arg, env, gvars, expected_ty=ft))
                    for (idx, fg, ft), arg in zip(inst_fields, args, strict=True)
                )
                return IRRecordMk(spec.rec_id, rec_fields, nominal_name=spec.identity), None
            if (constructor := self._sum_constructor(cname)) is not None:
                args = self._positional_constructor_values(arguments)
                uname, cidx = constructor
                uspec = self._ensure_union(uname)
                if len(args) != 1 or not uspec.ctors[cidx][1]:
                    raise self.protocol.error("grade", "graded sum construction requires one declared payload", node)
                if isinstance(expected_ty, IRSum):
                    lhs_t, rhs_t = expected_ty.lhs, expected_ty.rhs
                else:
                    lhs_t = self._lower_type(uspec.ctors[0][1][0][1], env, gvars) if uspec.ctors[0][1] else IRNat()
                    rhs_t = self._lower_type(uspec.ctors[1][1][0][1], env, gvars) if uspec.ctors[1][1] else IRNat()
                val = self._lower_expr(args[0], env, gvars, expected_ty=lhs_t if cidx == 0 else rhs_t)
                return (IRInl(rhs_t, val, uname) if cidx == 0 else IRInr(lhs_t, val, uname)), None
            if cname in env:
                uid, _, ty = env[cname]
                if not arguments:
                    raise self.protocol.error("grade", "empty call requires a nullary declaration", node)
                return self._lower_call_arguments(IRVar(uid), ty, arguments, env, gvars)
            resolved = self._resolve_callable_import(cname, node)
            if resolved is not None:
                fn_term, fn_ty = resolved
                self._check_nullary_call(cname, arguments, node)
                return self._lower_call_arguments(fn_term, fn_ty, arguments, env, gvars)
        if not arguments:
            raise self.protocol.error("grade", "empty call requires a nullary declaration", node)
        if callee["kind"] == "call":
            # Keep the declared result telescope when applying a returned callable.
            fn_term, fn_ty = self._lower_call_expr(callee, env, gvars, expected_ty=None)
        else:
            fn_term, fn_ty = self._lower_expr(callee, env, gvars), None
        if fn_ty is None:
            analyzer = _IRAnalyzer(self.domain)
            analyzer.env_types.update((uid, ty) for uid, _, ty in env.values())
            fn_ty, _, _ = analyzer.infer(fn_term)
        return self._lower_call_arguments(fn_term, fn_ty, arguments, env, gvars)

    def _record_pattern_arguments(self, spec: _RecordSpec, pattern: Node) -> list[Node]:
        arguments = cast("list[Node]", pattern["arguments"])
        if len(arguments) != len(spec.fields):
            raise self.protocol.error("grade", f"record '{spec.name}' expects {len(spec.fields)} pattern arguments", pattern)
        labeled = False
        fields: list[Node] = []
        for argument, (field_name, _, _, _, _) in zip(arguments, spec.fields, strict=True):
            if argument["kind"] == "labeled_pattern":
                labeled = True
                if (spelling := _name(argument["label"])) != field_name:
                    raise self.protocol.error(
                        "name", f"expected pattern field label '{field_name}', got '{spelling}'", argument,
                    )
                fields.append(cast("Node", argument["pattern"]))
            else:
                if labeled:
                    raise self.protocol.error("name", "positional pattern arguments cannot follow a labeled pattern argument", argument)
                fields.append(argument)
        return fields

    def _lower_box_elimination(
        self,
        pat: Node,
        scrut_term: IRTerm,
        scrut_ty: IRBox,
        body_node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
        *,
        motive_uid: int,
        expected_ty: IRTy | None,
        motive_node: Node | None = None,
        kappa: GExpr | None = None,
    ) -> IRLetBox:
        if pat["kind"] != "constructor_pattern" or not self._is_box_name(_name(pat["name"]), pat):
            raise self.protocol.error("grade", "Box scrutinee must match a Box constructor pattern", pat)
        pargs = cast("list[Node]", pat["arguments"])
        if len(pargs) != 1 or pargs[0]["kind"] not in {"binding_pattern", "wildcard_pattern"}:
            raise self.protocol.error("unsupported", "graded Box patterns require one binding or wildcard", pat)
        [bpat] = pargs
        bname = _name(bpat["name"]) if bpat["kind"] == "binding_pattern" else "_"
        xuid = self._fresh_uid()
        motive_ty = expected_ty
        if motive_node is not None:
            mot_env = dict(env)
            mot_env[_name(motive_node["name"])] = (motive_uid, "unbox", scrut_ty)
            motive_ty = self._lower_type(cast("Node", motive_node["type"]), mot_env, gvars)
        elif motive_ty is not None and isinstance(scrut_term, IRVar):
            # Abstract the stable box for
            # [motive specialization](../../docs/extensions/graded-foundation.md#dependent-data-and-elimination).
            motive_ty = _subst_uid_ty(motive_ty, scrut_term.uid, rep_idx=IRIdxVar(motive_uid))

        analyzer = _IRAnalyzer(self.domain, infer_holes=self.infer_grades)
        body_expected = motive_ty
        if motive_ty is not None and isinstance(scrut_ty.inner, IRNat):
            body_expected = analyzer._subst_box_nat_ty(motive_ty, motive_uid, scrut_ty.grade, IRIdxVar(xuid))
        local_env = dict(env)
        if bname != "_":
            local_env[bname] = (xuid, "val", scrut_ty.inner)
        body = self._lower_expr(body_node, local_env, gvars, expected_ty=body_expected)
        if motive_ty is None:
            analyzer.env_types.update((uid, ty) for uid, _, ty in local_env.values())
            analyzer.env_types[xuid] = scrut_ty.inner
            motive_ty, _, _ = analyzer.infer(body)
            if analyzer._ty_uses_uid(motive_ty, xuid):
                raise self.protocol.error("grade", "dependent Box elimination requires an expected result type", body_node)
        if kappa is None:
            kappa = analyzer.ty_demand(motive_ty).get(motive_uid, _gzero(self.domain))
        self._register_binder(bname, _span(bpat), scrut_ty.grade, None, False, role="pattern", uid=xuid)
        return IRLetBox(xuid, bname, tuple(_span(bpat)), kappa, motive_uid, motive_ty, scrut_term, body)

    def _lower_pair_elimination(
        self,
        pat: Node,
        scrut_term: IRTerm,
        scrut_ty: IRSigma,
        body_node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
        *,
        motive_uid: int,
        expected_ty: IRTy | None,
        motive_node: Node | None = None,
        kappa: GExpr | None = None,
    ) -> IRLetPair:
        if pat["kind"] == "constructor_pattern":
            pat_cname = _name(pat["name"])
            pat_record = self._resolve_record_spec(pat_cname, pat)
            if (scrut_ty.nominal_name is not None
                    and (pat_record is None or pat_record.identity != scrut_ty.nominal_name)):
                record_name = self.record_specs[scrut_ty.nominal_name].name
                raise self.protocol.error(
                    "grade",
                    f"inferred graded type differs from the declared dependent type ('{pat_cname}' vs '{record_name}')",
                    pat,
                )
            pargs = (self._record_pattern_arguments(pat_record, pat) if pat_record is not None
                     else cast("list[Node]", pat["arguments"]))
        elif pat["kind"] == "tuple_pattern":
            pargs = cast("list[Node]", pat["patterns"])
        else:
            raise self.protocol.error("grade", "expected constructor or tuple pattern for pair", pat)
        wide_product = len(pargs) > 2 and pat["kind"] == "tuple_pattern" and scrut_ty.nominal_name is None
        if len(pargs) != 2 and not wide_product:
            raise self.protocol.error("grade", "pair pattern requires 2 binders", pat)
        for argument in pargs:
            if argument["kind"] != "binding_pattern":
                raise self.protocol.error("unsupported", "graded pair patterns require binding patterns", argument)
        xpat, ypat = pargs[:2]
        xuid, yuid = self._fresh_uid(), self._fresh_uid()
        xname = _name(xpat["name"])
        # The synthetic tail cannot capture a name in the source body.
        yname = f"$pair_tail{yuid}" if wide_product else _name(ypat["name"])
        motive_ty = expected_ty
        if motive_node is not None:
            mot_env = dict(env)
            mot_env[_name(motive_node["name"])] = (motive_uid, "record_scrut", scrut_ty)
            motive_ty = self._lower_type(cast("Node", motive_node["type"]), mot_env, gvars)
        elif motive_ty is not None and isinstance(scrut_term, IRVar):
            # Abstract the stable scrutinee for
            # [motive specialization](../../docs/extensions/graded-foundation.md#dependent-data-and-elimination).
            motive_ty = _subst_uid_ty(motive_ty, scrut_term.uid, rep_idx=IRIdxVar(motive_uid))
        analyzer = _IRAnalyzer(self.domain)
        zero = _gzero(self.domain)
        bod_env = dict(env)
        snd_ty = _subst_uid_ty(scrut_ty.snd_ty, scrut_ty.uid, rep_idx=IRIdxVar(xuid), rep_ty=IRTVar(xuid))
        bod_env[xname] = (xuid, "val", scrut_ty.fst_ty)
        bod_env[yname] = (yuid, "val", snd_ty)
        bod_exp = (analyzer._subst_pair_ty(motive_ty, motive_uid, IRIdxVar(xuid), IRIdxVar(yuid))
                   if motive_ty is not None else None)
        if wide_product:
            if not isinstance(snd_ty, IRSigma) or snd_ty.nominal_name is not None:
                raise self.protocol.error("grade", "tuple pattern has more fields than the product", pat)
            # Use the same right association as tuple introduction and retain each checked pair elimination.
            tail_pattern: Node = {**pat, "patterns": pargs[1:]}
            bod_term = self._lower_pair_elimination(
                tail_pattern, IRVar(yuid), snd_ty, body_node, bod_env, gvars,
                motive_uid=self._fresh_uid(), expected_ty=bod_exp,
            )
        else:
            bod_term = self._lower_expr(body_node, bod_env, gvars, expected_ty=bod_exp)
        analyzer.env_types.update((uid, ty) for uid, _, ty in env.values())
        analyzer.env_types.update({xuid: scrut_ty.fst_ty, yuid: snd_ty})
        bod_ty, uses, _ = analyzer.infer(bod_term)
        if motive_ty is None:
            if any(analyzer._ty_uses_uid(bod_ty, uid) for uid in (xuid, yuid)):
                raise self.protocol.error("grade", "dependent pair elimination requires an expected result type", body_node)
            motive_ty = bod_ty
        if kappa is None:
            kappa = analyzer.ty_demand(motive_ty).get(motive_uid, zero)
        s_g = _gexpr_join(uses.get(xuid, zero), uses.get(yuid, zero), self.domain)
        if xpat.get("grade") is not None:
            s_g, _, _ = self._parse_grade_ann(cast("Node", xpat["grade"]), xpat, gvars)
        self._register_binder(xname, _span(xpat), s_g, None, False, role="pattern", uid=xuid)
        self._register_binder(yname, _span(ypat), s_g, None, False, role="pattern", uid=yuid)
        return IRLetPair(xuid, yuid, xname, yname, tuple(_span(xpat)), tuple(_span(ypat)),
                         s_g, kappa, motive_uid, motive_ty, scrut_term, bod_term)

    def _lower_record_elimination(
        self,
        pat: Node,
        scrut_term: IRTerm,
        scrut_ty: IRRecord,
        body_node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
        *,
        motive_uid: int,
        expected_ty: IRTy | None,
        motive_node: Node | None = None,
    ) -> IRMatchRecord:
        if pat["kind"] != "constructor_pattern":
            raise self.protocol.error("grade", "expected constructor pattern for record", pat)
        pat_cname = _name(pat["name"])
        pat_record = self._resolve_record_spec(pat_cname, pat)
        if (scrut_ty.nominal_name is not None
                and (pat_record is None or pat_record.identity != scrut_ty.nominal_name)):
            record_name = self.record_specs[scrut_ty.nominal_name].name
            raise self.protocol.error(
                "grade",
                f"inferred graded type differs from the declared dependent type ('{pat_cname}' vs '{record_name}')",
                pat,
            )
        pargs = (self._record_pattern_arguments(pat_record, pat) if pat_record is not None
                 else cast("list[Node]", pat["arguments"]))
        if len(pargs) != len(scrut_ty.fields):
            raise self.protocol.error(
                "grade", f"record '{pat_cname}' expects {len(scrut_ty.fields)} pattern arguments", pat,
            )
        binders: list[tuple[int, str, tuple[int, ...]]] = []
        bod_env = dict(env)
        for parg, (_, fg, ft) in zip(pargs, scrut_ty.fields, strict=True):
            if parg["kind"] not in {"binding_pattern", "wildcard_pattern"}:
                raise self.protocol.error("unsupported", "graded record patterns require binding or wildcard patterns", parg)
            bname = _name(parg["name"]) if parg["kind"] == "binding_pattern" else "_"
            buid = self._register_binder(bname, _span(parg), fg, None, False, role="pattern")
            binders.append((buid, bname, tuple(_span(parg))))
            if bname != "_":
                bod_env[bname] = (buid, "val", ft)
        mot_ty = (
            self._lower_type(cast("Node", motive_node["type"]), env, gvars)
            if motive_node is not None else expected_ty
        )
        bod = self._lower_expr(body_node, bod_env, gvars, expected_ty=mot_ty)
        if mot_ty is None:
            analyzer = _IRAnalyzer(self.domain)
            analyzer.env_types.update((uid, ty) for uid, _, ty in bod_env.values())
            bod_ty, _, _ = analyzer.infer(bod)
            if any(analyzer._ty_uses_uid(bod_ty, buid) for buid, _, _ in binders):
                raise self.protocol.error("grade", "dependent record elimination requires an expected result type", body_node)
            mot_ty = bod_ty
        return IRMatchRecord(scrut_ty.rec_id, _gone(self.domain), motive_uid, mot_ty, scrut_term, tuple(binders), bod)

    def _lower_match_expr(
        self,
        node: Node,
        env: Mapping[str, tuple[int, str, IRTy]],
        gvars: Mapping[str, int],
        *,
        expected_ty: IRTy | None,
    ) -> IRTerm:
        scrut_node = cast("Node", node["value"])
        scrut_term = self._lower_expr(scrut_node, env, gvars)
        an = _IRAnalyzer(self.domain)
        for uid, _, ty in env.values():
            an.env_types[uid] = ty
        scrut_ty, _, _ = an.infer(scrut_term)
        motive_node = cast("Node | None", node.get("motive"))
        cases = self._graded_match_cases(scrut_ty, node)
        muid = self._fresh_uid()
        mot_var = _name(motive_node["name"]) if motive_node is not None else f"_whole_{muid}"
        kappa_g = _gzero(self.domain)
        explicit_kappa = False
        if motive_node is not None and motive_node.get("grade") is not None:
            kappa_g, _, _ = self._parse_grade_ann(cast("Node", motive_node["grade"]), motive_node, gvars)
            explicit_kappa = True

        # Lower Box match
        if isinstance(scrut_ty, IRBox):
            if len(cases) != 1:
                raise self.protocol.error("grade", "Box match requires exactly 1 Box(...) branch", node)
            if explicit_kappa:
                self._register_binder(f"{mot_var}(motive)", _span(motive_node or node), kappa_g, kappa_g, True, role="motive", uid=0)
            arm = cases[0]
            return self._lower_box_elimination(
                cast("Node", arm["pattern"]), scrut_term, scrut_ty, cast("Node", arm["value"]), env, gvars,
                motive_uid=muid, expected_ty=expected_ty, motive_node=motive_node,
                kappa=kappa_g if explicit_kappa else None,
            )

        # Lower dependent pair / Sigma match
        if isinstance(scrut_ty, IRSigma):
            if len(cases) != 1:
                raise self.protocol.error("grade", "dependent record match requires 1 branch", node)
            arm = cases[0]
            return self._lower_pair_elimination(
                cast("Node", arm["pattern"]), scrut_term, scrut_ty, cast("Node", arm["value"]), env, gvars,
                motive_uid=muid, expected_ty=expected_ty, motive_node=motive_node,
                kappa=kappa_g if explicit_kappa else None,
            )

        # Lower Sum match (2 constructors)
        if isinstance(scrut_ty, IRSum):
            if len(cases) != 2:
                raise self.protocol.error("grade", "sum match requires 2 branches", node)
            lcase, rcase = self._ordered_sum_cases(scrut_ty, cases)
            lp, rp = cast("Node", lcase["pattern"]), cast("Node", rcase["pattern"])
            lp_args = cast("list[Node]", lp["arguments"]) if lp.get("arguments") else []
            rp_args = cast("list[Node]", rp["arguments"]) if rp.get("arguments") else []
            xpat = lp_args[0] if lp_args else lp
            ypat = rp_args[0] if rp_args else rp
            xname = _name(xpat["name"]) if xpat.get("name") else "l"
            yname = _name(ypat["name"]) if ypat.get("name") else "r"
            xuid = self._fresh_uid()
            yuid = self._fresh_uid()
            motive_ty = expected_ty
            if motive_node is not None:
                mot_env = dict(env)
                mot_env[mot_var] = (muid, "sum_scrut", scrut_ty)
                motive_ty = self._lower_type(cast("Node", motive_node["type"]), mot_env, gvars)
            elif motive_ty is not None and isinstance(scrut_term, IRVar):
                # Abstract the stable sum before
                # [motive specialization](../../docs/extensions/graded-foundation.md#dependent-data-and-elimination).
                motive_ty = an._spec_sum_subj(IRVar(muid), motive_ty, scrut_term.uid)
            l_env = dict(env)
            r_env = dict(env)
            if xpat["kind"] == "binding_pattern":
                l_env[xname] = (xuid, "val", scrut_ty.lhs)
            if ypat["kind"] == "binding_pattern":
                r_env[yname] = (yuid, "val", scrut_ty.rhs)
            l_expected = (an._spec_sum_subj(IRInl(scrut_ty.rhs, IRVar(xuid)), motive_ty, muid)
                          if motive_ty is not None else None)
            lb = self._lower_expr(cast("Node", lcase["value"]), l_env, gvars, expected_ty=l_expected)
            an.env_types[xuid] = scrut_ty.lhs
            l_type, u_l, _ = an.infer(lb)
            if motive_ty is None:
                if an._ty_uses_uid(l_type, xuid):
                    raise self.protocol.error("grade", "dependent sum elimination requires an expected result type", lcase)
                motive_ty = l_type
            r_expected = an._spec_sum_subj(IRInr(scrut_ty.lhs, IRVar(yuid)), motive_ty, muid)
            rb = self._lower_expr(cast("Node", rcase["value"]), r_env, gvars, expected_ty=r_expected)
            an.env_types[yuid] = scrut_ty.rhs
            _, u_r, _ = an.infer(rb)
            if not explicit_kappa:
                kappa_g = an.ty_demand(motive_ty).get(muid, _gzero(self.domain))
            ux = u_l.get(xuid, _gzero(self.domain))
            uy = u_r.get(yuid, _gzero(self.domain))
            s_g = _gexpr_join(ux, uy, self.domain)
            if _is_gzero(s_g, self.domain):
                s_g = _gone(self.domain)
            if xpat.get("grade") is not None or ypat.get("grade") is not None:
                if pattern_grade(xpat) != pattern_grade(ypat):
                    raise self.protocol.error("grade", "both sum payloads require the same grade", ypat)
                s_g, _, explicit_type = self._parse_grade_ann(cast("Node", xpat["grade"]), xpat, gvars)
                if explicit_type or isinstance(s_g, GHole):
                    raise self.protocol.error("unsupported", "sum patterns require a single explicit computation grade", xpat)
                self.annotations.add(id(ypat))
            return IRMatchSum(xuid, yuid, xname, yname, tuple(_span(xpat)), tuple(_span(ypat)),
                              s_g, kappa_g, muid, motive_ty, scrut_term, lb, rb, tuple(_span(node)))

        # Lower general non-dependent record match
        if isinstance(scrut_ty, IRRecord):
            if len(cases) != 1:
                raise self.protocol.error("grade", "record match requires 1 branch", node)
            arm = cases[0]
            return self._lower_record_elimination(
                cast("Node", arm["pattern"]), scrut_term, scrut_ty, cast("Node", arm["value"]), env, gvars,
                motive_uid=muid, expected_ty=expected_ty, motive_node=motive_node,
            )

        # Lower bool match `match (flag) { true => ..., false => ... }` to IRIf
        if isinstance(scrut_ty, IRBool) and len(cases) == 2:
            p0 = cast("Node", cases[0]["pattern"])
            p1 = cast("Node", cases[1]["pattern"])
            if p0["kind"] == "bool_pattern" and p1["kind"] == "bool_pattern" and p0["value"] != p1["value"]:
                th_case, el_case = (cases[0], cases[1]) if p0["value"] else (cases[1], cases[0])
                th = self._lower_expr(cast("Node", th_case["value"]), env, gvars, expected_ty=expected_ty)
                el = self._lower_expr(cast("Node", el_case["value"]), env, gvars, expected_ty=expected_ty)
                return IRIf(scrut_term, th, el)

        raise self.protocol.error("unsupported", "unsupported match scrutinee in GradedCore", node)

    def _extract_callable_body(self, decl: Node) -> Node:
        kind = decl["kind"]
        if kind == "definition":
            return definition_expression(cast("Node", decl["value"]))
        if kind == "function":
            body = cast("Node | None", decl.get("body"))
            if body is None:
                raise self.protocol.error("unsupported", "abstract function cannot be grade-replayed", decl)
            if body["kind"] == "expression_body":
                return cast("Node", body["value"])
            if body["kind"] == "block":
                stmts = cast("list[Node]", body["statements"])
                if not stmts:
                    raise self.protocol.error("unsupported", "empty function block has no graded return", body)
                return self._block_to_let_expr(stmts, body)
        raise self.protocol.error("unsupported", f"declaration kind '{kind}' has no pure expression body", decl)

    def _block_to_let_expr(self, stmts: list[Node], owner: Node) -> Node:
        if len(stmts) == 1:
            last = stmts[0]
            if last["kind"] == "return" and last.get("value") is not None:
                return cast("Node", last["value"])
            if last["kind"] == "expression_statement":
                return cast("Node", last["value"])
            raise self.protocol.error("unsupported", "graded function block must end in a return expression", last)
        head = stmts[0]
        if head["kind"] not in {"let", "let_pattern", "var", "typed_local"}:
            raise self.protocol.error("unsupported", f"statement '{head['kind']}' in graded function is unsupported", head)
        return {
            "kind": "let_expression",
            "span": head["span"],
            "binding": head,
            "body": self._block_to_let_expr(stmts[1:], owner),
        }

    def definition(self, name: str) -> _Definition:
        if name in self.seen_definitions:
            for d in self.definitions:
                if d.name == name:
                    return d
        decl = self.declarations.get(name)
        if decl is None:
            raise self.protocol.error("unsupported", f"unknown graded declaration '{name}'", self.syntax)

        # Parse generic parameters: Type/Type<n> generics -> outer Pi binders; <grade q : D> -> symbolic gvars!
        generics = cast("list[Node]", decl["generics"])
        gvars: dict[str, int] = {}
        env: dict[str, tuple[int, str, IRTy]] = {}
        type_param_binders: list[tuple[int, str, list[int], GExpr, GExpr | None, bool, IRTy]] = []
        next_gv = 0
        for gp in generics:
            gname = _name(gp["name"])
            gmode = cast("str", gp["mode"])
            if gmode == "grade":
                self._check_grade_parameter(gp)
                gvars[gname] = next_gv
                next_gv += 1
                self.annotations.add(id(gp))
            elif gmode == "type":
                lvl = 0
                if gp.get("type") is not None:
                    tnode = cast("Node", gp["type"])
                    if tnode["kind"] == "type" and _name(tnode["name"]) == "Type":
                        targs = cast("list[Node]", tnode["arguments"])
                        if targs:
                            lvl_arg = _type_arg(targs[0])
                            if lvl_arg["kind"] == "nat":
                                lvl = _nat_val(lvl_arg)
                dom_ty: IRTy = IRUniv(lvl)
                uid = self._register_binder(gname, _span(gp), _gzero(self.domain), None, False, role="type_generic")
                env[gname] = (uid, "val", dom_ty)
                type_param_binders.append((uid, gname, _span(gp), _gzero(self.domain), None, False, dom_ty))
            elif gmode == "ghost":
                dom_ty = self._lower_type(cast("Node", gp["type"]), env, gvars)
                uid = self._register_binder(gname, _span(gp), _gzero(self.domain), None, False, role="ghost_generic")
                env[gname] = (uid, "val", dom_ty)
                type_param_binders.append((uid, gname, _span(gp), _gzero(self.domain), None, False, dom_ty))

        val_params = cast("list[Node]", decl["parameters"])
        param_binders: list[tuple[int, str, list[int], GExpr, GExpr | None, bool, IRTy]] = []
        top_params: list[_Parameter] = []
        for p in val_params:
            if p.get("const"):
                raise self.protocol.error("unsupported", "const parameters are not supported in graded checking", p)
            pname = _name(p["name"])
            if pname == "_" or pname in env:
                raise self.protocol.error("grade", f"duplicate or invalid graded binder '{pname}'", p)
            dom_ty = self._lower_type(cast("Node", p["type"]), env, gvars)
            s_g, r_g, explicit_r = self._parse_grade_ann(cast("Node | None", p.get("grade")), p, gvars)
            puid = self._register_binder(pname, _span(p), s_g, r_g, explicit_r, role="param")
            env[pname] = (puid, "val", dom_ty)
            param_binders.append((puid, pname, _span(p), s_g, r_g, explicit_r, dom_ty))

        all_binders = [*type_param_binders, *param_binders]
        ret_node = cast("Node", decl["result"])
        ret_ty = self._lower_type(ret_node, env, gvars)
        body_node = self._extract_callable_body(decl)
        open_body = self._lower_expr(body_node, env, gvars, expected_ty=ret_ty)

        # Build closed term and closed expected Pi
        closed_term: IRTerm = open_body
        closed_expected: IRTy = ret_ty
        for uid, pname, pspan, s_g, r_g, explicit_r, dom_ty in reversed(all_binders):
            closed_term = IRLam(uid, pname, tuple(pspan), s_g, r_g, dom_ty, closed_term, explicit_r)
            label = pname if self.binders[uid].role == "param" else None
            closed_expected = IRPi(uid, s_g, r_g, dom_ty, closed_expected, label=label)

        # Solve any GHole grade inference targets via graded_inference.py
        solved_term, solved_exp, inferred_info = _solve_ir_grade_holes(self.protocol, closed_term, closed_expected, self.domain)
        # Fill omitted r values inside the IR so Rocq source_check_core verifies exact (s, r) everywhere
        filled_term, filled_exp, uid_aliases = _fill_omitted_r_and_pi(solved_term, solved_exp, self.domain)

        # Extract body, result and parameters by peeling declaration binders and leading curried lambdas.
        cur_t: IRTerm = filled_term
        cur_e: IRTy = filled_exp
        open_env_entries: list[tuple[int, IRTy, str]] = []
        param_meta_by_uid: dict[int, tuple[GExpr, GExpr, IRTy]] = {}
        peeled_binders: list[tuple[int, str, list[int], GExpr, GExpr | None, bool, IRTy]] = list(all_binders)
        for uid, pname, _pspan, _, _, _, _ in all_binders:
            if not isinstance(cur_t, IRLam) or not isinstance(cur_e, IRPi) or cur_t.r is None:
                raise RuntimeError("expected lambda/pi telescope matching binders")
            open_env_entries.append((uid, cur_t.dom, pname))
            param_meta_by_uid[uid] = (cur_t.s, cur_t.r, cur_t.dom)
            cur_t = cur_t.body
            cur_e = cur_e.cod
        # Peel leading IRLam binders matched against Fn(...) -> ... codomain
        while isinstance(cur_t, IRLam) and isinstance(cur_e, IRPi):
            lam_r = cur_t.r if cur_t.r is not None else _gzero(self.domain)
            sig_uid = uid_aliases.get(cur_t.uid, cur_e.uid)
            sig_meta = self.binders.get(sig_uid)
            exposed_name = (
                sig_meta.name
                if sig_meta is not None and sig_meta.role == "fn_param" and not sig_meta.name.startswith("_arg")
                else cur_t.name
            )
            open_env_entries.append((cur_t.uid, cur_t.dom, exposed_name))
            param_meta_by_uid[cur_t.uid] = (cur_t.s, lam_r, cur_t.dom)
            peeled_binders.append((cur_t.uid, exposed_name, list(cur_t.span), cur_t.s, lam_r, cur_t.explicit_r, cur_t.dom))
            if cur_e.uid != cur_t.uid:
                cur_e = _subst_uid_ty(cur_e.cod, cur_e.uid, rep_idx=IRIdxVar(cur_t.uid), rep_ty=IRTVar(cur_t.uid))
            else:
                cur_e = cur_e.cod
            cur_t = cur_t.body
        open_body_filled = cur_t
        open_ret_filled = cur_e

        # Collect trailing Pis, e.g. for Specialize, StereoRoute or Shape. Retain LetBox/LetPair
        # motives for result_type_uses.
        trailing_pi_params: list[tuple[int, str, list[int], GExpr, GExpr | None, bool, IRTy]] = []
        if not isinstance(open_body_filled, (IRLetBox, IRLetPair)):
            probe_e = open_ret_filled
            while isinstance(probe_e, IRPi):
                p_meta = self.binders.get(probe_e.uid)
                pname = p_meta.name if p_meta is not None else f"_p{probe_e.uid}"
                pspan = list(p_meta.span) if p_meta is not None else [0, 0]
                pr = probe_e.r if probe_e.r is not None else _gzero(self.domain)
                trailing_pi_params.append((probe_e.uid, pname, pspan, probe_e.s, pr, False, probe_e.dom))
                param_meta_by_uid[probe_e.uid] = (probe_e.s, pr, probe_e.dom)
                probe_e = probe_e.cod

        # Compute symbolic sample valuation (for <grade q : D> polymorphism) + symbolic gexpr obligations
        is_sub = isinstance(self.domain, CustomDomainSpec) or _domain_spec(self.domain).subgraded
        gvar_env: dict[int, str] | None = None
        symbolic_obs: list[tuple[GExpr, GExpr, str, int, str, bool]] = []
        symbolic_sum_demands: dict[tuple[GExpr, tuple[int, ...]], None] = {}
        if gvars:
            default_sample = (
                self.domain.one_expr
                if isinstance(self.domain, CustomDomainSpec)
                else _domain_spec(self.domain).one
            )
            gvar_env = dict.fromkeys(gvars.values(), default_sample)
            exact_branch_checks: dict[tuple[int, GExpr, GExpr, str], None] | None = (
                {} if not is_sub else None
            )
            def observe_grade(uid: int, actual: GExpr, allowance: GExpr, demand_kind: str) -> None:
                binder = self.binders.get(uid)
                if binder is not None and (actual.has_var() or allowance.has_var()):
                    symbolic_obs.append((actual, allowance, binder.name, uid, demand_kind, False))

            def observe_type(
                actual_ty: IRTy,
                expected_ty: IRTy,
                sub: bool,
                uid: int,
                demand_kind: str,
            ) -> None:
                binder = self.binders.get(uid)
                bname = "" if binder is None else binder.name
                symbolic_obs.extend(
                    _collect_symbolic_type_obligations(
                        actual_ty,
                        expected_ty,
                        subgraded=sub,
                        uid=uid,
                        name=bname,
                        demand_kind=demand_kind,
                    )
                )

            an = _IRAnalyzer(
                self.domain,
                exact_branch_checks=exact_branch_checks,
                observe_grade=observe_grade,
                observe_type=observe_type,
                symbolic_sum_demands=symbolic_sum_demands,
            )
            inferred_ty, _, _ = an.infer(filled_term)
            observe_type(inferred_ty, filled_exp, is_sub, 0, "type")
            if exact_branch_checks is not None:
                an.ty_demand(filled_exp)
            for uid, lhs, rhs, demand_kind in exact_branch_checks or ():
                binder = self.binders.get(uid)
                symbolic_obs.append((lhs, rhs, "" if binder is None else binder.name, uid, f"{demand_kind} branch", True))

        # Build parameter list for JSON report (peeled params + trailing Pi params in declaration order!)
        report_binders = [*peeled_binders, *trailing_pi_params]
        for idx, (uid, pname, pspan, _, _, explicit_r, _) in enumerate(report_binders):
            s_val, r_val, _ = param_meta_by_uid[uid]
            s_str = _serialize_gexpr_rocq(s_val, self.domain, gvar_env)
            r_str = _serialize_gexpr_rocq(r_val, self.domain, gvar_env)
            top_params.append(_Parameter(
                index=idx,
                uid=uid,
                name=pname,
                span=pspan,
                domain=self.domain.name if isinstance(self.domain, CustomDomainSpec) else self.domain.value,
                allowance=s_str,
                expected_type_uses=r_str if explicit_r else None,
            ))

        # Skipping substitution also requires absence from the rest of the telescope.
        zero_binders: list[tuple[int, str, list[int]]] = []
        for pos, (uid, pname, pspan, _, _, _, _) in enumerate(peeled_binders):
            _, r_val, _ = param_meta_by_uid[uid]
            r_lit = _serialize_gexpr_rocq(r_val, self.domain, gvar_env)
            if r_lit not in _BOUND_ZERO_VALUES or _IRAnalyzer._ty_uses_uid(open_ret_filled, uid):
                continue
            if not any(_IRAnalyzer._ty_uses_uid(dom, uid) for _, dom, _ in open_env_entries[pos + 1:]):
                zero_binders.append((uid, pname, pspan))

        # Detect if closed check has omitted-r elimination divergence (`r_body != r_cod` in exact domain).
        closed_compatible = True
        if not is_sub and open_env_entries:
            an_compat = _IRAnalyzer(self.domain)
            for u, dt, _ in open_env_entries:
                an_compat.env_types[u] = dt
            _, _, v_bod = an_compat.infer(open_body_filled)
            dem_ret = an_compat.ty_demand(open_ret_filled)
            for uid, _, _pspan, _, _, explicit_r, _ in peeled_binders:
                if not explicit_r:
                    rb = _serialize_gexpr_rocq(v_bod.get(uid, _gzero(self.domain)), self.domain, gvar_env)
                    rc = _serialize_gexpr_rocq(dem_ret.get(uid, _gzero(self.domain)), self.domain, gvar_env)
                    if rb != rc:
                        closed_compatible = False
                        break

        # Serialize closed and open forms for Rocq GradedCoreSource
        closed_term_g = _to_rocq_cterm(filled_term, [], self.domain, gvar_env)
        closed_exp_g = _to_rocq_cty(filled_exp, [], self.domain, gvar_env)

        # Build open_env in De Bruijn order (newest innermost at index 0)
        open_env_items: list[str] = []
        open_uids_prefix: list[int] = []
        an_open = _IRAnalyzer(self.domain)
        for uid, dom_ty, _ in open_env_entries:
            # Prior binders are in open_uids_prefix (already innermost-first)
            dom_s = _to_rocq_cty(dom_ty, open_uids_prefix, self.domain, gvar_env)
            dem = an_open.ty_demand(dom_ty)
            t_uses = [
                _serialize_gexpr_rocq(dem.get(prev_uid, _gzero(self.domain)), self.domain, gvar_env)
                for prev_uid in open_uids_prefix
            ]
            entry = (
                f"{{| cbinder := {uid}; cannotation := {dom_s}; "
                f"ctype_uses := [{'; '.join(t_uses)}] |}}"
            )
            open_env_items.insert(0, entry)
            open_uids_prefix.insert(0, uid)

        open_env_g = "[" + "; ".join(open_env_entries_g := open_env_items) + "]"
        _ = open_env_entries_g
        open_body_g = _to_rocq_cterm(open_body_filled, open_uids_prefix, self.domain, gvar_env)
        open_ret_g = _to_rocq_cty(open_ret_filled, open_uids_prefix, self.domain, gvar_env)

        used_records = tuple(sorted(self.record_names | self.union_specs.keys() | self.inductive_specs.keys() | self.used_box_names))
        # Build top-level binder allowances in De Bruijn order (`None` when omitted for open-check)
        open_expected_s: list[str] = []
        open_expected_r: list[str | None] = []
        open_uids_db: list[int] = [uid for uid, _, _ in reversed(open_env_entries)]
        explicit_type_grades = {uid for uid, _, _, _, _, explicit_r, _ in peeled_binders if explicit_r}
        for uid in open_uids_db:
            s_g, r_g, _ = param_meta_by_uid[uid]
            open_expected_s.append(_serialize_gexpr_rocq(s_g, self.domain, gvar_env))
            open_expected_r.append(
                _serialize_gexpr_rocq(r_g, self.domain, gvar_env) if uid in explicit_type_grades else None
            )

        # Build trailing Pi param metadata when IRLet precedes inner lambdas (e.g. Shape)
        trailing_meta: list[tuple[_Parameter, tuple[int, object, list[int], object]]] = []
        base_idx = len(peeled_binders)
        an_trail = _IRAnalyzer(self.domain)
        trail_env_params: list[_Parameter] = list(reversed(top_params[:base_idx]))
        for t_offset, (t_uid, _t_name, t_span, t_s, t_r, _, t_dom) in enumerate(trailing_pi_params):
            t_param = top_params[base_idx + t_offset]
            t_dem = an_trail.ty_demand(t_dom)
            t_ann = [
                {
                    "name": ep.name,
                    "span": ep.span,
                    "uses": _format_grade_atom(_serialize_gexpr_rocq(t_dem.get(ep.uid, _gzero(self.domain)), self.domain, gvar_env)),
                }
                for ep in trail_env_params
                if ep.uid in t_dem and not _is_gzero(t_dem[ep.uid], self.domain)
            ]
            t_s_atom = _format_grade_atom(_serialize_gexpr_rocq(t_s, self.domain, gvar_env))
            t_r_atom = _format_grade_atom(_serialize_gexpr_rocq(t_r or _gzero(self.domain), self.domain, gvar_env))
            trailing_meta.append((t_param, (t_uid, t_s_atom, t_span, cast("object", (t_r_atom, t_ann)))))
            trail_env_params.insert(0, t_param)

        defn = _Definition(
            index=len(self.definitions) + 1,
            name=name,
            source=decl,
            domain=self.domain,
            ir_term=filled_term,
            ir_expected=filled_exp,
            closed_term_gallina=closed_term_g,
            closed_expected_gallina=closed_exp_g,
            open_env_gallina=open_env_g,
            open_body_gallina=open_body_g,
            open_ret_gallina=open_ret_g,
            top_params=tuple(top_params[:base_idx]),
            binders=dict(self.binders),
            zero_type_use_binders=tuple(zero_binders),
            records=used_records,
            symbolic_gvars=tuple(gvars.items()),
            symbolic_obligations=tuple(dict.fromkeys(symbolic_obs)),
            symbolic_sum_demands=tuple(symbolic_sum_demands),
            inferred_grades=inferred_info,
            context="core" if closed_compatible else "core-open",
            open_expected_s=tuple(open_expected_s),
            open_expected_r=tuple(open_expected_r),
            trailing_pi_params=tuple(trailing_meta),
        )
        self.compiled_defs[name] = (filled_term, filled_exp)
        self.seen_definitions.add(name)
        self.definitions.append(defn)
        return defn
