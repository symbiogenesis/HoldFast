# SPDX-License-Identifier: Apache-2.0
"""Unified typed IR and Rocq Core replay checker for graded HoldFast sources."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from contextlib import ExitStack
from pathlib import Path
from types import MappingProxyType
from typing import cast

from toolchain import parser, proofenv
from toolchain.ast import MAX_SOURCE_BYTES, HoldFastError
from toolchain.elaborate_intrinsics import _IntrinsicsMixin
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder, syntax_nodes
from toolchain.elaborate_types import Node
from toolchain.graded_domains import (
    CustomDomainSpec,
    GHole,
    GradeDomain,
    _add_grades,
    _domain_spec,
    _eval_gexpr,
    _is_gzero,
    _name,
    _span,
    domain_carrier_key,
)
from toolchain.graded_ir import IRPi, _IRAnalyzer
from toolchain.graded_lowerer import (
    BoxExport,
    BoxResolver,
    GradeExport,
    GradeResolver,
    RecordExport,
    RecordResolver,
    _CoreLowerer,
    _Definition,
    _grade_parameter_domain,
    _local_box,
    _Parameter,
    _stable_capture_graph,
    indexed_record_export,
)
from toolchain.graded_replay import (
    _MODAL_NONZERO_SPECS,
    REPLAY_DEADLINE,
    SUPPORT_FILES,
    SharedReplayContext,
    _certificate,
    _default_replay_context,
    _format_grade_atom,
    _PersistentRocqSession,
    _replay,
    _replay_check,
    _rocq_top_command,
    check_certificate_refusal,
)
from toolchain.jsonutil import json_digest
from toolchain.source_file import ensure_unchanged, read_source

__all__ = [
    "REPLAY_DEADLINE",
    "SUPPORT_FILES",
    "_MODAL_NONZERO_SPECS",
    "BoxExport",
    "BoxResolver",
    "CustomDomainSpec",
    "GradeDomain",
    "GradeExport",
    "GradeResolver",
    "ModuleReplay",
    "Node",
    "RecordExport",
    "RecordResolver",
    "SharedReplayContext",
    "_CoreLowerer",
    "_Definition",
    "_PersistentRocqSession",
    "_replay",
    "_rocq_top_command",
    "check",
    "check_certificate_refusal",
    "domain_carrier_key",
    "indexed_record_export",
]

def _core_dependency_row(env_params: list[_Parameter], counts: list[object]) -> list[dict[str, object]]:
    # env_params is in De Bruijn order (innermost first), matching GradedCore rows.
    out: list[dict[str, object]] = []
    for param, val in zip(env_params, counts, strict=True):
        if isinstance(val, str) and val in {"LZero", "AZero", "Lo", "false", "0"}:
            continue
        if isinstance(val, (int, bool)) and int(val) == 0:
            continue
        out.append({"name": param.name, "span": param.span, "uses": val})
    return out


def _domain(protocol: _SurfaceSyntaxDecoder, node: Node, custom_domains: Mapping[str, CustomDomainSpec] | None = None) -> GradeDomain | CustomDomainSpec:
    annotation = cast("Node | None", node.get("grade"))
    if annotation is None:
        raise protocol.error("unsupported", "graded checking requires a grade domain annotation", node)
    if annotation["kind"] == "call":
        callee = cast("Node", annotation["callee"])
        if callee["kind"] == "name":
            name = _name(callee["name"])
            if name in GradeDomain:
                return GradeDomain(name)
            if custom_domains is not None and name in custom_domains:
                return custom_domains[name]
    raise protocol.error("unsupported", "graded checking requires a supported grade domain allowance", annotation)




class ModuleReplay:
    """Replay each graded declaration in its resolved import context via GradedCore."""

    def __init__(
        self,
        root: Path,
        protocol: _SurfaceSyntaxDecoder,
        syntax: Node,
        stack: ExitStack,
        *,
        resolve_box: BoxResolver | None = None,
        resolve_record: RecordResolver | None = None,
        requires_record_check: Callable[[str], bool] | None = None,
        infer_grades: bool = False,
        custom_domains: Mapping[str, CustomDomainSpec] | None = None,
        uid_counter: list[int] | None = None,
        shared_context: SharedReplayContext | None = None,
    ) -> None:
        self.root = root
        self.protocol = protocol
        self.syntax = syntax
        _ = stack
        self.resolve_box = resolve_box
        self.resolve_record = resolve_record
        self.requires_record_check = requires_record_check
        self.infer_grades = infer_grades
        self._uid_counter = uid_counter
        self._context: SharedReplayContext | None = shared_context
        self.custom_domains: dict[str, CustomDomainSpec] = dict(custom_domains or {})
        declarations = cast("list[Node]", syntax["declarations"])
        self.modal_type_names = {"bool", *(
            _name(node["name"]) for node in declarations if node["kind"] in {"record", "union", "inductive"}
        )}
        self.union_ctor_names = {
            _name(ctor["name"])
            for node in declarations if node["kind"] == "union"
            for ctor in cast("list[Node]", node["constructors"])
        }
        box_info = _local_box(protocol, declarations)
        self.box = None if box_info is None else box_info[0]
        self.box_domain = None if box_info is None else box_info[1]
        self.receipts: list[str] = []
        self.exports: dict[str, GradeExport] = {}
        self.modal_definitions: set[str] = set()
        self.zero_type_use_binders: dict[str, tuple[tuple[int, str, list[int]], ...]] = {}
        self.definition_certificates: dict[str, str] = {}
        self.last_definition: _Definition | None = None

    @property
    def context(self) -> SharedReplayContext:
        if self._context is None:
            self._context = _default_replay_context(self.root)
        return self._context

    def _is_box_name(self, name: str) -> bool:
        return ((name == "Box" and self.box_domain is not None)
                or (self.resolve_box is not None and self.resolve_box(name) is not None))

    def check(self, declaration: Node, resolve_import: GradeResolver) -> tuple[set[int], str | None]:
        protocol = self.protocol
        if declaration is self.box:
            return ({id(cast("list[Node]", declaration["generics"])[1]),
                     id(cast("list[Node]", declaration["parameters"])[0])}, None)
        if declaration["kind"] == "domain":
            return set(), None
        if declaration["kind"] in {"record", "union", "inductive"}:
            # Lift Box-only restriction: allow `<grade q : D>` and graded fields/constructors.
            ann_ids: set[int] = set()
            for node in syntax_nodes(declaration):
                if node["kind"] == "generic_parameter" and node["mode"] == "grade":
                    _grade_parameter_domain(protocol, node, self.custom_domains)
                    ann_ids.add(id(node))
                elif node.get("grade") is not None:
                    ann_ids.add(id(node))
            has_field_grade = declaration["kind"] == "record" and any(
                field.get("grade") is not None for field in cast("list[Node]", declaration["parameters"])
            )
            return ann_ids, "record" if has_field_grade else None

        modal = False
        annotations: list[Node] = []
        grade_generics: list[Node] = []
        box_uses: list[Node] = []
        record_uses: list[Node] = []
        for node in syntax_nodes(declaration):
            if node["kind"] == "generic_parameter" and node["mode"] == "grade":
                grade_generics.append(node)
                annotations.append(node)
            elif node.get("grade") is not None:
                annotations.append(node)
            if node["kind"] in {"type", "name", "member", "constructor_pattern"}:
                path = _IntrinsicsMixin._dotted_member_path(node) or (
                    _name(node["name"]) if isinstance(node.get("name"), dict) else None
                )
                if path is not None:
                    if self._is_box_name(path):
                        box_uses.append(node)
                        modal = True
                    elif self.requires_record_check is not None and self.requires_record_check(path):
                        record_uses.append(node)
                        modal = True
                    elif (path in self.modal_definitions
                          or path in self.union_ctor_names
                          or ((imported := resolve_import(path)) is not None and imported[1].modal)
                          or (node["kind"] == "type" and (
                              path in self.modal_type_names
                              or (self.resolve_record is not None and self.resolve_record(path) is not None)
                          ))):
                        modal = True
            elif node["kind"] in {"if_expression", "bool", "match_expression", "tuple", "tuple_type"}:
                modal = True

        if not annotations:
            if box_uses:
                raise protocol.error("unsupported", "graded Box operations require an annotated pure definition", box_uses[0])
            if record_uses:
                raise protocol.error(
                    "unsupported", "graded record operations require an annotated pure definition", record_uses[0],
                )
            return set(), None
        if declaration["kind"] not in {"definition", "function", "theorem", "lemma"}:
            raise protocol.error("unsupported", "graded checking supports definitions, functions, theorems, and data declarations", annotations[0])

        signature = (
            [*cast("list[Node]", declaration["parameters"]), cast("Node", declaration["result"])]
            if declaration["kind"] in {"definition", "function"} else []
        )
        interface_nodes = {id(node) for part in signature for node in syntax_nodes(part)}
        box_interface = any(id(node) in interface_nodes for node in box_uses)

        # Determine domain from explicit parameter/local annotations or <grade q : D> generic!
        domain: GradeDomain | CustomDomainSpec | None = None
        callable_input = False
        for gg in grade_generics:
            gg_dom = _grade_parameter_domain(protocol, gg, self.custom_domains)
            if domain is None:
                domain = gg_dom
            elif gg_dom != domain:
                raise protocol.error("unsupported", "a graded definition requires a single grade domain", gg)

        for annotation in annotations:
            if annotation in grade_generics:
                continue
            ann_node = cast("Node", annotation["grade"])
            if ann_node["kind"] == "call":
                ann_dom = _domain(protocol, annotation, self.custom_domains)
                if domain is None:
                    domain = ann_dom
                elif ann_dom != domain:
                    raise protocol.error("unsupported", "a graded definition requires a single grade domain", annotation)
            if (id(annotation) in interface_nodes and annotation["kind"] == "parameter"
                    and annotation["type"] is not None and any(
                        node["kind"] == "function_type" for node in syntax_nodes(cast("Node", annotation["type"]))
                    )):
                callable_input = True
        if domain is None:
            domain = GradeDomain.EXACT

        lowerer = _CoreLowerer(
            protocol,
            self.syntax,
            domain,
            resolve_box=self.resolve_box,
            resolve_record=self.resolve_record,
            infer_grades=self.infer_grades,
            custom_domains=self.custom_domains,
        )
        lowerer.resolve_import = resolve_import
        selected = lowerer.definition(_name(declaration["name"]))
        self.last_definition = selected
        self.zero_type_use_binders[selected.name] = selected.zero_type_use_binders
        for annotation in annotations:
            if id(annotation) not in lowerer.annotations and annotation not in grade_generics:
                raise protocol.error("unsupported", "grade annotation has no checked projection", annotation)
        self._check_lowerer(lowerer, selected)
        if modal:
            self.modal_definitions.add(selected.name)
        caller_requirement = "callback" if callable_input else ("box" if box_interface else None)
        if caller_requirement is None and any(id(node) in interface_nodes for node in record_uses):
            caller_requirement = "record"
        return lowerer.annotations, caller_requirement

    def _check_lowerer(self, lowerer: _CoreLowerer, definition: _Definition) -> None:
        source_hash = self.protocol.source_sha256
        certificate = _certificate(self.protocol, lowerer.definitions, source_hash, lowerer.domain,
                                   lowerer.provider_receipts)
        try:
            if self._context is not None:
                hashes, _, checked = self._context.replay(self.root, lowerer, certificate)
            else:
                hashes, _, checked = _replay_check(self.root, proofenv.rocq_command(), lowerer, certificate)
        except SystemExit as error:
            raise self.protocol.error(
                "unsupported", "graded checking requires an available Rocq prover", definition.source,
            ) from error
        self.definition_certificates[definition.name] = checked
        receipt = json_digest({"certificate": checked, "support": hashes})
        dom_label = lowerer.domain.name if isinstance(lowerer.domain, CustomDomainSpec) else lowerer.domain.value
        self.receipts.append(f"(* Graded replay {definition.name} {dom_label}: SHA256 {receipt} *)\n")
        if definition.source["modifiers"] == ["public"] and isinstance(lowerer.domain, GradeDomain):
            self.exports[definition.name] = GradeExport(
                self.protocol, self.syntax, definition.name,
                lowerer.domain, receipt,
                MappingProxyType(lowerer.imports.copy()),
                modal=bool(definition.records),
                box_imports=MappingProxyType(lowerer.box_imports.copy()),
                record_imports=MappingProxyType(lowerer.record_imports.copy()),
                custom_domains=MappingProxyType(self.custom_domains),
            )


def _project(
    root: Path, source: bytes, declaration: str, domain: GradeDomain, *, infer_grades: bool,
) -> _CoreLowerer:
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    protocol = _SurfaceSyntaxDecoder(source)
    decoded = protocol.decode(parsed)
    lowerer = _CoreLowerer(protocol, decoded, domain, infer_grades=infer_grades)
    if (
        domain == GradeDomain.EXACT
        and lowerer.custom_domains
        and (decl_node := lowerer.declarations.get(declaration)) is not None
    ):
        for s_node in syntax_nodes(decl_node):
            if s_node.get("kind") in {"parameter", "lambda_parameter", "let", "var", "typed_local", "match_motive", "binding_pattern", "as_pattern"}:
                g_node = cast("Node | None", s_node.get("grade"))
                if g_node is not None and g_node.get("kind") == "call":
                    callee = cast("Node", g_node["callee"])
                    if callee.get("kind") == "name":
                        matched_custom = lowerer.custom_domains.get(_name(callee["name"]))
                        if isinstance(matched_custom, CustomDomainSpec):
                            lowerer = _CoreLowerer(
                                protocol, decoded, matched_custom, infer_grades=infer_grades,
                                custom_domains=lowerer.custom_domains,
                            )
                            break
    selected = lowerer.definition(declaration)
    lowerer.capture_graph = _stable_capture_graph(selected)
    return lowerer


def _checked_replacements(
    root: Path, source: bytes, domain: GradeDomain, original: _CoreLowerer, compiler: list[str],
    kernel_hashes: dict[str, str], demand: list[list[object]],
) -> list[dict[str, object]]:
    """Offer whole grade holes together, only after replaying the explicit source."""
    selected = original.definitions[-1]
    domain_name = selected.domain.name if isinstance(selected.domain, CustomDomainSpec) else selected.domain.value
    solution = cast("dict[str, str]", selected.inferred_grades["solution"])
    spans = {tuple(_span(grade)) for node in syntax_nodes(selected.source)
             if isinstance(grade := node.get("grade"), dict)}
    edits: list[dict[str, object]] = []
    parts: list[bytes] = []
    cursor = 0
    for binder in sorted(selected.binders.values(), key=lambda b: b.span):
        hole = binder.s
        if not isinstance(hole, GHole) or hole.span not in spans or hole.hole_id not in solution:
            continue
        start, end = hole.span
        if start < cursor or source[start:end] != b"_":
            return []
        replacement = f"{domain_name}({solution[hole.hole_id]})"
        edits.append({"name": binder.name, "hole": hole.hole_id, "span": [start, end], "replacement": replacement})
        parts.extend((source[cursor:start], replacement.encode()))
        cursor = end
    if not edits or len(edits) != len(solution):
        return []
    parts.append(source[cursor:])
    candidate = b"".join(parts)
    if len(candidate) > MAX_SOURCE_BYTES:
        return []

    def terms(lowerer: _CoreLowerer) -> list[tuple[str, str, str]]:
        return [(d.name, d.closed_term_gallina, d.closed_expected_gallina) for d in lowerer.definitions]

    try:
        explicit = _project(root, candidate, selected.name, domain, infer_grades=False)
        if (any(d.inferred_grades for d in explicit.definitions)
                or explicit.domain != original.domain or terms(explicit) != terms(original)):
            return []
        proof = _certificate(explicit.protocol, explicit.definitions, explicit.protocol.source_sha256, explicit.domain)
        hashes, rows, _ = _replay_check(root, compiler, explicit, proof)
    except HoldFastError:
        return []
    return edits if hashes == kernel_hashes and rows == demand else []


def check(
    root: Path,
    path: Path,
    declaration: str,
    *,
    domain: GradeDomain = GradeDomain.EXACT,
    infer_grades: bool = False,
) -> dict[str, object]:
    """Check one graded HoldFast declaration via GradedCoreSource in Rocq."""
    snapshot = read_source(path)
    lowerer = _project(root, snapshot.data, declaration, domain, infer_grades=infer_grades)
    protocol = lowerer.protocol
    effective_domain = lowerer.domain
    selected = lowerer.definitions[-1]
    definitions = lowerer.definitions
    source_hash = protocol.source_sha256
    certificate = _certificate(protocol, definitions, source_hash, effective_domain)
    compiler = proofenv.rocq_command()
    kernel_hashes, demand, certificate = _replay_check(root, compiler, lowerer, certificate)

    params_decl = list(selected.top_params)
    n_params = len(params_decl)
    comp_row = demand[0] if len(demand) >= 1 else []
    type_row = demand[1] if len(demand) >= 2 else []
    exp_row = demand[2] if len(demand) >= 3 else []
    ann_rows = demand[3:]

    # GradedCore returns open_env in De Bruijn order (innermost first), reverse back to decl order for binders!
    comp_decl = list(reversed(comp_row))
    type_decl = list(reversed(type_row))
    ann_decl = list(reversed(ann_rows))
    env_db_params = list(reversed(params_decl))

    binders_out: list[dict[str, object]] = []
    for idx in range(n_params):
        param = params_decl[idx]
        # param at declaration index `idx` has `idx` older params (De Bruijn slice `env_db_params[n_params - idx :]`)
        older_db_params = env_db_params[n_params - idx:]
        older_ann_counts = ann_decl[idx] if idx < len(ann_decl) else []
        base_type = type_decl[idx] if idx < len(type_decl) else 0
        # Total type-use of param[idx] includes uses in subsequent parameter annotations (ann_decl[j][j - 1 - idx])!
        total_type = base_type
        for j in range(idx + 1, n_params):
            pos_in_j = j - 1 - idx
            if j < len(ann_decl) and pos_in_j < len(ann_decl[j]):
                use_val = ann_decl[j][pos_in_j]
                if isinstance(total_type, int) and isinstance(use_val, int):
                    total_type = total_type + use_val
                else:
                    total_type = _add_grades(domain, str(total_type), str(use_val))
        binders_out.append({
            "name": param.name,
            "span": param.span,
            "allowance": _format_grade_atom(param.allowance),
            "computation_source": "body",
            "computation": comp_decl[idx] if idx < len(comp_decl) else 0,
            "type": total_type,
            "annotation_type_uses": _core_dependency_row(older_db_params, older_ann_counts),
        })

    for t_param, (_, t_s_atom, t_span, t_r_pair) in selected.trailing_pi_params:
        t_r_atom, t_ann = cast("tuple[object, list[dict[str, object]]]", t_r_pair)
        binders_out.append({
            "name": t_param.name,
            "span": list(t_span),
            "allowance": t_s_atom,
            "computation_source": "signature",
            "computation": t_s_atom,
            "type": t_r_atom,
            "annotation_type_uses": t_ann,
        })

    # Report result_type_uses on the innermost codomain after trailing Pis, e.g. Shape's
    # Fn(Vec<Nat, n+n>) -> Vec<Nat, n+n>.
    if selected.trailing_pi_params:
        an_res = _IRAnalyzer(effective_domain)
        cod_ir = selected.ir_expected
        for _ in selected.top_params:
            if isinstance(cod_ir, IRPi):
                cod_ir = cod_ir.cod
        while isinstance(cod_ir, IRPi):
            cod_ir = cod_ir.cod
        cod_dem = an_res.ty_demand(cod_ir)
        result_deps = [
            {
                "name": p.name,
                "span": p.span,
                "uses": _format_grade_atom(_eval_gexpr(cod_dem[p.uid], effective_domain)),
            }
            for p in env_db_params
            if p.uid in cod_dem and not _is_gzero(cod_dem[p.uid], effective_domain)
        ]
    else:
        result_deps = _core_dependency_row(env_db_params, exp_row)
    scope = "graded-core-source"
    dom_out = effective_domain.name if isinstance(effective_domain, CustomDomainSpec) else effective_domain.value
    output: dict[str, object] = {
        "status": "checked",
        "scope": scope,
        "domain": dom_out,
        "source_sha256": source_hash,
        "declaration": declaration,
        "span": _span(selected.source),
        "dependencies": list(selected.records) if selected.records else [d.name for d in definitions[:-1]],
        "kernel_sha256": kernel_hashes,
        "gallina": certificate,
        "binders": binders_out,
        "result_type_uses": result_deps,
        "zero_type_use_binders": [
            {"uid": uid, "name": bname, "span": bspan}
            for uid, bname, bspan in selected.zero_type_use_binders
        ],
    }
    if selected.symbolic_gvars:
        output["sample_grades"] = {
            name: _format_grade_atom(_domain_spec(effective_domain).one) for name, _ in selected.symbolic_gvars
        }
    if selected.inferred_grades:
        inferred = selected.inferred_grades.copy()
        if infer_grades:
            inferred["replacements"] = _checked_replacements(
                root, snapshot.data, domain, lowerer, compiler, kernel_hashes, demand,
            )
        output["inferred_grades"] = inferred
    if lowerer.capture_graph is not None:
        output["capture_demand"] = lowerer.capture_graph.report(comp_decl)
    ensure_unchanged(snapshot)
    return output
