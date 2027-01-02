# SPDX-License-Identifier: Apache-2.0
"""Check interface declarations and implementations and resolve their witnesses."""

from typing import TYPE_CHECKING, cast

from toolchain import loans
from toolchain.elaborate_types import (
    _BOOL,
    _SORT,
    _UNIT,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _ImplInstance,
    _InterfaceInfo,
    _InterfaceLawSpec,
    _InterfaceMethodSpec,
    _Term,
    _term,
    definition_expression,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator
    from toolchain.elaborate_types import _EffectInvocation


class _InterfacesMixin:
    def _interface_arguments(
        self: _Elaborator, iface: _InterfaceInfo, application: Node, environment: dict[str, _Binding], *,
        implicit_self: _Term | None = None,
    ) -> tuple[_Term, ...]:
        arguments = self.nodes(application["arguments"])
        if implicit_self is not None:
            expected = len(iface.generic_vars) - 1
            if len(arguments) != expected:
                raise self.fail(
                    "type",
                    f"interface '{self.name(application['name'])}' expects {expected} arguments, got {len(arguments)}",
                    application,
                )
            values: list[_Term] = [self.whnf(implicit_self)]
            for offset, argument in enumerate(arguments, start=1):
                domain = self._instantiate_generic_type(
                    iface.generic_vars[:offset], values, self.types[cast("int", iface.generic_vars[offset].value)],
                )
                values.append(self.whnf(self.argument(argument, domain, environment)))
            return tuple(values)
        if len(arguments) != len(iface.generic_vars):
            raise self.fail(
                "type",
                f"interface '{self.name(application['name'])}' expects {len(iface.generic_vars)} arguments, got {len(arguments)}",
                application,
            )
        values = []
        for index, argument in enumerate(arguments):
            domain = self._instantiate_generic_type(
                iface.generic_vars[:index], values, self.types[cast("int", iface.generic_vars[index].value)],
            )
            values.append(self.whnf(self.argument(argument, domain, environment)))
        return tuple(values)

    def _interface_constraints(
        self: _Elaborator,
        clauses: list[Node],
        generics: list[Node],
        environment: dict[str, _Binding],
    ) -> list[tuple[_InterfaceInfo, tuple[_Term, ...], Node]]:
        type_parameters = {
            self.name(generic["name"]) for generic in generics if generic["mode"] == "type"
        }
        seen: set[str] = set()
        constraints: list[tuple[_InterfaceInfo, tuple[_Term, ...], Node]] = []
        for clause in clauses:
            parameter = self.name(clause["parameter"])
            if parameter not in type_parameters:
                raise self.fail("type", f"where parameter '{parameter}' must be a declared type parameter", clause)
            if parameter in seen:
                raise self.fail("type", f"repeated where clause for type parameter '{parameter}'", clause)
            seen.add(parameter)
            for bound in self.nodes(clause["bounds"]):
                name = self.name(bound["name"])
                if name not in self.interfaces or name.split(".", 1)[0] in environment:
                    raise self.fail("name", f"unknown interface '{name}' in where clause", bound)
                iface = self.interfaces[name]
                args = self._interface_arguments(
                    iface, bound, environment, implicit_self=environment[parameter].term
                )
                constraints.append((iface, args, bound))
        return constraints

    def _bind_where_constraints(
        self: _Elaborator,
        where_iface_constraints: list[tuple[_InterfaceInfo, tuple[_Term, ...], Node]],
    ) -> tuple[list[_Term], list[tuple[str, tuple[_Term, ...]]]]:
        witness_vars: list[_Term] = []
        active_keys: list[tuple[str, tuple[_Term, ...]]] = []
        for iface, t_args, c_node in where_iface_constraints:
            key = (iface.name, t_args)
            if key in self.active_interface_witnesses:
                raise self.fail("type", f"duplicate interface constraint '{iface.name}' in where clause", c_node)
            active_keys.append(key)
            w_dict: dict[str, _Binding] = {}
            e_dict: dict[str, tuple[tuple[int, ...], tuple[_Term, ...]]] = {}
            if iface.methods:
                for mname, mspec in iface.methods.items():
                    inst_sig = mspec.signature
                    for gv, tv in zip(iface.generic_vars, t_args, strict=True):
                        inst_sig = self.substitute(inst_sig, cast("int", gv.value), tv)
                    w_var = self.fresh(inst_sig)
                    witness_vars.append(w_var)
                    w_dict[mname] = _Binding(w_var, inst_sig, mspec.method_generics)
                    if mspec.preconditions:
                        inst_preconds: list[tuple[tuple[int, ...], _Term]] = []
                        for p_ids, req_t in mspec.preconditions:
                            sub_req = req_t
                            for gv, tv in zip(iface.generic_vars, t_args, strict=True):
                                sub_req = self.substitute(sub_req, cast("int", gv.value), tv)
                            rem_ids = tuple(
                                pid for pid in p_ids if all(pid != cast("int", gv.value) for gv in iface.generic_vars)
                            )
                            inst_preconds.append((rem_ids, sub_req))
                        self.var_preconditions[cast("int", w_var.value)] = inst_preconds
                    if mspec.ensures_props:
                        inst_ens: list[_Term] = []
                        for ep in mspec.ensures_props:
                            sub_ep = ep
                            for gv, tv in zip(iface.generic_vars, t_args, strict=True):
                                sub_ep = self.substitute(sub_ep, cast("int", gv.value), tv)
                            sub_ep = self.substitute(sub_ep, cast("int", mspec.self_var.value), w_var)
                            inst_ens.append(sub_ep)
                        rem_m_ids = tuple(
                            cast("int", v.value) for v in [*mspec.generic_vars, *mspec.param_vars]
                        )
                        e_dict[mname] = (rem_m_ids, tuple(inst_ens))
            else:
                w_var = self.fresh(_UNIT)
                witness_vars.append(w_var)
            self.active_interface_witnesses[key] = w_dict
            if e_dict:
                self.active_interface_ensures[key] = e_dict
        return witness_vars, active_keys

    def _interface_declaration(self: _Elaborator, node: Node, first_meta: int) -> None:
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"}
        if (
            not isinstance(modifiers, list)
            or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
            or len(modifiers) != len(set(modifiers))
        ):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", node)
        if node["contracts"]:
            raise self.fail("unsupported", "interface-level contracts require the full frontend", node)
        name = self.name(node["name"])
        self._evict_builtin_if_shadowed(name)
        if (
            name in self.globals
            or name in self.records
            or name in self.unions
            or name in self.union_ctors
            or name in self.interfaces
            or name in self.effect_sets
            or name in {"Type", "_", "this"}
            or "." in name
        ):
            raise self.fail("name", f"duplicate or reserved declaration '{name}'", node)
        self._record_visibility(name, modifiers, node)
        generics = self.nodes(node["generics"])
        member_nodes = self.nodes(node["declarations"])
        if not member_nodes:
            raise self.fail("type", f"interface '{name}' requires at least one member or law declaration", node)
        for g in generics:
            if self.name(g["name"]) == "This":
                raise self.fail("name", "interface parameter 'This' is implicit and cannot be redeclared", g)
        this_var = self.fresh(_SORT)
        explicit_vars, generic_env = self.telescope(generics, [], {"This": _Binding(this_var, _SORT)}, unit=False)
        generic_vars = [this_var, *explicit_vars]
        methods: dict[str, _InterfaceMethodSpec] = {}
        laws: dict[str, _InterfaceLawSpec] = {}
        identity = f"{self.module_name}.{name}" if self.emission_prefix != "holdfast" else name
        if self.package_instance is not None:
            self.nominal_owners[identity] = self.package_instance
        active_key = (identity, tuple(generic_vars))
        self.active_interface_witnesses[active_key] = {}
        self.active_interface_ensures[active_key] = {}
        self.interfaces_by_identity[identity] = self.interfaces[name] = _InterfaceInfo(
            name=identity,
            generic_vars=tuple(generic_vars),
            methods={},
            laws={},
        )
        try:
            for mnode in member_nodes:
                self.site = mnode
                self.mutable_locals.clear()
                self.local_borrows.clear()
                self.indexed_local_borrows.clear()
                self.indexed_borrow_peers.clear()
                self.indexed_borrow_serial = 0
                self.readonly_in_params.clear()
                self.out_param_names.clear()
                self.uninitialized_out_params.clear()
                mkind = mnode["kind"]
                if mkind == "associated_type":
                    self._declare_interface_assoc_type(name, identity, mnode, generic_env)
                    continue
                if mkind not in {"function", "definition", "lemma", "theorem"}:
                    raise self.fail("unsupported", f"interface member '{mkind}' is not supported", mnode)
                m_modifiers = mnode["modifiers"]
                m_allowed = {"public", "private", "internal"} | (
                    {"const"} if mkind in {"function", "definition"} else set()
                )
                if (
                    not isinstance(m_modifiers, list)
                    or any(not isinstance(v, str) or v not in m_allowed for v in m_modifiers)
                    or len(m_modifiers) != len(set(m_modifiers))
                ):
                    raise self.fail("unsupported", "unsupported or repeated declaration modifiers", mnode)
                mname = self.name(mnode["name"])
                if (
                    mname in methods
                    or mname in laws
                    or mname == name
                    or mname in {"Type", "_", "this"}
                    or "." in mname
                ):
                    raise self.fail("name", f"duplicate or reserved interface member '{mname}'", mnode)
                if self.navigation is not None:
                    self.navigation.methods[identity, mname] = self.navigation.declare(self.module_name, mnode["name"], "method")
                m_generics = self.nodes(mnode["generics"])
                m_params = self.nodes(mnode["parameters"])
                if mkind in {"function", "definition"}:
                    raw_body = mnode["value"] if mkind == "definition" else mnode["body"]
                    if raw_body is not None:
                        raise self.fail(
                            "type",
                            f"interface member '{mname}' must be an abstract signature without a body",
                            mnode,
                        )
                    self.no_roles(mnode, "cancel")
                    m_reqs: list[Node] = []
                    m_enss: list[Node] = []
                    for cnode in self.nodes(mnode["contracts"]):
                        self.node(cnode, "contract")
                        crole = cnode["role"]
                        if crole == "requires":
                            m_reqs.append(cnode)
                        elif crole == "ensures":
                            m_enss.append(cnode)
                        else:
                            raise self.fail(
                                "unsupported",
                                f"interface member contract '{crole}' is not supported",
                                cnode,
                            )
                    m_vars, m_env = self.telescope(m_generics, m_params, generic_env, unit=True)
                    non_region_m_generics = [g for g in m_generics if g.get("mode") != "region"]
                    m_gen_vars = m_vars[: len(non_region_m_generics)]
                    m_param_vars = m_vars[len(non_region_m_generics) :]
                    m_param_labels = [
                        self.name(p["name"]) if p["name"] is not None else None for p in m_params
                    ]
                    m_param_mods = [self._parameter_mode(cast("int", v.value)) for v in m_param_vars[:len(m_params)]]
                    prev_sig_k = self.in_callable_signature_kind
                    self.in_callable_signature_kind = "function" if mkind == "function" else "definition"
                    try:
                        m_res_type = self.type(self.node(mnode["result"]), m_env)
                    finally:
                        self.in_callable_signature_kind = prev_sig_k
                    m_sig = self.wrap("pi", m_vars, m_res_type)
                    m_self_var = self.fresh(m_sig)
                    all_m_param_ids = tuple(cast("int", v.value) for v in [*generic_vars, *m_vars])
                    m_preconds: list[tuple[tuple[int, ...], _Term]] = []
                    m_req_bools: list[_Term] = []
                    for rc in m_reqs:
                        rv_node = self.node(rc["value"])
                        rb = self.expression(rv_node, m_env)
                        if self.whnf(rb.type) != _BOOL:
                            raise self.fail(
                                "type", "interface method requires clause must be a boolean expression", rc
                            )
                        m_preconds.append((all_m_param_ids, rb.term))
                        m_req_bools.append(rb.term)
                    if m_preconds:
                        rem_ids = tuple(cast("int", v.value) for v in m_vars)
                        self.var_preconditions[cast("int", m_self_var.value)] = [
                            (rem_ids, rt) for _, rt in m_preconds
                        ]
                    m_ens_terms: list[_Term] = []
                    if m_enss:
                        post_m_env = dict(m_env)
                        for out_pname in self.out_param_names:
                            self.uninitialized_out_params.discard(out_pname)
                        call_m_term = _apps(m_self_var, *m_vars)
                        post_m_env["result"] = _Binding(call_m_term, m_res_type)
                        saved_f = list(self.active_facts)
                        self.active_facts.extend(m_req_bools)
                        try:
                            for ec in m_enss:
                                ev_node = self.node(ec["value"])
                                eb = self.expression(ev_node, post_m_env)
                                if self.whnf(eb.type) != _BOOL:
                                    raise self.fail(
                                        "type",
                                        "interface method ensures clause must be a boolean expression",
                                        ec,
                                    )
                                m_ens_terms.append(eb.term)
                        finally:
                            self.active_facts = saved_f
                    mspec = _InterfaceMethodSpec(
                        name=mname,
                        method_generics=len(m_generics),
                        generic_vars=tuple(m_gen_vars),
                        param_vars=tuple(m_param_vars),
                        param_labels=tuple(m_param_labels),
                        param_modifiers=tuple(m_param_mods),
                        returns_receiver_loan=loans._returns_borrow_from(
                            mnode["result"], self.name(m_params[0]["name"]) if m_params and m_params[0]["name"] is not None else None
                        ),
                        return_type=m_res_type,
                        signature=m_sig,
                        self_var=m_self_var,
                        nullary=not bool(m_params),
                        preconditions=tuple(m_preconds),
                        ensures_props=tuple(m_ens_terms),
                    )
                    methods[mname] = mspec
                    self.active_interface_witnesses[active_key][mname] = _Binding(
                        m_self_var, m_sig, len(non_region_m_generics)
                    )
                    if m_ens_terms:
                        rem_ids = tuple(cast("int", v.value) for v in m_vars)
                        self.active_interface_ensures[active_key][mname] = (rem_ids, tuple(m_ens_terms))
                else:
                    if mnode["body"] is not None:
                        raise self.fail(
                            "type",
                            f"interface law '{mname}' must be an abstract signature without a proof body",
                            mnode,
                        )
                    if m_generics:
                        raise self.fail(
                            "unsupported", "generic interface laws require the full frontend", mnode
                        )
                    l_reqs: list[Node] = []
                    l_enss: list[Node] = []
                    for cnode in self.nodes(mnode["contracts"]):
                        self.node(cnode, "contract")
                        crole = cnode["role"]
                        if crole == "requires":
                            l_reqs.append(cnode)
                        elif crole == "ensures":
                            l_enss.append(cnode)
                        else:
                            raise self.fail(
                                "unsupported",
                                f"interface law contract '{crole}' is not supported",
                                cnode,
                            )
                    if not l_enss:
                        raise self.fail("protocol", "interface law requires at least one ensures clause", mnode)
                    l_vars, l_env = self.telescope([], m_params, generic_env, unit=True)
                    if self.out_param_names:
                        raise self.fail(
                            "type", "interface law parameters cannot use 'out' modifier", mnode
                        )
                    l_req_props: list[_Term] = []
                    l_req_bools: list[_Term] = []
                    for rc in l_reqs:
                        rp = self.asserted_proposition(self.node(rc["value"]), l_env)
                        l_req_props.append(rp)
                        ext = self._extract_equality(rp)
                        if (
                            ext is not None
                            and self.whnf(ext[0]) == _BOOL
                            and self.whnf(ext[2]) == _term("bool", value=1)
                        ):
                            l_req_bools.append(ext[1])
                    l_ens_props: list[_Term] = []
                    saved_f = list(self.active_facts)
                    self.active_facts.extend(l_req_bools)
                    try:
                        for ec in l_enss:
                            ep = self.proposition(self.node(ec["value"]), l_env)
                            l_ens_props.append(ep)
                    finally:
                        self.active_facts = saved_f
                    laws[mname] = _InterfaceLawSpec(
                        name=mname,
                        kind=cast("str", mkind),
                        param_vars=tuple(l_vars),
                        req_props=tuple(l_req_props),
                        ensures_props=tuple(l_ens_props),
                    )
                self.interfaces_by_identity[identity] = self.interfaces[name] = _InterfaceInfo(
                    name=identity,
                    generic_vars=tuple(generic_vars),
                    methods=dict(methods),
                    laws=dict(laws),
                )
        finally:
            self.active_interface_witnesses.pop(active_key, None)
            self.active_interface_ensures.pop(active_key, None)
            self.active_assoc_types.clear()
            self.mutable_locals.clear()
            self.local_borrows.clear()
            self.indexed_local_borrows.clear()
            self.indexed_borrow_peers.clear()
            self.indexed_borrow_serial = 0
            self.readonly_in_params.clear()
            self.out_param_names.clear()
            self.uninitialized_out_params.clear()
        for index in range(first_meta, len(self.metas)):
            self.complete(_term("meta", value=index))
            self.complete(self.metas[index].type)

    def _check_no_computed_impl_type(self: _Elaborator, node: Node) -> None:
        kind = node["kind"]
        if kind in {"computed_type", "function_type", "modified_type"}:
            raise self.fail(
                "type",
                f"impl target type head cannot contain '{kind}'",
                node,
            )
        if kind in {"group_type", "type_argument"}:
            self._check_no_computed_impl_type(self.node(node["type"]))
        elif kind == "tuple_type":
            for child in self.nodes(node["types"]):
                self._check_no_computed_impl_type(child)
        elif kind == "type":
            for arg in self.nodes(node["arguments"]):
                if arg["kind"] in {"type_argument", "type", "group_type", "tuple_type", "computed_type", "function_type", "modified_type"}:
                    self._check_no_computed_impl_type(arg)

    def _impl_instances_overlap(
        self: _Elaborator, first: _ImplInstance, second: _ImplInstance
    ) -> bool:
        if len(first.target_types) != len(second.target_types):
            return False
        with self.speculative_metas():
            first_metas: list[_Term] = []
            for gv in first.generic_vars:
                dom = self.types[cast("int", gv.value)]
                for prev_gv, prev_m in zip(first.generic_vars[: len(first_metas)], first_metas, strict=True):
                    dom = self.substitute(dom, cast("int", prev_gv.value), prev_m)
                first_metas.append(self.meta(dom, {}))
            second_metas: list[_Term] = []
            for gv in second.generic_vars:
                dom = self.types[cast("int", gv.value)]
                for prev_gv, prev_m in zip(second.generic_vars[: len(second_metas)], second_metas, strict=True):
                    dom = self.substitute(dom, cast("int", prev_gv.value), prev_m)
                second_metas.append(self.meta(dom, {}))
            inst_first: list[_Term] = []
            for t in first.target_types:
                sub_t = t
                for gv, gm in zip(first.generic_vars, first_metas, strict=True):
                    sub_t = self.substitute(sub_t, cast("int", gv.value), gm)
                inst_first.append(sub_t)
            inst_second: list[_Term] = []
            for t in second.target_types:
                sub_t = t
                for gv, gm in zip(second.generic_vars, second_metas, strict=True):
                    sub_t = self.substitute(sub_t, cast("int", gv.value), gm)
                inst_second.append(sub_t)
            return all(
                self._try_unify(t1, t2) for t1, t2 in zip(inst_first, inst_second, strict=True)
            )

    def _impl_declaration(self: _Elaborator, node: Node, _first_meta: int) -> None:
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"}
        if (
            not isinstance(modifiers, list)
            or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
            or len(modifiers) != len(set(modifiers))
        ):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", node)
        generics = self.nodes(node["generics"])
        impl_generic_vars, impl_env = self.telescope(generics, [], {}, unit=False)
        target_node = self.node(node["target"])
        self._check_no_computed_impl_type(target_node)
        self_type = self.whnf(self.type(target_node, impl_env, require_sort=False))
        impl_type_node = self.node(node["interface"])
        if impl_type_node["kind"] != "type":
            raise self.fail("type", "impl interface clause must name an interface application", impl_type_node)
        iface_name = self.name(impl_type_node["name"])
        if iface_name not in self.interfaces:
            raise self.fail("name", f"unknown interface '{iface_name}' in impl declaration", impl_type_node)
        iface = self.interfaces[iface_name]
        for arg_node in self.nodes(impl_type_node["arguments"]):
            self._check_no_computed_impl_type(arg_node)
        target_types = self._interface_arguments(iface, impl_type_node, impl_env, implicit_self=self_type)
        impl_member_env = impl_env if "This" in impl_env else {**impl_env, "This": _Binding(self_type, _SORT)}
        if all(self.resolve(t) in impl_generic_vars for t in target_types):
            raise self.fail(
                "type",
                f"blanket impl for '{iface_name}' over bare type parameters is not permitted",
                impl_type_node,
            )
        if self.package_instance is not None and self.nominal_owners.get(iface.name) != self.package_instance:
            heads = [self.spine(term)[0] for term in target_types]
            if not any(head.kind == "const" and self.nominal_owners.get(str(head.value)) == self.package_instance for head in heads):
                raise self.fail("type", f"package must own interface '{iface_name}' or an outer nominal implementing type", impl_type_node)
        used_gen_ids = set().union(*(self.free(t) for t in target_types))
        for gv in impl_generic_vars:
            if cast("int", gv.value) not in used_gen_ids:
                raise self.fail(
                    "type",
                    "impl generic parameter must be determined by the implemented interface arguments",
                    node,
                )
        constraint_clauses = self.nodes(node["contracts"])
        for clause in constraint_clauses:
            if clause["kind"] != "type_constraint":
                raise self.fail("unsupported", "impl declarations only support interface constraints", clause)
        where_iface_constraints = self._interface_constraints(constraint_clauses, generics, impl_env)
        candidate_inst = _ImplInstance(
            generic_vars=tuple(impl_generic_vars),
            target_types=tuple(target_types),
            where_constraints=tuple((wi.name, wt) for wi, wt, _ in where_iface_constraints),
            methods={},
        )
        for existing_inst in self.impls.get(iface.name, []):
            if self._impl_instances_overlap(existing_inst, candidate_inst):
                raise self.fail(
                    "type",
                    f"overlapping or duplicate impl for interface '{iface_name}'",
                    node,
                )
        member_nodes = self.nodes(node["declarations"])
        impl_assoc_nodes: dict[str, Node] = {}
        impl_methods_by_name: dict[str, Node] = {}
        impl_laws_by_name: dict[str, Node] = {}
        for mnode in member_nodes:
            self.site = mnode
            mkind = mnode["kind"]
            if mkind == "associated_type":
                aname = self.name(mnode["name"])
                if aname in impl_assoc_nodes:
                    raise self.fail("name", f"duplicate associated type '{aname}' in impl of '{iface_name}'", mnode)
                impl_assoc_nodes[aname] = mnode
                continue
            if mkind not in {"function", "definition", "lemma", "theorem"}:
                raise self.fail("unsupported", f"impl member '{mkind}' is not supported", mnode)
            mname = self.name(mnode["name"])
            if mname in impl_methods_by_name or mname in impl_laws_by_name:
                raise self.fail("name", f"duplicate member '{mname}' in impl of '{iface_name}'", mnode)
            if mkind in {"function", "definition"}:
                if mname not in iface.methods:
                    raise self.fail(
                        "name",
                        f"method '{mname}' is not declared by interface '{iface_name}'",
                        mnode,
                    )
                impl_methods_by_name[mname] = mnode
            else:
                if mname not in iface.laws:
                    raise self.fail(
                        "name",
                        f"law '{mname}' is not declared by interface '{iface_name}'",
                        mnode,
                    )
                impl_laws_by_name[mname] = mnode
        for req_mname in iface.methods:
            if req_mname not in impl_methods_by_name:
                raise self.fail(
                    "type",
                    f"impl of '{iface_name}' is missing required method '{req_mname}'",
                    node,
                )
        for req_lname in iface.laws:
            if req_lname not in impl_laws_by_name:
                raise self.fail(
                    "type",
                    f"impl of '{iface_name}' is missing required law '{req_lname}'",
                    node,
                )
        impl_witness_vars, active_where_keys = self._bind_where_constraints(where_iface_constraints)
        self_active_key = (iface.name, tuple(target_types))
        self.active_interface_witnesses[self_active_key] = {}
        self.active_interface_ensures[self_active_key] = {}
        emitted_methods: dict[str, _Binding] = {}
        applied_self_methods: dict[str, _Term] = {}
        try:
            resolved_assoc = self._check_impl_assoc_types(
                iface_name, iface.name, impl_assoc_nodes, impl_env, tuple(target_types), node
            )
            if resolved_assoc:
                self.impl_assoc_types[(iface.name, tuple(target_types))] = resolved_assoc
            for mname, mspec in iface.methods.items():
                self._reset_borrow_callable_state()
                mnode = impl_methods_by_name[mname]
                self.site = mnode
                self.reset_budget()
                m_first_meta = len(self.metas)
                self.mutable_locals.clear()
                self.local_borrows.clear()
                self.indexed_local_borrows.clear()
                self.indexed_borrow_peers.clear()
                self.indexed_borrow_serial = 0
                self.readonly_in_params.clear()
                self.out_param_names.clear()
                self.uninitialized_out_params.clear()
                self.entry_env = {}
                self.final_ref_bindings = {}
                self.final_return_facts = []
                self.frozen_collections.clear()
                self.lifted_invariants.clear()
                self.active_lift_scopes = 0
                self.in_loop_depth = 0
                mkind = mnode["kind"]
                raw_body = mnode["value"] if mkind == "definition" else mnode["body"]
                if raw_body is None:
                    raise self.fail(
                        "type",
                        f"impl method '{mname}' requires a concrete body",
                        mnode,
                    )
                m_generics = self.nodes(mnode["generics"])
                if len(m_generics) != mspec.method_generics:
                    raise self.fail(
                        "type",
                        f"impl method '{mname}' generic arity does not match interface '{iface_name}'",
                        mnode,
                    )
                m_params = self.nodes(mnode["parameters"])
                expected_p_count = 0 if mspec.nullary else len(mspec.param_vars)
                if len(m_params) != expected_p_count:
                    raise self.fail(
                        "type",
                        f"impl method '{mname}' parameter count does not match interface '{iface_name}'",
                        mnode,
                    )
                for p_idx, p_node in enumerate(m_params):
                    pt = self.node(p_node["type"])
                    p_mod = self._extract_type_region_qualifiers(pt).modifier
                    if p_mod != mspec.param_modifiers[p_idx]:
                        raise self.fail(
                            "type",
                            f"parameter modifier of '{mname}' in impl does not match interface '{iface_name}'",
                            p_node,
                        )
                    p_const = bool(p_node.get("const", False))
                    expected_const = (
                        cast("int", mspec.param_vars[p_idx].value) in self.constant_parameters
                    )
                    if p_const != expected_const:
                        raise self.fail(
                            "type",
                            f"constant-parameter requirement of '{mname}' in impl does not match interface '{iface_name}'",
                            p_node,
                        )
                m_vars, m_env = self.telescope(m_generics, m_params, impl_member_env, unit=True)
                ref_param_names = self.mutable_locals | self.shared_ref_locals
                self.entry_env = dict(m_env)
                self.final_ref_bindings = dict(m_env)
                spec_m_vars = [*mspec.generic_vars, *mspec.param_vars]
                for idx_v, (mv, spec_mv) in enumerate(zip(m_vars, spec_m_vars, strict=True)):
                    expected_dom = self.types[cast("int", spec_mv.value)]
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        expected_dom = self.substitute(expected_dom, cast("int", gv.value), tv)
                    for prev_smv, prev_mv in zip(spec_m_vars[:idx_v], m_vars[:idx_v], strict=True):
                        expected_dom = self.substitute(expected_dom, cast("int", prev_smv.value), prev_mv)
                    for aspec, arhs in self.active_assoc_types.values():
                        if aspec.abstract_var.kind == "var":
                            expected_dom = self.substitute(expected_dom, cast("int", aspec.abstract_var.value), arhs)
                    self.site = mnode
                    self.unify(self.types[cast("int", mv.value)], expected_dom)
                expected_ret = mspec.return_type
                for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                    expected_ret = self.substitute(expected_ret, cast("int", gv.value), tv)
                for spec_mv, mv in zip(spec_m_vars, m_vars, strict=True):
                    expected_ret = self.substitute(expected_ret, cast("int", spec_mv.value), mv)
                for aspec, arhs in self.active_assoc_types.values():
                    if aspec.abstract_var.kind == "var":
                        expected_ret = self.substitute(expected_ret, cast("int", aspec.abstract_var.value), arhs)
                m_res_node = self.node(mnode["result"])
                non_region_impl_m_generics = [g for g in m_generics if g.get("mode") != "region"]
                self._prepare_callable_prophecy_context(
                    m_params, m_vars[len(non_region_impl_m_generics):], m_res_node
                )
                prev_sig_k = self.in_callable_signature_kind
                self.in_callable_signature_kind = "function" if mkind == "function" else "definition"
                self._prophecy_return_depth += 1
                try:
                    m_res_type = self.type(m_res_node, m_env)
                finally:
                    self._prophecy_return_depth -= 1
                    self.in_callable_signature_kind = prev_sig_k
                self.site = m_res_node
                self.unify(m_res_type, expected_ret)

                inst_req_bools: list[_Term] = []
                for _, req_t in mspec.preconditions:
                    sub_req = req_t
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        sub_req = self.substitute(sub_req, cast("int", gv.value), tv)
                    for spec_mv, mv in zip(spec_m_vars, m_vars, strict=True):
                        sub_req = self.substitute(sub_req, cast("int", spec_mv.value), mv)
                    inst_req_bools.append(sub_req)

                m_ens_clauses: list[Node] = []
                m_checked_reqs: list[tuple[Node, _Term]] = []
                for cnode in self.nodes(mnode["contracts"]):
                    self.node(cnode, "contract")
                    crole = cnode["role"]
                    if crole == "requires":
                        rv_b = self.expression(self.node(cnode["value"]), m_env)
                        if self.whnf(rv_b.type) != _BOOL:
                            raise self.fail(
                                "type",
                                "impl method requires clause must be a boolean expression",
                                cnode,
                            )
                        saved_rf = list(self.active_facts)
                        self.active_facts.extend(inst_req_bools)
                        try:
                            if not self._prove_bool_precondition(rv_b.term, m_env):
                                raise self.fail(
                                    "type",
                                    f"impl method '{mname}' cannot strengthen preconditions beyond interface '{iface_name}'",
                                    cnode,
                                )
                        finally:
                            self.active_facts = saved_rf
                        m_checked_reqs.append((cnode, rv_b.term))
                    elif crole == "ensures":
                        m_ens_clauses.append(cnode)
                    else:
                        raise self.fail(
                            "unsupported",
                            f"impl method contract '{crole}' is not supported",
                            cnode,
                        )

                self._lint_contracts("requires", m_checked_reqs, inherited=tuple(inst_req_bools))
                body_node = self.node(raw_body)
                if mkind == "definition":
                    body_node = definition_expression(body_node)
                prev_ret = self.current_return_type
                self.current_return_type = m_res_type
                prev_executable = self.in_executable_function
                self.in_executable_function = mkind == "function"
                param_vars = m_vars[len(non_region_impl_m_generics):]
                effect_calls: set[_Term] = set()
                invocations: set[_EffectInvocation] = set()
                self.body_effect_invocations = invocations
                self.inferred_effect_calls = effect_calls
                self.inferred_effect_parameters = {cast("int", var.value) for var in param_vars}
                self.definition_effects_closed = True
                self.summarizing_implementation = True
                self.unread_loan_sites.clear()
                self.unread_loan_applications.clear()
                self.runtime_reads.clear()
                self.runtime_writes.clear()
                self.result_bindings.clear()
                saved_body_f = list(self.active_facts)
                self.active_facts.extend([*inst_req_bools, *self._fact_bool_terms((), m_env)])
                try:
                    m_body = self.check(body_node, m_res_type, m_env)
                    reads, writes = self._memory_footprint(m_params, ref_param_names, body_node, m_body)
                    if self.uninitialized_out_params:
                        uninit_name = min(self.uninitialized_out_params)
                        raise self.fail(
                            "type",
                            f"out parameter '{uninit_name}' is not initialized on all exit paths",
                            body_node,
                        )
                    for pname in ref_param_names:
                        if pname in self.final_ref_bindings:
                            fin_b = self.final_ref_bindings[pname]
                            fin_head, fin_targs = self.spine(self.whnf(fin_b.type))
                            if (
                                fin_head.kind == "const"
                                and isinstance(fin_head.value, str)
                                and fin_head.value in self.records_by_type
                            ):
                                rinfo = self.records_by_type[fin_head.value]
                                self._check_record_invariants(
                                    rinfo, fin_targs, fin_b.term, self.final_ref_bindings, body_node
                                )
                    self._check_callable_loans(mnode)
                finally:
                    self.summarizing_implementation = False
                    self.inferred_effect_calls = None
                    self.inferred_effect_parameters = None
                    self.body_effect_invocations = None
                    self.active_facts = saved_body_f
                    self.current_return_type = prev_ret
                    self.in_executable_function = prev_executable

                full_m_vars = [*impl_generic_vars, *impl_witness_vars, *m_vars]
                m_sig = self.wrap("pi", full_m_vars, m_res_type)
                m_def = self.wrap("lam", full_m_vars, m_body)
                self.site = mnode
                self.complete(m_sig)
                self.complete(m_def)
                for index in range(m_first_meta, len(self.metas)):
                    self.complete(_term("meta", value=index))
                    self.complete(self.metas[index].type)
                m_emitted = f"{self.emission_prefix}_d{len(self.output)}_impl_{iface_name.replace('.', '_')}_{mname}"
                self._classify_phase(m_emitted, body_node, executable=True)
                if mkind == "function":
                    self.checked_resource_consumers.add(m_emitted)
                self.output.append(
                    f"Definition {m_emitted} : {self.render(m_sig)} :=\n  {self.render(m_def)}."
                )
                m_binding = _Binding(
                    _constant(m_emitted), m_sig, len(impl_generic_vars) + len(m_generics)
                )
                self.constants[m_emitted] = m_binding
                self.definitions[m_emitted] = m_def
                self.callable_source_names[m_emitted] = f"{iface_name}.{mname}"
                self._publish_implementation_effects(m_emitted, m_params, param_vars, m_env, effect_calls, invocations, reads, writes)
                if mkind == "function":
                    self.sealed_bodies.add(m_emitted)
                emitted_methods[mname] = m_binding
                if self.navigation is not None:
                    self.navigation.declare(self.module_name, mnode["name"], "implementation", binding=m_emitted,
                                            emitted=m_emitted, implements=self.navigation.methods[iface.name, mname])

                if ref_param_names:
                    all_m_ids = tuple(cast("int", v.value) for v in full_m_vars)
                    idx_to_t: dict[int, _Term] = {}
                    for p_idx, p_node in enumerate(m_params):
                        if p_node["name"] is not None:
                            pname = self.name(p_node["name"])
                            if pname in ref_param_names and pname in self.final_ref_bindings:
                                ft = self.final_ref_bindings[pname].term
                                if self.free(ft) <= set(all_m_ids):
                                    idx_to_t[p_idx] = ft
                    if idx_to_t:
                        self.callable_ref_updates[m_emitted] = (all_m_ids, idx_to_t)

                applied_m_term = _apps(_constant(m_emitted), *impl_generic_vars, *impl_witness_vars)
                applied_m_sig = self.wrap("pi", m_vars, m_res_type)
                applied_self_methods[mname] = applied_m_term
                self.active_interface_witnesses[self_active_key][mname] = _Binding(
                    applied_m_term, applied_m_sig, len(m_generics)
                )
                if mspec.ensures_props:
                    inst_self_ens: list[_Term] = []
                    for ep in mspec.ensures_props:
                        sub_ep = ep
                        for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                            sub_ep = self.substitute(sub_ep, cast("int", gv.value), tv)
                        sub_ep = self.substitute(
                            sub_ep, cast("int", mspec.self_var.value), applied_m_term
                        )
                        inst_self_ens.append(sub_ep)
                    rem_self_ids = tuple(
                        cast("int", v.value) for v in [*mspec.generic_vars, *mspec.param_vars]
                    )
                    self.active_interface_ensures[self_active_key][mname] = (
                        rem_self_ids,
                        tuple(inst_self_ens),
                    )

                if mspec.ensures_props or m_ens_clauses:
                    post_env = dict(m_env)
                    for pname in ref_param_names:
                        if pname in self.final_ref_bindings:
                            post_env[pname] = self.final_ref_bindings[pname]
                    call_term = _apps(_constant(m_emitted), *full_m_vars)
                    post_env["result"] = _Binding(call_term, m_res_type)
                    saved_pf = list(self.active_facts)
                    self.active_facts.extend(
                        [
                            *inst_req_bools,
                            *self.final_return_facts,
                            *self._fact_bool_terms((), self.entry_env),
                            *self._fact_bool_terms((), post_env),
                        ]
                    )
                    self.post_env = dict(post_env)
                    try:
                        inherited_ensures: list[_Term] = []
                        for spec_ep in mspec.ensures_props:
                            sub_ep = spec_ep
                            for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                                sub_ep = self.substitute(sub_ep, cast("int", gv.value), tv)
                            for spec_mv, mv in zip(spec_m_vars, m_vars, strict=True):
                                sub_ep = self.substitute(sub_ep, cast("int", spec_mv.value), mv)
                            sub_ep = self.substitute(
                                sub_ep, cast("int", mspec.self_var.value), applied_m_term
                            )
                            if not self._prove_bool_precondition(sub_ep, post_env):
                                raise self.fail(
                                    "type",
                                    f"impl method '{mname}' does not satisfy ensures clause of interface '{iface_name}'",
                                    mnode,
                                )
                            inherited_ensures.append(sub_ep)
                        authored_ensures: list[tuple[Node, _Term]] = []
                        for ec in m_ens_clauses:
                            ev_b = self.expression(self.node(ec["value"]), post_env)
                            if self.whnf(ev_b.type) != _BOOL or not self._prove_bool_precondition(
                                ev_b.term, post_env
                            ):
                                raise self.fail(
                                    "type",
                                    f"impl method '{mname}' does not satisfy its ensures clause",
                                    ec,
                                )
                            authored_ensures.append((ec, ev_b.term))
                        self._lint_contracts("ensures", authored_ensures, inherited=tuple(inherited_ensures))
                    finally:
                        self.post_env = {}
                        self.active_facts = saved_pf

            for lname, lspec in iface.laws.items():
                lnode = impl_laws_by_name[lname]
                self.site = lnode
                self.reset_budget()
                l_first_meta = len(self.metas)
                self.mutable_locals.clear()
                self.local_borrows.clear()
                self.indexed_local_borrows.clear()
                self.indexed_borrow_peers.clear()
                self.indexed_borrow_serial = 0
                self.readonly_in_params.clear()
                self.out_param_names.clear()
                self.uninitialized_out_params.clear()
                if lnode["body"] is None:
                    raise self.fail(
                        "type",
                        f"impl law '{lname}' requires an explicit proof body",
                        lnode,
                    )
                if self.nodes(lnode["generics"]):
                    raise self.fail(
                        "unsupported",
                        "generic impl laws require the full frontend",
                        lnode,
                    )
                l_params = self.nodes(lnode["parameters"])
                expected_l_pcount = (
                    0
                    if (
                        len(lspec.param_vars) == 1
                        and cast("int", lspec.param_vars[0].value) in self.nullary_parameters
                    )
                    else len(lspec.param_vars)
                )
                if len(l_params) != expected_l_pcount:
                    raise self.fail(
                        "type",
                        f"impl law '{lname}' parameter count does not match interface '{iface_name}'",
                        lnode,
                    )
                l_vars, l_env = self.telescope([], l_params, impl_member_env, unit=True)
                for idx_v, (lv, spec_lv) in enumerate(zip(l_vars, lspec.param_vars, strict=True)):
                    expected_dom = self.types[cast("int", spec_lv.value)]
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        expected_dom = self.substitute(expected_dom, cast("int", gv.value), tv)
                    for prev_slv, prev_lv in zip(lspec.param_vars[:idx_v], l_vars[:idx_v], strict=True):
                        expected_dom = self.substitute(expected_dom, cast("int", prev_slv.value), prev_lv)
                    self.site = lnode
                    self.unify(self.types[cast("int", lv.value)], expected_dom)

                inst_l_reqs: list[_Term] = []
                inst_l_req_bools: list[_Term] = []
                for rp in lspec.req_props:
                    sub_rp = rp
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        sub_rp = self.substitute(sub_rp, cast("int", gv.value), tv)
                    for spec_lv, lv in zip(lspec.param_vars, l_vars, strict=True):
                        sub_rp = self.substitute(sub_rp, cast("int", spec_lv.value), lv)
                    for mname, mspec in iface.methods.items():
                        sub_rp = self.substitute(
                            sub_rp,
                            cast("int", mspec.self_var.value),
                            applied_self_methods[mname],
                        )
                    inst_l_reqs.append(sub_rp)
                    ext = self._extract_equality(sub_rp)
                    if (
                        ext is not None
                        and self.whnf(ext[0]) == _BOOL
                        and self.whnf(ext[2]) == _term("bool", value=1)
                    ):
                        inst_l_req_bools.append(ext[1])

                l_ens_nodes = [
                    c for c in self.nodes(lnode["contracts"]) if c["role"] == "ensures"
                ]
                if len(l_ens_nodes) != len(lspec.ensures_props):
                    raise self.fail(
                        "type",
                        f"impl law '{lname}' ensures clause count does not match interface '{iface_name}'",
                        lnode,
                    )
                for ens_idx, (spec_ep, impl_ec) in enumerate(
                    zip(lspec.ensures_props, l_ens_nodes, strict=True)
                ):
                    expected_ep = spec_ep
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        expected_ep = self.substitute(expected_ep, cast("int", gv.value), tv)
                    for spec_lv, lv in zip(lspec.param_vars, l_vars, strict=True):
                        expected_ep = self.substitute(expected_ep, cast("int", spec_lv.value), lv)
                    for mname, mspec in iface.methods.items():
                        expected_ep = self.substitute(
                            expected_ep,
                            cast("int", mspec.self_var.value),
                            applied_self_methods[mname],
                        )
                    saved_lf = list(self.active_facts)
                    self.active_facts.extend(inst_l_req_bools)
                    try:
                        impl_ep = self.proposition(self.node(impl_ec["value"]), l_env)
                    finally:
                        self.active_facts = saved_lf
                    self.site = impl_ec
                    self.unify(impl_ep, expected_ep)
                    law_goal = expected_ep
                    for rp in reversed(inst_l_reqs):
                        law_goal = self.pi(rp, law_goal)
                    full_l_vars = [*impl_generic_vars, *impl_witness_vars, *l_vars]
                    law_sig = self.wrap("pi", full_l_vars, law_goal)
                    prev_ret = self.current_return_type
                    self.current_return_type = law_goal
                    saved_lbody_f = list(self.active_facts)
                    self.active_facts.extend([*inst_l_req_bools, *self._fact_bool_terms((), l_env)])
                    try:
                        law_proof = self.check(self._proof_body(lnode), law_goal, l_env)
                    finally:
                        self.active_facts = saved_lbody_f
                        self.current_return_type = prev_ret
                    law_def = self.wrap("lam", full_l_vars, law_proof)
                    self.site = lnode
                    self.complete(law_sig)
                    self.complete(law_def)
                    for index in range(l_first_meta, len(self.metas)):
                        self.complete(_term("meta", value=index))
                        self.complete(self.metas[index].type)
                    suffix = "" if ens_idx == 0 else f"_ensures_{ens_idx}"
                    l_emitted = f"{self.emission_prefix}_d{len(self.output)}_impl_{iface_name.replace('.', '_')}_{lname}{suffix}"
                    self.output.append(
                        f"Definition {l_emitted} : {self.render(law_sig)} :=\n  {self.render(law_def)}."
                    )
                    l_binding = _Binding(_constant(l_emitted), law_sig, len(impl_generic_vars))
                    self.constants[l_emitted] = l_binding
                    self.definitions[l_emitted] = law_def
        finally:
            self.active_interface_witnesses.pop(self_active_key, None)
            self.active_interface_ensures.pop(self_active_key, None)
            self.active_assoc_types.clear()
            for wk in active_where_keys:
                self.active_interface_witnesses.pop(wk, None)
                self.active_interface_ensures.pop(wk, None)
            self.mutable_locals.clear()
            self.local_borrows.clear()
            self.indexed_local_borrows.clear()
            self.indexed_borrow_peers.clear()
            self.indexed_borrow_serial = 0
            self.readonly_in_params.clear()
            self.out_param_names.clear()
            self.uninitialized_out_params.clear()

        final_inst = _ImplInstance(
            generic_vars=tuple(impl_generic_vars),
            target_types=tuple(target_types),
            where_constraints=tuple((wi.name, wt) for wi, wt, _ in where_iface_constraints),
            methods=emitted_methods,
        )
        self.impls.setdefault(iface.name, []).append(final_inst)
        if self.package_instance is not None:
            self.local_instances.append((iface.name, final_inst))

    def _publish_implementation_effects(
        self: _Elaborator, m_emitted: str, m_params: list[Node], param_vars: list[_Term], m_env: dict[str, _Binding],
        effect_calls: set[_Term], invocations: set[_EffectInvocation], reads: set[str], writes: set[str],
    ) -> None:
        # An instance body can reach mutable storage through a field of an aggregate argument.
        # Its originating caller place needs a separate capture summary.
        parameter_types = [self.types[cast("int", var.value)] for var in param_vars]
        captured_storage = any(
            self._contains_borrow_or_region_type(ty) and (
                self.spine(self.whnf(ty))[0] not in {_constant("Span"), _constant("Slots")}
                or bool(self.runtime_writes - writes)
            ) for ty in parameter_types
        )
        if self.definition_effects_closed and not captured_storage:
            self._save_effect_invocations(m_emitted, invocations, param_vars, set())
            self.callable_has_effects.add(m_emitted)
            named_calls, callbacks = self._split_effect_calls(effect_calls, m_params, m_env)
            self.callable_effect_calls[m_emitted] = named_calls
            self.callable_callback_effects[m_emitted] = callbacks
            names = [self.name(p["name"]) if p["name"] else None for p in m_params]
            self.callable_effect_reads[m_emitted] = {i for i, name in enumerate(names) if name in reads}
            self.callable_effect_writes[m_emitted] = {i for i, name in enumerate(names) if name in writes}
        else:
            self.untracked_effect_functions.add(m_emitted)
            self.nonstatic_callables.add(m_emitted)

    def _match_impl_arguments(
        self: _Elaborator, instance: _ImplInstance, arguments: tuple[_Term, ...], environment: dict[str, _Binding],
    ) -> list[_Term] | None:
        saved_metas = self.snapshot_metas()
        g_metas: list[_Term] = []
        for gv in instance.generic_vars:
            dom = self.types[cast("int", gv.value)]
            for prev_gv, prev_m in zip(instance.generic_vars[: len(g_metas)], g_metas, strict=True):
                dom = self.substitute(dom, cast("int", prev_gv.value), prev_m)
            g_metas.append(self.meta(dom, environment))
        inst_targets: list[_Term] = []
        for t in instance.target_types[:len(arguments)]:
            sub_t = t
            for gv, gm in zip(instance.generic_vars, g_metas, strict=True):
                sub_t = self.substitute(sub_t, cast("int", gv.value), gm)
            inst_targets.append(sub_t)
        if all(self._try_unify(target, arg) for target, arg in zip(inst_targets, arguments, strict=True)):
            return g_metas
        self.restore_metas(saved_metas)
        return None

    def _resolve_single_interface_witness(
        self: _Elaborator,
        iface_name: str,
        inst_t_args: tuple[_Term, ...],
        environment: dict[str, _Binding],
        call_site: Node | None,
    ) -> tuple[dict[str, _Binding], dict[str, tuple[tuple[int, ...], tuple[_Term, ...]]]]:
        # Candidate probes roll back their metavariables and solutions. Reapply the unique match.
        active_matches = []
        for key, witness in self.active_interface_witnesses.items():
            name, arguments = key
            if name != iface_name:
                continue
            with self.speculative_metas():
                if all(self._try_unify(a, b) for a, b in zip(arguments, inst_t_args, strict=True)):
                    active_matches.append((key, witness))
        if len(active_matches) > 1:
            raise self.fail("type", f"ambiguous bounds for interface '{iface_name}'", call_site)
        if active_matches:
            key, witness = active_matches[0]
            for bound, target in zip(key[1], inst_t_args, strict=True):
                self.unify(bound, target)
            return witness, self.active_interface_ensures.get(key, {})

        matches = []
        for instance in self.impls.get(iface_name, []):
            with self.speculative_metas():
                if self._match_impl_arguments(instance, inst_t_args, environment) is not None:
                    matches.append(instance)
        if not matches:
            raise self.fail(
                "type", f"no implementation of interface '{iface_name}' for the given type arguments", call_site,
            )
        if len(matches) > 1:
            raise self.fail("type", f"ambiguous implementations of interface '{iface_name}'", call_site)
        impl_inst = matches[0]
        g_metas = self._match_impl_arguments(impl_inst, inst_t_args, environment)
        assert g_metas is not None  # noqa: S101
        g_sols = [self.whnf(self.resolve(gm)) for gm in g_metas]
        iface = self.interfaces_by_identity[iface_name]
        impl_witness_args: list[_Term] = []
        for w_iface_name, w_raw_t_args in impl_inst.where_constraints:
            w_inst_t_args: list[_Term] = []
            for wt in w_raw_t_args:
                wt_sub = wt
                for gv, gsol in zip(impl_inst.generic_vars, g_sols, strict=True):
                    wt_sub = self.substitute(wt_sub, cast("int", gv.value), gsol)
                w_inst_t_args.append(self.whnf(wt_sub))
            sub_w_dict, _ = self._resolve_single_interface_witness(
                w_iface_name, tuple(w_inst_t_args), environment, call_site
            )
            sub_iface = self.interfaces_by_identity[w_iface_name]
            if sub_iface.methods:
                impl_witness_args.extend(
                    sub_w_dict[sub_mname].term for sub_mname in sub_iface.methods
                )
            else:
                impl_witness_args.append(_term("unit"))
        res_methods: dict[str, _Binding] = {}
        res_ensures: dict[str, tuple[tuple[int, ...], tuple[_Term, ...]]] = {}
        for mname, mspec in iface.methods.items():
            m_b = impl_inst.methods[mname]
            m_term, m_type = m_b.term, m_b.type
            for arg_term in [*g_sols, *impl_witness_args]:
                m_type = self.whnf(m_type)
                m_term = _app(m_term, arg_term)
                m_type = self.substitute(m_type.args[1], cast("int", m_type.value), arg_term)
            res_methods[mname] = _Binding(m_term, m_type, mspec.method_generics)
            if mspec.ensures_props:
                inst_ens: list[_Term] = []
                for ep in mspec.ensures_props:
                    sub_ep = ep
                    for gv, tv in zip(iface.generic_vars, inst_t_args, strict=True):
                        sub_ep = self.substitute(sub_ep, cast("int", gv.value), tv)
                    sub_ep = self.substitute(
                        sub_ep, cast("int", mspec.self_var.value), m_term
                    )
                    inst_ens.append(sub_ep)
                rem_m_ids = tuple(
                    cast("int", v.value) for v in [*mspec.generic_vars, *mspec.param_vars]
                )
                res_ensures[mname] = (rem_m_ids, tuple(inst_ens))
        return res_methods, res_ensures

    def _resolve_interface_witnesses(
        self: _Elaborator,
        callee_emitted: str,
        full_args: list[_Term],
        environment: dict[str, _Binding],
        call_site: Node | None,
    ) -> list[_Term]:
        param_ids, specs = self.callable_where_constraints[callee_emitted]
        witness_terms: list[_Term] = []
        for iface_name, raw_t_args in specs:
            inst_t_args: list[_Term] = []
            for rt in raw_t_args:
                sub_t = rt
                for pid, aval in zip(param_ids, full_args, strict=False):
                    sub_t = self.substitute(sub_t, pid, aval)
                inst_t_args.append(self.whnf(sub_t))
            w_dict, _ = self._resolve_single_interface_witness(
                iface_name, tuple(inst_t_args), environment, call_site
            )
            iface = self.interfaces_by_identity[iface_name]
            if iface.methods:
                witness_terms.extend(w_dict[mname].term for mname in iface.methods)
            else:
                witness_terms.append(_term("unit"))
        return witness_terms
