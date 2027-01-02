# SPDX-License-Identifier: Apache-2.0
"""Resolve method receivers, check method calls and elaborate record projections and updates."""

from dataclasses import replace
from typing import TYPE_CHECKING, cast

from toolchain import loans
from toolchain.elaborate_types import (
    _BOOL,
    _NAT,
    _U8,
    _USIZE,
    _WORD_SPAN_ELEMENTS,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _InterfaceInfo,
    _InterfaceMethodSpec,
    _RecordInfo,
    _RecordMethod,
    _Term,
    _term,
    runtime_site,
)
from toolchain.package_navigation import Site

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _MembersMixin:
    def _interface_type_receiver(
        self: _Elaborator, receiver: Node, environment: dict[str, _Binding],
    ) -> _Term | None:
        base = self.node(receiver["value"]) if receiver["kind"] == "generic_application" else receiver
        name = self._dotted_member_path(base)
        if name is None or ("." in name and name.split(".", 1)[0] in environment):
            return None
        binding = environment.get(name, self.globals.get(name))
        if binding is None:
            return None
        arguments = self.nodes(receiver["arguments"]) if receiver["kind"] == "generic_application" else []
        kind = self.whnf(binding.type)
        for _ in arguments:
            if kind.kind != "pi":
                return None
            kind = self.whnf(kind.args[1])
        if kind.kind != "sort":
            return None
        name_node = cast("Node", base["name"])
        type_node = {"kind": "type", "name": {**name_node, "text": name},
                     "arguments": arguments, "span": receiver["span"]}
        result = self.type(type_node, environment)
        if self.navigation is not None:
            head, _ = self.spine(self.resolve(binding.term))
            self.navigation.reference(self.module_name, name_node, head.value)
        return result

    def _select_interface_method_call(
        self: _Elaborator,
        node: Node,
        implementing_type: _Term,
        method: str,
        gen_args: list[Node],
        receiver: _Binding | None,
        call_args: list[Node],
        environment: dict[str, _Binding],
    ) -> _Binding | None:
        arity = len(call_args) + (receiver is not None)
        candidates: list[_InterfaceInfo] = []
        for iface in {value.name: value for value in self.interfaces.values()}.values():
            spec = iface.methods.get(method)
            if spec is None or (0 if spec.nullary else len(spec.param_vars)) != arity:
                continue
            with self.speculative_metas():
                available = any(
                    name == iface.name and method in witness and self._try_unify(args[0], implementing_type)
                    for (name, args), witness in self.active_interface_witnesses.items()
                ) or any(
                    self._match_impl_arguments(instance, (implementing_type,), environment) is not None
                    for instance in self.impls.get(iface.name, [])
                )
            if available:
                candidates.append(iface)
        if not candidates:
            return None
        if len(candidates) > 1:
            names = ", ".join(sorted(iface.name for iface in candidates))
            raise self.fail("type", f"ambiguous interface method '{method}' for the implementing type: {names}", node)
        iface = candidates[0]
        return self._elaborate_interface_method_call(
            node, iface, iface.methods[method], implementing_type, gen_args, receiver, call_args, environment,
        )

    def _elaborate_interface_method_call(
        self: _Elaborator,
        node: Node,
        iface: _InterfaceInfo,
        mspec: _InterfaceMethodSpec,
        implementing_type: _Term,
        method_gen_args: list[Node],
        pre_evaluated_recv: _Binding | None,
        call_args: list[Node],
        environment: dict[str, _Binding],
        *, cleanup_site: Node | None = None,
    ) -> _Binding:
        self.site = node
        if method_gen_args and len(method_gen_args) != len(mspec.generic_vars):
            raise self.fail(
                "type",
                f"interface method '{mspec.name}' expects {len(mspec.generic_vars)} generic arguments, got {len(method_gen_args)}",
                node,
            )
        type_args = [implementing_type]
        for idx, gv in enumerate(iface.generic_vars[1:], start=1):
            dom = self._instantiate_generic_type(iface.generic_vars[:idx], type_args, self.types[cast("int", gv.value)])
            type_args.append(self.meta(dom, environment))
        m_gen_args: list[_Term] = []
        for idx, mgv in enumerate(mspec.generic_vars):
            dom = self._instantiate_generic_type(
                iface.generic_vars, type_args, self.types[cast("int", mgv.value)]
            )
            dom = self._instantiate_generic_type(mspec.generic_vars[:idx], m_gen_args, dom)
            value = self.argument(method_gen_args[idx], dom, environment) if method_gen_args else self.meta(dom, environment)
            m_gen_args.append(value)
        arg_terms: list[_Term] = []
        effect_arguments = list(call_args)
        loan_targets: dict[int, tuple[Node, _Term]] = {}
        indices: dict[int, _Term] = {}
        shared_indices: dict[int, _Term] = {}
        seen_loan_names: set[str] = set()
        all_arg_var_names: set[str] = set()
        out_loan_names: set[str] = set()
        if mspec.nullary:
            if pre_evaluated_recv is not None or call_args:
                got_n = (1 if pre_evaluated_recv is not None else 0) + len(call_args)
                raise self.fail(
                    "type",
                    f"interface method '{iface.name}.{mspec.name}' expects 0 arguments, got {got_n}",
                    node,
                )
            arg_terms.append(_term("unit"))
            if self.expected_call_type is not None:
                expected_ret = self._instantiate_generic_type(
                    iface.generic_vars, type_args, mspec.return_type
                )
                for mgv, mgt in zip(mspec.generic_vars, m_gen_args, strict=True):
                    expected_ret = self.substitute(expected_ret, cast("int", mgv.value), mgt)
                self._try_unify(expected_ret, self.expected_call_type)
        else:
            total_given = (1 if pre_evaluated_recv is not None else 0) + len(call_args)
            if total_given != len(mspec.param_vars):
                raise self.fail(
                    "type",
                    f"interface method '{iface.name}.{mspec.name}' expects {len(mspec.param_vars)} arguments, got {total_given}",
                    node,
                )
            labeled_seen = False
            for idx, pvar in enumerate(mspec.param_vars):
                p_dom = self._instantiate_generic_type(
                    iface.generic_vars, type_args, self.types[cast("int", pvar.value)]
                )
                for mgv, mgt in zip(mspec.generic_vars, m_gen_args, strict=True):
                    p_dom = self.substitute(p_dom, cast("int", mgv.value), mgt)
                for j in range(idx):
                    p_dom = self.substitute(p_dom, cast("int", mspec.param_vars[j].value), arg_terms[j])
                if idx == 0 and pre_evaluated_recv is not None:
                    receiver_mode = mspec.param_modifiers[0]
                    if receiver_mode == "shared_ref":
                        raise self.fail("type", "a 'shared ref' interface parameter requires a type-qualified call with an explicit 'shared ref' argument", node)
                    if receiver_mode == "owned":
                        raise self.fail("type", "an 'owned' interface parameter requires a type-qualified call with an explicit 'move' argument", node)
                    callee = self.node(node["callee"])
                    if callee["kind"] == "generic_application":
                        callee = self.node(callee["value"])
                    target = self._unwrap_group(self.node(callee["value"]))
                    effect_arguments.insert(0, {"kind": "argument", "span": target["span"], "value": target})
                    if receiver_mode in {"ref", "out", "in"}:
                        self.checked_receivers[tuple(cast("list[int]", node["span"]))] = loans._Receiver(
                            "shared" if receiver_mode == "in" else "exclusive",
                            None,
                            mspec.returns_receiver_loan,
                            two_phase=receiver_mode == "ref",
                        )
                    if receiver_mode in {"ref", "out"}:
                        # A [computed receiver](../../docs/language/loan-analysis.md#two-phase-receiver-trial)
                        # owns a fresh temporary. No reference to it may survive the call.
                        producer = self.node(target["callee"]) if target["kind"] == "call" else None
                        producer_name = (
                            self.name(producer["name"]) if producer is not None and producer["kind"] == "name" else ""
                        )
                        binding = environment.get(producer_name) or self.globals.get(producer_name)
                        signature = self.fn_region_signatures.get(str(binding.term.value)) if binding else None
                        temporary = (
                            receiver_mode == "ref" and target["kind"] == "call"
                            and signature is not None and signature.return_qualifiers.modifier is None
                            and self.in_executable_function and not self.in_inline_proof
                            and not mspec.returns_receiver_loan
                            and self._int_spec(mspec.return_type) is not None
                            and self._type_crosses_modes(pre_evaluated_recv.type, runtime_represented=True)
                        )
                        if target["kind"] == "name":
                            target_name = self.name(target["name"])
                            if target_name in self.readonly_in_params or self._is_readonly_span(environment[target_name].term):
                                raise self.fail("type", f"cannot pass read-only 'in' parameter '{target_name}' as '{receiver_mode}' receiver", target)
                            if target_name in self.frozen_collections:
                                raise self.fail("type", f"cannot pass frozen collection '{target_name}' as '{receiver_mode}' receiver", target)
                            if target_name not in self.mutable_locals:
                                raise self.fail("type", f"a '{receiver_mode}' interface receiver requires a mutable local", target)
                            if receiver_mode == "out":
                                out_loan_names.add(target_name)
                        elif not temporary:
                            self._resolve_local_borrow_target(receiver_mode, target, environment, target)
                        if not temporary:
                            loan_targets[idx] = (target, p_dom)
                    self.unify(pre_evaluated_recv.type, p_dom)
                    if receiver_mode is None:
                        self._check_value_copy(target, pre_evaluated_recv.type)
                    arg_terms.append(pre_evaluated_recv.term)
                    continue
                arg_node = call_args[idx - (1 if pre_evaluated_recv is not None else 0)]
                self.node(arg_node, "argument")
                if arg_node["label"] is not None:
                    if pre_evaluated_recv is not None:
                        raise self.fail(
                            "name",
                            "labeled arguments are not supported on receiver-syntax interface calls",
                            arg_node,
                        )
                    labeled_seen = True
                    lbl = self.name(arg_node["label"])
                    if lbl != mspec.param_labels[idx]:
                        raise self.fail(
                            "name",
                            f"expected argument label '{mspec.param_labels[idx]}', got '{lbl}'",
                            arg_node,
                        )
                elif labeled_seen:
                    raise self.fail(
                        "name",
                        "positional arguments cannot follow a labeled argument",
                        arg_node,
                    )
                p_mod = mspec.param_modifiers[idx]
                is_out_param = p_mod == "out"
                is_ref_param = p_mod == "ref"
                arg_val_node = self._unwrap_group(self.node(arg_node["value"]))
                if arg_val_node["kind"] == "out_variable":
                    if not is_out_param:
                        raise self.fail("type", "inline 'out' local requires an 'out' parameter", arg_val_node)
                    raise self.fail("unsupported", "inline 'out' local requires a checked callee output value", arg_val_node)
                arg_mod = (
                    cast("Node", arg_val_node["operator"]).get("text")
                    if (
                        arg_val_node["kind"] == "unary"
                        and isinstance(arg_val_node.get("operator"), dict)
                        and cast("Node", arg_val_node["operator"]).get("text") in {"ref", "in", "out", "move", "shared_ref"}
                    )
                    else None
                )
                self._check_argument_mode(p_mod, arg_mod, arg_node)
                if arg_mod == "shared_ref":
                    target = self._unwrap_group(self.node(arg_val_node["value"]))
                    if target["kind"] != "name":
                        raise self.fail("unsupported", "'shared ref' interface arguments require a named place", target)
                    name = self.name(target["name"])
                    self._check_shared_ref_target(name, environment, target)
                    if name in all_arg_var_names:
                        raise self.fail("type", f"overlapping loan for '{name}' in call", arg_node)
                    seen_loan_names.add(name)
                    all_arg_var_names.add(name)
                    loan_targets[idx] = (target, p_dom)
                    borrowed = self.expression(target, environment)
                    self.unify(borrowed.type, p_dom)
                    arg_terms.append(borrowed.term)
                    continue
                if arg_mod == "out":
                    arg_ident_node = self._unwrap_group(self.node(arg_val_node["value"]))
                    if arg_ident_node["kind"] != "name":
                        raise self.fail(
                            "type", "'out' argument target must be a mutable local or loan variable", arg_node
                        )
                    arg_vname = self.name(arg_ident_node["name"])
                    if arg_vname not in self.mutable_locals:
                        raise self.fail(
                            "type", f"cannot pass immutable binding '{arg_vname}' as an 'out' argument", arg_node
                        )
                    if arg_vname in all_arg_var_names:
                        raise self.fail("type", f"overlapping loan for '{arg_vname}' in call", arg_node)
                    seen_loan_names.add(arg_vname)
                    all_arg_var_names.add(arg_vname)
                    out_loan_names.add(arg_vname)
                    target_b = self.lookup(arg_vname, environment)
                    self.site = arg_node
                    self.unify(target_b.type, p_dom)
                    arg_terms.append(target_b.term)
                    loan_targets[idx] = (arg_ident_node, p_dom)
                else:
                    arg_ident_node = (
                        self._unwrap_group(self.node(arg_val_node["value"]))
                        if arg_mod in {"ref", "in", "move"}
                        else arg_val_node
                    )
                    if arg_mod in {"ref", "in"} and arg_ident_node["kind"] == "index":
                        if is_ref_param:
                            element, indices[idx] = self._indexed_call_loan(arg_ident_node, environment)
                            loan_targets[idx] = (arg_ident_node, p_dom)
                        else:
                            named = self._unwrap_group(self.node(arg_ident_node["value"]))["kind"] == "name"
                            element, index = self._read_indexed_place(arg_ident_node, environment, check_view=not named)
                            if named:
                                shared_indices[idx] = index.term
                        self.unify(element.type, p_dom)
                        arg_terms.append(element.term)
                        continue
                    if is_ref_param and arg_ident_node["kind"] != "name":
                        self._resolve_local_borrow_target("ref", arg_ident_node, environment, arg_node)
                        loan_targets[idx] = (arg_ident_node, p_dom)
                    if arg_ident_node["kind"] == "name":
                        arg_vname = self.name(arg_ident_node["name"])
                        if is_ref_param or arg_mod == "ref":
                            if arg_vname not in self.mutable_locals:
                                raise self.fail(
                                    "type",
                                    f"cannot pass immutable binding '{arg_vname}' as a 'ref' argument",
                                    arg_node,
                                )
                            if arg_vname in all_arg_var_names:
                                raise self.fail("type", f"overlapping loan for '{arg_vname}' in call", arg_node)
                            seen_loan_names.add(arg_vname)
                            loan_targets[idx] = (arg_ident_node, p_dom)
                        elif arg_mod == "move":
                            if arg_vname in all_arg_var_names:
                                raise self.fail(
                                    "type",
                                    f"cannot use or borrow '{arg_vname}' after it was moved in the same call (use-after-owner-move)",
                                    arg_node,
                                )
                            seen_loan_names.add(arg_vname)
                        elif arg_vname in seen_loan_names:
                            raise self.fail("type", f"overlapping loan for '{arg_vname}' in call", arg_node)
                        all_arg_var_names.add(arg_vname)
                    val_node = (
                        arg_ident_node
                        if arg_mod in {"ref", "in"}
                        else self.node(arg_node["value"])
                    )
                    if self.whnf(p_dom).kind == "meta" or arg_mod in {"ref", "in"}:
                        arg_b = self.expression(val_node, environment)
                        self.unify(p_dom, arg_b.type)
                        if arg_mod is None:
                            self._check_value_copy(val_node, arg_b.type)
                        arg_terms.append(arg_b.term)
                    else:
                        arg_terms.append(self.check(val_node, p_dom, environment))
        resolved_targs = tuple(self.whnf(t) for t in type_args)
        concrete_assoc = self.impl_assoc_types.get((iface.name, resolved_targs))
        if concrete_assoc is None:
            for (iname, targs), assoc_map in self.impl_assoc_types.items():
                if iname == iface.name and len(targs) == len(resolved_targs) and all(
                    self._try_unify(t1, t2) for t1, t2 in zip(targs, resolved_targs, strict=True)
                ):
                    concrete_assoc = assoc_map
                    break
        assoc_specs = self.interface_assoc_types.get(iface.name, {})
        if self.expected_call_type is not None:
            expected_ret = self._instantiate_generic_type(iface.generic_vars, type_args, mspec.return_type)
            for mgv, mgt in zip(mspec.generic_vars, m_gen_args, strict=True):
                expected_ret = self.substitute(expected_ret, cast("int", mgv.value), mgt)
            for j, pv in enumerate(mspec.param_vars):
                expected_ret = self.substitute(expected_ret, cast("int", pv.value), arg_terms[j])
            if concrete_assoc is not None:
                for aname, aspec in assoc_specs.items():
                    if aspec.abstract_var.kind == "var" and aname in concrete_assoc:
                        expected_ret = self.substitute(
                            expected_ret, cast("int", aspec.abstract_var.value), concrete_assoc[aname].rhs_type
                        )
            self._try_unify(expected_ret, self.expected_call_type)
        offset = int(pre_evaluated_recv is not None)
        self._check_indexed_call_loans(
            call_args, {i - offset: pos for i, pos in indices.items()},
            {i - offset: pos for i, pos in shared_indices.items()}, environment,
        )
        witness_dict, ensures_dict = self._resolve_single_interface_witness(
            iface.name, resolved_targs, environment, node
        )
        fn_term = witness_dict[mspec.name].term
        if self.navigation is not None:
            callee = self._unwrap_group(self.node(node["callee"]))
            if callee["kind"] == "generic_application":
                callee = self._unwrap_group(self.node(callee["value"]))
            if callee["kind"] in {"name", "member"}:
                self.navigation.references.add((Site.at(self.module_name, cast("Node", callee["name"])),
                                                self.navigation.methods[iface.name, mspec.name]))
        all_spec_vars = [*iface.generic_vars, *mspec.generic_vars, *mspec.param_vars]
        all_call_vals = [*resolved_targs, *m_gen_args, *arg_terms]
        for _, req_t in mspec.preconditions:
            inst_req = req_t
            for sv, cv in zip(all_spec_vars, all_call_vals, strict=True):
                inst_req = self.substitute(inst_req, cast("int", sv.value), cv)
            self._check_precondition_term(inst_req, environment, node)
        fn_head, fn_partial_args = self.spine(self.resolve(fn_term))
        emitted = str(fn_head.value)
        known = fn_head.kind == "const" and emitted in self.local_effect_invocations
        if fn_head.kind == "const":
            self._record_runtime_call_target(cleanup_site or node, emitted)
        if (known and cleanup_site is not None and self._contains_borrow_or_region_type(implementing_type)
                and (self.callable_effect_reads[emitted] or self.callable_effect_writes[emitted])):
            known = False
        if known:
            self._check_call_effects(fn_head, [*fn_partial_args, *m_gen_args], effect_arguments, arg_terms, node)
            for index in self.callable_effect_reads[emitted]:
                self._note_runtime_access(effect_arguments[index], self.runtime_reads)
            if pre_evaluated_recv is not None and 0 in self.callable_effect_writes[emitted]:
                receiver_site = tuple(cast("list[int]", node["span"]))
                resolved = self.checked_receivers.get(receiver_site)
                if resolved is not None and resolved.two_phase:
                    self.checked_receivers[receiver_site] = replace(resolved, projections=((),))
        elif not self.in_inline_proof:
            if self.static_forbidden is not None:
                raise self.fail("type", "static evaluation requires a call with an empty effect footprint", node)
            self.static_effect_sites.append(node)
            if (self.active_effect_calls is not None or self.inferred_effect_calls is not None
                    or self.active_forbidden_rules or self.in_effects_block):
                self._unresolved_effect_call(
                    f"interface dispatch to '{mspec.name}' requires a checked closed footprint for this implementation", node,
                )
        res_term = _apps(fn_term, *m_gen_args)
        for index, arg in enumerate(arg_terms):
            res_term = _app(res_term, arg)
            if (known and index < len(effect_arguments) and mspec.param_modifiers[index] in {"in", "ref", "shared_ref"}
                    and index not in self.callable_effect_reads[emitted] and index not in self.callable_effect_writes[emitted]):
                place = self._unwrap_group(self.node(effect_arguments[index]["value"]))
                if place["kind"] == "unary":
                    place = self._unwrap_group(self.node(place["value"]))
                if place["kind"] == "name":
                    if cleanup_site is None:
                        self.unread_loan_sites.add(runtime_site(place))
                    self.unread_loan_applications.add(res_term)
        res_type = mspec.return_type
        for sv, cv in zip(all_spec_vars, all_call_vals, strict=True):
            res_type = self.substitute(res_type, cast("int", sv.value), cv)
        if concrete_assoc is not None:
            for aname, aspec in assoc_specs.items():
                if aspec.abstract_var.kind == "var" and aname in concrete_assoc:
                    res_type = self.substitute(
                        res_type, cast("int", aspec.abstract_var.value), concrete_assoc[aname].rhs_type
                    )
        for vname in out_loan_names:
            self.uninitialized_out_params.discard(vname)
        u_param_ids: tuple[int, ...] = ()
        idx_to_term: dict[int, _Term] = {}
        if fn_head.kind == "const" and isinstance(fn_head.value, str):
            u_param_ids, idx_to_term = self.callable_ref_updates.get(fn_head.value, ((), {}))
        full_call_args = [*fn_partial_args, *m_gen_args, *arg_terms]
        prophecy_owners: list[str] = []
        for idx, (t_node, t_dom) in loan_targets.items():
            if t_node["kind"] == "name":
                prophecy_owners.append(self.name(t_node["name"]))
            if known and idx not in self.callable_effect_writes[emitted]:
                continue
            if idx in idx_to_term and len(full_call_args) >= len(u_param_ids):
                upd_term = idx_to_term[idx]
                for pid, aval in zip(u_param_ids, full_call_args, strict=False):
                    upd_term = self.substitute(upd_term, pid, aval)
            else:
                upd_term = self.fresh(t_dom)
            self._record_call_update(t_node, _Binding(upd_term, t_dom), index=indices.get(idx))
        if mspec.name in ensures_dict:
            rem_m_ids, ens_props = ensures_dict[mspec.name]
            rem_vals = [*m_gen_args, *arg_terms]
            for ens_t in ens_props:
                inst_ens = ens_t
                for pid, aval in zip(rem_m_ids, rem_vals, strict=True):
                    inst_ens = self.substitute(inst_ens, pid, aval)
                self.active_facts.append(self.whnf(inst_ens))
        if prophecy_owners and self._is_prophecy_pair_type(res_type) is not None:
            self._record_prophecy_call_result(res_term, res_type, tuple(prophecy_owners), False)
            if offset == 0 and len(loan_targets) == len(prophecy_owners) == 1 and concrete_assoc is not None:
                [owner_index] = loan_targets
                if mspec.param_modifiers[owner_index] == "ref" and any(
                    assoc_specs[name].abstract_var == mspec.return_type and definition.qual.modifier == "ref"
                    for name, definition in concrete_assoc.items() if name in assoc_specs
                ):
                    self.checked_returned_ref_args[tuple(cast("list[int]", node["span"]))] = owner_index
        return _Binding(res_term, res_type)

    def _elaborate_record_method_call(
        self: _Elaborator,
        node: Node,
        rinfo: _RecordInfo,
        rmethod: _RecordMethod,
        rec_targs: list[_Term],
        recv_b: _Binding,
        gen_args: list[Node],
        call_args: list[Node],
        environment: dict[str, _Binding],
        recv_node: Node | None = None,
    ) -> _Binding:
        self.site = node
        receiver_post = rmethod.receiver_post_const
        if receiver_post is not None and recv_node is None:
            raise self.fail("unsupported", "an exclusive receiver view call requires a value receiver", node)
        if recv_node is not None:
            self.checked_receivers[tuple(cast("list[int]", node["span"]))] = loans._Receiver(
                "exclusive" if receiver_post is not None else "shared", None, rmethod.returns_receiver_loan,
                two_phase=receiver_post is not None,
                scalar_result=bool(rmethod.receiver_fields),
                projections=tuple((name,) for name in rmethod.receiver_fields) or None,
            )
            if rmethod.reads_receiver:
                self._note_runtime_access(recv_node, self.runtime_reads)
            unwrapped_recv = self._unwrap_group(recv_node)
            if receiver_post is not None:
                if not self.in_executable_function or unwrapped_recv["kind"] != "name":
                    raise self.fail("unsupported", "an exclusive receiver view call requires a named mutable receiver", recv_node)
                if self.name(unwrapped_recv["name"]) in self.indexed_local_borrows:
                    raise self.fail("unsupported", "exclusive receiver view writeback through an indexed loan is unsupported", recv_node)
                self._resolve_local_borrow_target("ref", unwrapped_recv, environment, recv_node)
            if unwrapped_recv["kind"] == "name":
                r_vname = self.name(unwrapped_recv["name"])
                lifted_set = self.lifted_invariants.get(r_vname)
                if lifted_set is not None and len(lifted_set) > 0:
                    clause_n = min(lifted_set)
                    raise self.fail(
                        "type",
                        f"cannot call method on record '{r_vname}' while invariant '{clause_n}' is lifted",
                        node,
                    )
        term = rmethod.binding.term
        value_type = rmethod.binding.type
        for r_targ in rec_targs:
            value_type = self.whnf(value_type)
            if value_type.kind != "pi":
                raise self.fail("type", "invalid record method generic telescope", node)
            term = _app(term, r_targ)
            value_type = self.substitute(value_type.args[1], cast("int", value_type.value), r_targ)
        if gen_args and len(gen_args) != rmethod.method_generics:
            raise self.fail(
                "type",
                f"expected {rmethod.method_generics} explicit generic arguments on '{rinfo.name}.{rmethod.name}', got {len(gen_args)}",
                node,
            )
        for idx in range(rmethod.method_generics):
            value_type = self.whnf(value_type)
            if value_type.kind != "pi":
                raise self.fail("type", "invalid record method generic telescope", node)
            domain = value_type.args[0]
            g_arg = self.argument(gen_args[idx], domain, environment) if gen_args else self.meta(domain, environment)
            term = _app(term, g_arg)
            value_type = self.substitute(value_type.args[1], cast("int", value_type.value), g_arg)
        value_type = self.whnf(value_type)
        if value_type.kind != "pi":
            raise self.fail("type", "invalid record method receiver parameter", node)
        term = _app(term, recv_b.term)
        if (recv_node is not None and rmethod.method_const in self.callable_has_effects
                and not rmethod.reads_receiver and not rmethod.writes_receiver):
            place = self._unwrap_group(recv_node)
            if place["kind"] == "name":
                self.unread_loan_sites.add(runtime_site(place))
                self.unread_loan_applications.add(term)
        value_type = self.substitute(value_type.args[1], cast("int", value_type.value), recv_b.term)
        if not call_args and rmethod.method_const in self.callable_preconditions:
            _, partial_args = self.spine(term)
            full_args = [*partial_args, _term("unit")]
            for param_ids, req_term in self.callable_preconditions[rmethod.method_const]:
                if len(full_args) >= len(param_ids):
                    inst_req = req_term
                    for pid, arg_val in zip(param_ids, full_args, strict=False):
                        inst_req = self.substitute(inst_req, pid, arg_val)
                    self._check_precondition_term(inst_req, environment, node)
        result = self.apply(_Binding(term, value_type), call_args, environment)
        if receiver_post is not None and recv_node is not None:
            head, args = self.spine(self.resolve(result.term))
            if head != _constant(rmethod.method_const) or len(call_args) != len(rmethod.param_labels):
                raise self.fail("unsupported", "an exclusive receiver view call requires all runtime arguments", node)
            post = _apps(_constant(receiver_post), *args)
            for index, record_field in enumerate(rinfo.fields):
                if record_field.name not in rmethod.receiver_fields:
                    continue
                target = {"kind": "member", "value": recv_node, "span": recv_node["span"],
                          "name": {"text": record_field.name, "span": recv_node["span"]}}
                post_field = _apps(_constant(record_field.proj_const), *rec_targs, post)
                field_type = self._instantiate_record_field_type(rinfo, rec_targs, index, post)
                self._record_call_update(target, _Binding(post_field, field_type), writes=rmethod.writes_receiver)
        if len(call_args) == len(rmethod.param_labels):
            self._record_runtime_call_target(node, rmethod.method_const)
        return result

    def _project_member(
        self: _Elaborator, receiver: _Binding, member_name: str, node: Node, environment: dict[str, _Binding],
    ) -> _Binding:
        self.site = node
        receiver_type = self.whnf(receiver.type)
        if receiver_type.kind == "prod":
            item_num = int(member_name[4:]) if member_name.startswith("Item") and member_name[4:].isdigit() and not member_name[4:].startswith("0") else 0
            if item_num < 1:
                raise self.fail("name", f"tuple has no property '{member_name}'", node)
            cur_term = receiver.term
            cur_ty = receiver_type
            for _ in range(1, item_num):
                if cur_ty.kind != "prod":
                    raise self.fail("name", f"tuple has no property '{member_name}'", node)
                cur_term = _apps(_constant("Snd"), cur_ty.args[0], cur_ty.args[1], cur_term)
                cur_ty = self.whnf(cur_ty.args[1])
            if cur_ty.kind == "prod":
                return _Binding(_apps(_constant("Fst"), cur_ty.args[0], cur_ty.args[1], cur_term), cur_ty.args[0])
            return _Binding(cur_term, cur_ty)
        head, type_args = self.spine(receiver_type)
        if head == _constant("Span") and len(type_args) == 1 and self.whnf(type_args[0]) in _WORD_SPAN_ELEMENTS:
            if member_name not in {"Length", "CanRead", "Tag", "PermRead"}:
                raise self.fail("name", f"read-only word span has no property '{member_name}'", node)
            return _Binding(
                _apps(_constant(f"Span_{member_name}"), self.whnf(type_args[0]), receiver.term),
                _USIZE if member_name == "Length" else _BOOL,
            )
        if head == _constant("Span") and len(type_args) == 1 and self.whnf(type_args[0]) == _U8:
            if member_name == "Model":
                self._check_span_can_read(receiver.term, environment, node)
                self._check_span_view_use(receiver.term, environment, node, use="read")
                return _Binding(
                    _apps(_constant("Span_Model"), _U8, receiver.term),
                    _app(_constant("Seq"), _U8),
                )
            span_props: dict[str, tuple[str, _Term]] = {
                "Base": ("Span_Base", _USIZE),
                "Length": ("Span_Length", _USIZE),
                "Tag": ("Span_Tag", _BOOL),
                "PermRead": ("Span_PermRead", _BOOL),
                "PermWrite": ("Span_PermWrite", _BOOL),
                "CanRead": ("Span_CanRead", _BOOL),
                "CanWrite": ("Span_CanWrite", _BOOL),
            }
            if member_name not in span_props:
                raise self.fail("name", f"Span<byte> has no property '{member_name}'", node)
            const_name, prop_ty = span_props[member_name]
            return _Binding(_apps(_constant(const_name), _U8, receiver.term), prop_ty)
        if head == _constant("Vec") and len(type_args) == 2:
            if member_name == "Model":
                return _Binding(
                    _apps(_constant("Vec_Model"), type_args[0], type_args[1], receiver.term),
                    _app(_constant("Seq"), type_args[0]),
                )
            if member_name == "Count":
                return _Binding(type_args[1], _NAT)
            if member_name == "ByteLength" and self.whnf(type_args[0]) == _NAT:
                return _Binding(_apps(_constant("ByteLength"), type_args[1], receiver.term), _NAT)
            raise self.fail("name", f"Vec has no property '{member_name}'", node)
        if head == _constant("TextBuilder") and len(type_args) == 1:
            cap_t = type_args[0]
            if member_name == "Fits":
                return _Binding(_apps(_constant("Fits"), cap_t, receiver.term), _BOOL)
            if member_name == "Written":
                return _Binding(_apps(_constant("Written"), cap_t, receiver.term), _NAT)
            if member_name == "WrittenBytes":
                return _Binding(_apps(_constant("WrittenBytes"), cap_t, receiver.term), _app(_constant("Seq"), _NAT))
            raise self.fail("name", f"TextBuilder has no property '{member_name}'", node)
        if head == _constant("Seq") and len(type_args) == 1:
            if member_name == "Count":
                return _Binding(_apps(_constant("Seq_Count"), type_args[0], receiver.term), _NAT)
            if member_name == "Model":
                return receiver
            raise self.fail("name", f"Seq has no property '{member_name}'", node)
        if head == _constant("Slots") and len(type_args) == 2:
            elem_t, cap_t = type_args[0], type_args[1]
            if member_name == "Capacity":
                return _Binding(_apps(_constant("Slots_Capacity"), elem_t, cap_t, receiver.term), _USIZE)
            if member_name == "Model":
                return _Binding(
                    _apps(_constant("Slots_Model"), elem_t, cap_t, receiver.term),
                    _app(_constant("Seq"), elem_t),
                )
            slots_props: dict[str, tuple[str, _Term]] = {
                "Base": ("Slots_Base", _USIZE),
                "LiveCount": ("Slots_LiveCount", _USIZE),
                "Tag": ("Slots_Tag", _BOOL),
                "PermRead": ("Slots_PermRead", _BOOL),
                "PermWrite": ("Slots_PermWrite", _BOOL),
                "CanRead": ("Slots_CanRead", _BOOL),
                "CanWrite": ("Slots_CanWrite", _BOOL),
            }
            if member_name not in slots_props:
                raise self.fail("name", f"Slots has no property '{member_name}'", node)
            const_name, prop_ty = slots_props[member_name]
            return _Binding(_apps(_constant(const_name), elem_t, cap_t, receiver.term), prop_ty)
        if head.kind != "const" or not isinstance(head.value, str) or head.value not in self.records_by_type:
            raise self.fail(
                "unsupported",
                "member projection requires a supported receiver or the full frontend",
                node,
            )
        record_info = self.records_by_type[head.value]
        for idx, rf in enumerate(record_info.fields):
            if rf.name == member_name:
                ftype = self._instantiate_record_field_type(record_info, type_args, idx, receiver.term)
                fterm = _apps(_constant(rf.proj_const), *type_args, receiver.term)
                return _Binding(fterm, ftype)
        if member_name in record_info.properties:
            prop_info = record_info.properties[member_name]
            if prop_info.private_to is not None and prop_info.private_to != self.module_name:
                raise self.fail("name", f"cannot access private property '{member_name}' of module '{prop_info.private_to}'", node)
            ptype = self._instantiate_record_type(record_info, type_args, prop_info.type)
            ptype = self.substitute(ptype, cast("int", prop_info.self_var.value), receiver.term)
            pterm = _apps(_constant(prop_info.prop_const), *type_args, receiver.term)
            return _Binding(pterm, ptype)
        raise self.fail("name", f"record '{record_info.name}' has no field or property '{member_name}'", node)

    def with_expression(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], expected: _Term | None = None
    ) -> _Binding:
        self.site = node
        base_node = self.node(node["value"])
        expected_head = self.spine(self.whnf(expected))[0] if expected is not None else None
        if (
            expected is not None
            and expected_head is not None
            and expected_head.kind == "const"
            and expected_head.value in self.records_by_type
        ):
            base_term = self.check(base_node, expected, environment)
            base = _Binding(base_term, expected)
        else:
            base = self.expression(base_node, environment)
        self._check_value_copy(base_node, base.type)
        updates = [(tuple(self.name(update["name"]).split(".")), update)
                   for update in self.nodes(node["updates"])]
        base_unwrapped = self._unwrap_group(base_node)
        if (
            base_unwrapped["kind"] == "unary"
            and isinstance(base_unwrapped.get("operator"), dict)
            and cast("Node", base_unwrapped["operator"]).get("text") == "move"
        ):
            base_unwrapped = self._unwrap_group(self.node(base_unwrapped["value"]))
        base_name = self.name(base_unwrapped["name"]) if base_unwrapped["kind"] == "name" else None
        assign_target = self._in_lifted_target_assignment
        excluded = (
            self.lifted_invariants.get(base_name, set())
            if base_name is not None and base_name == assign_target
            else set()
        )
        return self._update_record_fields(
            base, updates, environment, node, base_node, exclude_clauses=excluded,
            nested=any(len(path) > 1 for path, _ in updates), expected=expected,
        )

    def _update_record_fields(
        self: _Elaborator,
        base: _Binding,
        updates: list[tuple[tuple[str, ...], Node]],
        environment: dict[str, _Binding],
        node: Node,
        base_node: Node,
        *,
        nested: bool,
        exclude_clauses: set[str] | None = None,
        expected: _Term | None = None,
    ) -> _Binding:
        self.tick()
        base_type = self.whnf(base.type)
        head, type_args = self.spine(base_type)
        if head.kind != "const" or not isinstance(head.value, str) or head.value not in self.records_by_type:
            raise self.fail("type", "record update 'with { ... }' requires a record value", base_node)
        record_info = self.records_by_type[head.value]
        if nested and (record_info.is_distinct or self._is_non_copyable_type(base_type)):
            raise self.fail("type", "nested record updates require copyable records", base_node)
        field_index_by_name = {rf.name: idx for idx, rf in enumerate(record_info.fields)}
        update_by_index: dict[int, list[tuple[tuple[str, ...], Node]]] = {}
        last_index = -1
        last_name = ""
        for path, update_node in updates:
            self.node(update_node, "field_update")
            fname, *tail = path
            if fname not in field_index_by_name:
                raise self.fail("name", f"record '{record_info.name}' has no field '{fname}'", update_node)
            fidx = field_index_by_name[fname]
            previous = update_by_index.get(fidx, [])
            if previous and (not tail or not previous[0][0]):
                detail = "overlapping" if tail or previous[0][0] else "duplicate"
                raise self.fail("name", f"{detail} field '{fname}' in record update", update_node)
            if fidx < last_index:
                raise self.fail(
                    "name",
                    f"record update fields must appear in declaration order; '{fname}' cannot follow '{last_name}'",
                    update_node,
                )
            update_by_index.setdefault(fidx, []).append((tuple(tail), update_node))
            last_index = fidx
            last_name = fname
        if not record_info.fields:
            raise self.fail("type", f"record '{record_info.name}' has no fields to update", node)
        final_fields: list[_Term] = []
        for idx, rf in enumerate(record_info.fields):
            ftype = self._instantiate_record_type(record_info, type_args, rf.type)
            for j in range(idx):
                ftype = self.substitute(ftype, cast("int", record_info.fields[j].var.value), final_fields[j])
            entries = update_by_index.get(idx, [])
            if entries and not entries[0][0]:
                final_fields.append(self.check(self.node(entries[0][1]["value"]), ftype, environment))
                continue
            old_ftype = self._instantiate_record_field_type(record_info, type_args, idx, base.term)
            if not self._try_unify(old_ftype, ftype):
                raise self.fail(
                    "type",
                    f"record update changes an index that field '{rf.name}' depends on; update '{rf.name}' as well",
                    node,
                )
            old_field = _apps(_constant(rf.proj_const), *type_args, base.term)
            if not entries:
                final_fields.append(old_field)
                continue
            updated = self._update_record_fields(
                _Binding(old_field, old_ftype), entries, environment, node, entries[0][1], nested=True,
            )
            self.unify(updated.type, ftype)
            final_fields.append(updated.term)
        result_term = _apps(_constant(record_info.ctor_const), *type_args, *final_fields)
        result_type = _apps(_constant(record_info.type_const), *type_args)
        if expected is not None:
            self.unify(result_type, expected)
        self._check_record_invariants(
            record_info, type_args, result_term, environment, node, exclude_clauses=exclude_clauses
        )
        return _Binding(result_term, result_type)
