# SPDX-License-Identifier: Apache-2.0
"""Check invariant scopes, nested effect blocks and cleanup on exit."""

from collections.abc import Callable, Generator
from contextlib import contextmanager
from functools import partial
from typing import TYPE_CHECKING, cast

from toolchain.elaborate_resource_lints import lint_extra_lifts
from toolchain.elaborate_types import (
    _BOOL,
    _UNIT,
    Node,
    _app,
    _Binding,
    _constant,
    _InterfaceInfo,
    _InterfaceMethodSpec,
    _RecordInfo,
    _Term,
    _term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _ScopesMixin:
    def _elaborate_scope_statement(
        self: _Elaborator,
        statement: Node,
        extended: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> dict[str, _Binding]:
        self.site = statement
        loan_nodes = self.nodes(statement["resources"])
        lift_raw = statement.get("lifts")
        if lift_raw is not None and not isinstance(lift_raw, list):
            raise self.fail("protocol", "expected a syntax list", statement)
        lift_names = [] if lift_raw is None else [self.name(ln) for ln in lift_raw]
        if len(lift_names) != len(set(lift_names)):
            raise self.fail("name", "duplicate record invariant clause in open lifts list", statement)
        loaned_records: list[tuple[str, _RecordInfo, list[_Term]]] = []
        seen_targets: set[str] = set()
        for loan_node in loan_nodes:
            self.node(loan_node, "unary")
            tname, is_ref = self._extract_ref_or_var_name(loan_node)
            if not is_ref or tname is None:
                raise self.fail("type", "open header requires 'ref <variable>' loan targets", loan_node)
            if tname in seen_targets:
                raise self.fail("type", f"duplicate 'ref {tname}' loan in open header", loan_node)
            seen_targets.add(tname)
            if tname not in extended:
                raise self.fail("name", f"unknown identifier '{tname}' in open header", loan_node)
            if tname in self.uninitialized_out_params:
                raise self.fail(
                    "type",
                    f"cannot take mutable 'ref' loan of uninitialized 'out' parameter '{tname}'",
                    loan_node,
                )
            if tname in self.frozen_collections:
                raise self.fail("type", f"cannot mutably loan frozen collection '{tname}'", loan_node)
            if tname not in self.mutable_locals:
                raise self.fail("type", f"cannot open an invariant through immutable binding '{tname}'; "
                                "a mutable place or exclusive loan is required", loan_node)
            cur_b = extended[tname]
            if self._is_readonly_span(cur_b.term):
                raise self.fail(
                    "type", f"cannot take mutable 'ref' loan of read-only 'in' parameter '{tname}'", loan_node
                )
            rec_type = self.whnf(cur_b.type)
            head, type_args = self.spine(rec_type)
            if head.kind != "const" or not isinstance(head.value, str) or head.value not in self.records_by_type:
                raise self.fail(
                    "type", f"open invariant lifting requires a record target, got '{tname}'", loan_node
                )
            rinfo = self.records_by_type[head.value]
            loaned_records.append((tname, rinfo, type_args))
        for cname in lift_names:
            matching = [
                tname
                for tname, rinfo, _ in loaned_records
                if any(inv.name == cname and not inv.name.startswith("__anon_") for inv in rinfo.invariants)
            ]
            if not matching:
                raise self.fail(
                    "name",
                    f"none of the loaned records in open declare named invariant clause '{cname}'",
                    statement,
                )
        saved_mutable = set(self.mutable_locals)
        saved_lifted = {k: set(v) for k, v in self.lifted_invariants.items()}
        saved_active_facts = list(self.active_facts)
        # Drop lifted invariant facts. Keep entry-record Slots_LivePrefix and Slots_VacantRange facts.
        lifted_by_target: dict[str, set[str]] = {}
        lifted_fact_terms: set[_Term] = set()
        pre_scope_slot_facts: list[_Term] = []
        for tname, rinfo, type_args in loaned_records:
            clauses_for_t = {
                inv.name
                for inv in rinfo.invariants
                if inv.name in lift_names
            }
            lifted_by_target[tname] = clauses_for_t
            self.lifted_invariants.setdefault(tname, set()).update(clauses_for_t)
            for inv in rinfo.invariants:
                if inv.name in clauses_for_t:
                    inst_t = self._instantiate_record_type(rinfo, type_args, inv.term)
                    inst_t = self.substitute(inst_t, cast("int", inv.self_var.value), extended[tname].term)
                    w_inst = self.whnf(inst_t)
                    lifted_fact_terms.add(w_inst)
                    w_head, _ = self.spine(w_inst)
                    if w_head in {_constant("Slots_LivePrefix"), _constant("Slots_VacantRange")}:
                        pre_scope_slot_facts.append(inst_t)
        self.active_facts = [
            *(f for f in self.active_facts if self.whnf(f) not in lifted_fact_terms),
            *pre_scope_slot_facts,
        ]
        self.active_lift_scopes += 1
        try:
            body_block = self.node(statement["body"], "block")
            after_env, _ = self._elaborate_non_returning_block(body_block, extended, facts)
        finally:
            self.active_lift_scopes -= 1
            self.mutable_locals = saved_mutable
            self.lifted_invariants = saved_lifted
            self.active_facts = saved_active_facts
        for tname, rinfo, type_args in loaned_records:
            self._check_record_invariants(
                rinfo,
                type_args,
                after_env[tname].term,
                after_env,
                statement,
                only_clauses=lifted_by_target[tname],
            )
            for inv in rinfo.invariants:
                inst_ty = self._instantiate_record_type(rinfo, type_args, inv.type)
                inst_ty = self.substitute(inst_ty, cast("int", inv.self_var.value), after_env[tname].term)
                if self.whnf(inst_ty) == _BOOL:
                    inst_t = self._instantiate_record_type(rinfo, type_args, inv.term)
                    inst_t = self.substitute(inst_t, cast("int", inv.self_var.value), after_env[tname].term)
                    self.active_facts.append(inst_t)
        if len(loaned_records) == 1:
            target, record, _ = loaned_records[0]
            lint_extra_lifts(self, statement, target, record)
        return after_env

    @contextmanager
    def _effects_block_scope(
        self: _Elaborator,
        statement: Node,
        extended: dict[str, _Binding],
    ) -> Generator[Callable[[dict[str, _Binding]], None]]:
        self.site = statement
        parsed = self._parse_effects_items(
            self.nodes(statement["values"]), extended, set(self.mutable_locals),
        )
        if parsed.has_positive and self.active_effect_calls is not None and (
            extra := parsed.calls - self.active_effect_calls
        ):
            target = min(self._effect_call_name(item) for item in extra)
            raise self.fail(
                "type",
                f"effect block cannot widen the enclosing call bound with calls('{target}')",
                statement,
            )
        prev_active_calls = self.active_effect_calls
        prev_forbidden = self.active_forbidden_rules
        prev_block_forbidden = self.block_forbidden_rules
        prev_reads = self.runtime_reads
        prev_writes = self.runtime_writes
        local_reads: set[str] = set()
        local_writes: set[str] = set()
        if parsed.has_positive:
            self.active_effect_calls = set(parsed.calls)
        self.active_forbidden_rules = (*prev_forbidden, *parsed.forbid_rules)
        self.block_forbidden_rules = (*prev_block_forbidden, *parsed.forbid_rules)
        self.runtime_reads = local_reads
        self.runtime_writes = local_writes
        body_block = self.node(statement["body"], "block")

        def finalize(after_env: dict[str, _Binding]) -> None:
            changed_mutables = {
                name
                for name in extended
                if name in self.mutable_locals and name in after_env and after_env[name].term != extended[name].term
            }
            block_writes = local_writes | changed_mutables
            if violated := block_writes & parsed.forbid_writes:
                raise self.fail(
                    "type",
                    f"effect block mutates '{min(violated)}' forbidden by !writes(...)",
                    statement,
                )
            read_candidates = set(extended) - self.uninitialized_out_params
            ast_reads = self._collect_runtime_read_names(body_block, read_candidates)
            block_reads = local_reads | ast_reads
            if violated := block_reads & parsed.forbid_reads:
                raise self.fail(
                    "type",
                    f"effect block reads '{min(violated)}' forbidden by !reads(...)",
                    statement,
                )
            if parsed.has_positive:
                tracked_write = set(extended) & self.mutable_locals
                tracked_read = {
                    name
                    for name in extended
                    if name not in self.uninitialized_out_params
                    and (
                        name in self.mutable_locals
                        or name in self.readonly_in_params
                        or self._is_readonly_span(extended[name].term)
                    )
                }
                if missing := (block_writes & tracked_write) - parsed.writes:
                    raise self.fail(
                        "type",
                        f"effect block mutates '{min(missing)}' not declared in writes(...)",
                        statement,
                    )
                if missing := (block_reads & tracked_read) - parsed.reads - parsed.writes:
                    raise self.fail(
                        "type",
                        f"effect block reads '{min(missing)}' not declared in reads(...) or writes(...)",
                        statement,
                    )

        enclosing_effects_block = self.in_effects_block
        self.in_effects_block = True
        try:
            yield finalize
        finally:
            self.in_effects_block = enclosing_effects_block
            self.active_effect_calls = prev_active_calls
            self.active_forbidden_rules = prev_forbidden
            self.block_forbidden_rules = prev_block_forbidden
            prev_reads.update(local_reads)
            prev_writes.update(local_writes)
            self.runtime_reads = prev_reads
            self.runtime_writes = prev_writes

    def _elaborate_mid_block_returning(
        self: _Elaborator,
        node_tail: list[Node],
        extended: dict[str, _Binding],
        expected: _Term | None,
        combined_f: tuple[_Binding, ...],
        saved_active_len: int,
        statement: Node,
        scope_label: str,
    ) -> _Binding:
        target_ret = expected if expected is not None else self.current_return_type
        if target_ret is None:
            raise self.fail("type", f"returning '{scope_label}' scope requires a known return type", statement)
        ref_names = tuple(
            n for n in sorted(self.entry_env) if n in self.mutable_locals and n in extended
        )
        state_names = tuple(n for n in extended if n in self.mutable_locals)
        acc_term, _, _ = self._elaborate_returning_block(
            node_tail, extended, target_ret, combined_f,
            snap_names=ref_names, state_names=state_names,
        )
        acc_t = self.infer(acc_term)
        m_v = self.fresh(acc_t)
        ret_pk_t = acc_t.args[0]
        st_pk_t = acc_t.args[1]
        rp = self.fresh(ret_pk_t)
        rv, _ = self._unpack_names_with_head(ref_names, extended, _Binding(rp, ret_pk_t), target_ret)
        sv = self.fresh(st_pk_t)
        res_t = _term(
            "sum_match",
            _term("lam", acc_t, target_ret, value=m_v.value),
            acc_term,
            _term("lam", ret_pk_t, rv, value=rp.value),
            _term("lam", st_pk_t, self._default_term_for_type(target_ret), value=sv.value),
        )
        self.final_ref_bindings = dict(extended)
        self.final_return_facts = list(self.active_facts[saved_active_len:])
        return _Binding(res_t, target_ret)

    def _elaborate_effects_block(
        self: _Elaborator,
        statement: Node,
        extended: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> tuple[dict[str, _Binding], str | None]:
        body_block = self.node(statement["body"], "block")
        with self._effects_block_scope(statement, extended) as finalize:
            after_env, ctrl = self._elaborate_non_returning_block(body_block, extended, facts)
            finalize(after_env)
        return after_env, ctrl

    def _prepare_using_cleanup(
        self: _Elaborator,
        statement: Node,
        extended: dict[str, _Binding],
    ) -> tuple[
        str,
        dict[str, _Binding],
        Callable[[dict[str, _Binding], Node], tuple[_Term, dict[str, _Binding]]],
        Callable[[dict[str, _Binding]], dict[str, _Binding]],
    ]:
        self.site = statement
        binding_node = self.node(statement["binding"])
        bkind = binding_node["kind"]
        if bkind not in {"let", "var"}:
            raise self.fail(
                "type",
                "'using' requires a simple 'let' or 'var' binding (not a pattern)",
                binding_node,
            )
        self.no_roles(binding_node, "grade")
        h_name = self.name(binding_node["name"])
        if h_name in {"Type", "_", "this", "$"} or "." in h_name:
            raise self.fail("name", f"invalid or reserved 'using' binding name '{h_name}'", binding_node)
        if h_name in self.frozen_collections:
            raise self.fail("type", f"cannot rebind collection '{h_name}' while iterating over it", binding_node)
        init_node = self.node(binding_node["value"])
        if binding_node["type"] is not None:
            ann_ty = self.type(self.node(binding_node["type"]), extended)
            init_term = self.check(init_node, ann_ty, extended)
            res_type = ann_ty
        else:
            init_b = self.expression(init_node, extended)
            init_term = init_b.term
            res_type = init_b.type
        self._check_value_copy(init_node, res_type)
        body_env = dict(extended)
        self._consume_call_updates(body_env, binding_node)

        iface = self.interfaces.get("IDispose")
        if iface is None or len(iface.generic_vars) != 1 or "Dispose" not in iface.methods:
            raise self.fail(
                "name",
                "'using' requires interface 'IDispose' with a single-argument 'Dispose' method returning Unit",
                statement,
            )
        mspec = iface.methods["Dispose"]
        if mspec.nullary or len(mspec.param_vars) != 1:
            raise self.fail("type", "'IDispose.Dispose' must take exactly one parameter", statement)
        ret_inst = self._instantiate_generic_type(iface.generic_vars, [res_type], mspec.return_type)
        self.unify(ret_inst, _UNIT)
        self._resolve_single_interface_witness(iface.name, (self.whnf(res_type),), body_env, statement)

        had_prior = h_name in extended
        prior_binding = extended.get(h_name)
        saved_mut = h_name in self.mutable_locals
        saved_var_depth = self.var_local_depths.get(h_name)
        saved_borrow = self.local_borrows.pop(h_name, None)
        saved_indexed = self.indexed_local_borrows.pop(h_name, None)

        self.bind_local(body_env, h_name, _Binding(init_term, res_type))
        if bkind == "var":
            self.mutable_locals.add(h_name)
            self.var_local_depths[h_name] = self.in_loop_depth
        else:
            self.mutable_locals.discard(h_name)
            self.var_local_depths.pop(h_name, None)

        # Bind the checker and its context explicitly so a [proof fork](proof_probe.py) copies them together.
        def run_cleanup(
            self: _Elaborator, h_name: str, iface: _InterfaceInfo, mspec: _InterfaceMethodSpec,
            res_type: _Term, statement: Node,
            cur_env: dict[str, _Binding], exit_site: Node
        ) -> tuple[_Term, dict[str, _Binding]]:
            for bname, (_mode, owner_n, _fp) in self.local_borrows.items():
                if bname in cur_env and owner_n == h_name:
                    raise self.fail(
                        "type",
                        f"cannot end 'using' scope for '{h_name}' while borrow '{bname}' is still live",
                        exit_site,
                    )
            for bname, ib in self.indexed_local_borrows.items():
                if bname in cur_env and ib.owner == h_name:
                    raise self.fail(
                        "type",
                        f"cannot end 'using' scope for '{h_name}' while borrow '{bname}' is still live",
                        exit_site,
                    )
            p_mod = mspec.param_modifiers[0]
            name_node: Node = {"kind": "name", "span": exit_site["span"], "name": {"text": h_name, "span": exit_site["span"]}}
            if p_mod in {"in", "ref", "owned"}:
                op_name = "move" if p_mod == "owned" else p_mod
                arg_val_node: Node = {
                    "kind": "unary",
                    "span": exit_site["span"],
                    "operator": {"text": op_name, "span": exit_site["span"]},
                    "value": name_node,
                }
            else:
                arg_val_node = name_node
            synth_arg: Node = {"kind": "argument", "span": exit_site["span"], "label": None, "value": arg_val_node}
            synth_call: Node = {
                "kind": "call",
                "span": exit_site["span"],
                "callee": {"kind": "name", "span": exit_site["span"], "name": {"text": iface.name, "span": exit_site["span"]}},
                "arguments": [synth_arg],
            }
            cleanup_env = dict(cur_env)
            was_using = h_name in self.active_using_names
            was_mutable = h_name in self.mutable_locals
            was_nav = self.navigation
            self.active_using_names.discard(h_name)
            if p_mod == "ref":
                self.mutable_locals.add(h_name)
            self.navigation = None
            try:
                dispose_b = self._elaborate_interface_method_call(
                    synth_call, iface, mspec, self.whnf(res_type), [], None, [synth_arg], cleanup_env, cleanup_site=statement,
                )
                self._consume_call_updates(cleanup_env, synth_call)
            finally:
                self.navigation = was_nav
                if was_mutable:
                    self.mutable_locals.add(h_name)
                else:
                    self.mutable_locals.discard(h_name)
                if was_using:
                    self.active_using_names.add(h_name)
            return dispose_b.term, cleanup_env

        def restore_outer(cur_env: dict[str, _Binding]) -> dict[str, _Binding]:
            self.local_borrows.pop(h_name, None)
            self.indexed_local_borrows.pop(h_name, None)
            if saved_borrow is not None:
                self.local_borrows[h_name] = saved_borrow
            if saved_indexed is not None:
                self.indexed_local_borrows[h_name] = saved_indexed
            if saved_mut:
                self.mutable_locals.add(h_name)
            else:
                self.mutable_locals.discard(h_name)
            if saved_var_depth is not None:
                self.var_local_depths[h_name] = saved_var_depth
            else:
                self.var_local_depths.pop(h_name, None)
            outer_env = {k: v for k, v in cur_env.items() if k != h_name}
            if had_prior and prior_binding is not None:
                outer_env[h_name] = prior_binding
            return outer_env

        return h_name, body_env, partial(run_cleanup, self, h_name, iface, mspec, res_type, statement), restore_outer

    def _apply_using_cleanups(
        self: _Elaborator,
        ret_term: _Term,
        ret_type: _Term,
        cur_env: dict[str, _Binding],
        exit_site: Node,
    ) -> tuple[_Term, dict[str, _Binding]]:
        if not self.active_using_cleanups:
            return ret_term, cur_env
        res_var = self.fresh(ret_type)
        wrapped: _Term = res_var
        dispose_terms: list[_Term] = []
        work_env = dict(cur_env)
        for _h_name, cleanup_fn in reversed(self.active_using_cleanups):
            dispose_t, work_env = cleanup_fn(work_env, exit_site)
            dispose_terms.append(dispose_t)
        for dispose_t in reversed(dispose_terms):
            u_var = self.fresh(_UNIT)
            wrapped = _app(_term("lam", _UNIT, wrapped, value=u_var.value), dispose_t)
        wrapped = _app(_term("lam", ret_type, wrapped, value=res_var.value), ret_term)
        return wrapped, work_env

    def _lift_using_propagate(
        self: _Elaborator,
        node: Node,
        statement: Node,
        bnode: Node,
        statements: list[Node],
        index: int,
        extended: dict[str, _Binding],
        expected: _Term | None,
        active_facts: list[_Binding] | tuple[_Binding, ...],
        statement_facts: list[_Binding],
    ) -> _Binding | None:
        if bnode["kind"] not in {"let", "var"} or bnode.get("value") is None:
            return None
        split_res = self._split_first_propagate(self.node(bnode["value"]))
        if split_res is None:
            return None
        prop_node, rebuild = split_res
        target_ret = expected if expected is not None else self.current_return_type
        if target_ret is None:
            raise self.fail(
                "type",
                "'?' propagation requires an enclosing callable or block returning an Option or Result union",
                prop_node,
            )
        combined_f = (*active_facts, *statement_facts)
        term = self._elaborate_propagate(
            prop_node,
            extended,
            target_ret,
            lambda temp_name, _ok_b, ok_env: self.block(
                {
                    "kind": "block",
                    "span": node["span"],
                    "statements": [
                        {
                            **statement,
                            "binding": self._with_node_field(
                                bnode,
                                "value",
                                rebuild(
                                    {
                                        "kind": "name",
                                        "span": prop_node["span"],
                                        "name": {"text": temp_name, "span": prop_node["span"]},
                                    }
                                ),
                            ),
                        },
                        *statements[index + 1 :],
                    ],
                },
                ok_env,
                target_ret,
                facts=combined_f,
            ).term,
        )
        return _Binding(term, target_ret)
