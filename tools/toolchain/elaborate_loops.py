# SPDX-License-Identifier: Apache-2.0
"""Check loop invariants, decreases, iteration bindings and restoration of borrowed storage."""

from dataclasses import dataclass
from typing import TYPE_CHECKING, Literal, cast

from toolchain.ast import HoldFastError
from toolchain.elaborate_flow_lints import branch as lint_branch
from toolchain.elaborate_flow_lints import range_loop, stable_loop_fact, while_entry
from toolchain.elaborate_holes import clause_observer, observe_clause
from toolchain.elaborate_resource_lints import _walk
from toolchain.elaborate_search import Search, search_step
from toolchain.elaborate_types import (
    _BOOL,
    _INT_SPECS,
    _NAT,
    _PROP,
    _U8,
    _UNIT,
    _USIZE,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _int_term,
    _IntSpec,
    _Term,
    _term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


@dataclass(slots=True)
class _LendingExit:
    stop: _Term | None = None


@dataclass(frozen=True, slots=True)
class _CollectionIteration:
    kind: Literal["span", "slots", "vec", "seq"]
    owner: str | None
    collection: _Binding
    element_type: _Term
    arguments: tuple[_Term, ...]
    length: _Term
    position: str | None

    @property
    def index_type(self) -> _Term:
        return _USIZE if self.kind in {"span", "slots"} else _NAT

    def literal(self, value: int) -> _Term:
        return _int_term(_INT_SPECS["usize"], value) if self.index_type == _USIZE else _term("nat", value=value)

    def index(self, ordinal: _Term) -> _Term:
        return _app(_constant("nat_to_usize"), ordinal) if self.index_type == _USIZE else ordinal

    def count(self) -> _Term:
        return _app(_constant("int_to_nat_usize"), self.length) if self.index_type == _USIZE else self.length

    def step(self, index: _Term) -> _Term:
        return _apps(_constant("int_add_usize" if self.index_type == _USIZE else "+"), index, self.literal(1))

    def bound(self, index: _Term) -> _Term:
        return _apps(_constant("int_lt_usize" if self.index_type == _USIZE else "<"), index, self.length)

    def at(self, environment: dict[str, _Binding], index: _Term) -> dict[str, _Binding]:
        if self.position is None:
            return environment
        return {**environment, self.position: _Binding(index, self.index_type)}

    def restore_slots(self, updated: _Term, *, after_tail: bool = False) -> _Term:
        # Element writes visit only the live prefix. The code after the loop may also grow it.
        original = self.collection.term
        args = self.arguments
        return _apps(
            _constant("Slots_Mk"), *args,
            _apps(_constant("Slots_Base"), *args, original),
            _apps(_constant("Slots_LiveCount"), *args, updated) if after_tail else self.length,
            _apps(_constant("Slots_Tag"), *args, original),
            _apps(_constant("Slots_PermRead"), *args, original),
            _apps(_constant("Slots_PermWrite"), *args, original),
            _apps(_constant("Slots_RepModel"), *args, updated),
            _apps(_constant("Slots_Model"), *args, updated),
        )


class _LoopsMixin:
    def _loop_clause(
        self: _Elaborator, value: Node, env: dict[str, _Binding], earlier: list[_Term],
    ) -> _Binding:
        with self._clause_facts(earlier):
            if self._unwrap_group(value)["kind"] != "quantifier":
                binding = self.expression(value, env)
                if self.whnf(binding.type) == _BOOL:
                    return binding
            return _Binding(self.proposition(value, env), _PROP)

    def _check_loop_invariants(
        self: _Elaborator,
        contracts: list[Node],
        env: dict[str, _Binding],
        _site: Node,
        phase: str,
        search: Search | None = None,
    ) -> list[_Term]:
        proved_bools: list[_Term] = []
        for contract in contracts:
            self.node(contract, "contract")
            if contract["role"] == "decreases":
                continue
            if contract["role"] != "invariant":
                raise self.fail("unsupported", f"loop contract '{contract['role']}' is not supported", contract)
            c_val_node = self.node(contract["value"])
            c_val = self._loop_clause(c_val_node, env, proved_bools)
            c_label = f" '{self.name(contract['name'])}'" if contract.get("name") is not None else ""
            try:
                if self.whnf(c_val.type) == _BOOL:
                    if not self._prove_bool_precondition(c_val.term, env):
                        raise self.fail(
                            "type",
                            f"loop invariant{c_label} could not be established on loop {phase}",
                            contract,
                        )
                    proved_bools.append(c_val.term)
                elif search is None or search.partition(self, c_val.term, search.low, search.high) is None:
                    self._prove_proposition(c_val.term, env, (), contract)
            except HoldFastError as error:
                observe_clause(self, error, "loop-invariant-entry" if phase == "entry" else "loop-invariant-maintenance",
                               contract, c_val.term, env, extra=tuple(proved_bools))
                raise
        if phase == "entry":
            self._lint_identical_loop_invariants(contracts)
        return proved_bools

    def _assume_loop_invariants(
        self: _Elaborator,
        contracts: list[Node],
        env: dict[str, _Binding],
    ) -> list[_Term]:
        assumed_bools: list[_Term] = []
        inherited = list(self.active_facts)
        for contract in contracts:
            self.node(contract, "contract")
            if contract["role"] == "decreases":
                continue
            if contract["role"] != "invariant":
                raise self.fail("unsupported", f"loop contract '{contract['role']}' is not supported", contract)
            c_val_node = self.node(contract["value"])
            c_val = self._loop_clause(c_val_node, env, assumed_bools)
            if self.whnf(c_val.type) == _BOOL:
                stable_loop_fact(self, contract, c_val.term, inherited)
                assumed_bools.append(c_val.term)
            else:
                extracted = self._extract_equality(c_val.term)
                if extracted is not None:
                    eq_ty, u, v = extracted
                    eq_ty_w = self.whnf(eq_ty)
                    if eq_ty_w == _BOOL and self.whnf(v) == _term("bool", value=1):
                        assumed_bools.append(u)
                    elif self._int_spec(eq_ty_w) is not None or eq_ty_w == _NAT:
                        spec = self._int_spec(eq_ty_w)
                        eq_const = f"int_eq_{spec.name}" if spec is not None else "eq_nat"
                        assumed_bools.append(_apps(_constant(eq_const), u, v))
        return assumed_bools

    def _eval_loop_decreases(
        self: _Elaborator,
        contracts: list[Node],
        env: dict[str, _Binding],
    ) -> list[tuple[Node, _Term, _IntSpec | None]]:
        measures: list[tuple[Node, _Term, _IntSpec | None]] = []
        for contract in contracts:
            self.node(contract, "contract")
            if contract["role"] != "decreases":
                continue
            m_b = self.expression(self.node(contract["value"]), env)
            m_w = self.whnf(m_b.type)
            m_spec = self._int_spec(m_w)
            if m_w != _NAT and m_spec is None:
                raise self.fail(
                    "type",
                    "loop 'decreases' termination measure must have type Nat or a fixed-width integer",
                    contract,
                )
            if m_spec is not None and m_spec.signed:
                nonneg = _apps(_constant(f"int_ge_{m_spec.name}"), m_b.term, _int_term(m_spec, 0))
                if not self._prove_bool_precondition(nonneg, env):
                    error = self.fail(
                        "type",
                        "signed loop 'decreases' termination measure could not be proved non-negative",
                        contract,
                    )
                    observe_clause(self, error, "decreases-termination", contract, nonneg, env)
                    raise error
            measures.append((contract, m_b.term, m_spec))
        return measures

    def _check_loop_decreases(
        self: _Elaborator,
        before_measures: list[tuple[Node, _Term, _IntSpec | None]],
        after_env: dict[str, _Binding],
        phase: str,
        established: list[_Term],
    ) -> None:
        if not before_measures:
            return
        with self._clause_facts(established):
            after_measures = self._eval_loop_decreases([c for c, _, _ in before_measures], after_env)
        for j in range(len(before_measures)):
            prefix_eq = True
            for i in range(j):
                _, b_term, b_spec = before_measures[i]
                _, a_term, _ = after_measures[i]
                eq_op = f"int_eq_{b_spec.name}" if b_spec is not None else "eq_nat"
                if not self._prove_bool_precondition(_apps(_constant(eq_op), a_term, b_term), after_env):
                    prefix_eq = False
                    break
            if not prefix_eq:
                continue
            _, bj_term, bj_spec = before_measures[j]
            _, aj_term, _ = after_measures[j]
            lt_op = f"int_lt_{bj_spec.name}" if bj_spec is not None else "<"
            if self._prove_bool_precondition(_apps(_constant(lt_op), aj_term, bj_term), after_env):
                return
        error = self.fail(
            "type",
            f"loop 'decreases' termination measure could not be proved to strictly decrease on {phase}",
            before_measures[0][0],
        )
        if clause_observer.get() is not None:
            goal = None
            for (_, before, spec), (_, after, _) in reversed(list(zip(before_measures, after_measures, strict=True))):
                less = _apps(_constant(f"int_lt_{spec.name}" if spec else "<"), after, before)
                if goal is None:
                    goal = less
                else:
                    same = _apps(_constant(f"int_eq_{spec.name}" if spec else "eq_nat"), after, before)
                    goal = _apps(_constant("||"), less, _apps(_constant("&&"), same, goal))
            if goal is not None:
                observe_clause(self, error, "decreases-termination", before_measures[0][0], goal, after_env,
                               extra=tuple(established))
        raise error

    def _parse_foreach_range(
        self: _Elaborator, statement: Node, extended: dict[str, _Binding],
    ) -> tuple[_Term, _Term, _Term, _IntSpec | None, str, list[Node], Node]:
        range_node = self.node(statement["range"], "range")
        start_node = self.node(range_node["start"])
        end_node = self.node(range_node["end"])
        if statement.get("type") is not None:
            elem_type = self.type(self.node(statement["type"]), extended)
            start_term = self.check(start_node, elem_type, extended)
            end_term = self.check(end_node, elem_type, extended)
        elif self._is_unsuffixed_int_expr(start_node) and not self._is_unsuffixed_int_expr(end_node):
            end_b = self.expression(end_node, extended)
            elem_type = end_b.type
            end_term = end_b.term
            start_term = self.check(start_node, elem_type, extended)
        else:
            start_b = self.expression(start_node, extended)
            elem_type = start_b.type
            start_term = start_b.term
            end_term = self.check(end_node, elem_type, extended)
        elem_w = self.whnf(elem_type)
        elem_spec = self._int_spec(elem_w)
        if elem_w != _NAT and elem_spec is None:
            raise self.fail(
                "type", "foreach range loop variable must have type Nat or a fixed-width integer", statement
            )
        var_name = self.name(statement["name"])
        if var_name in self.frozen_collections:
            raise self.fail("type", f"cannot shadow frozen collection '{var_name}'", statement)
        return start_term, end_term, elem_type, elem_spec, var_name, self.nodes(statement["contracts"]), self.node(statement["body"], "block")

    def _split_range_foreach_return(
        self: _Elaborator, body_node: Node,
    ) -> tuple[list[Node], Node, list[Node], Node, list[Node]] | None:
        statements = self.nodes(body_node["statements"])
        ret_idx: int | None = None
        for idx, stmt in enumerate(statements):
            if stmt["kind"] == "if" and stmt["else"] is None:
                then_node = self.node(stmt["then"])
                then_stmts = self.nodes(then_node["statements"]) if then_node["kind"] == "block" else [then_node]
                if then_stmts and then_stmts[-1]["kind"] == "return":
                    if ret_idx is not None:
                        return None
                    ret_idx = idx
        if ret_idx is None:
            return None
        prefix = statements[:ret_idx]
        if_stmt = statements[ret_idx]
        then_node = self.node(if_stmt["then"])
        then_stmts = self.nodes(then_node["statements"]) if then_node["kind"] == "block" else [then_node]
        suffix = statements[ret_idx + 1:]

        def has_control_exit(node: object) -> bool:
            if isinstance(node, list):
                return any(has_control_exit(item) for item in node)
            if isinstance(node, dict):
                if node.get("kind") in {"return", "break", "continue"}:
                    return True
                return any(has_control_exit(val) for val in node.values())
            return False

        if any(has_control_exit(part) for part in (prefix, then_stmts[:-1], suffix)):
            return None
        return prefix, if_stmt, then_stmts[:-1], then_stmts[-1], suffix

    def _elaborate_returning_foreach_statement(
        self: _Elaborator,
        statement: Node,
        rest_statements: list[Node],
        extended: dict[str, _Binding],
        expected: _Term | None,
        facts: tuple[_Binding, ...],
    ) -> _Binding:
        self.site = statement
        split = self._split_range_foreach_return(self.node(statement["body"], "block"))
        if split is None:
            raise self.fail("unsupported", "early return inside a loop or open block is not supported", statement)
        prefix_stmts, if_stmt, then_prefix, ret_stmt, suffix_stmts = split
        ret_type = expected if expected is not None else self.current_return_type
        if ret_type is None:
            raise self.fail("type", "returning range loop requires a known return type", statement)
        start_term, end_term, elem_type, elem_spec, var_name, contracts, body_node = self._parse_foreach_range(
            statement, extended
        )
        if elem_spec is not None and elem_spec.signed:
            raise self.fail("unsupported", "symbolic signed ranges need a signed distance representation", statement)
        saved_mutable = set(self.mutable_locals)
        self.mutable_locals.discard(var_name)
        self.in_loop_depth += 1
        try:
            entry_env = dict(extended)
            entry_env[var_name] = _Binding(start_term, elem_type)
            self._check_loop_invariants(contracts, entry_env, statement, "entry")
            self._eval_loop_decreases(contracts, entry_env)
            range_loop(self, statement, contracts, extended, start_term, end_term, elem_spec)
            saved_uninit = set(self.uninitialized_out_params)
            sym_env = dict(extended)
            for mname, local in extended.items():
                if mname in self.mutable_locals and mname != var_name:
                    m_ty = local.type
                    sym_env[mname] = _Binding(self.fresh(m_ty), m_ty)
            i_var = self.fresh(elem_type)
            sym_env[var_name] = _Binding(i_var, elem_type)
            ge_op = f"int_ge_{elem_spec.name}" if elem_spec is not None else ">="
            lt_op = f"int_lt_{elem_spec.name}" if elem_spec is not None else "<"
            add_op = f"int_add_{elem_spec.name}" if elem_spec is not None else "+"
            one_term = _int_term(elem_spec, 1) if elem_spec is not None else _term("nat", value=1)
            next_i = _apps(_constant(add_op), i_var, one_term)
            saved_facts_len = len(self.active_facts)
            self.active_facts.append(_apps(_constant(ge_op), i_var, start_term))
            self.active_facts.append(_apps(_constant(lt_op), i_var, end_term))
            assumed = self._assume_loop_invariants(contracts, sym_env)
            self.active_facts.extend(assumed)
            try:
                before_sym_m = self._eval_loop_decreases(contracts, sym_env)
                pre_env, _ = self._non_returning_statements(
                    {"kind": "block", "span": body_node["span"], "statements": prefix_stmts}, sym_env, facts
                )
                pre_mutable = set(self.mutable_locals)
                pre_uninit = set(self.uninitialized_out_params)
                pre_indexed = dict(self.indexed_local_borrows)
                pre_peer_len = len(self.indexed_borrow_peers)
                pre_slice_views = dict(self.slice_views)
                pre_own_updates = {k: set(v) for k, v in self.slice_view_own_updates.items()}
                cond_raw = self.node(if_stmt["condition"])
                condition = self.check(cond_raw, _BOOL, pre_env)
                self._consume_call_updates(pre_env, cond_raw)
                lint_branch(self, cond_raw, condition, pre_env)
                self.active_facts.append(condition)
                ret_term: _Term | None = None
                try:
                    then_env, _ = self._non_returning_statements(
                        {"kind": "block", "span": if_stmt["span"], "statements": then_prefix},
                        dict(pre_env),
                        (*facts, *self._branch_guard(condition, True)),
                    )
                    if self.active_lift_scopes > 0:
                        raise self.fail(
                            "type",
                            "cannot return from a callable while a record invariant is lifted in an enclosing scope",
                            ret_stmt,
                        )
                    if ret_stmt["value"] is None:
                        ret_b = _Binding(_term("unit"), _UNIT)
                        self.unify(ret_b.type, ret_type)
                    else:
                        ret_node = self.node(ret_stmt["value"])
                        ret_term = self.check(ret_node, ret_type, then_env)
                        self._consume_call_updates(then_env, ret_stmt)
                        self._check_return_loan(ret_term, ret_node, then_env, ret_stmt, baseline=sym_env)
                        ret_b = _Binding(ret_term, ret_type)
                    self._check_out_on_return(ret_b.type, ret_stmt)
                    then_env = self._leave_statement_scope(pre_env.keys(), then_env)
                finally:
                    self.active_facts.pop()
                    self.mutable_locals = set(pre_mutable)
                    self.uninitialized_out_params = set(pre_uninit)
                    self.indexed_local_borrows = dict(pre_indexed)
                    del self.indexed_borrow_peers[pre_peer_len:]
                    self.slice_views = dict(pre_slice_views)
                    self.slice_view_own_updates = {k: set(v) for k, v in pre_own_updates.items()}
                self.active_facts.append(self._negate_bool_term(condition))
                try:
                    cont_env, _ = self._elaborate_non_returning_block(
                        {"kind": "block", "span": body_node["span"], "statements": suffix_stmts},
                        dict(pre_env),
                        (*facts, *self._branch_guard(condition, False)),
                    )
                    cont_env = self._leave_statement_scope(sym_env.keys(), cont_env)
                    if ret_term is not None:
                        span_u8 = _app(_constant("Span"), _U8)
                        j_var = self.fresh(elem_type)
                        iter_check_env = dict(extended)
                        changed_in_step = False
                        for k_name, k_ext in extended.items():
                            if (
                                k_name in self.entry_env
                                and self.entry_env[k_name].term.kind == "var"
                                and self.entry_env[k_name].term.value in self.ref_parameters
                                and self.whnf(k_ext.type) == span_u8
                                and k_name in cont_env
                                and k_name in sym_env
                                and cont_env[k_name].term != sym_env[k_name].term
                            ):
                                changed_in_step = True
                                step_t = cont_env[k_name].term
                                if sym_env[k_name].term.kind == "var":
                                    step_t = self.substitute(step_t, cast("int", sym_env[k_name].term.value), k_ext.term)
                                step_t = self.substitute(step_t, cast("int", i_var.value), j_var)
                                iter_check_env[k_name] = _Binding(step_t, k_ext.type)
                        if changed_in_step:
                            saved_j_facts = len(self.active_facts)
                            self.active_facts.append(_apps(_constant(ge_op), j_var, start_term))
                            self.active_facts.append(_apps(_constant(lt_op), j_var, i_var))
                            try:
                                self._check_span_view_use(
                                    ret_term, iter_check_env, ret_stmt, use="return", baseline=extended
                                )
                            finally:
                                del self.active_facts[saved_j_facts:]
                    step_env = dict(sym_env)
                    for k in list(sym_env):
                        if k != var_name and k in cont_env and k in self.mutable_locals:
                            step_env[k] = cont_env[k]
                    step_env[var_name] = _Binding(next_i, elem_type)
                    established = self._check_loop_invariants(contracts, step_env, statement, "inductive step")
                    self._check_loop_decreases(before_sym_m, step_env, "inductive step", established)
                finally:
                    self.active_facts.pop()
            finally:
                self.uninitialized_out_params = saved_uninit
                del self.active_facts[saved_facts_len:]
            changed = [
                name for name in extended
                if name in saved_mutable and name != var_name
                and (sym_env[name].term != cont_env[name].term or sym_env[name].term != then_env[name].term)
            ]
            ordinal = self.fresh(_NAT)
            start_nat = self._loop_nat(start_term, elem_spec)
            count = _apps(_constant("-"), self._loop_nat(end_term, elem_spec), start_nat)
            index = _apps(_constant("+"), start_nat, ordinal)
            if elem_spec is not None:
                index = _app(_constant("nat_to_usize"), index)
                if elem_type != _USIZE:
                    index = _app(_constant(f"int_from_usize_{elem_spec.name}"), index)
            step_cond = self.substitute(condition, cast("int", i_var.value), index)
            step_ret = self.substitute(ret_b.term, cast("int", i_var.value), index)
            then_sub = dict(then_env)
            cont_sub = dict(cont_env)
            for name in changed:
                then_sub[name] = _Binding(
                    self.substitute(then_env[name].term, cast("int", i_var.value), index), then_env[name].type
                )
                cont_sub[name] = _Binding(
                    self.substitute(cont_env[name].term, cast("int", i_var.value), index), cont_env[name].type
                )
            names = tuple(changed)
            status_type = _term("sum", _UNIT, ret_type)
            init_status = _Binding(_term("inl", _UNIT, ret_type, _term("unit")), status_type)
            initial = self._pack_guard_state(names, extended, init_status)
            state = self.fresh(initial.type)
            current, st_status = self._unpack_guard_state(names, extended, _Binding(state, initial.type))
            ret_state = self._pack_guard_state(
                names, then_sub, _Binding(_term("inr", _UNIT, ret_type, step_ret), status_type)
            ).term
            cont_state = self._pack_guard_state(names, cont_sub, init_status).term
            branch_state = self._at_loop_entry(_term("if", initial.type, step_cond, ret_state, cont_state), sym_env, current)
            step_body = self._sum_match_result(
                st_status.term, status_type, initial.type, lambda _u: branch_state, lambda _r: state
            )
            folded = _apps(
                _constant("NatFold"), initial.type, self.wrap("lam", [ordinal, state], step_body), initial.term, count
            )
            loop_env, final_status = self._unpack_guard_state(names, extended, _Binding(folded, initial.type))
            span_u8 = _app(_constant("Span"), _U8)
            for name in changed:
                if self.whnf(extended[name].type) == span_u8 and all(
                    self.convertible(
                        _apps(_constant(f"Span_{ftag}"), _U8, branch_env[name].term),
                        _apps(_constant(f"Span_{ftag}"), _U8, sym_env[name].term),
                    )
                    for branch_env in (then_env, cont_env)
                    for ftag in ("Base", "Length", "Tag", "PermRead", "PermWrite")
                ):
                    restored_span = _apps(_constant("Span_ReplaceStore"), _U8, extended[name].term, loop_env[name].term)
                    loop_env[name] = _Binding(restored_span, extended[name].type)
        finally:
            self.in_loop_depth -= 1
            self.mutable_locals = saved_mutable
        post_env = dict(loop_env)
        post_env[var_name] = _Binding(end_term, elem_type)
        post_assumed = self._assume_loop_invariants(contracts, post_env)
        saved_post_facts = len(self.active_facts)
        self.active_facts.extend(post_assumed)
        try:
            fallthrough = self.block(
                {"kind": "block", "span": statement["span"], "statements": rest_statements},
                post_env,
                ret_type,
                facts=facts,
            )
            fallthrough_refs = dict(self.final_ref_bindings)
        finally:
            del self.active_facts[saved_post_facts:]
        combined_term = self._sum_match_result(
            final_status.term, status_type, ret_type, lambda _u: fallthrough.term, lambda r: r
        )
        merged_refs = dict(loop_env)
        for rk in set(loop_env) & set(fallthrough_refs):
            lb = loop_env[rk]
            fb = fallthrough_refs[rk]
            if lb.term != fb.term:
                merged_refs[rk] = _Binding(
                    self._sum_match_result(
                        final_status.term,
                        status_type,
                        lb.type,
                        lambda _u, f_term=fb.term: f_term,
                        lambda _r, l_term=lb.term: l_term,
                    ),
                    lb.type,
                )
            else:
                merged_refs[rk] = fb
        self.final_ref_bindings = merged_refs
        return _Binding(combined_term, ret_type)

    def _elaborate_foreach_statement(
        self: _Elaborator,
        statement: Node,
        extended: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> dict[str, _Binding]:
        self.site = statement
        start_term, end_term, elem_type, elem_spec, var_name, contracts, body_node = self._parse_foreach_range(
            statement, extended
        )
        start_w = self.whnf(start_term)
        end_w = self.whnf(end_term)
        saved_mutable = set(self.mutable_locals)
        self.mutable_locals.discard(var_name)
        self.in_loop_depth += 1
        try:
            # Check the loop invariants with the iteration variable at the lower bound.
            entry_env = dict(extended)
            entry_env[var_name] = _Binding(start_term, elem_type)
            self._check_loop_invariants(contracts, entry_env, statement, "entry")
            self._eval_loop_decreases(contracts, entry_env)
            range_loop(self, statement, contracts, extended, start_term, end_term, elem_spec)
            if (
                start_w.kind in {"nat", "int"}
                and end_w.kind in {"nat", "int"}
                and cast("int", end_w.value) - cast("int", start_w.value) <= 64
            ):
                s_val = cast("int", start_w.value)
                e_val = cast("int", end_w.value)
                cur_env = dict(extended)
                broke = False
                for i_val in range(s_val, e_val):
                    i_term = (
                        _int_term(elem_spec, i_val)
                        if elem_spec is not None
                        else _term("nat", value=i_val)
                    )
                    next_term = (
                        _int_term(elem_spec, i_val + 1)
                        if elem_spec is not None
                        else _term("nat", value=i_val + 1)
                    )
                    iter_env = dict(cur_env)
                    iter_env[var_name] = _Binding(i_term, elem_type)
                    before_m = self._eval_loop_decreases(contracts, iter_env)
                    self.mutable_locals.discard(var_name)
                    after_iter, ctrl = self._elaborate_non_returning_block(body_node, iter_env, facts)
                    for k in list(cur_env):
                        if k != var_name and k in after_iter and k in self.mutable_locals:
                            cur_env[k] = after_iter[k]
                    if ctrl == "break":
                        check_env = dict(cur_env)
                        check_env[var_name] = _Binding(i_term, elem_type)
                        self._check_loop_invariants(contracts, check_env, statement, "break")
                        broke = True
                        break
                    check_env = dict(cur_env)
                    check_env[var_name] = _Binding(next_term, elem_type)
                    established = self._check_loop_invariants(contracts, check_env, statement, "step")
                    self._check_loop_decreases(before_m, check_env, "step", established)
                if not broke:
                    end_env = dict(cur_env)
                    end_env[var_name] = _Binding(end_term, elem_type)
                    proved = self._check_loop_invariants(contracts, end_env, statement, "exit")
                    self.active_facts.extend(proved)
                return cur_env

            # Symbolic range induction
            saved_uninit = set(self.uninitialized_out_params)
            sym_env = dict(extended)
            for mname, local in extended.items():
                if mname in self.mutable_locals and mname != var_name:
                    m_ty = local.type
                    sym_env[mname] = _Binding(self.fresh(m_ty), m_ty)
            i_var = self.fresh(elem_type)
            sym_env[var_name] = _Binding(i_var, elem_type)
            ge_op = f"int_ge_{elem_spec.name}" if elem_spec is not None else ">="
            lt_op = f"int_lt_{elem_spec.name}" if elem_spec is not None else "<"
            add_op = f"int_add_{elem_spec.name}" if elem_spec is not None else "+"
            one_term = _int_term(elem_spec, 1) if elem_spec is not None else _term("nat", value=1)
            next_i = _apps(_constant(add_op), i_var, one_term)
            saved_facts_len = len(self.active_facts)
            self.active_facts.append(_apps(_constant(ge_op), i_var, start_term))
            self.active_facts.append(_apps(_constant(lt_op), i_var, end_term))
            assumed = self._assume_loop_invariants(contracts, sym_env)
            self.active_facts.extend(assumed)
            try:
                before_sym_m = self._eval_loop_decreases(contracts, sym_env)
                after_sym, _ = self._elaborate_non_returning_block(body_node, sym_env, facts)
                step_env = dict(sym_env)
                for k in list(sym_env):
                    if k != var_name and k in after_sym and k in self.mutable_locals:
                        step_env[k] = after_sym[k]
                step_env[var_name] = _Binding(next_i, elem_type)
                established = self._check_loop_invariants(contracts, step_env, statement, "inductive step")
                self._check_loop_decreases(before_sym_m, step_env, "inductive step", established)
            finally:
                self.uninitialized_out_params = saved_uninit
                del self.active_facts[saved_facts_len:]
            if self._contains_break_statement(body_node):
                raise self.fail("unsupported", "symbolic range break needs a represented early-exit state", statement)
            if elem_spec is not None and elem_spec.signed:
                raise self.fail("unsupported", "symbolic signed ranges need a signed distance representation", statement)
            changed = [name for name in extended if name in self.mutable_locals and name != var_name
                       and sym_env[name].term != step_env[name].term]
            post_env = dict(extended)
            zero = _int_term(elem_spec, 0) if elem_spec else _term("nat", value=0)
            if len(changed) == 1 and self.whnf(start_term) == zero:
                name = changed[0]
                before = sym_env[name].term
                step = self.whnf(step_env[name].term)
                head, args = self.spine(step)
                if self.whnf(post_env[name].term) == zero and step == self.whnf(_apps(_constant(add_op), before, one_term)):
                    post_env[name] = _Binding(end_term, elem_type)
                    changed.clear()
                elif (elem_type == _USIZE and head == _constant("Span_Write") and len(args) == 4
                      and args[1] == before and args[2] == i_var
                      and not self.free(args[3]).intersection(self.free(i_var) | self.free(before))):
                    value = self._at_loop_entry(args[3], sym_env, extended)
                    filled = _apps(_constant("Span_Fill"), _U8, extended[name].term, zero, end_term, value)
                    post_env[name] = _Binding(filled, extended[name].type)
                    changed.clear()
            if changed:
                ordinal = self.fresh(_NAT)
                start_nat = self._loop_nat(start_term, elem_spec)
                count = _apps(_constant("-"), self._loop_nat(end_term, elem_spec), start_nat)
                index = _apps(_constant("+"), start_nat, ordinal)
                if elem_spec is not None:
                    index = _app(_constant("nat_to_usize"), index)
                    if elem_type != _USIZE:
                        index = _app(_constant(f"int_from_usize_{elem_spec.name}"), index)
                for name in changed:
                    step_env[name] = _Binding(self.substitute(step_env[name].term, cast("int", i_var.value), index),
                                              step_env[name].type)
                post_env = self._fold_loop(extended, sym_env, step_env, changed, count, ordinal)
            post_env_with_idx = dict(post_env)
            post_env_with_idx[var_name] = _Binding(end_term, elem_type)
            post_assumed = self._assume_loop_invariants(contracts, post_env_with_idx)
            self.active_facts.extend(post_assumed)
            return post_env
        finally:
            self.in_loop_depth -= 1
            self.mutable_locals = saved_mutable

    @staticmethod
    def _loop_nat(value: _Term, spec: _IntSpec | None) -> _Term:
        return value if spec is None else _app(_constant(f"int_to_nat_{spec.name}"), value)

    def _at_loop_entry(
        self: _Elaborator, term: _Term, symbolic: dict[str, _Binding], entry: dict[str, _Binding],
    ) -> _Term:
        for name, original in entry.items():
            variable = symbolic[name].term
            if variable.kind == "var" and variable != original.term:
                term = self.substitute(term, cast("int", variable.value), original.term)
        return term

    def _fold_loop(
        self: _Elaborator, entry: dict[str, _Binding], symbolic: dict[str, _Binding],
        after: dict[str, _Binding], changed: list[str], count: _Term, ordinal: _Term,
        condition: _Term | None = None,
        *,
        stop_after: _Term | None = None,
    ) -> dict[str, _Binding]:
        names = tuple(changed)
        status = _Binding(_term("unit"), _UNIT) if stop_after is None else _Binding(_term("bool", value=0), _BOOL)
        initial = self._pack_guard_state(names, entry, status)
        state = self.fresh(initial.type)
        current, stopped = self._unpack_guard_state(names, entry, _Binding(state, initial.type))
        step_status = status if stop_after is None else _Binding(stop_after, _BOOL)
        step = self._pack_guard_state(names, after, step_status).term
        if condition is not None:
            step = _term("if", initial.type, condition, step, state)
        if stop_after is not None:
            # Write back the element on its breaking step before freezing the loop state.
            step = _term("if", initial.type, stopped.term, state, step)
        step = self._at_loop_entry(step, symbolic, current)
        function = self.wrap("lam", [ordinal, state], step)
        folded = _apps(_constant("NatFold"), initial.type, function, initial.term, count)
        result, _ = self._unpack_guard_state(names, entry, _Binding(folded, initial.type))
        return result

    def _symbolic_span_aliases(self: _Elaborator, owner: str, environment: dict[str, _Binding]) -> set[str]:
        root = self._root_span(environment[owner].term)
        backing_variables = self.free(root)
        return {
            name for name, binding in environment.items()
            if name != owner and self._static_scalar_kind(self.whnf(binding.type)) is None
            and (self._root_span(binding.term) == root or self.free(binding.term) & backing_variables)
        }

    def _collection_iteration(
        self: _Elaborator, statement: Node, extended: dict[str, _Binding],
    ) -> _CollectionIteration:
        self.site = statement
        mode = cast("str", statement["mode"])
        var_name = self.name(statement["name"])
        position = self.name(statement["index"]) if "index" in statement else None
        if position is not None and (position in extended or position in {var_name, "_"}):
            raise self.fail("name", f"duplicate or invalid collection index '{position}'", cast("Node", statement["index"]))
        if var_name in extended:
            raise self.fail("name", f"duplicate collection element '{var_name}'", cast("Node", statement["name"]))
        coll_node = self._unwrap_group(self.node(statement["collection"]))
        if coll_node["kind"] == "range":
            raise self.fail("type", "an index binder requires collection iteration", coll_node)
        coll_name = self.name(coll_node["name"]) if coll_node["kind"] == "name" else None
        if coll_name is not None and coll_name in self.frozen_collections:
            raise self.fail("type", f"collection '{coll_name}' is already being iterated", coll_node)
        coll_b = self.expression(coll_node, extended)
        self._consume_call_updates(extended, coll_node)
        if mode == "ref":
            if coll_name is None or coll_name not in self.mutable_locals:
                raise self.fail(
                    "type",
                    "foreach 'ref' element iteration requires a mutable 'var' or 'ref' collection variable",
                    coll_node,
                )
            if self._is_readonly_span(coll_b.term):
                raise self.fail(
                    "type",
                    f"cannot iterate with 'ref' over read-only 'in' parameter '{coll_name}'",
                    coll_node,
                )
        kind_tag, elem_type, c_args = self._collection_kind_and_elem(coll_b.type, coll_node)
        if mode == "value" and self._is_non_copyable_type(elem_type):
            raise self.fail("type", "value iteration requires a copyable element type", statement)
        if kind_tag == "span":
            self._check_span_can_read(coll_b.term, extended, coll_node)
            self._check_span_view_use(coll_b.term, extended, coll_node, use="read")
            if mode == "ref":
                self._check_span_can_write(coll_b.term, extended, coll_node)
            len_t = self.whnf(_apps(_constant("Span_Length"), _U8, coll_b.term))
        elif kind_tag == "slots":
            slots_cap = c_args[1]
            can_r = _apps(_constant("Slots_CanRead"), elem_type, slots_cap, coll_b.term)
            if not self._prove_bool_precondition(can_r, extended):
                raise self.fail("type", "cannot prove Slots.CanRead for collection iteration", coll_node)
            if mode == "ref":
                can_w = _apps(_constant("Slots_CanWrite"), elem_type, slots_cap, coll_b.term)
                if not self._prove_bool_precondition(can_w, extended):
                    raise self.fail("type", "cannot prove Slots.CanWrite for 'ref' collection iteration", coll_node)
            len_t = self.whnf(_apps(_constant("Slots_LiveCount"), elem_type, slots_cap, coll_b.term))
        elif kind_tag == "vec":
            len_t = self.whnf(c_args[1])
        else:
            if mode == "ref":
                raise self.fail(
                    "type", "pure sequence 'Seq<T>' does not support mutable 'ref' element iteration", statement
                )
            len_t = self.whnf(_apps(_constant("Seq_Count"), elem_type, coll_b.term))
        if statement["type"] is not None:
            ann_type = self.type(self.node(statement["type"]), extended)
            self.unify(elem_type, ann_type)
        if mode == "ref" and coll_name is not None:
            if coll_name in self.local_borrows or coll_name in self.slice_views:
                raise self.fail("unsupported", "lending iteration requires a direct collection owner", coll_node)
            aliases = self._symbolic_span_aliases(coll_name, extended) if kind_tag == "span" else set()
            suspended = aliases | {coll_name}
            checked_sources: set[str] = set()
            for use in _walk(self.node(statement["body"])):
                if use["kind"] != "name":
                    continue
                name = self.name(use["name"])
                if name in suspended:
                    owner = "Span owner" if kind_tag == "span" else "collection"
                    raise self.fail("type", f"cannot access suspended {owner} '{coll_name}' during element iteration", use)
                if kind_tag == "span" and name in extended and name not in checked_sources:
                    source = extended[name]
                    if self.whnf(source.type) == _app(_constant("Span"), _U8):
                        self._check_span_disjoint(coll_b.term, source.term, extended, use, operation="foreach")
                    checked_sources.add(name)
            if aliases:
                names = ", ".join(sorted(aliases))
                raise self.fail("type", f"cannot establish exclusive iteration of '{coll_name}' with retained "
                                f"Span views or aliases ({names})", statement)
        return _CollectionIteration(kind_tag, coll_name, coll_b, elem_type, c_args, len_t, position)

    def _iteration_element(
        self: _Elaborator, iteration: _CollectionIteration, collection: _Term, index: _Term,
    ) -> _Term:
        elem = iteration.element_type
        if iteration.kind == "span":
            return _apps(_constant("Span_Read"), _U8, collection, index)
        if iteration.kind == "slots":
            model = _apps(_constant("Slots_Model"), *iteration.arguments, collection)
            default = self._sequence_lookup_default(elem, model)
            return _apps(_constant("Slots_Read"), *iteration.arguments, default, collection, index)
        model = (self.whnf(_apps(_constant("Vec_Model"), *iteration.arguments, collection))
                 if iteration.kind == "vec" else collection)
        return _apps(_constant("Seq_At"), elem, self._sequence_lookup_default(elem, model), model, index)

    def _elaborate_foreach_collection_statement(
        self: _Elaborator,
        statement: Node,
        extended: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> dict[str, _Binding]:
        mode = cast("str", statement["mode"])
        var_name = self.name(statement["name"])
        coll_node = self._unwrap_group(self.node(statement["collection"]))
        if coll_node["kind"] == "range" and "index" not in statement:
            if mode != "value":
                raise self.fail("type", "range iteration only supports 'let' value elements", statement)
            return self._elaborate_foreach_statement(
                {**statement, "kind": "foreach", "range": coll_node}, extended, facts,
            )
        iteration = self._collection_iteration(statement, extended)
        kind_tag, coll_name, coll_b = iteration.kind, iteration.owner, iteration.collection
        elem_type, c_args = iteration.element_type, iteration.arguments
        concrete_len = cast("int", iteration.length.value) if iteration.length.kind in {"nat", "int"} else None
        contracts = self.nodes(statement["contracts"])
        body_node = self.node(statement["body"], "block")
        saved_mutable = set(self.mutable_locals)
        saved_readonly = set(self.readonly_span_vars)
        if coll_name is not None:
            self.frozen_collections.add(coll_name)
        self.in_loop_depth += 1
        try:
            entry = iteration.at(extended, iteration.literal(0))
            self._check_loop_invariants(contracts, entry, statement, "entry")
            self._eval_loop_decreases(contracts, entry)
            cur_env = dict(extended)
            if concrete_len is not None and 0 < concrete_len <= 64:
                cur_coll_term = coll_b.term
                for idx in range(concrete_len):
                    idx_term = iteration.literal(idx)
                    elem_term = self.whnf(self._iteration_element(iteration, cur_coll_term, idx_term))
                    iter_env = iteration.at(dict(cur_env), idx_term)
                    iter_env[var_name] = _Binding(elem_term, elem_type)
                    if mode == "ref":
                        self.mutable_locals.add(var_name)
                    else:
                        self.mutable_locals.discard(var_name)
                    before_m = self._eval_loop_decreases(contracts, iter_env)
                    after_iter, ctrl = self._elaborate_non_returning_block(body_node, iter_env, facts)
                    for k in list(cur_env):
                        if k != var_name and k in after_iter and k in self.mutable_locals:
                            cur_env[k] = after_iter[k]
                    if mode == "ref" and coll_name is not None:
                        cur_coll_term = self._update_collection_element(
                            cur_env[coll_name], idx_term, after_iter[var_name].term, statement,
                        )
                        cur_env[coll_name] = _Binding(cur_coll_term, coll_b.type)
                        self._note_runtime_write(coll_node)
                    if ctrl == "break":
                        self._check_loop_invariants(contracts, iteration.at(cur_env, idx_term), statement, "break")
                        break
                    check_env = iteration.at(cur_env, iteration.literal(idx + 1))
                    established = self._check_loop_invariants(contracts, check_env, statement, "step")
                    self._check_loop_decreases(before_m, check_env, "step", established)
                return cur_env

            # Symbolic collection iteration
            saved_uninit = set(self.uninitialized_out_params)
            sym_env = dict(extended)
            for mname, local in extended.items():
                if mname in self.mutable_locals and mname not in {var_name, coll_name}:
                    m_ty = local.type
                    sym_env[mname] = _Binding(self.fresh(m_ty), m_ty)
            owner = coll_name if mode == "ref" else None
            ordinal = self.fresh(_NAT)
            index = iteration.index(ordinal)
            sym_env = iteration.at(sym_env, index)
            if owner is not None:
                sym_env[owner] = _Binding(self.fresh(coll_b.type), coll_b.type)
            source = sym_env[owner].term if owner is not None else coll_b.term
            scalar = self._static_scalar_kind(self.whnf(elem_type)) is not None
            elem_var = self._iteration_element(iteration, source, index) if scalar else self.fresh(elem_type)
            if mode == "ref":
                self.mutable_locals.add(var_name)
            else:
                self.mutable_locals.discard(var_name)
                if mode == "in" and not scalar:
                    self.readonly_span_vars.add(cast("int", elem_var.value))
            sym_env[var_name] = _Binding(elem_var, elem_type)
            saved_facts_len = len(self.active_facts)
            if iteration.position is not None:
                self.active_facts.append(iteration.bound(index))
            if owner is not None and kind_tag == "span":
                current = sym_env[owner].term
                length = _apps(_constant("Span_Length"), _U8, current)
                entry_length = _apps(_constant("Span_Length"), _U8, coll_b.term)
                self.active_facts.extend((
                    _apps(_constant("Span_CanRead"), _U8, current),
                    _apps(_constant("Span_CanWrite"), _U8, current),
                    _apps(_constant("int_eq_usize"), length, entry_length),
                ))
            if kind_tag == "span":
                coll_model = self.whnf(_apps(_constant("Span_Model"), _U8, coll_b.term))
            elif kind_tag == "slots":
                coll_model = self.whnf(_apps(_constant("Slots_Model"), elem_type, c_args[1], coll_b.term))
            elif kind_tag == "vec":
                coll_model = self.whnf(_apps(_constant("Vec_Model"), elem_type, c_args[1], coll_b.term))
            else:
                coll_model = self.whnf(coll_b.term)
            for f_term in self._expand_bool_facts([*self.active_facts, *self._fact_bool_terms(facts, extended)]):
                f_head, f_args = self.spine(f_term)
                if f_head == _constant("Seq_All") and len(f_args) == 3 and self.convertible(f_args[1], coll_model):
                    self.active_facts.append(self.whnf(_app(f_args[2], elem_var)))
            assumed = self._assume_loop_invariants(contracts, sym_env)
            self.active_facts.extend(assumed)
            prior_element_write = owner is not None and var_name in self.runtime_writes
            if owner is not None:
                self.runtime_writes.discard(var_name)
            lending_exit = _LendingExit()
            stop_after = None
            try:
                before_sym_m = self._eval_loop_decreases(contracts, sym_env)
                after_sym, control = self._elaborate_non_returning_block(
                    body_node, sym_env, facts, lending_exit=lending_exit,
                )
                stop_after = _term("bool", value=1) if control == "break" else lending_exit.stop
                writes_element = after_sym[var_name].term != elem_var or var_name in self.runtime_writes
                step_env = dict(sym_env)
                for k in list(sym_env):
                    if k != var_name and k in after_sym and k in self.mutable_locals:
                        step_env[k] = after_sym[k]
                if owner is not None and writes_element:
                    current = sym_env[owner]
                    if step_env[owner] != current:
                        raise self.fail("type", f"cannot mutate suspended owner '{owner}' during element iteration",
                                        statement)
                    step_env[owner] = _Binding(
                        self._update_collection_element(current, index, after_sym[var_name].term, statement), current.type,
                    )
                    self._note_runtime_write(coll_node)
                if stop_after is not None:
                    self.active_facts.append(stop_after)
                    try:
                        self._check_loop_invariants(contracts, step_env, statement, "break")
                    finally:
                        self.active_facts.pop()
                if stop_after != _term("bool", value=1):
                    if stop_after is not None:
                        self.active_facts.append(self._negate_bool_term(stop_after))
                    check_env = iteration.at(step_env, iteration.step(index))
                    established = self._check_loop_invariants(contracts, check_env, statement, "inductive step")
                    self._check_loop_decreases(before_sym_m, check_env, "inductive step", established)
            finally:
                if owner is not None:
                    self.runtime_writes.discard(var_name)
                if prior_element_write:
                    self.runtime_writes.add(var_name)
                self.uninitialized_out_params = saved_uninit
                del self.active_facts[saved_facts_len:]
            if stop_after is None and self._contains_break_statement(body_node):
                raise self.fail("unsupported", "symbolic collection break needs a represented early-exit state", statement)
            changed = [name for name in extended if name in self.mutable_locals and name != var_name
                       and sym_env[name].term != step_env[name].term]
            if changed and concrete_len != 0:
                if not scalar:
                    element = self._iteration_element(iteration, source, index)
                    variable = cast("int", elem_var.value)
                    for name in changed:
                        binding = step_env[name]
                        step_env[name] = _Binding(self.substitute(binding.term, variable, element), binding.type)
                    if stop_after is not None:
                        stop_after = self.substitute(stop_after, variable, element)
                cur_env = self._fold_loop(extended, sym_env, step_env, changed, iteration.count(), ordinal, stop_after=stop_after)
                if kind_tag == "span" and owner is not None and owner in changed:
                    restored = _apps(_constant("Span_ReplaceStore"), _U8, coll_b.term, cur_env[owner].term)
                    cur_env[owner] = _Binding(restored, coll_b.type)
                if kind_tag == "slots" and owner is not None and owner in changed:
                    cur_env[owner] = _Binding(iteration.restore_slots(cur_env[owner].term), coll_b.type)
            if iteration.position is not None and stop_after is not None:
                # A break establishes the invariant at its own index, which may precede exhaustion.
                return cur_env
            post_assumed = self._assume_loop_invariants(contracts, iteration.at(cur_env, iteration.length))
            self.active_facts.extend(post_assumed)
            return cur_env
        finally:
            self.in_loop_depth -= 1
            if coll_name is not None:
                self.frozen_collections.discard(coll_name)
            self.mutable_locals = saved_mutable
            self.readonly_span_vars = saved_readonly

    def _loop_preserves_span(self: _Elaborator, entry: _Term, after: _Term) -> bool:
        # A helper can update the store on just one branch. Require
        # preservation on every path, even one the guard might exclude.
        pending = [after]
        seen: set[_Term] = set()
        while pending:
            value = self.whnf(pending.pop())
            if value in seen:
                continue
            seen.add(value)
            if value.kind == "if":
                pending.extend(value.args[2:])
            elif not self._same_span_descriptor(entry, value):
                # An unconditional store may follow a conditional one.
                head, args = self.spine(value)
                if head != _constant("Span_Write") or len(args) != 4 or not self._same_span_descriptor(args[1], value):
                    return False
                pending.append(args[1])
        return True

    def _elaborate_while_statement(
        self: _Elaborator,
        statement: Node,
        extended: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> dict[str, _Binding]:
        self.site = statement
        contracts = self.nodes(statement["contracts"])
        cond_node = self.node(statement["condition"])
        body_node = self.node(statement["body"], "block")
        for contract in contracts:
            self.node(contract, "contract")
            if contract["role"] not in {"invariant", "decreases"}:
                raise self.fail("unsupported", f"loop contract '{contract['role']}' is not supported", contract)
        if not any(c["role"] == "decreases" for c in contracts):
            raise self.fail(
                "type",
                "while loop requires at least one 'decreases' termination contract",
                statement,
            )
        saved_mutable = set(self.mutable_locals)
        self.in_loop_depth += 1
        try:
            self._check_loop_invariants(contracts, extended, statement, "entry")
            self._eval_loop_decreases(contracts, extended)
            cur_env = dict(extended)
            unrolled_concretely = False
            concrete_steps = 0
            for _ in range(64):
                cond_t = self.check(cond_node, _BOOL, cur_env)
                if not concrete_steps:
                    while_entry(self, statement, cond_t, cur_env)
                cond_w = self.whnf(cond_t)
                if cond_w.kind != "bool":
                    break
                if cond_w.value == 0:
                    unrolled_concretely = True
                    break
                concrete_steps += 1
                before_m = self._eval_loop_decreases(contracts, cur_env)
                after_iter, ctrl = self._elaborate_non_returning_block(body_node, dict(cur_env), facts)
                next_env = dict(cur_env)
                for k in list(cur_env):
                    if k in after_iter and k in self.mutable_locals:
                        next_env[k] = after_iter[k]
                if ctrl == "break":
                    self._check_loop_invariants(contracts, next_env, statement, "break")
                    return next_env
                established = self._check_loop_invariants(contracts, next_env, statement, "step")
                self._check_loop_decreases(before_m, next_env, "step", established)
                cur_env = next_env
            else:
                cond_t = self.check(cond_node, _BOOL, cur_env)
                if self.whnf(cond_t) == _term("bool", value=0):
                    unrolled_concretely = True
            if unrolled_concretely and concrete_steps > 0:
                proved = self._check_loop_invariants(contracts, cur_env, statement, "exit")
                self.active_facts.extend(proved)
                return cur_env

            # Check the symbolic induction step even for a concrete zero-trip loop.
            saved_uninit = set(self.uninitialized_out_params)
            sym_env = dict(extended)
            # Fresh identifiers appear in the emitted proof. Allocate them in binding order.
            for mname, local in extended.items():
                if mname in self.mutable_locals:
                    m_ty = local.type
                    sym_env[mname] = _Binding(self.fresh(m_ty), m_ty)
            sym_cond = self.check(cond_node, _BOOL, sym_env)
            saved_facts_len = len(self.active_facts)
            # The loop may exit before reaching the body. Its guard is
            # unavailable when checking formation of the head invariants.
            assumed = self._assume_loop_invariants(contracts, sym_env)
            self.active_facts.append(sym_cond)
            self.active_facts.extend(assumed)
            try:
                before_sym_m = self._eval_loop_decreases(contracts, sym_env)
                after_sym, sym_ctrl = self._elaborate_non_returning_block(body_node, sym_env, facts)
                step_env = dict(sym_env)
                for k in list(sym_env):
                    if k in after_sym and k in self.mutable_locals:
                        step_env[k] = after_sym[k]
                changed = [name for name in extended if name in self.mutable_locals
                           and sym_env[name].term != step_env[name].term]
                search = (search_step(self, extended, sym_env, step_env, changed, sym_cond, before_sym_m[0][1])
                          if len(before_sym_m) == 1 else None)
                if sym_ctrl != "break":
                    established = self._check_loop_invariants(contracts, step_env, statement, "inductive step", search)
                    if search is None:
                        self._check_loop_decreases(before_sym_m, step_env, "inductive step", established)
                    else:
                        # The search lemma proves strict descent on both branches. Form the
                        # new distance with the ordinary ordered-clause checks as well.
                        with self._clause_facts(established):
                            self._eval_loop_decreases(contracts, step_env)
            finally:
                self.uninitialized_out_params = saved_uninit
                del self.active_facts[saved_facts_len:]
            if unrolled_concretely:
                return cur_env
            if self._contains_break_statement(body_node):
                raise self.fail("unsupported", "symbolic while break needs a represented early-exit state", statement)
            post_env = dict(extended)
            if len(changed) == 1:
                name = changed[0]
                initial = extended[name]
                spec = self._int_spec(initial.type)
                before = sym_env[name].term
                lt = _constant(f"int_lt_{spec.name}" if spec else "<")
                add = _constant(f"int_add_{spec.name}" if spec else "+")
                zero = _int_term(spec, 0) if spec else _term("nat", value=0)
                one = _int_term(spec, 1) if spec else _term("nat", value=1)
                head, args = self.spine(self.resolve(sym_cond))
                if (head == lt and len(args) == 2 and args[0] == before and (spec is None or not spec.signed)
                    and cast("int", before.value) not in self.free(args[1]) and self.whnf(initial.term) == zero
                    and self.whnf(step_env[name].term) == self.whnf(_apps(add, before, one))):
                    post_env[name] = _Binding(self._at_loop_entry(args[1], sym_env, extended), initial.type)
                    changed.clear()
            if changed:
                measures = self._eval_loop_decreases(contracts, extended)
                if len(measures) != 1:
                    raise self.fail("unsupported", "symbolic while execution needs a single natural-valued bound", statement)
                _, measure, spec = measures[0]
                post_env = self._fold_loop(extended, sym_env, step_env, changed, self._loop_nat(measure, spec),
                                           self.fresh(_NAT), sym_cond)
                # As for [returning loops](elaborate_borrows.py#_same_span_descriptor),
                # keep the entry descriptor only when one arbitrary iteration
                # preserves all its fields. The fold supplies the updated store.
                for name in changed:
                    if (name in self.entry_env and self.entry_env[name].term.value in self.ref_parameters
                            and sym_env[name].type == _app(_constant("Span"), _U8)
                            and self._loop_preserves_span(sym_env[name].term, step_env[name].term)):
                        store = _apps(_constant("Span_ReplaceStore"), _U8, extended[name].term, post_env[name].term)
                        post_env[name] = _Binding(store, extended[name].type)
                if search is not None:
                    self.search_folds[post_env[changed[0]].term] = search
            post_assumed = self._assume_loop_invariants(contracts, post_env)
            self.active_facts.extend(post_assumed)
            post_cond = self.check(cond_node, _BOOL, post_env)
            self.active_facts.append(self._negate_bool_term(post_cond))
            return post_env
        finally:
            self.in_loop_depth -= 1
            self.mutable_locals = saved_mutable

    def _contains_break_statement(self: _Elaborator, node: Node) -> bool:
        kind = node.get("kind")
        if kind == "break":
            return True
        if kind in {"while", "foreach", "foreach_collection"}:
            return False
        if kind == "block":
            return any(self._contains_break_statement(st) for st in self.nodes(node["statements"]))
        if kind == "if":
            then_b = self._contains_break_statement(self.node(node["then"]))
            else_b = self._contains_break_statement(self.node(node["else"])) if node.get("else") is not None else False
            return then_b or else_b
        if kind in {"let_else", "var_else"}:
            return self._contains_break_statement(self.node(node["else"]))
        if kind == "open_invariant":
            return self._contains_break_statement(self.node(node["body"]))
        return False
