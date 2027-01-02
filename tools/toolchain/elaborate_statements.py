# SPDX-License-Identifier: Apache-2.0
"""Check returning and fallthrough blocks, statement order and inline proof scopes."""

from collections.abc import Generator
from contextlib import contextmanager
from dataclasses import replace
from typing import TYPE_CHECKING, cast

from toolchain.ast import HoldFastError
from toolchain.elaborate_existentials import ExistentialScope
from toolchain.elaborate_flow_lints import branch as lint_branch
from toolchain.elaborate_flow_lints import observe
from toolchain.elaborate_loops import _LendingExit
from toolchain.elaborate_types import (
    _BOOL,
    _U8,
    _UNIT,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _IndexedBorrowPeer,
    _IndexedLocalBorrow,
    _Term,
    _term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _StatementsMixin:
    @contextmanager
    def _inline_proof_scope(self: _Elaborator) -> Generator[None]:
        if not self.in_executable_function or self.in_inline_proof:
            yield
            return
        # Proofs see current values and permissions. Export only stated facts, even with reused binder names.
        mutable, borrows, views = self.mutable_locals, self.local_borrows, self.slice_views
        own_updates = self.slice_view_own_updates
        indexed_borrows, peers = self.indexed_local_borrows, self.indexed_borrow_peers
        restored, uninitialized = self.restored_view_terms, self.uninitialized_out_params
        verdicts, updates, active = self.result_bindings, self.last_call_updates, self.active_facts
        exit_env, exit_facts, theorem_facts = self.final_ref_bindings, self.final_return_facts, self.final_theorem_facts
        self.mutable_locals, self.local_borrows, self.slice_views = mutable.copy(), borrows.copy(), views.copy()
        self.slice_view_own_updates = {k: set(v) for k, v in own_updates.items()}
        self.indexed_local_borrows, self.indexed_borrow_peers = indexed_borrows.copy(), peers.copy()
        self.restored_view_terms, self.uninitialized_out_params = restored.copy(), uninitialized.copy()
        self.result_bindings, self.last_call_updates, self.active_facts = {}, [], active.copy()
        self.final_ref_bindings, self.final_return_facts, self.final_theorem_facts = {}, [], ()
        self.in_inline_proof = True
        try:
            yield
        finally:
            self.in_inline_proof = False
            self.mutable_locals, self.local_borrows, self.slice_views = mutable, borrows, views
            self.slice_view_own_updates = own_updates
            self.indexed_local_borrows, self.indexed_borrow_peers = indexed_borrows, peers
            self.restored_view_terms, self.uninitialized_out_params = restored, uninitialized
            self.result_bindings, self.last_call_updates, self.active_facts = verdicts, updates, active
            self.final_ref_bindings, self.final_return_facts, self.final_theorem_facts = exit_env, exit_facts, theorem_facts

    def _statement_proof_facts(
        self: _Elaborator, statement: Node, environment: dict[str, _Binding], facts: tuple[_Binding, ...],
    ) -> list[_Binding]:
        with self._inline_proof_scope():
            environment = dict(environment)
            if statement["kind"] in {"assert", "calc"}:
                return [self._elaborate_assert(statement, environment, facts)]
            body = self.node(statement["body"], "block")
            return self._elaborate_proof_statement(body, environment, facts)

    def _fallible_out_hint(self: _Elaborator, result_type: _Term) -> str:
        if self._is_propagatable_union(result_type):
            return ". For a fallible constructor, return the completed value in the success case"
        return ""

    def _check_out_on_return(self: _Elaborator, result_type: _Term, site: Node) -> None:
        if self.uninitialized_out_params:
            names = ", ".join(sorted(self.uninitialized_out_params))
            raise self.fail(
                "type",
                f"cannot return before 'out' parameter '{names}' is initialized"
                + self._fallible_out_hint(result_type),
                site,
            )

    def _elaborate_expression_statement(
        self: _Elaborator, statement: Node, extended: dict[str, _Binding]
    ) -> dict[str, _Binding]:
        self.site = statement
        expr_node = self._unwrap_group(self.node(statement["value"]))
        updated = dict(extended)
        if expr_node["kind"] == "call":
            callee = self._unwrap_group(self.node(expr_node["callee"]))
            call_args = self.nodes(expr_node["arguments"])
            outputs = [target for arg in call_args if (target := self.node(arg["value"]))["kind"] == "out_variable"]
            if outputs:
                result = self.expression(expr_node, updated, standalone_call=True)
                if self.whnf(result.type) != _UNIT:
                    raise self.fail("type", "a standalone inline 'out' local call must return Unit", expr_node)
                self._consume_call_updates(updated, statement)
                paths: set[str] = set()
                for target in outputs:
                    name = self.name(target["name"])
                    if name not in updated:
                        raise self.fail("type", "inline 'out' local requires an 'out' parameter", target)
                    if self.in_executable_function:
                        paths.update(self._result_paths(name, updated[name].type))
                if paths:
                    self.result_bindings[id(statement)] = paths
                return updated
            path = self._dotted_member_path(callee)
            if path is None and callee["kind"] == "generic_application":
                path = self._dotted_member_path(self.node(callee["value"]))
            if path in {"TransferType", "Slots.TransferType"} and len(call_args) == 3:
                res_b = self.expression(expr_node, updated)
                prod_ty = self.whnf(res_b.type)
                if prod_ty.kind == "prod":
                    src_ty, dst_ty = prod_ty.args
                    src_b = _Binding(
                        self.whnf(_apps(_constant("Fst"), src_ty, dst_ty, res_b.term)), src_ty
                    )
                    dst_b = _Binding(
                        self.whnf(_apps(_constant("Snd"), src_ty, dst_ty, res_b.term)), dst_ty
                    )
                    self._note_runtime_write(call_args[0])
                    self._note_runtime_write(call_args[1])
                    self._consume_call_updates(updated, statement)
                    self._apply_ref_target_update(call_args[0], src_b, updated, statement)
                    self._apply_ref_target_update(call_args[1], dst_b, updated, statement)
                    return updated
            if path in {"CopyRepresentation", "Slots.CopyRepresentation"} and len(call_args) == 3:
                res_b = self.expression(expr_node, updated)
                self._note_runtime_write(call_args[1])
                self._consume_call_updates(updated, statement)
                if self._apply_ref_target_update(call_args[1], res_b, updated, statement):
                    return updated
            if path == "Slots.Write" and len(call_args) == 3:
                self._note_runtime_write(call_args[0])
                res_b = self.expression(expr_node, updated)
                self._consume_call_updates(updated, statement)
                if self._apply_ref_target_update(call_args[0], res_b, updated, statement):
                    return updated
            if callee["kind"] == "member":
                recv_node = self._unwrap_group(self.node(callee["value"]))
                mname = self.name(callee["name"])
                if mname in {"Write", "Fill", "CopyPrefix", "Restore"}:
                    receiver_type = None
                    if recv_node["kind"] == "name" and self.name(recv_node["name"]) in updated:
                        receiver_type = updated[self.name(recv_node["name"])].type
                    elif recv_node["kind"] == "member":
                        receiver_type = self.expression(recv_node, updated).type
                    is_mutated = False
                    if receiver_type is not None:
                        rhead, rtargs = self.spine(self.whnf(receiver_type))
                        is_mutated = (
                            (rhead == _constant("Span") and len(rtargs) == 1 and self.whnf(rtargs[0]) == _U8)
                            or (mname == "Write" and rhead == _constant("TextBuilder") and len(rtargs) == 1)
                            or (mname == "Write" and rhead == _constant("Slots") and len(rtargs) == 2)
                        )
                    if is_mutated:
                        self._note_runtime_write(recv_node)
                        res_b = self.expression(expr_node, updated)
                        self._consume_call_updates(updated, statement)
                        if self._apply_ref_target_update(recv_node, res_b, updated, statement):
                            return updated
        value = self.expression(expr_node, updated)
        if self.in_executable_function and self._result_paths("", value.type):
            raise self.fail("type", "unexamined Result: match it, propagate it with '?' or return it", expr_node)
        self._consume_call_updates(updated, statement)
        return updated

    @contextmanager
    def _clause_facts(self: _Elaborator, earlier: list[_Term]) -> Generator[None]:
        """Use prior clauses to form a later predicate, then restore the proof context."""
        start = len(self.active_facts)
        self.active_facts.extend(earlier)
        try:
            yield
        finally:
            del self.active_facts[start:]

    def _elaborate_non_returning_block(
        self: _Elaborator,
        block_node: Node,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        *,
        lending_exit: _LendingExit | None = None,
    ) -> tuple[dict[str, _Binding], str | None]:
        after, control = self._non_returning_statements(block_node, environment, facts, lending_exit=lending_exit)
        return self._leave_statement_scope(environment.keys(), after), control

    def _non_returning_statements(
        self: _Elaborator,
        block_node: Node,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        *,
        lending_exit: _LendingExit | None = None,
    ) -> tuple[dict[str, _Binding], str | None]:
        self.node(block_node, "block")
        statements = self.nodes(block_node["statements"])
        extended = dict(environment)
        statement_facts: list[_Binding] = []
        saved_active_len = len(self.active_facts)
        try:
            for index, statement in enumerate(statements):
                self.site = statement
                kind = cast("str", statement["kind"])
                if kind in {"let", "typed_local", "let_pattern", "constant_local", "var", "var_pattern"}:
                    extended = self._local_with_facts(
                        statement, extended, statement_facts, record_active=True
                    )
                    continue
                if kind in {"let_else", "var_else"}:
                    scrut = self.expression(self.node(statement["value"]), extended)
                    pat = self._parse_pattern(self.node(statement["pattern"]), set())
                    self._typecheck_pattern(pat, scrut.type, extended)
                    else_block = self.node(statement["else"], "block")
                    if self._pattern_matches_concretely(pat, scrut.term):
                        self._bind_concrete_pattern(
                            pat, scrut, extended, is_var=(kind == "var_else")
                        )
                        continue
                    if self._pattern_refuted_concretely(pat, scrut.term):
                        else_env, ctrl = self._elaborate_non_returning_block(
                            else_block, extended, (*facts, *statement_facts)
                        )
                        if ctrl not in {"break", "continue"}:
                            raise self.fail(
                                "type",
                                f"{kind.replace('_', '-')} else block must exit with return, break or continue",
                                statement,
                            )
                        return else_env, ctrl
                    raise self.fail("unsupported", "a symbolic guard with a loop exit needs an explicit control-flow result", statement)
                if kind == "assignment":
                    extended = self._elaborate_assignment(statement, extended)
                    continue
                if kind == "expression_statement":
                    extended = self._elaborate_expression_statement(statement, extended)
                    continue
                if kind in {"assert", "calc", "proof"}:
                    sub_facts = self._statement_proof_facts(statement, extended, (*facts, *statement_facts))
                    if kind == "assert" and statement["by"] is None:
                        observe(self, "HOLDFAST128", statement, "assertion repeats a proof fact already in scope"
                                if sub_facts[0] in statement_facts else None)
                    statement_facts.extend(sub_facts)
                    self.active_facts.extend(self._fact_bool_terms(sub_facts, extended))
                    continue
                if kind == "open_invariant":
                    extended = self._elaborate_scope_statement(
                        statement, extended, (*facts, *statement_facts)
                    )
                    continue
                if kind == "effects_block":
                    extended, ctrl = self._elaborate_effects_block(
                        statement, extended, (*facts, *statement_facts)
                    )
                    if ctrl in {"break", "continue"}:
                        return extended, ctrl
                    continue
                if kind == "using":
                    h_name, body_env, run_cleanup, restore_outer = self._prepare_using_cleanup(
                        statement, extended
                    )
                    tail_block: Node = {
                        "kind": "block",
                        "span": block_node["span"],
                        "statements": statements[index + 1 :],
                    }
                    self.active_using_cleanups.append((h_name, run_cleanup))
                    self.active_using_names.add(h_name)
                    try:
                        after_env, ctrl = self._elaborate_non_returning_block(
                            tail_block, body_env, (*facts, *statement_facts)
                        )
                        if ctrl in {"break", "continue"}:
                            raise self.fail(
                                "type",
                                f"cannot '{ctrl}' out of a 'using' scope without closing '{h_name}'",
                                statement,
                            )
                        self.active_using_cleanups.pop()
                        _, cleaned_env = run_cleanup(after_env, statement)
                    finally:
                        if self.active_using_cleanups and self.active_using_cleanups[-1][0] == h_name:
                            self.active_using_cleanups.pop()
                        self.active_using_names.discard(h_name)
                        if "cleaned_env" in locals():
                            extended = restore_outer(cleaned_env)
                        else:
                            restore_outer(extended)
                    return extended, None
                if kind == "foreach":
                    extended = self._elaborate_foreach_statement(
                        statement, extended, (*facts, *statement_facts)
                    )
                    continue
                if kind == "foreach_collection":
                    extended = self._elaborate_foreach_collection_statement(
                        statement, extended, (*facts, *statement_facts)
                    )
                    continue
                if kind == "while":
                    extended = self._elaborate_while_statement(
                        statement, extended, (*facts, *statement_facts)
                    )
                    continue
                if kind in {"break", "continue"}:
                    if self.in_loop_depth <= 0:
                        raise self.fail("type", f"'{kind}' statement is only permitted inside a loop", statement)
                    if self.active_lift_scopes > 0:
                        raise self.fail(
                            "type",
                            f"cannot '{kind}' out of a loop while a record invariant is lifted",
                            statement,
                        )
                    return extended, cast("str", kind)
                if kind == "if":
                    cond_raw = self.node(statement["condition"])
                    if operands := self._pattern_conjuncts(cond_raw):
                        extended, ctrl = self._guard_non_returning(
                            statement, operands, extended, (*facts, *statement_facts),
                        )
                        if ctrl is not None:
                            return extended, ctrl
                        continue
                    condition = self.check(cond_raw, _BOOL, extended)
                    self._consume_call_updates(extended, cond_raw)
                    lint_branch(self, cond_raw, condition, extended)
                    cond_w = self.whnf(condition)
                    then_node = self.node(statement["then"])
                    then_block = (
                        then_node
                        if then_node["kind"] == "block"
                        else {"kind": "block", "span": then_node["span"], "statements": [then_node]}
                    )
                    else_raw = statement["else"]
                    else_block = (
                        None
                        if else_raw is None
                        else (
                            self.node(else_raw)
                            if self.node(else_raw)["kind"] == "block"
                            else {
                                "kind": "block",
                                "span": self.node(else_raw)["span"],
                                "statements": [self.node(else_raw)],
                            }
                        )
                    )
                    if cond_w.kind == "bool":
                        if cond_w.value == 1:
                            extended, ctrl = self._elaborate_non_returning_block(
                                then_block, extended, (*facts, *statement_facts)
                            )
                            if ctrl is not None:
                                return extended, ctrl
                        elif else_block is not None:
                            extended, ctrl = self._elaborate_non_returning_block(
                                else_block, extended, (*facts, *statement_facts)
                            )
                            if ctrl is not None:
                                return extended, ctrl
                        continue
                    consumed_tail = False
                    tail_exit = None
                    if lending_exit is not None and else_block is None:
                        then_statements = self.nodes(then_block["statements"])
                        consumed_tail = bool(then_statements) and then_statements[-1]["kind"] in {"break", "continue"}
                        if consumed_tail:
                            # Elaborate later iteration guards only on the path that reaches them.
                            tail_exit = _LendingExit()
                            else_block = {
                                "kind": "block", "span": block_node["span"], "statements": statements[index + 1 :],
                            }
                    saved_uninit = set(self.uninitialized_out_params)
                    saved_indexed: dict[str, _IndexedLocalBorrow] = dict(self.indexed_local_borrows)
                    saved_peer_len = len(self.indexed_borrow_peers)
                    stable_alias = self._stable_guard_alias(cond_raw, extended)
                    then_guard = self._branch_guard(condition, True, stable_alias=stable_alias)
                    else_guard = self._branch_guard(condition, False, stable_alias=stable_alias)
                    self.active_facts.append(condition)
                    try:
                        then_env, then_ctrl = self._elaborate_non_returning_block(
                            then_block, dict(extended), (*facts, *statement_facts, *then_guard)
                        )
                        then_uninit = set(self.uninitialized_out_params)
                        then_indexed: dict[str, _IndexedLocalBorrow] = dict(self.indexed_local_borrows)
                        then_peers: list[_IndexedBorrowPeer] = self.indexed_borrow_peers[saved_peer_len:]
                    finally:
                        self.active_facts.pop()
                    self.uninitialized_out_params = set(saved_uninit)
                    self.indexed_local_borrows = dict(saved_indexed)
                    del self.indexed_borrow_peers[saved_peer_len:]
                    if else_block is not None:
                        self.active_facts.append(_app(_constant("!"), condition))
                        try:
                            else_env, else_ctrl = self._elaborate_non_returning_block(
                                else_block, dict(extended), (*facts, *statement_facts, *else_guard),
                                lending_exit=tail_exit,
                            )
                            else_uninit = set(self.uninitialized_out_params)
                            else_indexed: dict[str, _IndexedLocalBorrow] = dict(self.indexed_local_borrows)
                            else_peers: list[_IndexedBorrowPeer] = self.indexed_borrow_peers[saved_peer_len:]
                        finally:
                            self.active_facts.pop()
                    else:
                        else_env, else_ctrl = dict(extended), None
                        else_uninit = set(saved_uninit)
                        else_indexed = dict(saved_indexed)
                        else_peers = []
                    self.indexed_borrow_peers = [
                        *self.indexed_borrow_peers[:saved_peer_len],
                        *(then_peers if then_ctrl is None else []),
                        *(else_peers if else_ctrl is None else []),
                    ]
                    restored_indexed: dict[str, _IndexedLocalBorrow] = {}
                    for borrow_name, original_info in saved_indexed.items():
                        if borrow_name not in extended:
                            continue
                        then_info = then_indexed.get(borrow_name, original_info)
                        else_info = else_indexed.get(borrow_name, original_info)
                        if then_info.owner_term != else_info.owner_term and original_info.owner in extended:
                            joined_owner = self.whnf(self._branch_value(
                                extended[original_info.owner].type,
                                condition,
                                self.whnf(then_info.owner_term),
                                self.whnf(else_info.owner_term),
                                then_guard,
                                else_guard,
                            ))
                            restored_indexed[borrow_name] = replace(original_info, owner_term=joined_owner)
                        else:
                            restored_indexed[borrow_name] = original_info
                    self.indexed_local_borrows = restored_indexed
                    ends_iteration = {then_ctrl, else_ctrl} == {"break", "continue"}
                    if then_ctrl != else_ctrl:
                        terminal_split = statement is statements[-1] and {then_ctrl, else_ctrl} == {None, "break"}
                        if lending_exit is None or not (consumed_tail or ends_iteration or terminal_split):
                            raise self.fail("unsupported", "a conditional loop exit needs an explicit control-flow result", statement)
                        if tail_exit is not None and tail_exit.stop is not None:
                            then_stop = _term("bool", value=int(then_ctrl == "break"))
                            lending_exit.stop = self._branch_value(
                                _BOOL, condition, then_stop, tail_exit.stop, then_guard, else_guard,
                            )
                        elif then_ctrl == "break":
                            lending_exit.stop = condition
                        elif else_ctrl == "break":
                            lending_exit.stop = self._negate_bool_term(condition)
                    self.uninitialized_out_params = then_uninit | else_uninit
                    for name, original in list(extended.items()):
                        then_binding = then_env.get(name, original)
                        else_binding = else_env.get(name, original)
                        if then_binding.term != else_binding.term:
                            extended[name] = _Binding(
                                self.whnf(self._branch_value(
                                    original.type, condition,
                                    self.whnf(then_binding.term), self.whnf(else_binding.term),
                                    then_guard, else_guard,
                                )),
                                original.type,
                            )
                    if then_ctrl is not None and then_ctrl == else_ctrl:
                        return extended, then_ctrl
                    if consumed_tail or ends_iteration:
                        return extended, None
                    continue
                if kind == "block":
                    extended, ctrl = self._elaborate_non_returning_block(
                        statement, extended, (*facts, *statement_facts)
                    )
                    if ctrl is not None:
                        return extended, ctrl
                    continue
                if kind == "return":
                    if self.active_lift_scopes > 0:
                        raise self.fail(
                            "type",
                            "cannot return from a callable while a record invariant is lifted in an enclosing scope",
                            statement,
                        )
                    raise self.fail("unsupported", "early return inside a loop or open block is not supported", statement)
                raise self.fail("unsupported", f"statement '{kind}' requires the full frontend", statement)
            return extended, None
        finally:
            del self.active_facts[saved_active_len:]

    def block(self: _Elaborator, node: Node, environment: dict[str, _Binding], expected: _Term | None = None,
              *, facts: tuple[_Binding, ...] = ()) -> _Binding:
        self.node(node, "block")
        statements = self.nodes(node["statements"])
        extended = dict(environment)
        active_facts: list[_Binding] = list(facts)
        statement_facts: list[_Binding] = []
        peeled_vars: list[_Term] = []
        returns_lambda = False
        final_assert_value: Node | None = None
        if statements:
            last = statements[-1]
            if last["kind"] == "return" and isinstance(last.get("value"), dict):
                unwrapped = self._unwrap_group(cast("Node", last["value"]))
                returns_lambda = unwrapped["kind"] in {"lambda", "typed_lambda"}
            elif last["kind"] == "assert" and isinstance(last.get("value"), dict):
                final_assert_value = self._unwrap_group(cast("Node", last["value"]))
        if not returns_lambda:
            while expected is not None and self._is_prop_type(expected):
                resolved_expected = self.whnf(expected)
                if (resolved_expected.kind != "pi"
                        or cast("int", resolved_expected.value) in self.nullary_parameters):
                    break
                var_id = cast("int", resolved_expected.value)
                if var_id in self.parameter_names:
                    if final_assert_value is not None and final_assert_value["kind"] == "quantifier":
                        break
                    param_name = self.parameter_names[var_id]
                    if param_name in extended:
                        break
                    var = self.fresh(resolved_expected.args[0])
                    self.parameter_names[cast("int", var.value)] = param_name
                    self.bind_local(extended, param_name, _Binding(var, resolved_expected.args[0]))
                    if self._is_prop_type(resolved_expected.args[0]):
                        active_facts.append(_Binding(var, resolved_expected.args[0]))
                else:
                    if (final_assert_value is not None
                            and final_assert_value["kind"] == "binary"
                            and isinstance(final_assert_value.get("operator"), dict)
                            and cast("Node", final_assert_value["operator"]).get("text") == "==>"):
                        break
                    var = self.fresh(resolved_expected.args[0])
                    active_facts.append(_Binding(var, resolved_expected.args[0]))
                peeled_vars.append(var)
                expected = self.substitute(resolved_expected.args[1], var_id, var)

        scope = ExistentialScope(expected) if expected is not None and self._is_prop_type(expected) else None

        def finish(result: _Binding) -> _Binding:
            if scope is not None and scope.layers:
                self.unify(result.type, scope.goal)
                result = _Binding(scope.close(self, result.term), scope.goal)
            if not peeled_vars:
                return result
            return _Binding(
                self.wrap("lam", peeled_vars, result.term),
                self.wrap("pi", peeled_vars, result.type),
            )

        def lift_stmt_propagate(
            stmt: Node, field_key: str, idx_stmt: int
        ) -> _Binding | None:
            raw_field = stmt.get(field_key)
            if raw_field is None:
                return None
            value_node = self.node(raw_field)
            reserved = self._split_receiver_propagate(value_node) if stmt["kind"] == "expression_statement" else None
            split_res = reserved or self._split_first_propagate(value_node)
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
                                **stmt,
                                field_key: rebuild(
                                    {
                                        "kind": "name",
                                        "span": prop_node["span"],
                                        "name": {"text": temp_name, "span": prop_node["span"]},
                                    }
                                ),
                            },
                            *statements[idx_stmt + 1:],
                        ],
                    },
                    ok_env,
                    target_ret,
                    facts=combined_f,
                ).term,
                carry_post_state=bool(self.in_executable_function and self.mutable_locals & self.entry_env.keys()),
            )
            if reserved:
                # The continuation resolves the method. The original loan graph still
                # checks the complete argument, including the error edge.
                receiver = self.checked_receivers.get(tuple(cast("list[int]", value_node["span"])))
                if receiver is None or not receiver.two_phase:
                    raise self.fail("unsupported", "propagation requires an explicit earlier local", value_node)
            return finish(_Binding(term, target_ret))

        saved_active_len = len(self.active_facts)
        self.active_facts.extend(self._fact_bool_terms(active_facts, extended))
        saved_induction_facts = self.induction_facts
        saved_guards = self.call_guards
        self.call_guards = facts
        try:
            for index, statement in enumerate(statements):
                self.site = statement
                if self.current_induction is not None:
                    self.induction_facts = (*active_facts, *statement_facts)
                kind = cast("str", statement["kind"])
                if kind == "guard_scope":
                    extended = self._leave_statement_scope(cast("tuple[str, ...]", statement["locals"]), extended)
                    continue
                if kind == "block" and index < len(statements) - 1:
                    if self._stmt_may_return(statement):
                        return finish(
                            self._elaborate_mid_block_returning(
                                statements[index:],
                                extended,
                                expected,
                                (*active_facts, *statement_facts),
                                saved_active_len,
                                statement,
                                "block",
                            )
                        )
                    extended, _ = self._elaborate_non_returning_block(
                        statement, extended, (*active_facts, *statement_facts),
                    )
                    continue
                if kind in {"let", "typed_local", "let_pattern", "constant_local", "var", "var_pattern"}:
                    if kind != "constant_local":
                        lifted = lift_stmt_propagate(statement, "value", index)
                        if lifted is not None:
                            return lifted
                    extended = self._local_with_facts(
                        statement, extended, statement_facts, record_active=True, scope=scope, premises=tuple(active_facts),
                    )
                    continue
                if kind == "assignment":
                    lifted = lift_stmt_propagate(statement, "value", index)
                    if lifted is not None:
                        return lifted
                    extended = self._elaborate_assignment(statement, extended)
                    continue
                if kind == "expression_statement":
                    lifted = lift_stmt_propagate(statement, "value", index)
                    if lifted is not None:
                        return lifted
                    extended = self._elaborate_expression_statement(statement, extended)
                    continue
                if kind == "open_invariant":
                    extended = self._elaborate_scope_statement(
                        statement, extended, (*active_facts, *statement_facts)
                    )
                    continue
                if kind == "effects_block":
                    body_block = self.node(statement["body"], "block")
                    combined_f = (*active_facts, *statement_facts)
                    if index < len(statements) - 1 and self._stmt_may_return(body_block):
                        return finish(
                            self._elaborate_mid_block_returning(
                                statements[index:],
                                extended,
                                expected,
                                combined_f,
                                saved_active_len,
                                statement,
                                "effects",
                            )
                        )
                    if index == len(statements) - 1 and self._stmt_may_return(body_block):
                        with self._effects_block_scope(statement, extended) as finalize:
                            res_b = self.block(body_block, extended, expected, facts=combined_f)
                            finalize(self.final_ref_bindings)
                        return finish(res_b)
                    extended, _ = self._elaborate_effects_block(statement, extended, combined_f)
                    continue
                if kind == "using":
                    bnode = self.node(statement["binding"])
                    lifted = self._lift_using_propagate(
                        node, statement, bnode, statements, index, extended, expected, active_facts, statement_facts
                    )
                    if lifted is not None:
                        return finish(lifted)
                    tail_stmts = statements[index + 1 :]
                    tail_block: Node = {"kind": "block", "span": node["span"], "statements": tail_stmts}
                    combined_f = (*active_facts, *statement_facts)
                    h_name, body_env, run_cleanup, restore_outer = self._prepare_using_cleanup(
                        statement, extended
                    )
                    self.active_using_cleanups.append((h_name, run_cleanup))
                    self.active_using_names.add(h_name)
                    if self._stmt_may_return(tail_stmts):
                        try:
                            res_b = self.block(tail_block, body_env, expected, facts=combined_f)
                            self.final_ref_bindings = restore_outer(self.final_ref_bindings)
                            return finish(res_b)
                        finally:
                            if self.active_using_cleanups and self.active_using_cleanups[-1][0] == h_name:
                                self.active_using_cleanups.pop()
                            self.active_using_names.discard(h_name)
                            restore_outer(extended)
                    cleaned_env: dict[str, _Binding] | None = None
                    try:
                        after_env, ctrl = self._elaborate_non_returning_block(
                            tail_block, body_env, combined_f
                        )
                        if ctrl in {"break", "continue"}:
                            raise self.fail(
                                "type",
                                f"cannot '{ctrl}' out of a 'using' scope without closing '{h_name}'",
                                statement,
                            )
                        self.active_using_cleanups.pop()
                        dispose_t, cleaned_env = run_cleanup(after_env, statement)
                    finally:
                        if self.active_using_cleanups and self.active_using_cleanups[-1][0] == h_name:
                            self.active_using_cleanups.pop()
                        self.active_using_names.discard(h_name)
                        if cleaned_env is not None:
                            extended = restore_outer(cleaned_env)
                        else:
                            restore_outer(extended)
                    if expected is None or self.whnf(expected) != _UNIT:
                        raise self.fail("type", "a pure block requires an explicit terminal return", node)
                    if self.uninitialized_out_params:
                        uninit_list = ", ".join(sorted(self.uninitialized_out_params))
                        raise self.fail(
                            "type",
                            f"cannot return before 'out' parameter '{uninit_list}' is initialized",
                            node,
                        )
                    u_var = self.fresh(_UNIT)
                    unit_term = _app(_term("lam", _UNIT, _term("unit"), value=u_var.value), dispose_t)
                    self.final_ref_bindings = dict(extended)
                    self.final_return_facts = list(self.active_facts[saved_active_len:])
                    return finish(_Binding(unit_term, _UNIT))
                if kind == "foreach":
                    if index < len(statements) - 1 and self._stmt_may_return(self.node(statement["body"], "block")):
                        if self._split_range_foreach_return(self.node(statement["body"], "block")) is not None:
                            return finish(
                                self._elaborate_returning_foreach_statement(
                                    statement, statements[index + 1:], extended, expected, (*active_facts, *statement_facts)
                                )
                            )
                        return finish(
                            self._elaborate_general_returning_loop(
                                statement, statements[index + 1:], extended, expected, (*active_facts, *statement_facts)
                            )
                        )
                    extended = self._elaborate_foreach_statement(
                        statement, extended, (*active_facts, *statement_facts)
                    )
                    continue
                if kind == "foreach_collection":
                    coll_node = self._unwrap_group(self.node(statement["collection"]))
                    if (
                        coll_node["kind"] != "range"
                        and index < len(statements) - 1
                        and self._stmt_may_return(self.node(statement["body"], "block"))
                    ):
                        return finish(
                            self._elaborate_general_returning_loop(
                                statement, statements[index + 1:], extended, expected, (*active_facts, *statement_facts)
                            )
                        )
                    if (
                        coll_node["kind"] == "range"
                        and "index" not in statement
                        and statement["mode"] == "value"
                        and index < len(statements) - 1
                        and self._stmt_may_return(self.node(statement["body"], "block"))
                    ):
                        range_stmt: Node = {
                            "kind": "foreach",
                            "span": statement["span"],
                            "name": statement["name"],
                            "type": statement["type"],
                            "range": coll_node,
                            "contracts": statement["contracts"],
                            "body": statement["body"],
                        }
                        if self._split_range_foreach_return(self.node(statement["body"], "block")) is not None:
                            return finish(
                                self._elaborate_returning_foreach_statement(
                                    range_stmt, statements[index + 1:], extended, expected, (*active_facts, *statement_facts)
                                )
                            )
                        return finish(
                            self._elaborate_general_returning_loop(
                                range_stmt, statements[index + 1:], extended, expected, (*active_facts, *statement_facts)
                            )
                        )
                    extended = self._elaborate_foreach_collection_statement(
                        statement, extended, (*active_facts, *statement_facts)
                    )
                    continue
                if kind == "while":
                    if index < len(statements) - 1 and self._stmt_may_return(self.node(statement["body"], "block")):
                        return finish(
                            self._elaborate_general_returning_loop(
                                statement, statements[index + 1:], extended, expected, (*active_facts, *statement_facts)
                            )
                        )
                    extended = self._elaborate_while_statement(
                        statement, extended, (*active_facts, *statement_facts)
                    )
                    continue
                if kind in {"break", "continue"}:
                    raise self.fail("type", f"'{kind}' statement is only permitted inside a loop", statement)
                if kind in {"assert", "calc", "proof"}:
                    step_facts = self._statement_proof_facts(statement, extended, (*active_facts, *statement_facts))
                    if kind == "assert" and statement["by"] is None and index + 1 < len(statements):
                        observe(self, "HOLDFAST128", statement, "assertion repeats a proof fact already in scope"
                                if step_facts[0] in statement_facts else None)
                    statement_facts.extend(step_facts)
                    self.active_facts.extend(self._fact_bool_terms(tuple(step_facts), extended))
                    if index == len(statements) - 1:
                        self.final_ref_bindings = dict(extended)
                        self.final_return_facts = list(self.active_facts[saved_active_len:])
                        self.final_theorem_facts = tuple(statement_facts)
                        if self.in_post_env_theorem and expected is None:
                            return finish(statement_facts[-1] if statement_facts else _Binding(_constant("Tt"), _UNIT))
                        if expected is not None and self._is_prop_type(expected):
                            try:
                                term = self._prove_proposition(
                                    expected,
                                    extended,
                                    tuple(statement_facts),
                                    statement,
                                    allow_refl=False,
                                    include_env=False,
                                )
                                return finish(_Binding(term, expected))
                            except HoldFastError:
                                if (scope is None or not scope.layers) and self._entailed_by_theorem_facts(expected, extended):
                                    self.used_domain_solver_in_proof = True
                                    return finish(_Binding(_apps(_constant("Refl"), _BOOL, _term("bool", value=1)), expected))
                                raise
                    continue
                if kind in {"let_else", "var_else"}:
                    if index == len(statements) - 1:
                        raise self.fail(
                            "type",
                            f"a pure block requires an explicit terminal return after {kind.replace('_', '-')}",
                            statement,
                        )
                    lifted = lift_stmt_propagate(statement, "value", index)
                    if lifted is not None:
                        return lifted
                    else_block = self.node(statement["else"], "block")
                    else_statements = self.nodes(else_block["statements"])
                    rest_statements = statements[index + 1:]
                    combined_facts = (*active_facts, *statement_facts)
                    visited_arms: set[int] = set()
                    saved_mut = set(self.mutable_locals)
                    if kind == "var_else":
                        pat_preview = self._parse_pattern(self.node(statement["pattern"]), set())
                        pnames: set[str] = set()
                        self._collect_pattern_names(pat_preview, pnames)
                        self.mutable_locals.update(pnames)
                    synthetic_match: Node = {
                        "kind": "match",
                        "span": node["span"],
                        "value": statement["value"],
                        "motive": None,
                        "cases": [
                            {
                                "kind": "case",
                                "span": node["span"],
                                "pattern": statement["pattern"],
                                "statements": rest_statements,
                            },
                            {
                                "kind": "case",
                                "span": else_block["span"],
                                "pattern": {"kind": "wildcard_pattern", "span": else_block["span"]},
                                "statements": else_statements,
                            },
                        ],
                    }
                    try:
                        saved_uninit_match = set(self.uninitialized_out_params)
                        result = self.match(
                            synthetic_match,
                            extended,
                            expected,
                            expression_arms=False,
                            facts=combined_facts,
                            refine_scrutinee=True,
                            visited_arms=visited_arms,
                            synthetic=True,
                        )
                        after_match_uninit = set(self.uninitialized_out_params)
                        if 1 not in visited_arms:
                            self.uninitialized_out_params = saved_uninit_match
                            self.block(else_block, extended, result.type, facts=combined_facts)
                            self.uninitialized_out_params = after_match_uninit
                    finally:
                        self.mutable_locals = saved_mut
                    return finish(result)
                if kind == "if" and index < len(statements) - 1:
                    operands = self._pattern_conjuncts(self.node(statement["condition"]))
                    if not operands:
                        lifted = lift_stmt_propagate(statement, "condition", index)
                        if lifted is not None:
                            return lifted
                    then_node = self.node(statement["then"])
                    then_stmts = (
                        self.nodes(then_node["statements"])
                        if then_node["kind"] == "block"
                        else [then_node]
                    )
                    else_raw = statement["else"]
                    else_stmts = (
                        None
                        if else_raw is None
                        else (
                            self.nodes(self.node(else_raw)["statements"])
                            if self.node(else_raw)["kind"] == "block"
                            else [self.node(else_raw)]
                        )
                    )
                    then_returns = bool(then_stmts and then_stmts[-1]["kind"] == "return")
                    else_returns = bool(else_stmts and else_stmts[-1]["kind"] == "return")
                    if not then_returns and not else_returns:
                        if self._stmt_may_return(statement):
                            target_ret = expected if expected is not None else self.current_return_type
                            if target_ret is None:
                                raise self.fail("type", "returning conditional requires a known return type", statement)
                            ref_names = tuple(n for n in sorted(self.entry_env) if n in self.mutable_locals and n in extended)
                            state_names = tuple(n for n in extended if n in self.mutable_locals)
                            acc_term, _, _ = self._elaborate_returning_block(
                                statements[index:], extended, target_ret, (*active_facts, *statement_facts),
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
                            return finish(_Binding(res_t, target_ret))
                        extended, _ = self._elaborate_non_returning_block(
                            {"kind": "block", "span": statement["span"], "statements": [statement]},
                            extended,
                            (*active_facts, *statement_facts),
                        )
                        continue
                    rest_statements = statements[index + 1:]
                    leave_scope: Node = {"kind": "guard_scope", "span": statement["span"], "locals": tuple(extended)}
                    if then_returns and else_stmts is None:
                        cur_stmt: Node = {
                            **statement,
                            "else": {
                                "kind": "block",
                                "span": node["span"],
                                "statements": rest_statements,
                            },
                        }
                    elif then_returns and not else_returns and else_stmts is not None:
                        cur_stmt = {
                            **statement,
                            "else": {
                                "kind": "block",
                                "span": node["span"],
                                "statements": [*else_stmts, leave_scope, *rest_statements],
                            },
                        }
                    elif not then_returns and else_returns:
                        cur_stmt = {
                            **statement,
                            "then": {
                                "kind": "block",
                                "span": node["span"],
                                "statements": [*then_stmts, leave_scope, *rest_statements],
                            },
                        }
                    else:
                        raise self.fail("unsupported", "a returning terminal must be the final statement")
                elif kind == "match" and index < len(statements) - 1:
                    lifted = lift_stmt_propagate(statement, "value", index)
                    if lifted is not None:
                        return lifted
                    rest_statements = statements[index + 1:]
                    leave_scope = {"kind": "guard_scope", "span": statement["span"], "locals": tuple(extended)}
                    new_cases: list[Node] = []
                    for arm in self.nodes(statement["cases"]):
                        arm_stmts = self.nodes(arm["statements"])
                        if len(arm_stmts) == 1 and arm_stmts[0]["kind"] == "block":
                            arm_stmts = self.nodes(arm_stmts[0]["statements"])
                        if arm_stmts and arm_stmts[-1]["kind"] == "return":
                            new_cases.append(arm)
                        else:
                            new_cases.append({**arm, "statements": [*arm_stmts, leave_scope, *rest_statements]})
                    cur_stmt = {**statement, "cases": new_cases}
                elif index != len(statements) - 1:
                    raise self.fail("unsupported", "a returning terminal must be the final statement")
                else:
                    cur_stmt = statement
                if kind == "return":
                    if self.active_lift_scopes > 0:
                        raise self.fail(
                            "type",
                            "cannot return from a callable while a record invariant is lifted in an enclosing scope",
                            cur_stmt,
                        )
                    if cur_stmt["value"] is None:
                        self._check_out_on_return(_UNIT, cur_stmt)
                        value = _Binding(_term("unit"), _UNIT)
                        if expected is not None:
                            self.unify(value.type, expected)
                        if self.active_using_cleanups:
                            wrapped_u, extended = self._apply_using_cleanups(value.term, value.type, extended, cur_stmt)
                            value = _Binding(wrapped_u, value.type)
                        self.final_ref_bindings = dict(extended)
                        self.final_return_facts = list(self.active_facts[saved_active_len:])
                        return finish(value)
                    lifted = lift_stmt_propagate(cur_stmt, "value", index)
                    if lifted is not None:
                        return lifted
                    value_node = self.node(cur_stmt["value"])
                    unwrapped_ret = self._unwrap_group(value_node)
                    if unwrapped_ret["kind"] == "name" and self.name(unwrapped_ret["name"]) in self.active_using_names:
                        rname = self.name(unwrapped_ret["name"])
                        raise self.fail(
                            "type",
                            f"cannot return resource '{rname}' managed by an enclosing 'using' block",
                            cur_stmt,
                        )
                    result = (
                        self.expression(value_node, extended)
                        if expected is None
                        else _Binding(self.check(value_node, expected, extended), expected)
                    )
                    self._consume_call_updates(extended, cur_stmt)
                    self._check_return_loan(result.term, value_node, extended, cur_stmt)
                    self._check_out_on_return(result.type, cur_stmt)
                    if self.active_using_cleanups:
                        wrapped_ret, extended = self._apply_using_cleanups(result.term, result.type, extended, cur_stmt)
                        result = _Binding(wrapped_ret, result.type)
                    self.final_ref_bindings = dict(extended)
                    self.final_return_facts = list(self.active_facts[saved_active_len:])
                    return finish(result)
                if kind == "if":
                    cond_raw = self.node(cur_stmt["condition"])
                    combined_facts = (*active_facts, *statement_facts)
                    if operands := self._pattern_conjuncts(cond_raw):
                        if cur_stmt["else"] is None and expected is not None and self.whnf(expected) == _UNIT:
                            cur_stmt = {**cur_stmt, "else": {"kind": "return", "span": cur_stmt["span"], "value": None}}
                        if cur_stmt["else"] is not None:
                            return finish(self._guard_return(cur_stmt, operands, extended, expected, combined_facts))
                    if cur_stmt["else"] is None:
                        raise self.fail("type", "every conditional branch must return")
                    lifted = lift_stmt_propagate(cur_stmt, "condition", index)
                    if lifted is not None:
                        return lifted
                    cond_unwrapped = self._unwrap_group(cond_raw)
                    if cond_unwrapped["kind"] == "is":
                        return finish(
                            self._if_is(
                                cond_unwrapped,
                                self.node(cur_stmt["then"]),
                                self.node(cur_stmt["else"]),
                                extended,
                                expected,
                                expression_branches=False,
                                facts=combined_facts,
                                site_node=cur_stmt,
                            )
                        )
                    condition = self.check(cond_raw, _BOOL, extended)
                    self._consume_call_updates(extended, cond_raw)
                    lint_branch(self, cond_raw, condition, extended)
                    saved_uninit = set(self.uninitialized_out_params)
                    saved_indexed = dict(self.indexed_local_borrows)
                    saved_peer_len = len(self.indexed_borrow_peers)
                    stable_alias = self._stable_guard_alias(cond_raw, extended)
                    then_guard = self._branch_guard(condition, True, stable_alias=stable_alias)
                    else_guard = self._branch_guard(condition, False, stable_alias=stable_alias)
                    self.active_facts.append(condition)
                    try:
                        then_branch = self.branch(
                            self.node(cur_stmt["then"]), extended, expected, facts=(*combined_facts, *then_guard),
                        )
                        then_refs = dict(self.final_ref_bindings)
                        then_uninit = set(self.uninitialized_out_params)
                    finally:
                        self.active_facts.pop()
                    self.uninitialized_out_params = set(saved_uninit)
                    self.indexed_local_borrows = dict(saved_indexed)
                    del self.indexed_borrow_peers[saved_peer_len:]
                    self.active_facts.append(_app(_constant("!"), condition))
                    try:
                        else_branch = self.branch(
                            self.node(cur_stmt["else"]), extended, then_branch.type,
                            facts=(*combined_facts, *else_guard),
                        )
                        else_refs = dict(self.final_ref_bindings)
                        else_uninit = set(self.uninitialized_out_params)
                    finally:
                        self.active_facts.pop()
                    self.indexed_local_borrows = dict(saved_indexed)
                    del self.indexed_borrow_peers[saved_peer_len:]
                    self.uninitialized_out_params = then_uninit | else_uninit
                    merged_refs = dict(extended)
                    for ref_name in set(then_refs) & set(else_refs):
                        then_binding = then_refs[ref_name]
                        else_binding = else_refs[ref_name]
                        if then_binding.term != else_binding.term:
                            merged_refs[ref_name] = _Binding(
                                self.whnf(self._branch_value(
                                    then_binding.type, condition,
                                    then_binding.term, else_binding.term, then_guard, else_guard,
                                )),
                                then_binding.type,
                            )
                        else:
                            merged_refs[ref_name] = then_binding
                    self.final_ref_bindings = merged_refs
                    self.final_return_facts = list(self.active_facts[saved_active_len:])
                    return finish(_Binding(
                        self._branch_value(
                            then_branch.type, condition,
                            then_branch.term, else_branch.term, then_guard, else_guard,
                        ),
                        then_branch.type,
                    ))
                if kind == "match":
                    lifted = lift_stmt_propagate(cur_stmt, "value", index)
                    if lifted is not None:
                        return lifted
                    return finish(
                        self.match(
                            cur_stmt,
                            extended,
                            expected,
                            expression_arms=False,
                            facts=(*active_facts, *statement_facts),
                        )
                    )
                if kind == "block":
                    return finish(
                        self.block(statement, extended, expected, facts=(*active_facts, *statement_facts))
                    )
                raise self.fail("unsupported", f"statement '{kind}' requires the full frontend")
            if (
                statements
                and statements[-1]["kind"]
                in {"assignment", "expression_statement", "open_invariant", "foreach", "foreach_collection", "while"}
                and expected is not None
                and self.whnf(expected) == _UNIT
            ):
                if self.uninitialized_out_params:
                    uninit_list = ", ".join(sorted(self.uninitialized_out_params))
                    raise self.fail(
                        "type",
                        f"cannot return before 'out' parameter '{uninit_list}' is initialized",
                        node,
                    )
                unit_val = _Binding(_term("unit"), _UNIT)
                if self.active_using_cleanups:
                    wrapped_u, extended = self._apply_using_cleanups(unit_val.term, _UNIT, extended, node)
                    unit_val = _Binding(wrapped_u, _UNIT)
                self.final_ref_bindings = dict(extended)
                return finish(unit_val)
            raise self.fail("type", "a pure block requires an explicit terminal return", node)
        finally:
            self.induction_facts = saved_induction_facts
            self.call_guards = saved_guards
            del self.active_facts[saved_active_len:]
