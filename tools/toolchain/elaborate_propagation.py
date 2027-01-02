# SPDX-License-Identifier: Apache-2.0
"""Split fallible expressions and preserve evaluation order across early exits."""

from collections.abc import Callable
from typing import TYPE_CHECKING

from toolchain.elaborate_types import (
    _BOOL,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _Term,
    _term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _PropagationMixin:
    def _is_propagatable_union(self: _Elaborator, value_type: _Term) -> bool:
        resolved = self.whnf(value_type)
        head, _ = self.spine(resolved)
        if head.kind != "const" or not isinstance(head.value, str) or head.value not in self.unions_by_type:
            return False
        union_info = self.unions_by_type[head.value]
        return union_info.propagation is not None

    @staticmethod
    def _with_node_field(node: Node, key: str, value: object) -> Node:
        copied = dict(node)
        copied[key] = value
        return copied

    @classmethod
    def _make_list_rebuilder(
        cls, node: Node, key: str, items: list[Node], idx: int, inner_rebuild: Callable[[Node], Node]
    ) -> Callable[[Node], Node]:
        return lambda repl: cls._with_node_field(
            node, key, [*items[:idx], inner_rebuild(repl), *items[idx + 1:]]
        )

    @classmethod
    def _make_nested_list_rebuilder(
        cls,
        node: Node,
        key: str,
        items: list[Node],
        idx: int,
        item_node: Node,
        child_key: str,
        inner_rebuild: Callable[[Node], Node],
    ) -> Callable[[Node], Node]:
        return lambda repl: cls._with_node_field(
            node,
            key,
            [*items[:idx], cls._with_node_field(item_node, child_key, inner_rebuild(repl)), *items[idx + 1:]],
        )

    def _has_order_sensitive_evaluation(self: _Elaborator, node: Node) -> bool:
        self.tick()
        if node.get("kind") in {"call", "block"}:
            return True
        if node.get("kind") == "unary" and self.operator(node["operator"]) in {"in", "ref", "out", "move"}:
            return True
        for value in node.values():
            if isinstance(value, dict) and self._has_order_sensitive_evaluation(value):
                return True
            if isinstance(value, list) and any(
                self._has_order_sensitive_evaluation(item) for item in value if isinstance(item, dict)
            ):
                return True
        return False

    def _require_propagation_order(
        self: _Elaborator, earlier: list[Node], propagated: Node, site: Node
    ) -> None:
        if earlier and (
            any(self._has_order_sensitive_evaluation(value) for value in earlier)
            or self._has_order_sensitive_evaluation(propagated)
        ):
            raise self.fail(
                "unsupported",
                "propagation across callable or ownership evaluation requires an explicit earlier local",
                site,
            )

    def _split_first_propagate(self: _Elaborator, node: Node) -> tuple[Node, Callable[[Node], Node]] | None:
        kind = node["kind"]
        if kind == "propagate":
            res_inner = self._split_first_propagate(self.node(node["value"]))
            if res_inner is not None:
                prop, inner_rebuild = res_inner
                return prop, lambda repl: self._with_node_field(node, "value", inner_rebuild(repl))
            return node, lambda repl: repl
        if kind in {"group", "unary", "member", "is", "generic_application", "expression_body"}:
            res = self._split_first_propagate(self.node(node["value"]))
            if res is not None:
                prop, inner_rebuild = res
                return prop, lambda repl: self._with_node_field(node, "value", inner_rebuild(repl))
            return None
        if kind == "binary":
            res_l = self._split_first_propagate(self.node(node["left"]))
            if res_l is not None:
                prop, inner_rebuild = res_l
                return prop, lambda repl: self._with_node_field(node, "left", inner_rebuild(repl))
            res_r = self._split_first_propagate(self.node(node["right"]))
            if res_r is not None:
                if self.operator(node["operator"]) in {"&&", "||"}:
                    # The RHS early exit belongs inside the Boolean guard.
                    return node, lambda repl: repl
                self._require_propagation_order([self.node(node["left"])], self.node(node["right"]), node)
                prop, inner_rebuild = res_r
                return prop, lambda repl: self._with_node_field(node, "right", inner_rebuild(repl))
            return None
        if kind == "comparison_chain":
            operands = self.nodes(node["operands"])
            for i in range(min(2, len(operands))):
                res_o = self._split_first_propagate(operands[i])
                if res_o is not None:
                    if i > 0:
                        self._require_propagation_order(operands[:i], operands[i], node)
                    prop, inner_rebuild = res_o
                    return prop, self._make_list_rebuilder(node, "operands", operands, i, inner_rebuild)
            return None
        if kind == "tuple":
            vals = self.nodes(node["values"])
            for i, v in enumerate(vals):
                res = self._split_first_propagate(v)
                if res is not None:
                    self._require_propagation_order(vals[:i], v, node)
                    prop, inner_rebuild = res
                    return prop, self._make_list_rebuilder(node, "values", vals, i, inner_rebuild)
            return None
        if kind == "call":
            res_c = self._split_first_propagate(self.node(node["callee"]))
            if res_c is not None:
                prop, inner_rebuild = res_c
                return prop, lambda repl: self._with_node_field(node, "callee", inner_rebuild(repl))
            args = self.nodes(node["arguments"])
            for i, a in enumerate(args):
                res_a = self._split_first_propagate(self.node(a["value"]))
                if res_a is not None:
                    callee = self.node(node["callee"])
                    plain_callee = callee
                    while plain_callee["kind"] in {"group", "generic_application"}:
                        plain_callee = self.node(plain_callee["value"])
                    stable_callee = (plain_callee["kind"] == "name"
                                     and self.name(plain_callee["name"]) not in self.mutable_locals)
                    earlier = [] if stable_callee else [callee]
                    earlier.extend(self.node(arg["value"]) for arg in args[:i])
                    self._require_propagation_order(earlier, self.node(a["value"]), node)
                    prop, inner_rebuild = res_a
                    return prop, self._make_nested_list_rebuilder(node, "arguments", args, i, a, "value", inner_rebuild)
            return None
        if kind == "with_expression":
            res_v = self._split_first_propagate(self.node(node["value"]))
            if res_v is not None:
                prop, inner_rebuild = res_v
                return prop, lambda repl: self._with_node_field(node, "value", inner_rebuild(repl))
            upds = self.nodes(node["updates"])
            for i, u in enumerate(upds):
                res_u = self._split_first_propagate(self.node(u["value"]))
                if res_u is not None:
                    self._require_propagation_order(
                        [self.node(node["value"]), *(self.node(upd["value"]) for upd in upds[:i])],
                        self.node(u["value"]), node,
                    )
                    prop, inner_rebuild = res_u
                    return prop, self._make_nested_list_rebuilder(node, "updates", upds, i, u, "value", inner_rebuild)
            return None
        if kind == "pipe":
            res_l = self._split_first_propagate(self.node(node["left"]))
            if res_l is not None:
                prop, inner_rebuild = res_l
                return prop, lambda repl: self._with_node_field(node, "left", inner_rebuild(repl))
            return None
        if kind == "if_expression":
            if self._pattern_conjuncts(self.node(node["condition"])):
                # Each operand's propagation is handled inside its successful guards.
                return None
            res_cond = self._split_first_propagate(self.node(node["condition"]))
            if res_cond is not None:
                prop, inner_rebuild = res_cond
                return prop, lambda repl: self._with_node_field(node, "condition", inner_rebuild(repl))
            return None
        if kind == "match_expression":
            res_val = self._split_first_propagate(self.node(node["value"]))
            if res_val is not None:
                prop, inner_rebuild = res_val
                return prop, lambda repl: self._with_node_field(node, "value", inner_rebuild(repl))
            return None
        if kind == "let_expression":
            bnode = self.node(node["binding"])
            if bnode.get("value") is not None:
                res_b = self._split_first_propagate(self.node(bnode["value"]))
                if res_b is not None:
                    prop, inner_rebuild = res_b
                    return prop, lambda repl: self._with_node_field(
                        node, "binding", self._with_node_field(bnode, "value", inner_rebuild(repl))
                    )
            return None
        if kind == "index":
            res_v = self._split_first_propagate(self.node(node["value"]))
            if res_v is not None:
                prop, inner_rebuild = res_v
                return prop, lambda repl: self._with_node_field(node, "value", inner_rebuild(repl))
            res_i = self._split_first_propagate(self.node(node["index"]))
            if res_i is not None:
                self._require_propagation_order([self.node(node["value"])], self.node(node["index"]), node)
                prop, inner_rebuild = res_i
                return prop, lambda repl: self._with_node_field(node, "index", inner_rebuild(repl))
            return None
        return None

    def _split_receiver_propagate(
        self: _Elaborator, call: Node,
    ) -> tuple[Node, Callable[[Node], Node]] | None:
        """Lift the first argument past a stable [reservation](../../docs/language/core-design.md#two-phase-receiver-borrows)."""
        if not self.in_executable_function or call["kind"] != "call":
            return None
        callee = self.node(call["callee"])
        args = self.nodes(call["arguments"])
        if callee["kind"] != "member" or not args:
            return None
        receiver = self.node(callee["value"])
        argument = self.node(args[0]["value"])
        if receiver["kind"] != "name" or argument["kind"] != "propagate":
            return None
        entry = self.entry_env.get(self.name(receiver["name"]))
        if not entry or entry.term.kind != "var" or entry.term.value not in self.ref_parameters:
            return None
        operand = self.node(argument["value"])
        if operand["kind"] != "call" or self._split_first_propagate(operand) is not None:
            return None
        return argument, self._make_nested_list_rebuilder(call, "arguments", args, 0, args[0], "value", lambda x: x)

    def _elaborate_propagate(
        self: _Elaborator,
        prop_node: Node,
        environment: dict[str, _Binding],
        target_return_type: _Term,
        continuation: Callable[[str, _Binding, dict[str, _Binding]], _Term],
        *,
        carry_post_state: bool = False,
    ) -> _Term:
        self.site = prop_node
        if prop_node["kind"] == "binary":
            return self._elaborate_short_circuit_propagate(
                prop_node, environment, target_return_type, continuation
            )
        if self.active_lift_scopes > 0:
            debts = sorted(f"{owner}.{clause}" for owner, clauses in self.lifted_invariants.items() for clause in clauses)
            raise self.fail(
                "type",
                "cannot propagate '?' early exit while a record invariant is lifted in an enclosing scope: "
                + ", ".join(debts),
                prop_node,
            )
        if self.uninitialized_out_params:
            names = ", ".join(repr(name) for name in sorted(self.uninitialized_out_params))
            owed = (f"'out' parameter {names} is" if len(self.uninitialized_out_params) == 1
                    else f"'out' parameters {names} are")
            raise self.fail(
                "type",
                f"cannot propagate '?' early exit before {owed} initialized"
                + self._fallible_out_hint(target_return_type),
                prop_node,
            )
        scrutinee = self.expression(self.node(prop_node["value"]), environment)
        if carry_post_state:
            environment = dict(environment)
            self._consume_call_updates(environment, prop_node)
        scrut_type = self.whnf(scrutinee.type)
        scrut_head, scrut_type_args = self.spine(scrut_type)
        if (
            scrut_head.kind != "const"
            or not isinstance(scrut_head.value, str)
            or scrut_head.value not in self.unions_by_type
        ):
            raise self.fail(
                "type",
                "'?' operator requires an Option (None/Some) or Result (Err/Ok) union operand",
                prop_node,
            )
        union_info = self.unions_by_type[scrut_head.value]
        if union_info.propagation is None:
            raise self.fail(
                "type",
                "'?' operator requires the standard Option or Result declaration",
                prop_node,
            )
        ok_idx, err_idx = union_info.propagation
        ret_type = self.whnf(target_return_type)
        ret_head, ret_type_args = self.spine(ret_type)
        if (
            ret_head.kind != "const"
            or not isinstance(ret_head.value, str)
            or ret_head.value != scrut_head.value
            or not self._is_propagatable_union(ret_type)
        ):
            raise self.fail(
                "type",
                "'?' propagation requires an enclosing callable or block returning a compatible Option or Result union",
                prop_node,
            )
        inst_payload_types = [
            self._instantiate_generic_type(union_info.generic_vars, scrut_type_args, c.payload_type)
            for c in union_info.constructors
        ]
        err_ctor = union_info.constructors[err_idx]
        err_var = self.fresh(inst_payload_types[err_idx])
        if not err_ctor.fields:
            early_return_term = _apps(_constant(err_ctor.ctor_const), *ret_type_args, _term("unit"))
        else:
            ret_err_type = self._instantiate_generic_type(
                union_info.generic_vars, ret_type_args, err_ctor.payload_type
            )
            self.unify(inst_payload_types[err_idx], ret_err_type)
            early_return_term = _apps(_constant(err_ctor.ctor_const), *ret_type_args, err_var)
        early_env = environment
        if self.active_using_cleanups:
            early_return_term, early_env = self._apply_using_cleanups(
                early_return_term, target_return_type, environment, prop_node
            )
        ok_type = inst_payload_types[ok_idx]
        ok_var = self.fresh(ok_type)
        temp_name = f"__holdfast_prop_{ok_var.value}"
        ok_binding = _Binding(ok_var, ok_type)
        ok_env = dict(environment)
        ok_env[temp_name] = ok_binding
        ok_branch_term = continuation(temp_name, ok_binding, ok_env)
        scrut_var = self.fresh(scrut_type)
        motive_lam = _term("lam", scrut_type, target_return_type, value=scrut_var.value)
        if ok_idx == 0:
            left_lam = _term("lam", ok_type, ok_branch_term, value=ok_var.value)
            right_lam = _term("lam", inst_payload_types[1], early_return_term, value=err_var.value)
        else:
            left_lam = _term("lam", inst_payload_types[0], early_return_term, value=err_var.value)
            right_lam = _term("lam", ok_type, ok_branch_term, value=ok_var.value)
        if carry_post_state:
            post = dict(environment)
            merged = self.mutable_locals & self.entry_env.keys() & early_env.keys() & self.final_ref_bindings.keys()
            for name in sorted(merged):
                on_error, on_success = early_env[name], self.final_ref_bindings[name]
                if on_error.term == on_success.term:
                    post[name] = on_error
                    continue
                self.unify(on_error.type, on_success.type)
                ok_post = _term("lam", ok_type, on_success.term, value=ok_var.value)
                err_post = _term("lam", inst_payload_types[err_idx], on_error.term, value=err_var.value)
                left_post, right_post = (ok_post, err_post) if ok_idx == 0 else (err_post, ok_post)
                motive = _term("lam", scrut_type, on_error.type, value=scrut_var.value)
                term = _term("sum_match", motive, scrutinee.term, left_post, right_post)
                post[name] = _Binding(term, on_error.type)
            self.final_ref_bindings = post
            self.final_return_facts = []
        return _term("sum_match", motive_lam, scrutinee.term, left_lam, right_lam)

    def _elaborate_short_circuit_propagate(
        self: _Elaborator,
        node: Node,
        environment: dict[str, _Binding],
        target_return_type: _Term,
        continuation: Callable[[str, _Binding, dict[str, _Binding]], _Term],
    ) -> _Term:
        if operands := self._pattern_conjuncts(node):
            if self.mutable_locals.intersection(self.entry_env):
                raise self.fail("unsupported", "propagating a pattern guard with borrowed outputs requires "
                                "an explicit control-flow branch", node)
            enclosing_guard = self.guard_value

            def resume_guard(truth: bool, branch: dict[str, _Binding]) -> _Term:
                value = _Binding(_term("bool", value=int(truth)), _BOOL)
                name = f"__holdfast_bool_{self.fresh(_BOOL).value}"
                outer = {key: branch[key] for key in environment}
                saved = self.guard_value
                self.guard_value = enclosing_guard
                try:
                    return continuation(name, value, {**outer, name: value})
                finally:
                    self.guard_value = saved

            resume_node: Node = {
                "kind": "guard_resume", "span": node["span"], "resume": resume_guard, "type": target_return_type,
            }
            guarded = self._guard_conditional(
                node, operands, {**resume_node, "truth": True}, {**resume_node, "truth": False},
                environment,
            )
            return self._check_guard_value(guarded, environment, target_return_type).term
        condition = self.check(self.node(node["left"]), _BOOL, environment)
        branch_env = dict(environment)
        self._consume_call_updates(branch_env, node)

        def resume(value: _Term, extended: dict[str, _Binding]) -> _Term:
            variable = self.fresh(_BOOL)
            name = f"__holdfast_bool_{variable.value}"
            binding = _Binding(variable, _BOOL)
            next_env = {**extended, name: binding}
            body = continuation(name, binding, next_env)
            return _term("let", _BOOL, value, body, value=variable.value)

        def evaluate_right(value_node: Node, extended: dict[str, _Binding]) -> _Term:
            split = self._split_first_propagate(value_node)
            if split is None:
                return resume(self.check(value_node, _BOOL, extended), extended)
            prop, rebuild = split
            return self._elaborate_propagate(
                prop, extended, target_return_type,
                lambda name, _binding, next_env: evaluate_right(
                    rebuild({"kind": "name", "span": prop["span"],
                             "name": {"text": name, "span": prop["span"]}}),
                    next_env,
                ),
            )

        saved_uninit = set(self.uninitialized_out_params)
        branches: list[_Term] = []
        branch_refs: list[dict[str, _Binding]] = []
        branch_uninit: list[set[str]] = []
        for truth in (True, False):
            self.uninitialized_out_params = set(saved_uninit)
            self.active_facts.append(condition if truth else _app(_constant("!"), condition))
            try:
                if truth == (self.operator(node["operator"]) == "&&"):
                    branches.append(evaluate_right(self.node(node["right"]), dict(branch_env)))
                else:
                    branches.append(resume(_term("bool", value=int(truth)), dict(branch_env)))
                branch_refs.append(dict(self.final_ref_bindings))
                branch_uninit.append(set(self.uninitialized_out_params))
            finally:
                self.active_facts.pop()
        self.uninitialized_out_params = branch_uninit[0] | branch_uninit[1]
        self.final_ref_bindings = dict(branch_env)
        for name in branch_refs[0].keys() & branch_refs[1].keys():
            then_binding, else_binding = branch_refs[0][name], branch_refs[1][name]
            self.final_ref_bindings[name] = (then_binding if then_binding.term == else_binding.term else _Binding(
                self.whnf(_term("if", then_binding.type, condition, then_binding.term, else_binding.term)),
                then_binding.type
            ))
        return _term("if", target_return_type, condition, *branches)
