# SPDX-License-Identifier: Apache-2.0
"""Type unary, arithmetic and comparison operators, including structural equality."""

from typing import TYPE_CHECKING, cast

from toolchain import elaborate_refinements
from toolchain.ast import DiagnosticRule, HoldFastError
from toolchain.elaborate_flow_lints import report, short_circuit
from toolchain.elaborate_holes import observe_clause
from toolchain.elaborate_types import (
    _BOOL,
    _CHAR,
    _INT_SPECS,
    _NAT,
    _UNIT,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _int_term,
    _IntSpec,
    _parse_numeric_magnitude,
    _Term,
    _term,
    runtime_site,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _OperatorsMixin:
    def _is_unsuffixed_int_expr(self: _Elaborator, node: Node) -> bool:
        kind = node["kind"]
        if kind == "nat":
            return cast("str", node.get("suffix", "")) == ""
        if kind == "group":
            return self._is_unsuffixed_int_expr(self.node(node["value"]))
        if kind == "unary" and isinstance(node.get("operator"), dict):
            op = cast("Node", node["operator"]).get("text")
            if op in {"-", "~"}:
                return self._is_unsuffixed_int_expr(self.node(node["value"]))
        if kind == "binary" and isinstance(node.get("operator"), dict):
            op = cast("Node", node["operator"]).get("text")
            if op in {"+", "-", "*", "/", "%", "&", "|", "^"}:
                return self._is_unsuffixed_int_expr(self.node(node["left"])) and self._is_unsuffixed_int_expr(
                    self.node(node["right"])
                )
        return False

    def _elaborate_unary(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], *, expected_int: _Term | None = None
    ) -> _Binding:
        if isinstance(node["operator"], dict) and node["operator"].get("text") in {"in", "shared_ref"}:
            bmode = cast("str", node["operator"]["text"])
            val_node = self.node(node["value"])
            if self._is_indexed_borrow_target(self._unwrap_group(val_node)):
                _, projected = self._resolve_indexed_local_borrow("in", self._unwrap_group(val_node), environment, node)
                return projected
            _, _, projected = self._resolve_local_borrow_target(
                bmode, val_node, environment, node
            )
            return projected
        if isinstance(node["operator"], dict) and node["operator"].get("text") == "ref":
            val_node = self.node(node["value"])
            if self._is_indexed_borrow_target(self._unwrap_group(val_node)):
                _, projected = self._resolve_indexed_local_borrow("ref", self._unwrap_group(val_node), environment, node)
                return projected
            _, _, projected = self._resolve_local_borrow_target(
                "ref", val_node, environment, node
            )
            return projected
        if isinstance(node["operator"], dict) and node["operator"].get("text") == "move":
            if self.in_inline_proof:
                raise self.fail("type", "an erased proof cannot move a runtime value", node)
            target_node = self._unwrap_group(self.node(node["value"]))
            if target_node["kind"] == "index":
                raise self.fail(
                    "type",
                    "cannot move a projected field or element out of its owning container (partial-owner-move-unsupported)",
                    node,
                )
            if target_node["kind"] == "member":
                split = self._split_member_path(target_node)
                if split is None:
                    raise self.fail(
                        "type",
                        "cannot move a projected field or element out of its owning container (partial-owner-move-unsupported)",
                        node,
                    )
                return self._record_partial_field_move(split[0], split[1], environment, node)
            if target_node["kind"] == "pipe_placeholder":
                vname = "$"
                if vname not in environment:
                    raise self.fail("name", "'$' pipeline placeholder is only valid on the right-hand side of '|>'", target_node)
                self._check_path_not_moved(vname, (), node)
                self.partially_moved_fields.setdefault(vname, set()).add(())
                return environment[vname]
            if target_node["kind"] != "name":
                raise self.fail(
                    "type",
                    "'move' requires a named local or owned parameter binding",
                    node,
                )
            vname = self.name(target_node["name"])
            if vname == "this":
                raise self.fail("type", "cannot move borrowed receiver 'this'", node)
            if vname in self.active_using_names:
                raise self.fail(
                    "type",
                    f"cannot move or consume resource '{vname}' managed by an enclosing 'using' block",
                    node,
                )
            if vname not in environment:
                if vname in self.globals:
                    raise self.fail(
                        "type",
                        f"cannot move constant or top-level declaration '{vname}'",
                        node,
                    )
                self.lookup(vname, environment)
            binding = environment[vname]
            if binding.constant:
                raise self.fail("type", f"cannot move constant binding '{vname}'", node)
            if vname in self.uninitialized_out_params:
                raise self.fail("type", f"cannot move uninitialized 'out' parameter '{vname}'", node)
            if vname in self.local_borrows:
                raise self.fail(
                    "type",
                    f"cannot move through local borrow '{vname}' (move-through-loan-unsupported)",
                    node,
                )
            if vname in self.readonly_in_params or self._is_readonly_span(binding.term):
                raise self.fail("type", f"cannot move borrowed 'in' parameter '{vname}'", node)
            if vname in self.out_param_names or (
                binding.term.kind == "var" and cast("int", binding.term.value) in self.ref_parameters
            ):
                raise self.fail("type", f"cannot move borrowed 'ref' or 'out' parameter '{vname}'", node)
            if vname in self.frozen_collections:
                raise self.fail(
                    "type",
                    f"cannot move collection '{vname}' while it is traversed by 'foreach'",
                    node,
                )
            lifted_set = self.lifted_invariants.get(vname)
            if lifted_set is not None and len(lifted_set) > 0:
                clause_n = min(lifted_set)
                raise self.fail(
                    "type",
                    f"cannot move record '{vname}' while invariant '{clause_n}' is lifted",
                    node,
                )
            return binding
        operator = self.operator(node["operator"])
        operand_node = self.node(node["value"])
        if operator == "!":
            value = self.check(operand_node, _BOOL, environment)
            return _Binding(_app(_constant("!"), value), _BOOL)
        if operator == "-" and operand_node["kind"] == "nat":
            suffix = cast("str", operand_node["suffix"])
            mag = _parse_numeric_magnitude(cast("str", operand_node["value"]))
            val = -mag
            if suffix:
                canonical = "u8" if suffix == "byte" else suffix
                spec = _INT_SPECS.get(canonical)
            else:
                spec = self._int_spec(expected_int) if expected_int is not None else None
            if spec is None:
                raise self.fail(
                    "type",
                    "negative integer literal requires a signed integer type annotation or suffix",
                    node,
                )
            if not spec.signed:
                raise self.fail("type", f"unsigned integer type '{spec.name}' does not support negation", node)
            if not spec.min_val <= val <= spec.max_val:
                raise self.fail(
                    "type",
                    f"integer literal {val} is out of range for '{spec.name}' ({spec.min_val}..{spec.max_val})",
                    node,
                )
            if not suffix:
                self.contextual_literal_types[cast("list[int]", operand_node["span"])[0]] = spec.name
            return _Binding(_int_term(spec, val), spec.const)
        if operator in {"-", "~"}:
            if expected_int is not None and self._int_spec(expected_int) is not None:
                operand = _Binding(self.check(operand_node, expected_int, environment), expected_int)
            else:
                operand = self.expression(operand_node, environment)
            spec = self._int_spec(operand.type)
            if spec is None:
                raise self.fail(
                    "type",
                    f"unary operator '{operator}' requires a fixed-width integer operand",
                    node,
                )
            if operator == "~":
                site = cast("list[int]", cast("Node", node["operator"])["span"])[0]
                self.integer_operations[site] = (operator, spec.name)
                return _Binding(_app(_constant(f"int_not_{spec.name}"), operand.term), spec.const)
            if not spec.signed:
                raise self.fail(
                    "type",
                    f"unsigned integer type '{spec.name}' does not support unary negation; use WrappingNeg if modular negation is intended",
                    node,
                )
            facts = self._expand_bool_facts([*self.active_facts, *self._fact_bool_terms((), environment)])
            o_lo, o_hi, o_ne = self._term_bounds(operand.term, spec, facts)
            if (
                o_lo <= o_hi
                and o_lo <= spec.min_val <= o_hi
                and spec.min_val not in o_ne
                and not self._prove_comparison("ne", spec, operand.term, _int_term(spec, spec.min_val), facts)
            ):
                raise self.fail(
                    "type",
                    f"signed negation on '{spec.name}' may overflow at {spec.name}.Min; "
                    f"prove operand != {spec.name}.Min or use WrappingNeg, SaturatingNeg or CheckedNeg",
                    node,
                )
            return self._certify_word_operation("neg", spec, (operand.term,), environment, node)
        raise self.fail("unsupported", f"prefix '{operator}' is unsupported")

    def _elaborate_binary(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], *, expected_int: _Term | None = None
    ) -> _Binding:
        operator = self.operator(node["operator"])
        left_node = self.node(node["left"])
        right_node = self.node(node["right"])
        if operator == "&&" and (operands := self._pattern_conjuncts(node)):
            literal: Node = {"kind": "bool", "span": node["span"], "value": True}
            guarded = self._guard_conditional(
                node, operands, literal, {**literal, "value": False}, environment,
            )
            return self._check_guard_value(guarded, environment, _BOOL)
        if operator == "==>":
            guarded = self._binding_guard(node, left_node, right_node, environment, _BOOL, fallback_truth=True)
            if guarded is not None:
                return _Binding(guarded, _BOOL)
        if operator in {"&&", "||", "==>", "<==>"}:
            left_b = _Binding(self.check(left_node, _BOOL, environment), _BOOL)
            short_circuit(self, right_node, operator, left_b.term, environment)
            if operator in {"&&", "||", "==>"}:
                prior_writes = len(self.last_call_updates)
                prior_uninit = set(self.uninitialized_out_params)
                self.active_facts.append(self._negate_bool_term(left_b.term) if operator == "||" else left_b.term)
                try:
                    right_b = _Binding(self.check(right_node, _BOOL, environment), _BOOL)
                finally:
                    self.active_facts.pop()
                self.uninitialized_out_params.update(prior_uninit)
                if len(self.last_call_updates) > prior_writes:
                    writes = self.last_call_updates[prior_writes:]
                    del self.last_call_updates[prior_writes:]
                    then_updates, else_updates = ([], writes) if operator == "||" else (writes, [])
                    self._join_operand_updates(environment, right_node, left_b.term, then_updates, else_updates)
            else:
                right_b = _Binding(self.check(right_node, _BOOL, environment), _BOOL)
            return _Binding(_apps(_constant(operator), left_b.term, right_b.term), _BOOL)
        expected_spec = self._int_spec(expected_int) if expected_int is not None else None
        if expected_spec is not None and operator in {"+", "-", "*", "/", "%", "&", "|", "^"}:
            left = _Binding(self.check(left_node, expected_spec.const, environment), expected_spec.const)
            right = _Binding(self.check(right_node, expected_spec.const, environment), expected_spec.const)
        elif self._is_unsuffixed_int_expr(left_node) and not self._is_unsuffixed_int_expr(right_node):
            right = self.expression(right_node, environment)
            if self._int_spec(right.type) is not None:
                left = _Binding(self.check(left_node, right.type, environment), right.type)
            else:
                left = self.expression(left_node, environment)
        elif self._is_unsuffixed_int_expr(right_node) and not self._is_unsuffixed_int_expr(left_node):
            left = self.expression(left_node, environment)
            if self._int_spec(left.type) is not None:
                right = _Binding(self.check(right_node, left.type, environment), left.type)
            else:
                right = self.expression(right_node, environment)
        else:
            left = self.expression(left_node, environment)
            right = self.expression(right_node, environment)
        if operator in {"==", "!=", "<", "<=", ">", ">="}:
            comparison = self._elaborate_comparison_pair(
                operator,
                cast("Node", node["operator"]),
                left,
                right,
                left_node,
                right_node,
                node,
            )
            if len(self.comparison_sites) < elaborate_refinements.MAX_COMPARISONS:
                self.comparison_sites[id(comparison.term)] = (comparison.term, runtime_site(node)[1:], operator)
            return comparison
        return self._numeric_binary(node, operator, left, right, environment)

    def _numeric_binary(
        self: _Elaborator, node: Node, operator: str, left: _Binding, right: _Binding,
        environment: dict[str, _Binding],
    ) -> _Binding:
        if self._int_spec(left.type) is not None or self._int_spec(right.type) is not None:
            self.unify(left.type, right.type)
            spec = cast("_IntSpec", self._int_spec(left.type))
            site = cast("list[int]", cast("Node", node["operator"])["span"])[0]
            self.integer_operations[site] = (operator, spec.name)
            if operator in {"&", "|", "^"}:
                bit_map = {"&": "and", "|": "or", "^": "xor"}
                return _Binding(
                    _apps(_constant(f"int_{bit_map[operator]}_{spec.name}"), left.term, right.term), spec.const
                )
            if operator in {"+", "-", "*", "/", "%"}:
                try:
                    self._check_int_arith_precondition(operator, spec, left.term, right.term, environment, node)
                except HoldFastError as error:
                    if error.rule == DiagnosticRule.NONZERO_DIVISOR:
                        elaborate_refinements.divisor(self, error, node, right.term, environment)
                    observe_clause(self, error, "representability", node, left.term, environment,
                                   arithmetic=(operator, spec, right.term))
                    raise
                arith_map = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem"}
                return self._certify_word_operation(arith_map[operator], spec, (left.term, right.term), environment, node)
            raise self.fail("type", f"operator '{operator}' is not defined on integer type '{spec.name}'", node)
        if operator in {"&", "|", "^"}:
            raise self.fail(
                "type",
                f"bitwise operator '{operator}' requires a fixed-width integer operand; Nat does not support bitwise operations",
                node,
            )
        binding = self.globals.get(operator)
        if binding is None:
            raise self.fail("unsupported", f"operator '{operator}' is unsupported")
        signature = self.whnf(binding.type)
        self.unify(left.type, signature.args[0])
        signature = self.whnf(signature.args[1])
        self.unify(right.type, signature.args[0])
        if operator == "-":
            condition = _apps(_constant("<="), right.term, left.term)
            if not self._prove_bool_precondition(condition, environment):
                error = self.fail(
                    "type",
                    "Nat subtraction requires proof that the left operand is at least the right operand. "
                    "Use Nat.SaturatingSub to clamp at zero",
                    cast("Node", node["operator"]),
                    rule=DiagnosticRule.NAT_SUBTRACTION_BOUND,
                )
                observe_clause(self, error, "representability", node, condition, environment)
                raise error
        elif operator in {"/", "%"}:
            condition = _apps(_constant("ne_nat"), right.term, _term("nat", value=0))
            if not self._prove_bool_precondition(condition, environment):
                operation = "division" if operator == "/" else "remainder"
                error = self.fail(
                    "type", f"Nat {operation} requires proof of a nonzero divisor", cast("Node", node["operator"]),
                    rule=DiagnosticRule.NONZERO_DIVISOR,
                )
                elaborate_refinements.divisor(self, error, node, right.term, environment)
                observe_clause(self, error, "representability", node, condition, environment)
                raise error
        return _Binding(_apps(binding.term, left.term, right.term), signature.args[1])

    def _elaborate_comparison_pair(
        self: _Elaborator,
        operator: str,
        op_node: Node,
        left: _Binding,
        right: _Binding,
        left_node: Node,
        right_node: Node,
        site_node: Node,
    ) -> _Binding:
        if operator in {"==", "!="}:
            self.unify(left.type, right.type)
            operand_type = self.whnf(left.type)
            if operand_type == _BOOL and any(
                self._unwrap_group(operand)["kind"] == "bool" for operand in (left_node, right_node)
            ):
                report(
                    self,
                    "HOLDFAST103",
                    op_node,
                    "Boolean literal comparison is redundant; prefer direct Boolean logic",
                )
            int_spec = self._int_spec(operand_type)
            if int_spec is not None:
                op_name = f"int_{'eq' if operator == '==' else 'ne'}_{int_spec.name}"
                return _Binding(_apps(_constant(op_name), left.term, right.term), _BOOL)
            if operand_type in {_NAT, _BOOL, _CHAR, _UNIT}:
                op_map = {
                    (_NAT, "=="): "eq_nat",
                    (_NAT, "!="): "ne_nat",
                    (_BOOL, "=="): "eq_bool",
                    (_BOOL, "!="): "ne_bool",
                    (_CHAR, "=="): "char_eq",
                    (_CHAR, "!="): "char_ne",
                    (_UNIT, "=="): "eq_unit",
                    (_UNIT, "!="): "ne_unit",
                }
                return _Binding(_apps(_constant(op_map[(operand_type, operator)]), left.term, right.term), _BOOL)
            eq_term = self._structural_eq_bool(operand_type, left.term, right.term, site_node)
            if operator == "!=":
                return _Binding(_app(_constant("!"), eq_term), _BOOL)
            return _Binding(eq_term, _BOOL)
        if self.whnf(left.type) == _CHAR or self.whnf(right.type) == _CHAR:
            self.unify(left.type, right.type)
            cmp_map = {"<": "char_lt", "<=": "char_le", ">": "char_gt", ">=": "char_ge"}
            return _Binding(_apps(_constant(cmp_map[operator]), left.term, right.term), _BOOL)
        if self._int_spec(left.type) is not None or self._int_spec(right.type) is not None:
            self.unify(left.type, right.type)
            spec = cast("_IntSpec", self._int_spec(left.type))
            site = cast("list[int]", op_node["span"])[0]
            self.integer_operations[site] = (operator, spec.name)
            cmp_map = {"<": "lt", "<=": "le", ">": "gt", ">=": "ge"}
            return _Binding(_apps(_constant(f"int_{cmp_map[operator]}_{spec.name}"), left.term, right.term), _BOOL)
        binding = self.globals.get(operator)
        if binding is None:
            raise self.fail("unsupported", f"operator '{operator}' is unsupported")
        signature = self.whnf(binding.type)
        self.unify(left.type, signature.args[0])
        signature = self.whnf(signature.args[1])
        self.unify(right.type, signature.args[0])
        return _Binding(_apps(binding.term, left.term, right.term), signature.args[1])

    def _elaborate_comparison_chain(
        self: _Elaborator, node: Node, environment: dict[str, _Binding],
    ) -> _Binding:
        self.site = node
        operand_nodes = self.nodes(node["operands"])
        op_nodes = cast("list[Node]", node["operators"])
        operators = [self.operator(op_node) for op_node in op_nodes]
        if len(operators) < 2 or len(operand_nodes) != len(operators) + 1:
            raise self.fail("protocol", "comparison_chain requires at least two operators and one more operand", node)
        if "!=" in operators:
            raise self.fail("type", "chained comparisons cannot include '!='", node)
        has_asc = any(op in {"<", "<="} for op in operators)
        has_desc = any(op in {">", ">="} for op in operators)
        if has_asc and has_desc:
            raise self.fail(
                "type",
                "chained comparisons must be monotonic (use '<'/'<=' with '==' or '>'/'>=' with '==')",
                node,
            )

        enclosing_updates = self.last_call_updates
        self.last_call_updates = []
        chain_env = dict(environment)
        chain_updates: list[tuple[Node, _Binding, _Term | None]] = []
        chain_int_type: _Term | None = None
        pre_op1: tuple[_Binding, list[tuple[Node, _Binding, _Term | None]]] | None = None

        first_typed = next((idx for idx, opnd in enumerate(operand_nodes) if not self._is_unsuffixed_int_expr(opnd)), None)
        if first_typed == 1:
            self.last_call_updates = []
            op1_b = self.expression(operand_nodes[1], chain_env)
            op1_updates = list(self.last_call_updates)
            self.last_call_updates = []
            if self._int_spec(op1_b.type) is not None:
                chain_int_type = self.whnf(op1_b.type)
            pre_op1 = (op1_b, op1_updates)
        elif first_typed is not None and first_typed >= 2:
            unwrapped_typed = self._unwrap_group(operand_nodes[first_typed])
            if unwrapped_typed["kind"] in {"name", "member"}:
                saved_updates = list(self.last_call_updates)
                self.last_call_updates = []
                try:
                    peek_b = self.expression(operand_nodes[first_typed], chain_env)
                    if not self.last_call_updates and self._int_spec(peek_b.type) is not None:
                        chain_int_type = self.whnf(peek_b.type)
                finally:
                    self.last_call_updates = saved_updates

        eval_bindings: list[_Binding] = []
        mids: list[_Term | None] = [None] * len(operand_nodes)
        cmps: list[_Term] = []
        subst_map: list[tuple[int, _Term]] = []
        pushed_facts = 0
        try:
            for idx, opnd in enumerate(operand_nodes):
                if idx >= 2:
                    fact = cmps[-1]
                    for mid_id, actual_term in subst_map:
                        fact = self.substitute(fact, mid_id, actual_term)
                    self.active_facts.append(fact)
                    pushed_facts += 1
                if idx == 1 and pre_op1 is not None:
                    b, op_updates = pre_op1
                else:
                    self.last_call_updates = []
                    if chain_int_type is not None and self._is_unsuffixed_int_expr(opnd):
                        b = _Binding(self.check(opnd, chain_int_type, chain_env), chain_int_type)
                    else:
                        b = self.expression(opnd, chain_env)
                    op_updates = list(self.last_call_updates)
                    self.last_call_updates = []
                if idx < 2 and op_updates:
                    self._apply_call_updates(chain_env, opnd, op_updates)
                    chain_updates.extend(op_updates)
                elif idx >= 2 and op_updates:
                    raise self.fail(
                        "unsupported",
                        "chained comparison short-circuit operand cannot mutate a loan",
                        opnd,
                    )
                if chain_int_type is None and self._int_spec(b.type) is not None:
                    chain_int_type = self.whnf(b.type)
                eval_bindings.append(b)
                if 1 <= idx <= len(operand_nodes) - 2 and b.term.kind not in {"var", "int", "nat", "bool"}:
                    mid_var = self.fresh(b.type)
                    mids[idx] = mid_var
                    subst_map.append((cast("int", mid_var.value), b.term))
                if idx >= 1:
                    link_idx = idx - 1
                    lhs_term = mids[link_idx]
                    lhs_b = _Binding(lhs_term, eval_bindings[link_idx].type) if lhs_term is not None else eval_bindings[link_idx]
                    rhs_term = mids[idx]
                    rhs_b = _Binding(rhs_term, b.type) if rhs_term is not None else b
                    cmp_b = self._elaborate_comparison_pair(
                        operators[link_idx],
                        op_nodes[link_idx],
                        lhs_b,
                        rhs_b,
                        operand_nodes[link_idx],
                        opnd,
                        node,
                    )
                    cmps.append(cmp_b.term)
        finally:
            for _ in range(pushed_facts):
                self.active_facts.pop()
            self.last_call_updates = enclosing_updates

        self.last_call_updates = [*enclosing_updates, *chain_updates]
        acc = cmps[-1]
        for j in range(len(operators) - 2, -1, -1):
            mid_var = mids[j + 1]
            conj = _apps(_constant("&&"), cmps[j], acc)
            if mid_var is None:
                acc = conj
            else:
                acc = _app(_term("lam", eval_bindings[j + 1].type, conj, value=mid_var.value), eval_bindings[j + 1].term)
        return _Binding(acc, _BOOL)

    def _structural_eq_bool(
        self: _Elaborator, operand_type: _Term, left_term: _Term, right_term: _Term, node: Node
    ) -> _Term:
        ty_w = self.whnf(operand_type)
        int_spec = self._int_spec(ty_w)
        if int_spec is not None:
            return _apps(_constant(f"int_eq_{int_spec.name}"), left_term, right_term)
        if ty_w == _NAT:
            return _apps(_constant("eq_nat"), left_term, right_term)
        if ty_w == _BOOL:
            return _apps(_constant("eq_bool"), left_term, right_term)
        if ty_w == _CHAR:
            return _apps(_constant("char_eq"), left_term, right_term)
        if ty_w == _UNIT:
            return _apps(_constant("eq_unit"), left_term, right_term)
        if ty_w.kind == "prod":
            t1, t2 = ty_w.args[0], ty_w.args[1]
            l1 = _apps(_constant("Fst"), t1, t2, left_term)
            r1 = _apps(_constant("Fst"), t1, t2, right_term)
            l2 = _apps(_constant("Snd"), t1, t2, left_term)
            r2 = _apps(_constant("Snd"), t1, t2, right_term)
            return _apps(
                _constant("&&"),
                self._structural_eq_bool(t1, l1, r1, node),
                self._structural_eq_bool(t2, l2, r2, node),
            )
        head, targs = self.spine(ty_w)
        if head == _constant("Vec") and len(targs) == 2:
            elem_t, len_t = targs
            seq_l = _apps(_constant("Vec_Model"), elem_t, len_t, left_term)
            seq_r = _apps(_constant("Vec_Model"), elem_t, len_t, right_term)
            return self._structural_eq_bool(_app(_constant("Seq"), elem_t), seq_l, seq_r, node)
        if head == _constant("Seq") and len(targs) == 1:
            elem_t = targs[0]
            vx = self.fresh(elem_t)
            vy = self.fresh(elem_t)
            eq_body = self._structural_eq_bool(elem_t, vx, vy, node)
            eq_lam = _term("lam", elem_t, _term("lam", elem_t, eq_body, value=vy.value), value=vx.value)
            return _apps(_constant("Seq_Eq"), elem_t, eq_lam, left_term, right_term)
        if head.kind == "const" and isinstance(head.value, str) and head.value in self.records_by_type:
            rinfo = self.records_by_type[head.value]
            if rinfo.is_dependent:
                raise self.fail(
                    "unsupported",
                    f"Boolean equality is not supported on dependent record '{rinfo.name}'",
                    node,
                )
            if not rinfo.fields:
                return _apps(_constant("eq_unit"), _term("unit"), _term("unit"))
            conj: _Term | None = None
            for rf in rinfo.fields:
                f_ty = self._instantiate_record_type(rinfo, targs, rf.type)
                l_f = _apps(_constant(rf.proj_const), *targs, left_term)
                r_f = _apps(_constant(rf.proj_const), *targs, right_term)
                step_eq = self._structural_eq_bool(f_ty, l_f, r_f, node)
                conj = step_eq if conj is None else _apps(_constant("&&"), conj, step_eq)
            return cast("_Term", conj)
        if head.kind == "const" and isinstance(head.value, str) and head.value in self.unions_by_type:
            uinfo = self.unions_by_type[head.value]
            if any(c.is_dependent for c in uinfo.constructors):
                raise self.fail(
                    "unsupported",
                    f"Boolean equality is not supported on dependent union '{uinfo.name}'",
                    node,
                )
            suffix_inst = [
                self._instantiate_generic_type(uinfo.generic_vars, targs, st)
                for st in uinfo.suffix_types
            ]
            payload_inst = [
                self._instantiate_generic_type(uinfo.generic_vars, targs, uc.payload_type)
                for uc in uinfo.constructors
            ]

            def match_union_step(idx: int, l_rem: _Term, r_rem: _Term) -> _Term:
                p_ty = payload_inst[idx]
                s_ty = suffix_inst[idx]
                if idx == len(uinfo.constructors) - 1:
                    if len(uinfo.constructors) == 1 and len(uinfo.constructors[0].fields) == 1:
                        f0_ty = self._instantiate_generic_type(
                            uinfo.generic_vars, targs, uinfo.constructors[0].fields[0].type
                        )
                        l_f0 = _apps(_constant("Fst"), f0_ty, _UNIT, l_rem)
                        r_f0 = _apps(_constant("Fst"), f0_ty, _UNIT, r_rem)
                        return self._structural_eq_bool(f0_ty, l_f0, r_f0, node)
                    return self._structural_eq_bool(p_ty, l_rem, r_rem, node)
                rest_ty = suffix_inst[idx + 1]
                l_motive_v = self.fresh(s_ty)
                l_motive = _term("lam", s_ty, _BOOL, value=l_motive_v.value)
                ll_v = self.fresh(p_ty)
                lr_v = self.fresh(rest_ty)
                r_motive_v1 = self.fresh(s_ty)
                r_motive1 = _term("lam", s_ty, _BOOL, value=r_motive_v1.value)
                rl_v1 = self.fresh(p_ty)
                rr_v1 = self.fresh(rest_ty)
                left_arm_body = _term(
                    "sum_match",
                    r_motive1,
                    r_rem,
                    _term("lam", p_ty, self._structural_eq_bool(p_ty, ll_v, rl_v1, node), value=rl_v1.value),
                    _term("lam", rest_ty, _term("bool", value=0), value=rr_v1.value),
                )
                r_motive_v2 = self.fresh(s_ty)
                r_motive2 = _term("lam", s_ty, _BOOL, value=r_motive_v2.value)
                rl_v2 = self.fresh(p_ty)
                rr_v2 = self.fresh(rest_ty)
                right_arm_body = _term(
                    "sum_match",
                    r_motive2,
                    r_rem,
                    _term("lam", p_ty, _term("bool", value=0), value=rl_v2.value),
                    _term("lam", rest_ty, match_union_step(idx + 1, lr_v, rr_v2), value=rr_v2.value),
                )
                return _term(
                    "sum_match",
                    l_motive,
                    l_rem,
                    _term("lam", p_ty, left_arm_body, value=ll_v.value),
                    _term("lam", rest_ty, right_arm_body, value=lr_v.value),
                )

            return match_union_step(0, left_term, right_term)
        raise self.fail(
            "unsupported",
            "Boolean equality is defined only on Nat, bool, char, Unit, fixed-width integers, tuples, Vec, Seq, and non-dependent records/unions",
            node,
        )
