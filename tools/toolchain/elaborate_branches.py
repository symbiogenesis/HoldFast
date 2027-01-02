# SPDX-License-Identifier: Apache-2.0
"""Check branch conditions, pattern bindings and joins of guarded values."""

from collections.abc import Callable, Collection
from typing import TYPE_CHECKING, cast

from toolchain.ast import HoldFastError
from toolchain.elaborate_types import (
    _BOOL,
    _NAT,
    _PROP,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _Pattern,
    _Term,
    _term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _BranchesMixin:
    def _branch_guard(
        self: _Elaborator, condition: _Term, truth: bool, *, stable_alias: bool = False,
    ) -> tuple[_Binding, ...]:
        if not self.in_executable_function and self.current_induction is None:
            return ()
        cond_w = self.resolve(condition)
        if ((cond_w.kind == "var" and self.whnf(self.types[cast("int", cond_w.value)]) == _BOOL)
                or (stable_alias and self.whnf(cond_w).kind in {"if", "bool_match", "nat_match"})):
            prop = _apps(_constant("Eq"), _BOOL, cond_w, _term("bool", value=int(truth)))
            return (_Binding(self.fresh(prop), prop),)
        head, _ = self.spine(cond_w)
        if head.kind != "const" or not isinstance(head.value, str):
            return ()
        cname = head.value
        if cname not in {
            "<=", "<", ">=", ">", "eq_nat", "ne_nat",
            "eq_bool", "ne_bool", "&&", "||", "!", "==>", "<==>",
        } and cname not in self.imported_postconditions and not cname.startswith(
            ("int_le_", "int_lt_", "int_ge_", "int_gt_", "int_eq_", "int_ne_")
        ):
            return ()
        prop = _apps(_constant("Eq"), _BOOL, cond_w, _term("bool", value=int(truth)))
        return (_Binding(self.fresh(prop), prop),)

    def _stable_guard_alias(
        self: _Elaborator, node: Node, environment: dict[str, _Binding],
    ) -> bool:
        operand = self._unwrap_group(node)
        if operand["kind"] != "name":
            return False
        name = self.name(operand["name"])
        return (name in environment and name not in self.mutable_locals
                and name not in self.local_borrows and name not in self.indexed_local_borrows)

    def _branch_value(
        self: _Elaborator, value_type: _Term, condition: _Term, then_branch: _Term, else_branch: _Term,
        then_guard: tuple[_Binding, ...], else_guard: tuple[_Binding, ...],
    ) -> _Term:
        if then_guard and else_guard:
            positive, negative = then_guard[0], else_guard[0]
            then_guard_id, else_guard_id = cast("int", positive.term.value), cast("int", negative.term.value)
            if then_guard_id in self.free(then_branch) or else_guard_id in self.free(else_branch):
                # Dependent elimination supplies the equality for the selected arm.
                bit = self.fresh(_BOOL)
                premise = _apps(_constant("Eq"), _BOOL, condition, bit)
                motive = _term("lam", _BOOL, self.pi(premise, value_type), value=bit.value)
                match = _term(
                    "bool_match", motive, condition,
                    _term("lam", positive.type, then_branch, value=then_guard_id),
                    _term("lam", negative.type, else_branch, value=else_guard_id),
                )
                return _app(match, _apps(_constant("Refl"), _BOOL, condition))
        return _term("if", value_type, condition, then_branch, else_branch)

    @staticmethod
    def _unwrap_group(node: Node) -> Node:
        while node["kind"] == "group" and isinstance(node.get("value"), dict):
            node = cast("Node", node["value"])
        return node

    def _conjuncts(self: _Elaborator, condition: Node) -> list[Node]:
        pending = [condition]
        operands: list[Node] = []
        while pending:
            operand = self._unwrap_group(pending.pop())
            if operand["kind"] == "binary" and self.operator(operand["operator"]) == "&&":
                pending.extend((self.node(operand["right"]), self.node(operand["left"])))
            else:
                operands.append(operand)
        return operands

    def _pattern_conjuncts(self: _Elaborator, condition: Node) -> list[Node]:
        """Find the positive pattern tests on a short-circuit conjunction's spine."""
        operands = self._conjuncts(condition)
        return operands if len(operands) > 1 and any(op["kind"] == "is" for op in operands) else []

    def _binding_guard(
        self: _Elaborator, node: Node, condition: Node, consequent: Node,
        environment: dict[str, _Binding], expected: _Term, *, fallback_truth: bool, prefer_bool: bool = False,
    ) -> _Term | None:
        operands = self._conjuncts(condition)
        if not any(op["kind"] == "is" and self._pattern_names(self.node(op["pattern"])) for op in operands):
            return None
        fallback: Node = {"kind": "bool", "span": node["span"], "value": fallback_truth}
        if prefer_bool:
            # Keep decidable guards as Boolean case splits for bounded span proofs.
            conditional = self._guard_conditional(node, operands, consequent, fallback, environment)
            saved = self.snapshot_metas()
            try:
                boolean = self._check_guard_value(conditional, environment, _BOOL)
            except HoldFastError as error:
                if error.kind not in {"type", "unsupported"}:
                    raise
                self.restore_metas(saved)
            else:
                return _apps(_constant("Eq"), _BOOL, boolean.term, _term("bool", value=1))
        if expected == _PROP:
            consequent = {"kind": "guard_proposition", "span": consequent["span"], "value": consequent}
            fallback = {"kind": "guard_proposition", "span": fallback["span"], "value": fallback}
        guarded = self._guard_conditional(node, operands, consequent, fallback, environment)
        return self._check_guard_value(guarded, environment, expected).term

    @staticmethod
    def _guard_environment(scope: Node, environment: dict[str, _Binding]) -> dict[str, _Binding]:
        return {name: environment[name] for name in cast("tuple[str, ...]", scope["locals"])}

    def _leave_statement_scope(
        self: _Elaborator, visible: Collection[str], environment: dict[str, _Binding],
    ) -> dict[str, _Binding]:
        for name in environment.keys() - visible:
            self.mutable_locals.discard(name)
            self.var_local_depths.pop(name, None)
            self.readonly_in_params.discard(name)
            self.local_borrows.pop(name, None)
            self.indexed_local_borrows.pop(name, None)
            self.slice_views.pop(name, None)
            self.slice_view_own_updates.pop(name, None)
            self.local_value_regions.pop(name, None)
        return {name: binding for name, binding in environment.items() if name in visible}

    def _guard_conditional(
        self: _Elaborator, site: Node, operands: list[Node], then_branch: Node, else_branch: Node,
        environment: dict[str, _Binding],
    ) -> Node:
        # A failed test evaluates the fallback in the scope from before the guard.
        fallback: Node = {
            "kind": "guard_scope", "span": else_branch["span"], "locals": tuple(environment), "value": else_branch,
        }
        result = then_branch
        for operand in reversed(operands):
            result = {"kind": "if_expression", "span": site["span"], "condition": operand, "then": result, "else": fallback}
        return result

    def _guard_block_state(
        self: _Elaborator, node: Node, environment: dict[str, _Binding],
    ) -> _Binding:
        mutable = set(self.mutable_locals)
        try:
            after, control = self._elaborate_non_returning_block(
                self.node(node["body"]), environment, cast("tuple[_Binding, ...]", node["facts"]),
            )
        finally:
            self.mutable_locals = mutable
        cast("set[str]", node["remaining"]).update(self.uninitialized_out_params)
        cast("set[str | None]", node["exits"]).add(control)
        control_code = {None: 0, "break": 1, "continue": 2}[control]
        result = _Binding(_term("nat", value=control_code), _NAT)
        return self._pack_guard_state(cast("tuple[str, ...]", node["mutable"]), after, result)

    @staticmethod
    def _pack_guard_state(names: tuple[str, ...], after: dict[str, _Binding], result: _Binding) -> _Binding:
        for name in reversed(names):
            value = after[name]
            result = _Binding(
                _term("pair", value.type, result.type, value.term, result.term),
                _term("prod", value.type, result.type),
            )
        return result

    def _unpack_guard_state(
        self: _Elaborator, names: tuple[str, ...], environment: dict[str, _Binding], result: _Binding,
    ) -> tuple[dict[str, _Binding], _Binding]:
        after = dict(environment)
        for name in names:
            value_type, tail_type = result.type.args
            after[name] = _Binding(self.whnf(_apps(_constant("Fst"), value_type, tail_type, result.term)), value_type)
            result = _Binding(self.whnf(_apps(_constant("Snd"), value_type, tail_type, result.term)), tail_type)
        return after, result

    def _guard_non_returning(
        self: _Elaborator, statement: Node, operands: list[Node], environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> tuple[dict[str, _Binding], str | None]:
        names = tuple(name for name in environment if name in self.mutable_locals)
        remaining: set[str] = set()
        exits: set[str | None] = set()

        def state(raw: object) -> Node:
            body = [] if raw is None else [self.node(raw)]
            return {
                "kind": "guard_block_state", "span": statement["span"], "mutable": names, "facts": facts,
                "body": {"kind": "block", "span": statement["span"], "statements": body},
                "remaining": remaining, "exits": exits,
            }

        expr = self._guard_conditional(
            statement, operands, state(statement["then"]), state(statement["else"]), environment,
        )
        result = self.if_expression(expr, environment)
        self.uninitialized_out_params = remaining
        after, result = self._unpack_guard_state(names, environment, result)
        if len(exits) == 1:
            return after, next(iter(exits))
        control = self.whnf(result.term)
        if control.kind == "nat":
            return after, {0: None, 1: "break", 2: "continue"}[cast("int", control.value)]
        for code, outcome in ((0, None), (1, "break"), (2, "continue")):
            if self._prove_bool_precondition(_apps(_constant("eq_nat"), control, _term("nat", value=code)), after):
                return after, outcome
        raise self.fail("unsupported", "symbolic pattern-dependent loop control requires the full frontend", statement)

    def _guard_return(
        self: _Elaborator, statement: Node, operands: list[Node], environment: dict[str, _Binding],
        expected: _Term | None, facts: tuple[_Binding, ...],
    ) -> _Binding:
        names = tuple(name for name in self.entry_env if name in self.mutable_locals and name in environment)

        def branch(raw: object) -> Node:
            return {"kind": "guard_return", "span": statement["span"], "body": self.node(raw),
                    "mutable": names, "expected": expected, "facts": facts}

        guarded = self._guard_conditional(
            statement, operands, branch(statement["then"]), branch(statement["else"]), environment,
        )
        packed = self.if_expression(guarded, environment)
        self.final_ref_bindings, result = self._unpack_guard_state(names, environment, packed)
        self.final_return_facts = []
        return result

    def _pattern_matches_concretely(self: _Elaborator, pat: _Pattern, term: _Term) -> bool:
        w = self.whnf(term)
        if pat.kind == "wild":
            return True
        if pat.kind == "bool":
            return w.kind == "bool" and bool(w.value) == pat.value
        if pat.kind == "zero":
            return w.kind == "nat" and w.value == 0
        if pat.kind == "succ":
            return w.kind == "nat" and cast("int", w.value) > 0
        if pat.kind == "int_lit":
            return w.kind == "int" and w.value == pat.value
        if pat.kind == "char":
            return w.kind == "char" and w.value == pat.value
        if pat.kind == "pair" and w.kind == "pair":
            return (
                self._pattern_matches_concretely(pat.args[0], w.args[2])
                and self._pattern_matches_concretely(pat.args[1], w.args[3])
            )
        if pat.kind == "record":
            rinfo = self.records[cast("str", pat.value)]
            head, args = self.spine(w)
            if head == _constant(rinfo.ctor_const):
                payload_args = args[len(rinfo.generic_vars) :]
                if not rinfo.fields:
                    return True
                return all(
                    self._pattern_matches_concretely(sp, pa)
                    for sp, pa in zip(pat.args, payload_args, strict=True)
                )
        if pat.kind == "union":
            uinfo, uctor = self.union_ctors[cast("str", pat.value)]
            head, args = self.spine(w)
            if head == _constant(uctor.ctor_const):
                payload_args = args[len(uinfo.generic_vars) :]
                if not uctor.fields:
                    return True
                return all(
                    self._pattern_matches_concretely(sp, pa)
                    for sp, pa in zip(pat.args, payload_args, strict=True)
                )
        return False

    def _pattern_refuted_concretely(self: _Elaborator, pat: _Pattern, term: _Term) -> bool:
        w = self.whnf(term)
        if pat.kind == "bool" and w.kind == "bool":
            return bool(w.value) != pat.value
        if pat.kind == "zero" and w.kind == "nat":
            return cast("int", w.value) != 0
        if pat.kind == "succ" and w.kind == "nat":
            return cast("int", w.value) == 0
        if pat.kind == "int_lit" and w.kind == "int":
            return w.value != pat.value
        if pat.kind == "char" and w.kind == "char":
            return w.value != pat.value
        if pat.kind == "pair" and w.kind == "pair":
            return (
                self._pattern_refuted_concretely(pat.args[0], w.args[2])
                or self._pattern_refuted_concretely(pat.args[1], w.args[3])
            )
        if pat.kind == "record":
            rinfo = self.records[cast("str", pat.value)]
            head, args = self.spine(w)
            if head == _constant(rinfo.ctor_const):
                payload_args = args[len(rinfo.generic_vars) :]
                if not rinfo.fields:
                    return False
                return any(
                    self._pattern_refuted_concretely(sp, pa)
                    for sp, pa in zip(pat.args, payload_args, strict=True)
                )
        if pat.kind == "union":
            uinfo, uctor = self.union_ctors[cast("str", pat.value)]
            head, _ = self.spine(w)
            if head.kind == "const" and any(head == _constant(c.ctor_const) for c in uinfo.constructors):
                return head != _constant(uctor.ctor_const)
        return False

    def _bind_concrete_pattern(
        self: _Elaborator, pat: _Pattern, current: _Binding, extended: dict[str, _Binding], *, is_var: bool
    ) -> None:
        for name in pat.names:
            if is_var:
                self.mutable_locals.add(name)
            else:
                self.mutable_locals.discard(name)
            extended[name] = current
        w = self.whnf(current.term)
        if pat.kind == "succ" and w.kind == "nat":
            pred_b = _Binding(_term("nat", value=cast("int", w.value) - 1), _NAT)
            self._bind_concrete_pattern(pat.args[0], pred_b, extended, is_var=is_var)
        elif pat.kind == "pair":
            prod_type = self.whnf(current.type)
            left_type, right_type = prod_type.args
            if w.kind == "pair":
                left_term, right_term = w.args[2], w.args[3]
            else:
                left_term = _apps(_constant("Fst"), left_type, right_type, current.term)
                right_term = _apps(_constant("Snd"), left_type, right_type, current.term)
            self._bind_concrete_pattern(pat.args[0], _Binding(left_term, left_type), extended, is_var=is_var)
            self._bind_concrete_pattern(pat.args[1], _Binding(right_term, right_type), extended, is_var=is_var)
        elif pat.kind == "record":
            rec_ty = self.whnf(current.type)
            _, type_args = self.spine(rec_ty)
            rinfo = self.records[cast("str", pat.value)]
            _, args = self.spine(w)
            payload_args = args[len(rinfo.generic_vars) :]
            for idx, (sp, rf) in enumerate(zip(pat.args, rinfo.fields, strict=True)):
                fty = self._instantiate_record_field_type(rinfo, type_args, idx, current.term)
                val_term = (
                    payload_args[idx]
                    if idx < len(payload_args) and len(payload_args) == len(rinfo.fields)
                    else _apps(_constant(rf.proj_const), *type_args, current.term)
                )
                self._bind_concrete_pattern(sp, _Binding(val_term, fty), extended, is_var=is_var)
        elif pat.kind == "union":
            uinfo, uctor = self.union_ctors[cast("str", pat.value)]
            _, type_args = self.spine(self.whnf(current.type))
            _, args = self.spine(w)
            payload_args = args[len(uinfo.generic_vars) :]
            for idx, (sp, pa) in enumerate(zip(pat.args, payload_args, strict=False)):
                fty = self._instantiate_generic_type(uinfo.generic_vars, type_args, uctor.fields[idx].type)
                self._bind_concrete_pattern(sp, _Binding(pa, fty), extended, is_var=is_var)

    def _bind_symbolic_pattern(
        self: _Elaborator, pat: _Pattern, current: _Binding, extended: dict[str, _Binding], *, is_var: bool
    ) -> None:
        for name in pat.names:
            if is_var:
                self.mutable_locals.add(name)
            else:
                self.mutable_locals.discard(name)
            extended[name] = current
        if pat.kind == "succ":
            pred_v = self.fresh(_NAT)
            self._bind_symbolic_pattern(pat.args[0], _Binding(pred_v, _NAT), extended, is_var=is_var)
        elif pat.kind == "pair":
            prod_type = self.whnf(current.type)
            left_type, right_type = prod_type.args
            left_v = self.fresh(left_type)
            right_v = self.fresh(right_type)
            self._bind_symbolic_pattern(pat.args[0], _Binding(left_v, left_type), extended, is_var=is_var)
            self._bind_symbolic_pattern(pat.args[1], _Binding(right_v, right_type), extended, is_var=is_var)
        elif pat.kind == "record":
            rec_ty = self.whnf(current.type)
            _, type_args = self.spine(rec_ty)
            rinfo = self.records[cast("str", pat.value)]
            for idx, sp in enumerate(pat.args):
                fty = self._instantiate_record_field_type(rinfo, type_args, idx, current.term)
                fv = self.fresh(fty)
                self._bind_symbolic_pattern(sp, _Binding(fv, fty), extended, is_var=is_var)
        elif pat.kind == "union":
            uinfo, uctor = self.union_ctors[cast("str", pat.value)]
            _, type_args = self.spine(self.whnf(current.type))
            for idx, sp in enumerate(pat.args):
                fty = self._instantiate_generic_type(uinfo.generic_vars, type_args, uctor.fields[idx].type)
                fv = self.fresh(fty)
                self._bind_symbolic_pattern(sp, _Binding(fv, fty), extended, is_var=is_var)

    def _sum_match_result(
        self: _Elaborator,
        status_term: _Term,
        status_type: _Term,
        result_type: _Term,
        on_left: Callable[[_Term], _Term],
        on_right: Callable[[_Term], _Term],
    ) -> _Term:
        left_type, right_type = status_type.args
        scrut_var = self.fresh(status_type)
        motive_lam = _term("lam", status_type, result_type, value=scrut_var.value)
        left_var = self.fresh(left_type)
        right_var = self.fresh(right_type)
        left_lam = _term("lam", left_type, on_left(left_var), value=left_var.value)
        right_lam = _term("lam", right_type, on_right(right_var), value=right_var.value)
        return _term("sum_match", motive_lam, status_term, left_lam, right_lam)

    def branch(self: _Elaborator, node: Node, environment: dict[str, _Binding], expected: _Term | None,
               *, facts: tuple[_Binding, ...] = ()) -> _Binding:
        if node["kind"] == "block":
            return self.block(node, environment, expected, facts=facts)
        return self.block(
            {"kind": "block", "span": node["span"], "statements": [node]},
            environment,
            expected,
            facts=facts,
        )

    def _if_is(
        self: _Elaborator,
        is_node: Node,
        then_node: Node,
        else_node: Node,
        environment: dict[str, _Binding],
        expected: _Term | None = None,
        *,
        expression_branches: bool = True,
        facts: tuple[_Binding, ...] = (),
        site_node: Node,
    ) -> _Binding:
        pat_node = self.node(is_node["pattern"])
        if pat_node["kind"] == "not_pattern":
            is_node = {**is_node, "pattern": self.node(pat_node["pattern"])}
            then_node, else_node = else_node, then_node
        visited_arms: set[int] = set()
        if expression_branches:
            synthetic: Node = {
                "kind": "match_expression",
                "span": site_node["span"],
                "value": is_node["value"],
                "motive": None,
                "cases": [
                    {
                        "kind": "expression_case",
                        "span": then_node["span"],
                        "pattern": is_node["pattern"],
                        "value": then_node,
                    },
                    {
                        "kind": "expression_case",
                        "span": else_node["span"],
                        "pattern": {"kind": "wildcard_pattern", "span": else_node["span"]},
                        "value": else_node,
                    },
                ],
            }
            result = self.match(
                synthetic,
                environment,
                expected,
                expression_arms=True,
                facts=facts,
                refine_scrutinee=True,
                visited_arms=visited_arms,
                synthetic=True,
            )
            if 1 not in visited_arms:
                self.check(else_node, result.type, environment)
            return result
        then_stmts = self.nodes(then_node["statements"]) if then_node["kind"] == "block" else [then_node]
        else_stmts = self.nodes(else_node["statements"]) if else_node["kind"] == "block" else [else_node]
        synthetic = {
            "kind": "match",
            "span": site_node["span"],
            "value": is_node["value"],
            "motive": None,
            "cases": [
                {
                    "kind": "case",
                    "span": then_node["span"],
                    "pattern": is_node["pattern"],
                    "statements": then_stmts,
                },
                {
                    "kind": "case",
                    "span": else_node["span"],
                    "pattern": {"kind": "wildcard_pattern", "span": else_node["span"]},
                    "statements": else_stmts,
                },
            ],
        }
        result = self.match(
            synthetic,
            environment,
            expected,
            expression_arms=False,
            facts=facts,
            refine_scrutinee=True,
            visited_arms=visited_arms,
            synthetic=True,
        )
        if 1 not in visited_arms:
            self.branch(else_node, environment, result.type, facts=facts)
        return result

    def if_expression(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], expected: _Term | None = None
    ) -> _Binding:
        self.site = node
        cond_raw = self.node(node["condition"])
        cond_unwrapped = self._unwrap_group(cond_raw)
        then_node = self.node(node["then"])
        else_node = self.node(node["else"])
        if operands := self._pattern_conjuncts(cond_raw):
            guarded = self._guard_conditional(node, operands, then_node, else_node, environment)
            return self._check_guard_value(guarded, environment, expected)
        if cond_unwrapped["kind"] == "is":
            return self._if_is(
                cond_unwrapped,
                then_node,
                else_node,
                environment,
                expected,
                expression_branches=True,
                site_node=node,
            )
        synthetic: Node = {
            "kind": "match_expression",
            "span": node["span"],
            "value": cond_raw,
            "motive": None,
            "cases": [
                {
                    "kind": "expression_case",
                    "span": then_node["span"],
                    "pattern": {"kind": "bool_pattern", "span": cond_raw["span"], "value": True},
                    "value": then_node,
                },
                {
                    "kind": "expression_case",
                    "span": else_node["span"],
                    "pattern": {"kind": "bool_pattern", "span": cond_raw["span"], "value": False},
                    "value": else_node,
                },
            ],
        }
        return self.match(
            synthetic,
            environment,
            expected,
            expression_arms=True,
            refine_scrutinee=True,
            expected_scrutinee_type=_BOOL,
            synthetic=True,
        )

    def _check_guard_value(
        self: _Elaborator, guarded: Node, environment: dict[str, _Binding], expected: _Term | None,
    ) -> _Binding:
        if self.last_call_updates:
            raise self.fail("unsupported", "evaluate the earlier mutable loan call in a separate statement", guarded)
        saved = self.guard_value
        self.guard_value = True
        try:
            if expected is not None:
                return _Binding(self.check(guarded, expected, environment), expected)
            return self.expression(guarded, environment)
        finally:
            self.guard_value = saved

    def _is_expression(self: _Elaborator, node: Node, environment: dict[str, _Binding]) -> _Binding:
        self.site = node
        pat_node = self.node(node["pattern"])
        negate = pat_node["kind"] == "not_pattern"
        if negate:
            pat_node = self.node(pat_node["pattern"])
        synthetic: Node = {
            "kind": "match_expression",
            "span": node["span"],
            "value": node["value"],
            "motive": None,
            "cases": [
                {
                    "kind": "expression_case",
                    "span": pat_node["span"],
                    "pattern": pat_node,
                    "value": {"kind": "bool", "span": pat_node["span"], "value": not negate},
                },
                {
                    "kind": "expression_case",
                    "span": node["span"],
                    "pattern": {"kind": "wildcard_pattern", "span": pat_node["span"]},
                    "value": {"kind": "bool", "span": node["span"], "value": negate},
                },
            ],
        }
        return self.match(synthetic, environment, _BOOL, expression_arms=True, synthetic=True)
