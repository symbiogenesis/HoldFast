# SPDX-License-Identifier: Apache-2.0
"""Bounded equational reasoning, congruence closure, and proof-block elaboration for HoldFast."""

from collections import deque
from collections.abc import Iterator
from typing import TYPE_CHECKING, cast

from toolchain import elaborate_refinements
from toolchain.ast import DiagnosticRule, HoldFastError
from toolchain.elaborate_existentials import ExistentialScope, introduce
from toolchain.elaborate_flow_lints import observe
from toolchain.elaborate_holes import MAX_ASSERTION_COMPARISON_BYTES, HoleInspection
from toolchain.elaborate_quantifiers import universal_instances
from toolchain.elaborate_ranges import prove_range
from toolchain.elaborate_types import (
    _BOOL,
    _CHAR,
    _HAS_META,
    _INT_SPECS,
    _NAT,
    _PROP,
    _SORT,
    _U8,
    _UNIT,
    MAX_DEPTH,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _int_term,
    _Term,
    _term,
)
from toolchain.proof_certificates import (
    FiniteDomainCaseProver,
    FixedWidthIntOrderProver,
    NatAffineProver,
    NatAffineSearchLimitError,
    NatDifferenceLogicProver,
    NatPolynomialEqualityProver,
    PropositionalPrechecker,
    VersionedEGraph,
    compose_equalities,
    compose_order_chain,
)
from toolchain.slotted_egraph import SlottedEGraph, SlottedExpr, SlottedRewriteRule

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


_MAX_NAT_BOUND_JOINS = 256
_MAX_EXPLICIT_MATCH_STEPS = 8
_MAX_EXPLICIT_MATCH_DEPTH = 16


class _ProofsMixin:
    def constant_value(self: _Elaborator, node: Node, environment: dict[str, _Binding]) -> tuple[_Binding, _Term]:
        previous = self.static_forbidden
        # Check the whole initializer under surrounding bindings, keeping fresh callable locals distinct.
        self.static_forbidden = (set() if previous is None else previous) | {
            id(binding) for binding in environment.values() if not binding.constant}
        try:
            value_type = self.type(self.node(node["type"]), environment)
            self._check_freezable_type(value_type)
            initializer = self.node(node["value"])
            value = self.check(initializer, value_type, environment)
            self._classify_phase("", initializer, executable=True)
            self.complete(value)
            available = set().union(*(self.free(binding.term) for binding in environment.values()
                                      if binding.constant))
            dependencies = self.free(value) | self.free(value_type)
            if not dependencies <= available:
                raise self.fail("type", "constant initializer is not a closed static value", node)
            marked = _term("static", value_type, value)
            if dependencies:
                result = marked
            elif node["kind"] == "constant_local":
                result = self.whnf(marked)
            else:
                result = self._freeze_static(value_type, value)
            return _Binding(result, value_type, constant=True), value
        finally:
            self.static_forbidden = previous

    def _try_unify(self: _Elaborator, left: _Term, right: _Term) -> bool:
        trace = self.unfolding_trace
        if trace is not None and trace.shadow is not None and not trace.shadow.reference:
            return trace.shadow.unify(self, left, right)
        error = self._unification_error(left, right)
        if error is not None and error.kind != "type":
            raise error
        return error is None

    def _unification_error(self: _Elaborator, left: _Term, right: _Term) -> HoldFastError | None:
        saved = self.snapshot_metas()
        try:
            self.unify(left, right)
        except HoldFastError as error:
            self.restore_metas(saved)
            return error
        return None

    def convertible(self: _Elaborator, left: _Term, right: _Term) -> bool:
        if left == right:
            return True
        return self._try_unify(left, right)

    def _match_meta_pattern(self: _Elaborator, pattern: _Term, target: _Term) -> bool:
        p = self.resolve(pattern)
        t = self.resolve(target)
        if p == t:
            return True
        if p.kind == "meta" or t.kind == "meta":
            return self._try_unify(p, t)
        if (
            p.kind == t.kind
            and p.value == t.value
            and len(p.args) == len(t.args)
            and p.kind not in {"pi", "lam", "let"}
        ):
            saved = self.snapshot_metas()
            if all(self._match_meta_pattern(pa, ta) for pa, ta in zip(p.args, t.args, strict=True)):
                return True
            self.restore_metas(saved)
        return self._try_unify(p, t)

    def _is_prop_type(self: _Elaborator, value_type: _Term) -> bool:
        if value_type in {_PROP, _NAT, _BOOL, _UNIT, _CHAR, _SORT}:
            return False
        if value_type.kind in {"const", "app"}:
            head, _ = self.spine(value_type)
            if head == _constant("Eq"):
                return True
            if (
                head.kind == "const"
                and isinstance(head.value, str)
                and (
                    head.value in _INT_SPECS
                    or head.value in {"Span", "Vec", "Fin", "TextBuilder", "Seq", "Slots"}
                    or head.value in self.records_by_type
                    or head.value in self.unions_by_type
                )
            ):
                return False
        return self.whnf(self.infer(value_type)) == _PROP

    def _extract_equality(self: _Elaborator, prop: _Term) -> tuple[_Term, _Term, _Term] | None:
        head, args = self.spine(self.resolve(prop))
        if head == _constant("Eq") and len(args) == 3:
            return args[0], args[1], args[2]
        head, args = self.spine(self.whnf(prop))
        if head == _constant("Eq") and len(args) == 3:
            return args[0], args[1], args[2]
        return None

    def _replace_subterm(
        self: _Elaborator, term: _Term, eq_type: _Term, u: _Term, z: _Term, depth: int = 0
    ) -> tuple[_Term, bool]:
        if depth > 6:
            return term, False
        term = self.resolve(term)
        if term == u or (
            depth <= 3 and self._try_unify(self.infer(term), eq_type) and self._try_unify(term, u)
        ):
            return z, True
        if term.kind not in {"pi", "lam", "let"} and term.args:
            new_args: list[_Term] = []
            any_rep = False
            for arg in term.args:
                n_arg, rep = self._replace_subterm(arg, eq_type, u, z, depth + 1)
                new_args.append(n_arg)
                any_rep = any_rep or rep
            if any_rep:
                return _Term(term.kind, term.value, tuple(new_args)), True
        if depth <= 2:
            whnf_term = self.whnf(term)
            if whnf_term != term and whnf_term.kind != "if":
                return self._replace_subterm(whnf_term, eq_type, u, z, depth + 1)
        return term, False

    def _try_congruence(
        self: _Elaborator,
        goal_type: _Term,
        lhs: _Term,
        rhs: _Term,
        eq_type: _Term,
        u: _Term,
        v: _Term,
        proof_term: _Term,
    ) -> _Term | None:
        saved = self.snapshot_metas()
        if not (self._try_unify(self.infer(goal_type), _SORT)
                and self._try_unify(self.infer(eq_type), _SORT)):
            self.restore_metas(saved)
            return None
        z = self.fresh(eq_type)
        z_id = cast("int", z.value)

        def build_ctx(sub_l: _Term, sub_r: _Term) -> tuple[_Term | None, bool]:
            sub_l = self.resolve(sub_l)
            sub_r = self.resolve(sub_r)
            if sub_l == u and sub_r == v:
                return z, True
            if (sub_l != lhs or sub_r != rhs) and (
                self._try_unify(self.infer(sub_l), eq_type)
                and self._try_unify(sub_l, u)
                and self._try_unify(sub_r, v)
            ):
                return z, True
            if (sub_l.kind == sub_r.kind
                    and sub_l.value == sub_r.value
                    and len(sub_l.args) == len(sub_r.args)
                    and sub_l.kind not in {"pi", "lam", "let"}):
                child_ctxs: list[_Term] = []
                any_replaced = False
                ok = True
                for c_l, c_r in zip(sub_l.args, sub_r.args, strict=True):
                    c_ctx, c_rep = build_ctx(c_l, c_r)
                    if c_ctx is None:
                        ok = False
                        break
                    child_ctxs.append(c_ctx)
                    any_replaced = any_replaced or c_rep
                if ok and any_replaced:
                    return _Term(sub_l.kind, sub_l.value, tuple(child_ctxs)), True
            whnf_l = self.whnf(sub_l)
            whnf_r = self.whnf(sub_r)
            if (whnf_l != sub_l or whnf_r != sub_r) and (
                whnf_l.kind == whnf_r.kind
                and whnf_l.value == whnf_r.value
                and len(whnf_l.args) == len(whnf_r.args)
                and whnf_l.kind not in {"pi", "lam", "let"}
            ):
                child_ctxs = []
                any_replaced = False
                ok = True
                for c_l, c_r in zip(whnf_l.args, whnf_r.args, strict=True):
                    c_ctx, c_rep = build_ctx(c_l, c_r)
                    if c_ctx is None:
                        ok = False
                        break
                    child_ctxs.append(c_ctx)
                    any_replaced = any_replaced or c_rep
                if ok and any_replaced:
                    return _Term(whnf_l.kind, whnf_l.value, tuple(child_ctxs)), True
            if self._try_unify(sub_l, sub_r):
                return sub_l, False
            return None, False

        ctx, replaced = build_ctx(lhs, rhs)
        if replaced and ctx is not None and ctx != z:
            fn = _term("lam", eq_type, ctx, value=z.value)
            return _apps(_constant("Congr"), eq_type, goal_type, u, v, fn, proof_term)
        self.restore_metas(saved)
        if not (self._try_unify(self.infer(goal_type), _SORT)
                and self._try_unify(self.infer(eq_type), _SORT)):
            self.restore_metas(saved)
            return None
        ctx_l, rep_l = (
            self._replace_subterm(lhs, eq_type, u, z) if u.kind != "bool" else (lhs, False)
        )
        if rep_l and ctx_l != z and self._try_unify(self.substitute(ctx_l, z_id, v), rhs):
            fn = _term("lam", eq_type, ctx_l, value=z.value)
            return _apps(_constant("Congr"), eq_type, goal_type, u, v, fn, proof_term)
        self.restore_metas(saved)
        if not (self._try_unify(self.infer(goal_type), _SORT)
                and self._try_unify(self.infer(eq_type), _SORT)):
            self.restore_metas(saved)
            return None
        ctx_r, rep_r = (
            self._replace_subterm(rhs, eq_type, v, z) if v.kind != "bool" else (rhs, False)
        )
        if rep_r and ctx_r != z and self._try_unify(self.substitute(ctx_r, z_id, u), lhs):
            fn = _term("lam", eq_type, ctx_r, value=z.value)
            return _apps(_constant("Congr"), eq_type, goal_type, u, v, fn, proof_term)
        self.restore_metas(saved)
        return None

    def _try_congruence_trans(
        self: _Elaborator,
        goal_type: _Term,
        lhs: _Term,
        rhs: _Term,
        eq_type: _Term,
        u: _Term,
        v: _Term,
        proof_term: _Term,
        edges: list[tuple[int, _Term, _Term, _Term]],
    ) -> _Term | None:
        if not edges:
            return None
        saved = self.snapshot_metas()
        if not (self._try_unify(self.infer(goal_type), _SORT)
                and self._try_unify(self.infer(eq_type), _SORT)):
            self.restore_metas(saved)
            return None
        z = self.fresh(eq_type)
        z_id = cast("int", z.value)
        ctx_l, rep_l = self._replace_subterm(lhs, eq_type, u, z)
        if rep_l and ctx_l != z:
            mid = self.substitute(ctx_l, z_id, v)
            fn = _term("lam", eq_type, ctx_l, value=z.value)
            congr_p = _apps(_constant("Congr"), eq_type, goal_type, u, v, fn, proof_term)
            for _, eu, ev, ep in edges:
                step_saved = self.snapshot_metas()
                if self._try_unify(eu, mid) and self._try_unify(ev, rhs):
                    return _apps(_constant("Trans"), goal_type, lhs, mid, rhs, congr_p, ep)
                self.restore_metas(step_saved)
                congr2 = self._try_congruence(goal_type, mid, rhs, goal_type, eu, ev, ep)
                if congr2 is not None:
                    return _apps(_constant("Trans"), goal_type, lhs, mid, rhs, congr_p, congr2)
        self.restore_metas(saved)
        if not (self._try_unify(self.infer(goal_type), _SORT)
                and self._try_unify(self.infer(eq_type), _SORT)):
            self.restore_metas(saved)
            return None
        ctx_r, rep_r = self._replace_subterm(rhs, eq_type, v, z)
        if rep_r and ctx_r != z:
            mid = self.substitute(ctx_r, z_id, u)
            fn = _term("lam", eq_type, ctx_r, value=z.value)
            congr_p = _apps(_constant("Congr"), eq_type, goal_type, u, v, fn, proof_term)
            for _, eu, ev, ep in edges:
                step_saved = self.snapshot_metas()
                if self._try_unify(eu, lhs) and self._try_unify(ev, mid):
                    return _apps(_constant("Trans"), goal_type, lhs, mid, rhs, ep, congr_p)
                self.restore_metas(step_saved)
                congr1 = self._try_congruence(goal_type, lhs, mid, goal_type, eu, ev, ep)
                if congr1 is not None:
                    return _apps(_constant("Trans"), goal_type, lhs, mid, rhs, congr1, congr_p)
        self.restore_metas(saved)
        return None

    def _equality_edges(
        self: _Elaborator, goal_type: _Term, facts: tuple[_Binding, ...]
    ) -> list[tuple[int, _Term, _Term, _Term]]:
        edges: list[tuple[int, _Term, _Term, _Term]] = []
        for idx, fact in enumerate(facts):
            extracted = self._extract_equality(fact.type)
            if extracted is None:
                continue
            eq_type, u, v = extracted
            if not self._try_unify(eq_type, goal_type):
                continue
            edges.append((idx, u, v, fact.term))
            if u != v:
                edges.append((idx, v, u, _apps(_constant("Symm"), goal_type, u, v, fact.term)))
        return edges

    def _chain_sequence(
        self: _Elaborator, goal_type: _Term, lhs: _Term, rhs: _Term, sequence: tuple[_Binding, ...]
    ) -> _Term | None:
        if len(sequence) < 2:
            return None
        saved = self.snapshot_metas()
        steps: list[tuple[_Term, _Term, _Term]] = []
        current = lhs
        for fact in sequence:
            extracted = self._extract_equality(fact.type)
            if extracted is None:
                self.restore_metas(saved)
                return None
            eq_type, u, v = extracted
            if not self._try_unify(eq_type, goal_type):
                self.restore_metas(saved)
                return None
            if u == current:
                steps.append((u, v, fact.term))
                current = v
            elif v == current:
                steps.append((v, u, _apps(_constant("Symm"), goal_type, u, v, fact.term)))
                current = u
            elif self._try_unify(u, current):
                steps.append((current, v, fact.term))
                current = v
            elif self._try_unify(v, current):
                steps.append((current, u, _apps(_constant("Symm"), goal_type, u, v, fact.term)))
                current = u
            else:
                congr = None
                if self._try_unify(self.infer(eq_type), _SORT) and self._try_unify(self.infer(goal_type), _SORT):
                    z = self.fresh(eq_type)
                    z_id = cast("int", z.value)
                    ctx_u, rep_u = self._replace_subterm(current, eq_type, u, z)
                    if rep_u and ctx_u != z:
                        next_t = self.substitute(ctx_u, z_id, v)
                        fn = _term("lam", eq_type, ctx_u, value=z.value)
                        congr = (
                            current,
                            next_t,
                            _apps(_constant("Congr"), eq_type, goal_type, u, v, fn, fact.term),
                        )
                    elif u != v:
                        ctx_v, rep_v = self._replace_subterm(current, eq_type, v, z)
                        if rep_v and ctx_v != z:
                            next_t = self.substitute(ctx_v, z_id, u)
                            fn = _term("lam", eq_type, ctx_v, value=z.value)
                            sym_p = _apps(_constant("Symm"), eq_type, u, v, fact.term)
                            congr = (
                                current,
                                next_t,
                                _apps(_constant("Congr"), eq_type, goal_type, v, u, fn, sym_p),
                            )
                if congr is not None:
                    steps.append(congr)
                    current = congr[1]
                else:
                    self.restore_metas(saved)
                    return None
        if current != rhs and not self._try_unify(current, rhs):
            self.restore_metas(saved)
            return None
        return compose_equalities(goal_type, [lhs, *(v for _, v, _ in steps)], [p for _, _, p in steps])

    def _expand_fact_bindings(
        self: _Elaborator, facts: tuple[_Binding, ...]
    ) -> tuple[_Binding, ...]:
        expanded: list[_Binding] = []

        def add_fact(fact: _Binding, depth: int = 0) -> None:
            expanded.append(fact)
            if depth > 8:
                return
            if fact.type.kind == "and":
                left, right = fact.type.args
                add_fact(_Binding(_apps(_constant("AndLeft"), left, right, fact.term), left), depth + 1)
                add_fact(_Binding(_apps(_constant("AndRight"), left, right, fact.term), right), depth + 1)
                return
            extracted = self._extract_equality(fact.type)
            if extracted is None:
                return
            eq_type, lhs, rhs = extracted
            if self.whnf(eq_type) != _BOOL:
                return
            rhs_w = self.whnf(rhs)
            lhs_r = self.resolve(lhs)
            head, args = self.spine(lhs_r)
            if rhs_w == _term("bool", value=1):
                if head != _constant("&&") or len(args) != 2:
                    lhs_w = self.whnf(lhs_r)
                    head_w, args_w = self.spine(lhs_w)
                    if head_w == _constant("&&") and len(args_w) == 2:
                        head, args = head_w, args_w
                if head == _constant("&&") and len(args) == 2:
                    a, b = args
                    left_fact = _Binding(
                        _apps(_constant("holdfast_and_left"), a, b, fact.term),
                        _apps(_constant("Eq"), _BOOL, a, _term("bool", value=1)),
                    )
                    right_fact = _Binding(
                        _apps(_constant("holdfast_and_right"), a, b, fact.term),
                        _apps(_constant("Eq"), _BOOL, b, _term("bool", value=1)),
                    )
                    add_fact(left_fact, depth + 1)
                    add_fact(right_fact, depth + 1)
                    return
                if (
                    head.kind == "const"
                    and isinstance(head.value, str)
                    and head.value.startswith("int_eq_")
                    and len(args) == 2
                ):
                    spec = _INT_SPECS.get(head.value[len("int_eq_") :])
                    if spec is not None:
                        tag = _term("nat", value=spec.tag)
                        expanded.append(
                            _Binding(
                                _apps(_constant("holdfast_int_eq_true"), tag, args[0], args[1], fact.term),
                                _apps(_constant("Eq"), spec.const, args[0], args[1]),
                            )
                        )
                elif head in {_constant("eq_bool"), _constant("<==>")} and len(args) == 2:
                    expanded.append(
                        _Binding(
                            _apps(_constant("holdfast_eq_bool_true"), args[0], args[1], fact.term),
                            _apps(_constant("Eq"), _BOOL, args[0], args[1]),
                        )
                    )
            elif rhs_w == _term("bool", value=0):
                if head != _constant("||") or len(args) != 2:
                    lhs_w = self.whnf(lhs_r)
                    head_w, args_w = self.spine(lhs_w)
                    if head_w == _constant("||") and len(args_w) == 2:
                        head, args = head_w, args_w
                if head == _constant("||") and len(args) == 2:
                    a, b = args
                    left_fact = _Binding(
                        _apps(_constant("holdfast_or_false_l"), a, b, fact.term),
                        _apps(_constant("Eq"), _BOOL, a, _term("bool", value=0)),
                    )
                    right_fact = _Binding(
                        _apps(_constant("holdfast_or_false_r"), a, b, fact.term),
                        _apps(_constant("Eq"), _BOOL, b, _term("bool", value=0)),
                    )
                    add_fact(left_fact, depth + 1)
                    add_fact(right_fact, depth + 1)
                    return
                if (
                    head.kind == "const"
                    and isinstance(head.value, str)
                    and head.value.startswith("int_gt_")
                    and len(args) == 2
                ):
                    spec_name = head.value[len("int_gt_") :]
                    spec = _INT_SPECS.get(spec_name)
                    if spec is not None:
                        tag = _term("nat", value=spec.tag)
                        expanded.append(
                            _Binding(
                                _apps(_constant("holdfast_int_le_of_gt_false"), tag, args[0], args[1], fact.term),
                                _apps(
                                    _constant("Eq"),
                                    _BOOL,
                                    _apps(_constant(f"int_le_{spec_name}"), args[0], args[1]),
                                    _term("bool", value=1),
                                ),
                            )
                        )

        for f in facts:
            add_fact(f)
        return tuple(expanded)

    def _store_slice_offset(self: _Elaborator, st: _Term, depth: int = 0) -> _Term:
        if depth > MAX_DEPTH:
            return _app(_constant("holdfast_store_slice_offset"), st)
        st_r = self.resolve(st)
        head, args = self.spine(st_r)
        if head == _constant("holdfast_bs_empty") and not args:
            return _int_term(_INT_SPECS["usize"], 0)
        if head == _constant("holdfast_bs_slice") and len(args) == 3:
            return args[0]
        if head == _constant("holdfast_bs_write") and len(args) == 3:
            return self._store_slice_offset(args[2], depth + 1)
        if head == _constant("holdfast_bs_fill") and len(args) == 4:
            return self._store_slice_offset(args[3], depth + 1)
        if head == _constant("holdfast_bs_copy") and len(args) == 5:
            return self._store_slice_offset(args[4], depth + 1)
        return _app(_constant("holdfast_store_slice_offset"), st_r)

    def _shift_store_offsets(self: _Elaborator, off: _Term, st: _Term, depth: int = 0) -> _Term:
        if depth > MAX_DEPTH:
            return _apps(_constant("holdfast_bs_shift"), off, st)
        st_r = self.resolve(st)
        head, args = self.spine(st_r)
        if head == _constant("holdfast_bs_empty") and not args:
            return _constant("holdfast_bs_empty")
        if head == _constant("holdfast_bs_slice") and len(args) == 3:
            return args[2]
        if head == _constant("holdfast_bs_write") and len(args) == 3:
            return _apps(
                _constant("holdfast_bs_write"),
                self.whnf(_apps(_constant("int_add_usize"), off, args[0])),
                args[1],
                self._shift_store_offsets(off, args[2], depth + 1),
            )
        if head == _constant("holdfast_bs_fill") and len(args) == 4:
            return _apps(
                _constant("holdfast_bs_fill"),
                self.whnf(_apps(_constant("int_add_usize"), off, args[0])),
                args[1],
                args[2],
                self._shift_store_offsets(off, args[3], depth + 1),
            )
        if head == _constant("holdfast_bs_copy") and len(args) == 5:
            return _apps(
                _constant("holdfast_bs_copy"),
                self.whnf(_apps(_constant("int_add_usize"), off, args[0])),
                args[1],
                args[2],
                args[3],
                self._shift_store_offsets(off, args[4], depth + 1),
            )
        return _apps(_constant("holdfast_bs_shift"), off, st_r)

    def _span_store_term(self: _Elaborator, span: _Term, depth: int = 0) -> _Term:
        if depth > MAX_DEPTH:
            return _apps(_constant("holdfast_Span_Store"), _U8, span)
        span_r = self.whnf(span)
        head, args = self.spine(span_r)
        if head in {_constant("Span_ReadOnly"), _constant("Span_Invalidate")} and len(args) == 2:
            return self._span_store_term(args[1], depth + 1)
        if head == _constant("Span_AllocZeroed") and len(args) == 3:
            return _constant("holdfast_bs_empty")
        if head == _constant("Span_Slice") and len(args) == 4:
            return _apps(
                _constant("holdfast_bs_slice"),
                args[2],
                args[3],
                self._span_store_term(args[1], depth + 1),
            )
        if head == _constant("Span_Write") and len(args) == 4:
            return _apps(
                _constant("holdfast_bs_write"),
                args[2],
                args[3],
                self._span_store_term(args[1], depth + 1),
            )
        if head == _constant("Span_Fill") and len(args) == 5:
            return _apps(
                _constant("holdfast_bs_fill"),
                args[2],
                args[3],
                args[4],
                self._span_store_term(args[1], depth + 1),
            )
        if head == _constant("Span_CopyPrefix") and len(args) == 4:
            zero_usize = _int_term(_INT_SPECS["usize"], 0)
            return _apps(
                _constant("holdfast_bs_copy"),
                zero_usize,
                zero_usize,
                args[3],
                self._span_store_term(args[2], depth + 1),
                self._span_store_term(args[1], depth + 1),
            )
        if head == _constant("Span_Restore") and len(args) == 3:
            view_store = self._span_store_term(args[2], depth + 1)
            off = self._store_slice_offset(view_store)
            return self._shift_store_offsets(off, view_store)
        return _apps(_constant("holdfast_Span_Store"), _U8, span_r)

    def _prove_extent_bound(
        self: _Elaborator, base: _Term, count: _Term, hi: _Term, facts: tuple[_Binding, ...]
    ) -> _Term | None:
        truth = _term("bool", value=1)
        refl = _apps(_constant("Refl"), _BOOL, truth)
        start, ceiling = self.whnf(base), self.whnf(hi)
        if start.kind == "int" and start.value == 0 and self._same_cond_term(count, hi):
            return _app(_constant("holdfast_usize_le_refl"), hi)
        end = self.whnf(_apps(_constant("int_add_usize"), base, count))
        if self.whnf(_apps(_constant("int_le_usize"), end, hi)) == truth:
            return refl
        if start.kind != "int" or ceiling.kind != "int":
            return None
        for fact in reversed(facts):
            equality = self._extract_equality(fact.type)
            if equality is None or self.whnf(equality[2]) != truth:
                continue
            operator, args = self.spine(self.resolve(equality[1]))
            if operator != _constant("int_le_usize") or len(args) != 2 or not self._same_cond_term(args[0], count):
                continue
            limit = self.whnf(args[1])
            if (limit.kind == "int"
                    and cast("int", start.value) + cast("int", limit.value) <= cast("int", ceiling.value)):
                self.uses_extent_bound = True
                return _apps(_constant("holdfast_extent_bound"), base, count, limit, hi, fact.term, refl)
        return None

    def _vacant_prefix_proof(self: _Elaborator, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        head, args = self.spine(goal)
        zero = _int_term(_INT_SPECS["usize"], 0)
        if head != _constant("Slots_VacantRange") or len(args) != 5 or not self.convertible(args[3], zero):
            return None
        elem, cap, slots, _, count = args
        truth = _term("bool", value=1)
        for fact in facts:
            equality = self._extract_equality(fact.type)
            if equality is None or not self.convertible(equality[2], truth):
                continue
            operator, bounds = self.spine(equality[1])
            if operator != _constant("int_le_usize") or len(bounds) != 2 or not self.convertible(count, bounds[0]):
                continue
            larger = _apps(head, elem, cap, slots, zero, bounds[1])
            premise = _apps(_constant("Eq"), _BOOL, larger, truth)
            vacancy = next((known.term for known in facts if self._try_unify(known.type, premise)), None)
            if vacancy is not None:
                return _apps(_constant("holdfast_Slots_vacant_shrink"), elem, cap, slots, count, bounds[1], vacancy, fact.term)
        return None

    def _transferred_vacancy_proof(self: _Elaborator, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        head, args = self.spine(goal)
        if head != _constant("Slots_VacantRange") or len(args) != 5:
            return None
        elem, cap, slots, start, stop = args
        zero = _int_term(_INT_SPECS["usize"], 0)
        transfer, moved = self.spine(self.whnf(slots))
        if len(moved) != 4:
            return None
        truth = _term("bool", value=1)
        if transfer == _constant("Slots_TransferSource") and self.convertible(start, zero):
            for fact in facts:
                equality = self._extract_equality(fact.type)
                if equality is None or not self.convertible(equality[2], truth):
                    continue
                vacancy, old = self.spine(equality[1])
                if (vacancy == head and len(old) == 5 and self.convertible(old[2], moved[2])
                        and self.convertible(old[4], stop)):
                    return _apps(_constant("holdfast_Slots_vacant_after_move"), elem, cap, moved[2], moved[3], old[3], stop, fact.term)
        if transfer == _constant("Slots_TransferDest") and self.convertible(moved[3], start):
            copy, params = self.spine(self.whnf(moved[2]))
            if copy != _constant("Slots_CopyRepresentation") or len(params) != 6 or not self.convertible(params[5], start):
                return None
            _, src_cap, _, src, dst, _ = params
            vacant = _apps(_constant("Eq"), _BOOL, _apps(head, elem, cap, dst, zero, stop), truth)
            bounded = _apps(_constant("Eq"), _BOOL, _apps(_constant("int_le_usize"), start, stop), truth)
            hv = next((f.term for f in facts if self._try_unify(f.type, vacant)), None)
            hb = next((f.term for f in facts if self._try_unify(f.type, bounded)), None)
            if hv is not None and hb is not None:
                return _apps(_constant("holdfast_Slots_vacant_after_copy"), elem, src_cap, cap, src, dst, start, stop, hv, hb)
        return None

    def _repeated_take_proof(self: _Elaborator, lhs: _Term, rhs: _Term) -> _Term | None:
        head, outer = self.spine(self.whnf(lhs))
        if head != _constant("Seq_Take") or len(outer) != 3:
            return None
        nested = self.whnf(outer[1])
        inner_head, inner = self.spine(nested)
        if (inner_head != head or len(inner) != 3 or not self.convertible(inner[2], outer[2])
                or not self.convertible(nested, rhs)):
            return None
        return _apps(_constant("holdfast_Seq_take_idempotent"), inner[0], inner[2], inner[1])

    def _copied_live_prefix_proof(self: _Elaborator, lhs: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        head, args = self.spine(lhs)
        if head != _constant("Slots_LivePrefix") or len(args) != 4:
            return None
        elem, cap, slots, count = args
        transfer, moved = self.spine(self.whnf(slots))
        if transfer != _constant("Slots_TransferDest") or len(moved) != 4 or not self.convertible(moved[3], count):
            return None
        copy, params = self.spine(self.whnf(moved[2]))
        if copy != _constant("Slots_CopyRepresentation") or len(params) != 6 or not self.convertible(params[5], count):
            return None
        _, source_cap, _, source, dest, _ = params
        premises = (
            _apps(_constant("Slots_LivePrefix"), elem, source_cap, source, count),
            _apps(_constant("Slots_VacantRange"), elem, cap, dest, _int_term(_INT_SPECS["usize"], 0), count),
            _apps(_constant("Slots_CanRead"), elem, cap, dest),
        )
        proofs: list[_Term] = []
        for premise in premises:
            expected = _apps(_constant("Eq"), _BOOL, premise, _term("bool", value=1))
            fact = next((fact for fact in facts if self._try_unify(fact.type, expected)), None)
            proof = fact.term if fact is not None else self._vacant_prefix_proof(premise, facts)
            if proof is None:
                return None
            proofs.append(proof)
        return _apps(_constant("holdfast_Slots_live_after_copy"), elem, source_cap, cap, source, dest, count, *proofs)

    def _prove_store_byte(
        self: _Elaborator, store: _Term, idx: _Term, rhs: _Term, facts: tuple[_Binding, ...]
    ) -> _Term | None:
        truth = _term("bool", value=1)
        refl = _apps(_constant("Refl"), _BOOL, truth)
        zero = _int_term(_INT_SPECS["usize"], 0)
        lowers: list[tuple[_Term, _Term]] = []
        uppers: list[tuple[_Term, _Term]] = []
        for fact in facts:
            equality = self._extract_equality(fact.type)
            if equality is None or self.whnf(equality[2]) != truth:
                continue
            head, args = self.spine(self.resolve(equality[1]))
            if len(args) == 2 and self._same_cond_term(args[0], idx):
                if head == _constant("int_ge_usize"):
                    lowers.append((args[1], fact.term))
                elif head == _constant("int_lt_usize"):
                    uppers.append((args[1], fact.term))
            elif len(args) == 2 and self._same_cond_term(args[1], idx):
                if head == _constant("int_le_usize"):
                    lowers.append((args[0], fact.term))
                elif head == _constant("int_gt_usize"):
                    uppers.append((args[0], fact.term))

        def bound(rows: list[tuple[_Term, _Term]], value: _Term) -> _Term | None:
            return next((proof for term, proof in rows if self._same_cond_term(term, value)), None)

        cur = store
        steps: list[tuple[_Term, _Term]] = []
        while True:
            head, args = self.spine(cur)
            if head == _constant("holdfast_bs_write") and len(args) == 3:
                widx, val, tail = args
                skip = next(((lo, p) for lo, p in lowers if
                             self.whnf(_apps(_constant("int_lt_usize"), widx, lo)) == truth), None)
                if skip is None:
                    return None
                step = _apps(_constant("holdfast_store_lookup_write_ge"), widx, skip[0], idx, val, tail, refl, skip[1])
            elif head == _constant("holdfast_bs_copy") and len(args) == 5:
                base, src_base, count, src, tail = args
                if self.whnf(base).kind != "int":
                    return None
                end = count if self._same_cond_term(base, zero) else self.whnf(_apps(_constant("int_add_usize"), base, count))
                lo, hi = bound(lowers, base), bound(uppers, end)
                src_head, src_args = self.spine(src)
                rhs_head, rhs_args = self.spine(rhs)
                if (lo is not None and hi is not None and self._same_cond_term(src_base, zero)
                        and src_head == _constant("holdfast_bs_slice") and len(src_args) == 3
                        and self._same_cond_term(src_args[0], base) and self._same_cond_term(src_args[1], count)
                        and rhs_head == _constant("Span_Read") and len(rhs_args) == 3
                        and self._same_cond_term(idx, rhs_args[2])
                        and self._span_store_term(rhs_args[1]) == src_args[2]):
                    proof = _apps(_constant("holdfast_store_read_aligned_copy"), base, count, idx, src_args[2], tail, lo, hi)
                    break
                after = bound(lowers, end)
                if after is None:
                    return None
                step = _apps(_constant("holdfast_store_lookup_copy_ge"), base, src_base, count, end, idx,
                             src, tail, _app(_constant("holdfast_usize_le_refl"), end), after)
            elif head == _constant("holdfast_bs_fill") and len(args) == 4:
                base, count, val, tail = args
                if self.whnf(base).kind != "int":
                    return None
                end = count if self._same_cond_term(base, zero) else self.whnf(_apps(_constant("int_add_usize"), base, count))
                hi = bound(uppers, end)
                lo = _app(_constant("holdfast_usize_zero_le"), idx) if self._same_cond_term(base, zero) else bound(lowers, base)
                if hi is None or lo is None or not self._same_cond_term(val, rhs):
                    return None
                proof = _apps(_constant("holdfast_store_fill_byte"), base, count, idx, val, tail, lo, hi)
                break
            else:
                return None
            steps.append((cur, step))
            cur = tail
        for previous, step in reversed(steps):
            lookup = _constant("holdfast_store_lookup")
            proof = _apps(_constant("Trans"), _U8, _apps(lookup, previous, idx), _apps(lookup, cur, idx), rhs, step, proof)
            cur = previous
        return proof

    def _prove_span_read_equality(
        self: _Elaborator, lhs: _Term, rhs: _Term, all_facts: tuple[_Binding, ...]
    ) -> _Term | None:
        lhs_r = self.resolve(lhs)
        rhs_r = self.resolve(rhs)
        l_head, l_args = self.spine(lhs_r)
        if l_head != _constant("Span_Read") or len(l_args) != 3:
            lhs_w = self.whnf(lhs_r)
            l_head, l_args = self.spine(lhs_w)
        if l_head != _constant("Span_Read") or len(l_args) != 3:
            return None
        elem_l, span_l, idx_l = l_args
        if self.whnf(elem_l) != _U8:
            return None
        span_l_r = self.resolve(span_l)
        sl_head, sl_args = self.spine(span_l_r)
        if sl_head in {_constant("Span_Restore"), _constant("Span_Fill")}:
            direct = self._prove_store_byte(self._span_store_term(span_l_r), idx_l, rhs_r, all_facts)
            if direct is not None:
                return direct
        if sl_head == _constant("Span_Write") and len(sl_args) == 4:
            base_s, widx, val = sl_args[1], sl_args[2], sl_args[3]
            if self._same_cond_term(widx, idx_l) and self._same_cond_term(val, rhs_r):
                return _apps(_constant("holdfast_Span_Read_write_same"), _U8, base_s, idx_l, val)
            r_head, r_args = self.spine(rhs_r)
            if r_head != _constant("Span_Read") or len(r_args) != 3:
                rhs_w = self.whnf(rhs_r)
                r_head, r_args = self.spine(rhs_w)
            if (
                r_head == _constant("Span_Read")
                and len(r_args) == 3
                and self._same_cond_term(base_s, r_args[1])
                and self._same_cond_term(idx_l, r_args[2])
            ):
                for fact in reversed(all_facts):
                    ext = self._extract_equality(fact.type)
                    if ext is None or self.whnf(ext[0]) != _BOOL or self.whnf(ext[2]) != _term("bool", value=1):
                        continue
                    fh, fa = self.spine(self.resolve(ext[1]))
                    if (
                        fh == _constant("int_ne_usize")
                        and len(fa) == 2
                        and self._same_cond_term(fa[0], widx)
                        and self._same_cond_term(fa[1], idx_l)
                    ):
                        return _apps(
                            _constant("holdfast_Span_Read_write_other_ne"),
                            _U8,
                            base_s,
                            widx,
                            idx_l,
                            val,
                            fact.term,
                        )
        r_head, r_args = self.spine(rhs_r)
        if r_head != _constant("Span_Read") or len(r_args) != 3:
            rhs_w = self.whnf(rhs_r)
            r_head, r_args = self.spine(rhs_w)
        if r_head != _constant("Span_Read") or len(r_args) != 3 or not self._same_cond_term(idx_l, r_args[2]):
            return None
        span_r = self.resolve(r_args[1])
        initial_store = self._span_store_term(span_l_r)
        target_store = self._span_store_term(span_r)
        if initial_store == target_store:
            return None
        for fact in reversed(all_facts):
            ext = self._extract_equality(fact.type)
            if ext is None or self.whnf(ext[0]) != _BOOL or self.whnf(ext[2]) != _term("bool", value=1):
                continue
            fh, fa = self.spine(self.resolve(ext[1]))
            if len(fa) != 2:
                continue
            if fh == _constant("int_ge_usize") and self._same_cond_term(fa[0], idx_l):
                hi = fa[1]
            elif fh == _constant("int_le_usize") and self._same_cond_term(fa[1], idx_l):
                hi = fa[0]
            else:
                continue
            hge_term = fact.term
            cur_st = initial_store
            steps: list[tuple[_Term, _Term, _Term]] = []
            while cur_st != target_store and len(steps) <= 32:
                st_head, st_args = self.spine(cur_st)
                if st_head == _constant("holdfast_bs_write") and len(st_args) == 3:
                    widx, val, rest = st_args
                    if self.whnf(_apps(_constant("int_lt_usize"), widx, hi)) != _term("bool", value=1):
                        break
                    hw = _apps(_constant("Refl"), _BOOL, _term("bool", value=1))
                    step_p = _apps(
                        _constant("holdfast_store_lookup_write_ge"), widx, hi, idx_l, val, rest, hw, hge_term
                    )
                    u_term = _apps(_constant("holdfast_store_lookup"), cur_st, idx_l)
                    v_term = _apps(_constant("holdfast_store_lookup"), rest, idx_l)
                    steps.append((u_term, v_term, step_p))
                    cur_st = rest
                elif st_head == _constant("holdfast_bs_fill") and len(st_args) == 4:
                    base, length, val, rest = st_args
                    hbound = self._prove_extent_bound(base, length, hi, all_facts)
                    if hbound is None:
                        break
                    step_p = _apps(
                        _constant("holdfast_store_lookup_fill_ge"), base, length, hi, idx_l, val, rest, hbound, hge_term
                    )
                    u_term = _apps(_constant("holdfast_store_lookup"), cur_st, idx_l)
                    v_term = _apps(_constant("holdfast_store_lookup"), rest, idx_l)
                    steps.append((u_term, v_term, step_p))
                    cur_st = rest
                elif st_head == _constant("holdfast_bs_copy") and len(st_args) == 5:
                    dbase, sbase, count, src_st, rest = st_args
                    hbound = self._prove_extent_bound(dbase, count, hi, all_facts)
                    if hbound is None:
                        break
                    step_p = _apps(
                        _constant("holdfast_store_lookup_copy_ge"),
                        dbase,
                        sbase,
                        count,
                        hi,
                        idx_l,
                        src_st,
                        rest,
                        hbound,
                        hge_term,
                    )
                    u_term = _apps(_constant("holdfast_store_lookup"), cur_st, idx_l)
                    v_term = _apps(_constant("holdfast_store_lookup"), rest, idx_l)
                    steps.append((u_term, v_term, step_p))
                    cur_st = rest
                else:
                    break
            if cur_st == target_store and steps:
                acc_u, acc_v, acc_p = steps[0]
                for _, next_v, next_p in steps[1:]:
                    acc_p = _apps(_constant("Trans"), _U8, acc_u, acc_v, next_v, acc_p, next_p)
                    acc_v = next_v
                return acc_p
        return None

    def _imported_postcondition(self: _Elaborator, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        """Instantiate public guarantees inside out, so nested calls can supply a premise."""
        available = list(facts)
        free_vars: dict[int, tuple[_Term, frozenset[int]]] = {}
        visible = self.free(goal, free_vars)
        pending = [(goal, False)]
        seen: set[_Term] = set()
        while pending:
            expr, expanded = pending.pop()
            if expr in seen:
                continue
            self.tick()
            head, args = self.spine(expr)
            if not expanded:
                pending.append((expr, True))
                pending.extend((child, False) for child in (args if expr.kind == "app" else expr.args))
                continue
            seen.add(expr)
            if head.kind == "const" and isinstance(head.value, str):
                contracts = self.imported_postconditions.get(head.value, ())
                if not contracts and head.value in self.definitions:
                    # A transparent wrapper can forward the post-state of an opaque import.
                    reduced = self.whnf(expr)
                    origin, _ = self.spine(reduced)
                    if origin.kind == "const" and origin.value in self.imported_postconditions:
                        pending.append((reduced, False))
                if not contracts or not self.free(expr, free_vars) <= visible:
                    continue
                for name in contracts:
                    signature = self.constants[name].type
                    callable_type = self.constants[head.value].type
                    proof = _constant(name)
                    for arg in args:
                        # Guarantees bind only the declared callable's arguments. Returned functions' arguments cannot discharge premises.
                        if signature.kind != "pi" or callable_type.kind != "pi" or signature.value != callable_type.value:
                            break
                        proof = _app(proof, arg)
                        signature = self.substitute(signature.args[1], cast("int", signature.value), arg)
                        callable_type = callable_type.args[1]
                    while signature.kind == "pi" and self._is_prop_type(signature.args[0]):
                        premise = signature.args[0]
                        witness = next((f.term for f in available if self.convertible(f.type, premise)), None)
                        if witness is None:
                            equality = self._extract_equality(premise)
                            if equality is None or not self.convertible(equality[1], equality[2]):
                                break
                            witness = _apps(_constant("Refl"), equality[0], equality[1])
                        proof = _app(proof, witness)
                        signature = self.substitute(signature.args[1], cast("int", signature.value), witness)
                    if self.convertible(signature, goal):
                        return proof
                    available.append(_Binding(proof, signature))
        return None

    def _prove_proposition(
        self: _Elaborator,
        goal: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        node: Node,
        *,
        allow_refl: bool = True,
        include_env: bool = True,
        split_depth: int = 0,
    ) -> _Term:
        self.tick()
        self.site = node
        env_facts = (
            tuple(
                binding for binding in environment.values()
                if (self.current_rec_var is None or binding.term != self.current_rec_var)
                and self._is_prop_type(binding.type)
                and not any(binding.term == existing.term for existing in facts)
            )
            if include_env
            else ()
        )
        all_facts = self._expand_fact_bindings((*facts, *env_facts))
        for fact in reversed(all_facts):
            if fact.type == goal:
                return fact.term
        if self.imported_postconditions:
            postcondition = self._imported_postcondition(goal, all_facts)
            if postcondition is not None:
                return postcondition
        if allow_refl:
            for fact in reversed(all_facts):
                ext_f = self._extract_equality(fact.type)
                if ext_f is not None and self.whnf(ext_f[0]) == _BOOL:
                    u_w = self.whnf(ext_f[1])
                    v_w = self.whnf(ext_f[2])
                    if u_w == _term("bool", value=0) and v_w == _term("bool", value=1):
                        return _apps(_constant("holdfast_false_true_elim"), goal, fact.term)
                    if u_w == _term("bool", value=1) and v_w == _term("bool", value=0):
                        return _apps(_constant("holdfast_false_elim"), goal, fact.term)
        goal_whnf = self.whnf(goal)
        if goal_whnf.kind == "and":
            left, right = goal_whnf.args
            evidence = tuple(self._prove_proposition(side, environment, facts, node, allow_refl=allow_refl,
                                                     include_env=include_env, split_depth=split_depth)
                             for side in (left, right))
            return _term("conj", left, right, *evidence)
        if goal_whnf.kind == "pi" and cast("int", goal_whnf.value) not in self.nullary_parameters:
            for fact in reversed(all_facts):
                if self._try_unify(fact.type, goal):
                    return fact.term
            if allow_refl and self._unsolved_metas == 0:
                range_proof = prove_range(self, goal_whnf, all_facts)
                if range_proof is not None:
                    return range_proof
            if allow_refl and split_depth <= 8 and self._find_if_condition(goal_whnf.args[0]) is not None:
                pi_split = self._try_if_split_goal(
                    goal,
                    environment,
                    facts,
                    node,
                    include_env=include_env,
                    split_depth=split_depth,
                )
                if pi_split is not None:
                    return pi_split
            var_id = cast("int", goal_whnf.value)
            domain = goal_whnf.args[0]
            var = self.fresh(domain)
            child_env = dict(environment)
            child_facts = list(facts)
            if var_id in self.parameter_names:
                param_name = self.parameter_names[var_id]
                self.parameter_names[cast("int", var.value)] = param_name
                self.bind_local(child_env, param_name, _Binding(var, domain))
            if self._is_prop_type(domain):
                child_facts.append(_Binding(var, domain))
            codomain = self.substitute(goal_whnf.args[1], var_id, var)
            dom_bool_facts = self._fact_bool_terms((_Binding(var, domain),), child_env) if self._is_prop_type(domain) else []
            self.active_facts.extend(dom_bool_facts)
            try:
                body_term = self._prove_proposition(
                    codomain,
                    child_env,
                    tuple(child_facts),
                    node,
                    allow_refl=allow_refl,
                    include_env=include_env,
                    split_depth=split_depth,
                )
            finally:
                for _ in dom_bool_facts:
                    self.active_facts.pop()
            return _term("lam", domain, body_term, value=var.value)

        if goal_whnf.kind == "ex":
            for fact in reversed(all_facts):
                if self._try_unify(fact.type, goal):
                    return fact.term
            for fact in reversed(all_facts):
                inst = self._try_instantiate_existential(goal_whnf, fact.term, fact.type, environment)
                if inst is not None:
                    return inst

        if allow_refl and goal.kind == "app" and any(f.type.kind == "pi" for f in all_facts):
            instances: list[_Binding] = []
            for instance in universal_instances(self, goal, all_facts, node):
                if instance.type == goal:
                    return instance.term
                instances.append(instance)
            all_facts += self._expand_fact_bindings(tuple(instances))

        goal_eq = self._extract_equality(goal)
        if goal_eq is not None:
            goal_type, lhs, rhs = goal_eq
            if allow_refl and (
                not all_facts
                or (
                    not facts
                    and self._unsolved_metas == 0
                )
            ):
                if self._try_unify(lhs, rhs):
                    return _apps(_constant("Refl"), goal_type, lhs)
                if not all_facts:
                    split_proof = self._try_if_split_equality(goal_type, lhs, rhs)
                    if split_proof is not None:
                        return split_proof
            edges = self._equality_edges(goal_type, all_facts)
            for _, u, v, p in reversed(edges):
                if u == lhs and v == rhs:
                    return p
            for i1, u1, v1, p1 in edges:
                if u1 != lhs:
                    continue
                for i2, u2, v2, p2 in edges:
                    if v1 == u2 and v2 == rhs and (i1 != i2 or u1 != v1):
                        return _apps(_constant("Trans"), goal_type, lhs, v1, rhs, p1, p2)
                    if v1 == u2 and i1 != i2:
                        for i3, u3, v3, p3 in edges:
                            if v2 == u3 and v3 == rhs and i3 not in {i1, i2}:
                                step12 = _apps(_constant("Trans"), goal_type, lhs, v1, v2, p1, p2)
                                return _apps(_constant("Trans"), goal_type, lhs, v2, rhs, step12, p3)
            if self._unsolved_metas == 0:
                if allow_refl and self._try_unify(lhs, rhs):
                    return _apps(_constant("Refl"), goal_type, lhs)
                for _, u, v, p in reversed(edges):
                    if self._try_unify(u, lhs) and self._try_unify(v, rhs):
                        return p
            goal_type_w = self.whnf(goal_type)
            if goal_type_w == _BOOL and self.whnf(rhs) == _term("bool", value=1):
                lhs_r = self.resolve(lhs)
                copied = self._copied_live_prefix_proof(lhs_r, all_facts)
                if copied is not None:
                    return copied
                vacant = self._transferred_vacancy_proof(lhs_r, all_facts)
                if vacant is not None:
                    return vacant
                lhs_head, lhs_args = self.spine(lhs_r)
                if lhs_head != _constant("&&") or len(lhs_args) != 2:
                    lhs_w = self.whnf(lhs_r)
                    hw, aw = self.spine(lhs_w)
                    if hw == _constant("&&") and len(aw) == 2:
                        lhs_head, lhs_args = hw, aw
                if lhs_head == _constant("&&") and len(lhs_args) == 2:
                    saved_and = self.snapshot_metas()
                    try:
                        pa = self._prove_proposition(
                            _apps(_constant("Eq"), _BOOL, lhs_args[0], _term("bool", value=1)),
                            environment,
                            facts,
                            node,
                            allow_refl=allow_refl,
                            include_env=include_env,
                            split_depth=split_depth,
                        )
                        pb = self._prove_proposition(
                            _apps(_constant("Eq"), _BOOL, lhs_args[1], _term("bool", value=1)),
                            environment,
                            facts,
                            node,
                            allow_refl=allow_refl,
                            include_env=include_env,
                            split_depth=split_depth,
                        )
                        return _apps(_constant("holdfast_and_intro"), lhs_args[0], lhs_args[1], pa, pb)
                    except HoldFastError:
                        self.restore_metas(saved_and)
                        if allow_refl:
                            raise
                cmp_head, cmp_args = self.spine(lhs_r)
                if not (
                    cmp_head.kind == "const"
                    and isinstance(cmp_head.value, str)
                    and (cmp_head.value.startswith("int_eq_") or cmp_head.value in {"eq_bool", "eq_nat", "<==>"})
                    and len(cmp_args) == 2
                ):
                    cmp_head, cmp_args = self.spine(self.whnf(lhs_r))
                if cmp_head == _constant("eq_nat") and len(cmp_args) == 2:
                    if allow_refl and self._try_unify(cmp_args[0], cmp_args[1]):
                        return _apps(
                            _constant("holdfast_nat_eqb_of_eq"),
                            cmp_args[0],
                            cmp_args[0],
                            _apps(_constant("Refl"), _NAT, cmp_args[0]),
                        )
                    saved_neq = self.snapshot_metas()
                    try:
                        p_neq = self._prove_proposition(
                            _apps(_constant("Eq"), _NAT, cmp_args[0], cmp_args[1]),
                            environment,
                            facts,
                            node,
                            allow_refl=allow_refl,
                            include_env=include_env,
                            split_depth=split_depth,
                        )
                        return _apps(_constant("holdfast_nat_eqb_of_eq"), cmp_args[0], cmp_args[1], p_neq)
                    except HoldFastError:
                        self.restore_metas(saved_neq)
                if (
                    cmp_head.kind == "const"
                    and isinstance(cmp_head.value, str)
                    and cmp_head.value.startswith("int_eq_")
                    and len(cmp_args) == 2
                ):
                    spec = _INT_SPECS.get(cmp_head.value[len("int_eq_") :])
                    if spec is not None:
                        tag = _term("nat", value=spec.tag)
                        if allow_refl and self._try_unify(cmp_args[0], cmp_args[1]):
                            return _apps(_constant("holdfast_int_eq_refl"), tag, cmp_args[0])
                        saved_ieq = self.snapshot_metas()
                        try:
                            p_eq = self._prove_proposition(
                                _apps(_constant("Eq"), spec.const, cmp_args[0], cmp_args[1]),
                                environment,
                                facts,
                                node,
                                allow_refl=allow_refl,
                                include_env=include_env,
                                split_depth=split_depth,
                            )
                            return _apps(_constant("holdfast_int_eq_of_eq"), tag, cmp_args[0], cmp_args[1], p_eq)
                        except HoldFastError:
                            self.restore_metas(saved_ieq)
                if cmp_head in {_constant("eq_bool"), _constant("<==>")} and len(cmp_args) == 2:
                    if allow_refl and self._try_unify(cmp_args[0], cmp_args[1]):
                        return _app(_constant("holdfast_eq_bool_refl"), cmp_args[0])
                    saved_beq = self.snapshot_metas()
                    try:
                        p_beq = self._prove_proposition(
                            _apps(_constant("Eq"), _BOOL, cmp_args[0], cmp_args[1]),
                            environment,
                            facts,
                            node,
                            allow_refl=allow_refl,
                            include_env=include_env,
                            split_depth=split_depth,
                        )
                        return _apps(_constant("holdfast_eq_bool_of_eq"), cmp_args[0], cmp_args[1], p_beq)
                    except HoldFastError:
                        self.restore_metas(saved_beq)
                if allow_refl and cmp_head == _constant(">") and len(cmp_args) == 2:
                    gt_l_w = self.whnf(cmp_args[0])
                    gt_r_w = self.whnf(cmp_args[1])
                    add_h, add_a = self.spine(gt_l_w)
                    if (
                        add_h == _constant("+")
                        and len(add_a) == 2
                        and self._same_cond_term(add_a[0], gt_r_w)
                    ):
                        k_w = self.whnf(add_a[1])
                        if k_w.kind == "nat" and cast("int", k_w.value) >= 1:
                            return _apps(
                                _constant("holdfast_gt_add_pos"),
                                cmp_args[1],
                                _term("nat", value=cast("int", k_w.value) - 1),
                            )
            if allow_refl and self.spine(goal_type_w)[0] == _constant("Seq"):
                canonical = self._repeated_take_proof(lhs, rhs)
                if canonical is not None:
                    return canonical
                reverse = self._repeated_take_proof(rhs, lhs)
                if reverse is not None:
                    return _apps(_constant("Symm"), goal_type_w, rhs, lhs, reverse)
            if allow_refl and goal_type_w == _NAT:
                lhs_w = self.whnf(lhs)
                rhs_w = self.whnf(rhs)
                lh_head, lh_args = self.spine(lhs_w)
                if lh_head == _constant("+") and len(lh_args) == 2:
                    in_head, in_args = self.spine(self.whnf(lh_args[0]))
                    if in_head == _constant("+") and len(in_args) == 2:
                        assoc_rhs = _apps(_constant("+"), in_args[0], _apps(_constant("+"), in_args[1], lh_args[1]))
                        if self.convertible(assoc_rhs, rhs_w):
                            return _apps(_constant("holdfast_nat_add_assoc"), in_args[0], in_args[1], lh_args[1])
            if allow_refl and (int_spec_eq := self._int_spec(goal_type_w)) is not None:
                add_const = _constant(f"int_add_{int_spec_eq.name}")
                lhs_w = self.whnf(lhs)
                rhs_w = self.whnf(rhs)
                lh_head, lh_args = self.spine(lhs_w)
                if lh_head == add_const and len(lh_args) == 2:
                    in_head, in_args = self.spine(self.whnf(lh_args[0]))
                    if in_head == add_const and len(in_args) == 2:
                        assoc_rhs = _apps(add_const, in_args[0], _apps(add_const, in_args[1], lh_args[1]))
                        if self.convertible(assoc_rhs, rhs_w):
                            return _apps(
                                _constant("holdfast_int_add_assoc"),
                                _term("nat", value=int_spec_eq.tag),
                                in_args[0],
                                in_args[1],
                                lh_args[1],
                            )
            if allow_refl and goal_type_w == _U8:
                span_eq_p = self._prove_span_read_equality(lhs, rhs, all_facts)
                if span_eq_p is not None:
                    return span_eq_p
                span_eq_sym = self._prove_span_read_equality(rhs, lhs, all_facts)
                if span_eq_sym is not None:
                    return _apps(_constant("Symm"), _U8, rhs, lhs, span_eq_sym)
            if allow_refl and split_depth <= 8:
                lhs_kind = self.whnf(lhs).kind
                rhs_w = self.whnf(rhs)
                if goal_type_w == _BOOL and rhs_w == _term("bool", value=1) and lhs_kind in {"if", "sum_match", "pair_match"}:
                    early_split = self._try_if_split_goal(
                        goal,
                        environment,
                        facts,
                        node,
                        include_env=include_env,
                        split_depth=split_depth,
                    )
                    if early_split is not None:
                        return early_split
                elif lhs_kind in {"if", "sum_match", "pair_match"} or rhs_w.kind in {"if", "sum_match", "pair_match"}:
                    eq_split = self._try_if_split_equality(goal_type, lhs, rhs)
                    if eq_split is not None:
                        return eq_split
            for _, u, v, p in reversed(edges):
                if u.kind != "bool" and (u != lhs or v != rhs):
                    congr = self._try_congruence(goal_type, lhs, rhs, goal_type, u, v, p)
                    if congr is not None:
                        return congr
            congr_facts = (
                *facts,
                *env_facts,
                *(
                    f
                    for f in all_facts[len(facts) + len(env_facts) :]
                    if (ext := self._extract_equality(f.type)) is not None and self.whnf(ext[0]) != _BOOL
                ),
            )
            for fact in reversed(congr_facts):
                extracted = self._extract_equality(fact.type)
                if extracted is None:
                    continue
                eq_type, u, v = extracted
                if u != lhs or v != rhs:
                    congr = self._try_congruence(goal_type, lhs, rhs, eq_type, u, v, fact.term)
                    if congr is not None:
                        return congr
                    if u != v:
                        sym_p = _apps(_constant("Symm"), eq_type, u, v, fact.term)
                        congr_sym = self._try_congruence(goal_type, lhs, rhs, eq_type, v, u, sym_p)
                        if congr_sym is not None:
                            return congr_sym
            for fact in reversed(congr_facts):
                extracted = self._extract_equality(fact.type)
                if extracted is None:
                    continue
                eq_type, u, v = extracted
                ct = self._try_congruence_trans(goal_type, lhs, rhs, eq_type, u, v, fact.term, edges)
                if ct is not None:
                    return ct
                if u != v:
                    sym_p = _apps(_constant("Symm"), eq_type, u, v, fact.term)
                    ct_sym = self._try_congruence_trans(goal_type, lhs, rhs, eq_type, v, u, sym_p, edges)
                    if ct_sym is not None:
                        return ct_sym
            for _, u, v, p in reversed(edges):
                saved = self.snapshot_metas()
                if self._try_unify(u, lhs) and self._try_unify(v, rhs):
                    return p
                self.restore_metas(saved)
            if (egraph_proof := self._prove_with_egraph(
                goal_type, lhs, rhs, all_facts, allow_refl=allow_refl,
            )) is not None:
                return egraph_proof
            for i1, u1, v1, p1 in edges:
                saved1 = self.snapshot_metas()
                if not self._try_unify(u1, lhs):
                    self.restore_metas(saved1)
                    continue
                for i2, u2, v2, p2 in edges:
                    if i1 == i2:
                        continue
                    saved2 = self.snapshot_metas()
                    if self._try_unify(v1, u2) and self._try_unify(v2, rhs):
                        return _apps(_constant("Trans"), goal_type, lhs, v1, rhs, p1, p2)
                    self.restore_metas(saved2)
                self.restore_metas(saved1)
            if allow_refl and self._try_unify(lhs, rhs):
                return _apps(_constant("Refl"), goal_type, lhs)
            if allow_refl:
                split_proof = self._try_if_split_equality(goal_type, lhs, rhs)
                if split_proof is not None:
                    return split_proof
                if split_depth <= 8:
                    goal_split = self._try_if_split_goal(
                        goal,
                        environment,
                        facts,
                        node,
                        include_env=include_env,
                        split_depth=split_depth,
                    )
                    if goal_split is not None:
                        return goal_split

        for fact in reversed(all_facts):
            if self._try_unify(fact.type, goal):
                return fact.term

        if allow_refl and self._unsolved_metas == 0:
            saved_pre = self.snapshot_metas()
            pre_proof = PropositionalPrechecker(self).prove(goal, all_facts)
            if pre_proof is not None:
                return pre_proof
            self.restore_metas(saved_pre)
            saved_fd = self.snapshot_metas()
            fd_proof = FiniteDomainCaseProver(self).prove(goal, all_facts)
            if fd_proof is not None:
                return fd_proof
            self.restore_metas(saved_fd)

            # Only inline assertions have the statement context needed to
            # report a failed join and discharge unreachable branches.
            if self.in_inline_proof and node.get("kind") in {"assert", "calc_step"} and include_env:
                if witness := self._inline_nat_bound(goal, environment, facts, node):
                    return witness
                if witness := self._inline_int_bound(goal, environment, facts):
                    return witness
                if witness := self._inline_order_contradiction(goal, environment, facts):
                    return witness
            try:
                if witness := self._natural_arithmetic(goal, all_facts):
                    return witness
            except (NatAffineSearchLimitError, HoldFastError) as limit:
                if isinstance(limit, HoldFastError) and limit.kind != "limit":
                    raise
                reason = limit.message if isinstance(limit, HoldFastError) else str(limit)
                if node.get("kind") not in {"assert", "calc_step"}:
                    raise self.fail("limit", f"natural arithmetic proof search exhausted its limit for {reason}", node) from limit
                proposition = self._assertion_text(node)
                pending = self.fail(
                    "limit", f"assertion affine proof search exhausted its limit for {reason}: {proposition}; "
                    "supply an explicit proof with 'by'", node,
                )
                raise HoleInspection(self).assertion_error(pending, goal, environment, facts) from limit

        raise self.fail(
            "type",
            "assertion could not be established; terms or dependent indices are not definitionally equal",
            node,
        )

    def _natural_arithmetic(self: _Elaborator, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        if (proof := NatAffineProver(self).prove(goal, facts)) is not None:
            self.uses_affine_bound = True
        return proof

    def _same_cond_term(self: _Elaborator, a: _Term, b: _Term) -> bool:
        a = self.resolve(a)
        b = self.resolve(b)
        if a == b:
            return True
        if a.kind == "meta" or b.kind == "meta":
            return False
        ah, a_args = self.spine(a)
        bh, b_args = self.spine(b)
        if ah != bh or len(a_args) != len(b_args) or ah.kind == "meta":
            return False
        saved = self.snapshot_metas()
        try:
            self.unify(a, b)
        except HoldFastError:
            self.restore_metas(saved)
            return False
        else:
            self.restore_metas(saved)
            return True

    def _find_if_condition(self: _Elaborator, term: _Term, depth: int = 0) -> _Term | None:
        if depth > MAX_DEPTH:
            return None
        w = self.whnf(term)
        if w.kind == "if":
            return w.args[1]
        if w.kind in {"sum_match", "pair_match", "unit_match", "sigT_match"} and len(w.args) >= 2:
            for child in w.args[1:]:
                found = self._find_if_condition(child, depth + 1)
                if found is not None:
                    return found
        if w.kind == "lam":
            b_id = cast("int", w.value)
            found = self._find_if_condition(w.args[1], depth + 1)
            if found is not None and b_id not in self.free(found):
                return found
        if w.kind == "pi":
            b_id = cast("int", w.value)
            found_dom = self._find_if_condition(w.args[0], depth + 1)
            if found_dom is not None:
                return found_dom
            found_cod = self._find_if_condition(w.args[1], depth + 1)
            if found_cod is not None and b_id not in self.free(found_cod):
                return found_cod
            return None
        if w.kind == "app":
            _, args = self.spine(w)
            for child in args:
                found = self._find_if_condition(child, depth + 1)
                if found is not None:
                    return found
        return None

    def _replace_exact(self: _Elaborator, term: _Term, target: _Term, repl: _Term) -> tuple[_Term, bool]:
        term = self.resolve(term)
        if term == target:
            return repl, True
        if term.kind in {"pi", "lam", "let"} or not term.args:
            return term, False
        new_args: list[_Term] = []
        any_rep = False
        for arg in term.args:
            n_arg, rep = self._replace_exact(arg, target, repl)
            new_args.append(n_arg)
            any_rep = any_rep or rep
        if any_rep:
            return _Term(term.kind, term.value, tuple(new_args)), True
        return term, False

    def _expose_and_replace_if(
        self: _Elaborator, term: _Term, cond: _Term, repl: _Term, depth: int = 0
    ) -> tuple[_Term, bool]:
        if depth > MAX_DEPTH:
            return term, False
        term = self.resolve(term)
        if self._same_cond_term(term, cond):
            return repl, True
        cond_head, cond_args = self.spine(self.resolve(cond))
        ne_head: _Term | None = None
        if (
            cond_head.kind == "const"
            and isinstance(cond_head.value, str)
            and cond_head.value.startswith("int_eq_")
            and len(cond_args) == 2
        ):
            ne_head = _constant("int_ne_" + cond_head.value[len("int_eq_") :])
        t_head, t_args = self.spine(term)
        if (
            ne_head is not None
            and t_head == ne_head
            and len(t_args) == 2
            and self._same_cond_term(t_args[0], cond_args[0])
            and self._same_cond_term(t_args[1], cond_args[1])
        ):
            return _app(_constant("!"), repl), True
        if t_head in {_constant("Span_CanRead"), _constant("Span_CanWrite")} and len(t_args) == 2:
            s_rep, did_s = self._expose_and_replace_if(t_args[1], cond, repl, depth + 1)
            if did_s:
                return _apps(t_head, t_args[0], s_rep), True
            return term, False
        w = self.whnf(term)
        if self._same_cond_term(w, cond):
            return repl, True
        w_head, w_args = self.spine(w)
        if (
            ne_head is not None
            and w_head == ne_head
            and len(w_args) == 2
            and self._same_cond_term(w_args[0], cond_args[0])
            and self._same_cond_term(w_args[1], cond_args[1])
        ):
            return _app(_constant("!"), repl), True
        if w.kind == "if":
            if self._same_cond_term(w.args[1], cond):
                return _term("if", w.args[0], repl, w.args[2], w.args[3]), True
            cond_w1 = self.whnf(w.args[1])
            w1_head, w1_args = self.spine(cond_w1)
            if (
                ne_head is not None
                and w1_head == ne_head
                and len(w1_args) == 2
                and self._same_cond_term(w1_args[0], cond_args[0])
                and self._same_cond_term(w1_args[1], cond_args[1])
            ):
                return _term("if", w.args[0], _app(_constant("!"), repl), w.args[2], w.args[3]), True
            t_rep, did_t = self._expose_and_replace_if(w.args[2], cond, repl, depth + 1)
            e_rep, did_e = self._expose_and_replace_if(w.args[3], cond, repl, depth + 1)
            if did_t or did_e:
                return _term("if", w.args[0], w.args[1], t_rep, e_rep), True
            return term, False
        if w.kind in {"sum_match", "pair_match", "unit_match", "sigT_match"} and len(w.args) >= 2:
            s_rep, did_s = self._expose_and_replace_if(w.args[1], cond, repl, depth + 1)
            new_branches: list[_Term] = []
            did_b = False
            for br in w.args[2:]:
                nb, rb = self._expose_and_replace_if(br, cond, repl, depth + 1)
                new_branches.append(nb)
                did_b = did_b or rb
            if did_s or did_b:
                return _Term(w.kind, w.value, (w.args[0], s_rep, *new_branches)), True
            return term, False
        if w.kind == "lam":
            b_id = cast("int", w.value)
            if b_id not in self.free(cond) and b_id not in self.free(repl):
                body_rep, did_body = self._expose_and_replace_if(w.args[1], cond, repl, depth + 1)
                if did_body:
                    return _term("lam", w.args[0], body_rep, value=b_id), True
            return term, False
        if w.kind == "pi":
            b_id = cast("int", w.value)
            dom_rep, did_dom = self._expose_and_replace_if(w.args[0], cond, repl, depth + 1)
            if b_id not in self.free(cond) and b_id not in self.free(repl):
                cod_rep, did_cod = self._expose_and_replace_if(w.args[1], cond, repl, depth + 1)
            else:
                cod_rep, did_cod = w.args[1], False
            if did_dom or did_cod:
                return _term("pi", dom_rep, cod_rep, value=b_id), True
            return term, False
        if w.kind == "app":
            head, args = self.spine(w)
            new_args: list[_Term] = []
            any_rep = False
            for a in args:
                na, r = self._expose_and_replace_if(a, cond, repl, depth + 1)
                new_args.append(na)
                any_rep = any_rep or r
            if any_rep:
                return _apps(head, *new_args), True
        return term, False

    def _try_if_split_goal(
        self: _Elaborator,
        goal: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        node: Node,
        *,
        include_env: bool = True,
        split_depth: int = 0,
    ) -> _Term | None:
        if split_depth > 8:
            return None
        raw_cond = self._find_if_condition(goal)
        if raw_cond is None:
            return None
        cond = self._normalize_if_cond(raw_cond)
        b_var = self.fresh(_BOOL)
        b_id = cast("int", b_var.value)
        goal_b, did_rep = self._expose_and_replace_if(goal, cond, b_var)
        if not did_rep:
            return None
        true_term = _term("bool", value=1)
        false_term = _term("bool", value=0)
        goal_true = self.substitute(goal_b, b_id, true_term)
        goal_false = self.substitute(goal_b, b_id, false_term)
        eq_true_type = _apps(_constant("Eq"), _BOOL, cond, true_term)
        eq_false_type = _apps(_constant("Eq"), _BOOL, cond, false_term)
        h_true = self.fresh(eq_true_type)
        h_false = self.fresh(eq_false_type)
        saved = self.snapshot_metas()
        true_bool_facts = self._fact_bool_terms((_Binding(h_true, eq_true_type),), environment)
        self.active_facts.extend(true_bool_facts)
        try:
            true_proof = self._prove_proposition(
                goal_true,
                environment,
                (*facts, _Binding(h_true, eq_true_type)),
                node,
                allow_refl=True,
                include_env=include_env,
                split_depth=split_depth + 1,
            )
        except HoldFastError:
            self.restore_metas(saved)
            return None
        finally:
            for _ in true_bool_facts:
                self.active_facts.pop()
        false_bool_facts = self._fact_bool_terms((_Binding(h_false, eq_false_type),), environment)
        self.active_facts.extend(false_bool_facts)
        try:
            false_proof = self._prove_proposition(
                goal_false,
                environment,
                (*facts, _Binding(h_false, eq_false_type)),
                node,
                allow_refl=True,
                include_env=include_env,
                split_depth=split_depth + 1,
            )
        except HoldFastError:
            self.restore_metas(saved)
            return None
        finally:
            for _ in false_bool_facts:
                self.active_facts.pop()
        h_true_id = cast("int", h_true.value)
        h_false_id = cast("int", h_false.value)
        if h_true_id not in self.free(true_proof) and h_false_id not in self.free(false_proof):
            motive_lam = _term("lam", _BOOL, goal_b, value=b_id)
            return _term("bool_match", motive_lam, cond, true_proof, false_proof)
        eq_b_type = _apps(_constant("Eq"), _BOOL, cond, b_var)
        motive_lam = _term("lam", _BOOL, self.pi(eq_b_type, goal_b), value=b_id)
        true_lambda = _term("lam", eq_true_type, true_proof, value=h_true_id)
        false_lambda = _term("lam", eq_false_type, false_proof, value=h_false_id)
        match_term = _term("bool_match", motive_lam, cond, true_lambda, false_lambda)
        return _app(match_term, _apps(_constant("Refl"), _BOOL, cond))

    def _try_if_split_equality(
        self: _Elaborator, goal_type: _Term, lhs: _Term, rhs: _Term, depth: int = 0
    ) -> _Term | None:
        if depth > 8:
            return None
        saved = self.snapshot_metas()
        if self._try_unify(lhs, rhs):
            return _apps(_constant("Refl"), goal_type, self.whnf(rhs))
        self.restore_metas(saved)
        lhs_is_branch = self.whnf(lhs).kind in {"if", "sum_match", "pair_match"}
        rhs_is_branch = self.whnf(rhs).kind in {"if", "sum_match", "pair_match"}
        if rhs_is_branch and not lhs_is_branch:
            raw_cond = self._find_if_condition(rhs)
            if raw_cond is None:
                raw_cond = self._find_if_condition(lhs)
        else:
            raw_cond = self._find_if_condition(lhs)
            if raw_cond is None:
                raw_cond = self._find_if_condition(rhs)
        if raw_cond is None:
            return None
        cond = self._normalize_if_cond(raw_cond)
        b_var = self.fresh(_BOOL)
        b_id = cast("int", b_var.value)
        lhs_b, rep_l = self._expose_and_replace_if(lhs, cond, b_var)
        rhs_b, rep_r = self._expose_and_replace_if(rhs, cond, b_var)
        if not rep_l and not rep_r:
            return None
        motive_body = _apps(_constant("Eq"), goal_type, lhs_b, rhs_b)
        motive_lam = _term("lam", _BOOL, motive_body, value=b_id)
        lhs_true = self.substitute(lhs_b, b_id, _term("bool", value=1))
        rhs_true = self.substitute(rhs_b, b_id, _term("bool", value=1))
        true_proof = self._try_if_split_equality(goal_type, lhs_true, rhs_true, depth + 1)
        if true_proof is None:
            return None
        lhs_false = self.substitute(lhs_b, b_id, _term("bool", value=0))
        rhs_false = self.substitute(rhs_b, b_id, _term("bool", value=0))
        false_proof = self._try_if_split_equality(goal_type, lhs_false, rhs_false, depth + 1)
        if false_proof is None:
            return None
        return _term("bool_match", motive_lam, cond, true_proof, false_proof)

    def asserted_proposition(self: _Elaborator, node: Node, environment: dict[str, _Binding]) -> _Term:
        return self._elaborate_proposition(node, environment, promote_bool=True)

    def _check_proof_recursion(self: _Elaborator, term: _Term, site: Node) -> None:
        """Apply the [direct call check](elaborate_declarations.py) to a whole candidate, including nested branches."""
        recursive = self.current_rec_var
        if recursive is None or not term._var_mask & (recursive._var_mask | _HAS_META):
            return
        if self._has_unapplied_rec_var(term, cast("int", recursive.value)):
            raise self.fail("type", f"recursive reference to '{self.current_rec_name}' must be a direct call", site)

    def _instantiate_by_justification(
        self: _Elaborator,
        justification: _Binding,
        by_node: Node,
        goal_whnf: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> tuple[_Binding, tuple[_Term, HoldFastError] | None]:
        # Check once before inserting any implicit arguments that could hide a bare self-reference.
        inserting_arguments = False
        pending = None
        while (pi_type := self.whnf(justification.type)).kind == "pi":
            if cast("int", pi_type.value) in self.nullary_parameters:
                break
            # A theorem with premises can itself conclude a universal claim.
            # Preserve its quantified arguments when the goal is still a product.
            if goal_whnf.kind == "pi" and (
                not self._is_prop_type(pi_type.args[0]) or self._try_unify(pi_type, goal_whnf)
            ):
                break
            if not inserting_arguments:
                self._check_proof_recursion(justification.term, by_node)
                inserting_arguments = True
            domain = pi_type.args[0]
            if self._is_prop_type(domain):
                saved_pi = self.snapshot_metas()
                try:
                    arg = self._prove_proposition(domain, environment, facts, by_node)
                except HoldFastError as failure:
                    self.restore_metas(saved_pi)
                    pending = (domain, failure)
                    break
            else:
                arg = self.meta(domain, environment)
            justification = _Binding(
                _app(justification.term, arg),
                self.substitute(pi_type.args[1], cast("int", pi_type.value), arg),
            )
        if not self._is_prop_type(justification.type):
            raise self.fail("type", "assert 'by' justification must be a proof of a proposition", by_node)
        return justification, pending

    def _discharge_by_facts(
        self: _Elaborator,
        goal: _Term,
        by_facts: tuple[_Binding, ...],
        facts: tuple[_Binding, ...],
        justifications: tuple[_Binding, ...],
    ) -> _Term | None:
        goal_eq = self._extract_equality(goal)
        if goal_eq is not None:
            goal_type, lhs, rhs = goal_eq
            for justification in justifications:
                just_eq = self._extract_equality(justification.type)
                if just_eq is not None:
                    eq_type, u, v = just_eq
                    saved = self.snapshot_metas()
                    if (self._try_unify(eq_type, goal_type)
                            and self._try_unify(v, lhs)
                            and self._try_unify(u, rhs)):
                        return _apps(_constant("Symm"), goal_type, u, v, justification.term)
                    self.restore_metas(saved)
            if (egraph_proof := self._prove_with_egraph(
                goal_type, lhs, rhs, by_facts, allow_refl=True
            )) is not None:
                return egraph_proof
            if self.whnf(goal_type) == _BOOL and self.whnf(rhs) == _term("bool", value=1):
                cmp_head, cmp_args = self.spine(self.resolve(lhs))
                if not (
                    cmp_head.kind == "const"
                    and isinstance(cmp_head.value, str)
                    and (cmp_head.value.startswith("int_eq_") or cmp_head.value in {"eq_bool", "eq_nat", "<==>"})
                    and len(cmp_args) == 2
                ):
                    cmp_head, cmp_args = self.spine(self.whnf(lhs))
                if (
                    cmp_head == _constant("eq_nat")
                    and len(cmp_args) == 2
                    and (p_neq := self._prove_with_egraph(
                        _NAT, cmp_args[0], cmp_args[1], by_facts, allow_refl=True
                    )) is not None
                ):
                    return _apps(_constant("holdfast_nat_eqb_of_eq"), cmp_args[0], cmp_args[1], p_neq)
                if (
                    cmp_head.kind == "const"
                    and isinstance(cmp_head.value, str)
                    and cmp_head.value.startswith("int_eq_")
                    and len(cmp_args) == 2
                    and (spec := _INT_SPECS.get(cmp_head.value[len("int_eq_") :])) is not None
                    and (p_eq := self._prove_with_egraph(
                        spec.const, cmp_args[0], cmp_args[1], by_facts, allow_refl=True
                    )) is not None
                ):
                    return _apps(
                        _constant("holdfast_int_eq_of_eq"),
                        _term("nat", value=spec.tag),
                        cmp_args[0],
                        cmp_args[1],
                        p_eq,
                    )
                if (
                    cmp_head in {_constant("eq_bool"), _constant("<==>")}
                    and len(cmp_args) == 2
                    and (p_beq := self._prove_with_egraph(
                        _BOOL, cmp_args[0], cmp_args[1], by_facts, allow_refl=True
                    )) is not None
                ):
                    return _apps(_constant("holdfast_eq_bool_of_eq"), cmp_args[0], cmp_args[1], p_beq)

        if self._unsolved_metas == 0:
            saved_pre = self.snapshot_metas()
            if (pre_proof := PropositionalPrechecker(self).prove(goal, by_facts)) is not None:
                return pre_proof
            self.restore_metas(saved_pre)
            saved_fd = self.snapshot_metas()
            if (fd_proof := FiniteDomainCaseProver(self).prove(goal, by_facts)) is not None:
                return fd_proof
            self.restore_metas(saved_fd)

        if goal_eq is not None:
            goal_type, lhs, rhs = goal_eq
            for justification in justifications:
                just_eq = self._extract_equality(justification.type)
                if just_eq is None:
                    continue
                eq_type, u, v = just_eq
                if u != lhs or v != rhs:
                    congr = self._try_congruence(goal_type, lhs, rhs, eq_type, u, v, justification.term)
                    if congr is not None:
                        return congr
                    if u != v:
                        sym_p = _apps(_constant("Symm"), eq_type, u, v, justification.term)
                        congr_sym = self._try_congruence(goal_type, lhs, rhs, eq_type, v, u, sym_p)
                        if congr_sym is not None:
                            return congr_sym
                edges = self._equality_edges(goal_type, facts)
                ct = self._try_congruence_trans(goal_type, lhs, rhs, eq_type, u, v, justification.term, edges)
                if ct is not None:
                    return ct
                if u != v:
                    sym_p = _apps(_constant("Symm"), eq_type, u, v, justification.term)
                    ct_sym = self._try_congruence_trans(goal_type, lhs, rhs, eq_type, v, u, sym_p, edges)
                    if ct_sym is not None:
                        return ct_sym
                if self._try_unify(eq_type, goal_type):
                    just_orientations = [(u, v, justification.term)]
                    if u != v:
                        just_orientations.append((v, u, _apps(_constant("Symm"), goal_type, u, v, justification.term)))
                    for ju, jv, jp in just_orientations:
                        if ju == lhs or self._try_unify(ju, lhs):
                            for _, eu, ev, ep in edges:
                                if (jv == eu or self._try_unify(jv, eu)) and (ev == rhs or self._try_unify(ev, rhs)):
                                    return _apps(_constant("Trans"), goal_type, lhs, jv, rhs, jp, ep)
                        if jv == rhs or self._try_unify(jv, rhs):
                            for _, eu, ev, ep in edges:
                                if (eu == lhs or self._try_unify(eu, lhs)) and (ev == ju or self._try_unify(ev, ju)):
                                    return _apps(_constant("Trans"), goal_type, lhs, ju, rhs, ep, jp)
        if normalized := self._normalize_explicit_match_assertion(goal, by_facts, justifications):
            return normalized
        if self._unsolved_metas or len(justifications) != 1:
            return None
        # A single named proof can supply a bound, but the certificate
        # must actually use it. Tuple justifications have their own search.
        try:
            proof = NatAffineProver(self).prove(goal, by_facts)
        except NatAffineSearchLimitError:
            return None
        if proof is None:
            return None
        seen: set[_Term] = set()
        pending = [proof]
        while pending:
            self.tick()
            term = pending.pop()
            if term == justifications[0].term:
                self.uses_affine_bound = True
                return proof
            if term not in seen:
                seen.add(term)
                pending.extend(term.args)
        return None

    def _explicit_match_context(
        self: _Elaborator, term: _Term, scrutinee: _Term, proxy: _Term, depth: int = 0,
    ) -> _Term | None:
        if depth >= _MAX_EXPLICIT_MATCH_DEPTH:
            return None
        term = self.whnf(term)
        if term.kind in {"if", "bool_match", "nat_match"} and self.whnf(term.args[1]) == scrutinee:
            motive = term.args[0]
            if term.kind == "if" or cast("int", motive.value) not in self.free(motive.args[1]):
                return _Term(term.kind, term.value, (motive, proxy, *term.args[2:]))
        if term.kind == "app":
            head, arguments = self.spine(term)
            for index, argument in enumerate(arguments):
                if (context := self._explicit_match_context(argument, scrutinee, proxy, depth + 1)) is not None:
                    return _apps(head, *arguments[:index], context, *arguments[index + 1:])
        return None

    def _normalize_explicit_match_assertion(
        self: _Elaborator, goal: _Term, facts: tuple[_Binding, ...], justifications: tuple[_Binding, ...],
    ) -> _Term | None:
        if self._unsolved_metas or (equality := self._extract_equality(goal)) is None:
            return None
        goal_type, current, right = equality
        truth = _term("bool", value=1)
        if goal_type != _BOOL or right != truth:
            return None
        rewrites: list[tuple[_Term, _Term, _Term, _Term]] = []
        for fact in justifications:
            if (equality := self._extract_equality(fact.type)) is None:
                continue
            kind, left, right = equality
            if kind not in {_BOOL, _NAT}:
                continue
            canonical_kind = "bool" if kind == _BOOL else "nat"
            left_w, right_w = self.whnf(left), self.whnf(right)
            if left_w.kind != canonical_kind and right_w.kind == canonical_kind:
                rewrites.append((kind, left_w, right_w, fact.term))
            elif left_w.kind == canonical_kind and right_w.kind != canonical_kind:
                reverse = _apps(_constant("Symm"), kind, left, right, fact.term)
                rewrites.append((kind, right_w, left_w, reverse))

        steps: list[tuple[_Term, _Term, _Term]] = []
        for _ in range(_MAX_EXPLICIT_MATCH_STEPS):
            for kind, scrutinee, constructor, evidence in rewrites:
                proxy = self.fresh(kind)
                context = self._explicit_match_context(current, scrutinee, proxy)
                if context is None:
                    continue
                proxy_id = cast("int", proxy.value)
                before = self.substitute(context, proxy_id, scrutinee)
                try:
                    well_typed = self.convertible(self.infer(context), _BOOL)
                except HoldFastError as failure:
                    if failure.kind != "type":
                        raise
                    continue
                if not well_typed or not self.convertible(before, current):
                    continue
                after = self.whnf(self.substitute(context, proxy_id, constructor))
                function = _term("lam", kind, context, value=proxy_id)
                step = _apps(_constant("Congr"), kind, _BOOL, scrutinee, constructor, function, evidence)
                steps.append((current, after, step))
                current = after
                break
            else:
                break
        if not steps:
            return None
        if self.convertible(current, truth):
            proof = _apps(_constant("Refl"), _BOOL, truth)
        else:
            normalized = _apps(_constant("Eq"), _BOOL, current, truth)
            try:
                witness = self._natural_arithmetic(normalized, facts)
            except NatAffineSearchLimitError:
                return None
            if witness is None:
                return None
            proof = witness
        for before, after, step in reversed(steps):
            proof = _apps(_constant("Trans"), _BOOL, before, after, truth, step, proof)
        return proof

    def _elaborate_by_expression(
        self: _Elaborator,
        goal: _Term,
        by_node: Node,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        assert_node: Node,
    ) -> _Term:
        self.site = by_node
        if self.hole_inspection is not None and (operand := self._unwrap_group(by_node))["kind"] == "hole":
            return self.hole_inspection.observe(operand, goal, environment, facts=facts).term
        if by_node["kind"] in {"lambda", "typed_lambda", "match_expression", "if_expression"}:
            return self.check(by_node, goal, environment)
        goal_whnf = self.whnf(goal)
        unwrapped_by = self._unwrap_group(by_node)
        if unwrapped_by["kind"] == "witness":
            if goal_whnf.kind != "ex":
                raise self.fail("type", "'witness' requires an existential proposition", by_node)
            return introduce(self, goal_whnf, self.node(unwrapped_by["value"]), environment, facts, assert_node)
        if goal_whnf.kind != "ex" and unwrapped_by["kind"] == "tuple":
            tuple_nodes = self.nodes(unwrapped_by["values"])
            if not tuple_nodes:
                raise self.fail("type", "assert 'by' tuple justification cannot be empty", by_node)
            justifications = tuple(
                self._instantiate_by_justification(
                    self.expression(item, environment), item, goal_whnf, environment, facts,
                )[0]
                for item in tuple_nodes
            )
            for justification in justifications:
                if self._try_unify(justification.type, goal):
                    return justification.term
            by_facts = self._expand_fact_bindings((*facts, *justifications))
            discharged = self._discharge_by_facts(goal, by_facts, facts, justifications)
            if discharged is not None:
                return discharged
            saved_multi = self.snapshot_metas()
            try:
                return self._prove_proposition(
                    goal,
                    environment,
                    (*facts, *justifications),
                    assert_node,
                    allow_refl=True,
                    include_env=False,
                )
            except HoldFastError:
                self.restore_metas(saved_multi)
            raise self.fail("type", "assert justification does not establish the asserted proposition", assert_node)

        justification = self.expression(by_node, environment)
        if goal_whnf.kind == "ex" and not self._is_prop_type(justification.type):
            return introduce(self, goal_whnf, by_node, environment, facts, assert_node)
        justification, pending = self._instantiate_by_justification(justification, by_node, goal_whnf, environment, facts)
        if goal_whnf.kind == "ex":
            if self._try_unify(justification.type, goal):
                return justification.term
            inst = self._try_instantiate_existential(
                goal_whnf, justification.term, justification.type, environment
            )
            if inst is not None:
                return inst
        if self._try_unify(justification.type, goal):
            return justification.term
        by_facts = self._expand_fact_bindings((*facts, justification))
        discharged = self._discharge_by_facts(goal, by_facts, facts, (justification,))
        if discharged is not None:
            return discharged
        # A failed implicit argument is speculative until direct and fact-based proofs have both failed.
        other = justification.type
        if pending is not None:
            other, failure = pending
            if failure.budget_exhausted or failure.kind != "type":
                raise failure
        renderer = HoleInspection(self, budget=MAX_ASSERTION_COMPARISON_BYTES)
        detail = renderer.proof_comparison(goal, other, environment, missing=pending is not None)
        raise self.fail("type", "assert justification does not establish the asserted proposition" + detail,
                        assert_node, rule=DiagnosticRule.PROOF_JUSTIFICATION)

    def _elaborate_by_block(
        self: _Elaborator,
        goal: _Term,
        by_node: Node,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        assert_node: Node,
    ) -> _Term:
        self.node(by_node, "block")
        statements = self.nodes(by_node["statements"])
        if not statements:
            raise self.fail("type", "empty 'by' block cannot justify assertion", by_node)
        child_env = dict(environment)
        active_facts: list[_Binding] = list(facts)
        child_facts: list[_Binding] = []
        peeled_vars: list[_Term] = []
        target_goal = goal
        while self._is_prop_type(target_goal):
            resolved = self.whnf(target_goal)
            if resolved.kind != "pi" or cast("int", resolved.value) in self.nullary_parameters:
                break
            var_id = cast("int", resolved.value)
            if var_id in self.parameter_names:
                param_name = self.parameter_names[var_id]
                if param_name in child_env:
                    break
                var = self.fresh(resolved.args[0])
                self.parameter_names[cast("int", var.value)] = param_name
                self.bind_local(child_env, param_name, _Binding(var, resolved.args[0]))
                if self._is_prop_type(resolved.args[0]):
                    active_facts.append(_Binding(var, resolved.args[0]))
            else:
                var = self.fresh(resolved.args[0])
                active_facts.append(_Binding(var, resolved.args[0]))
            peeled_vars.append(var)
            target_goal = self.substitute(resolved.args[1], var_id, var)

        scope = ExistentialScope(target_goal)

        def finish(term: _Term) -> _Term:
            term = scope.close(self, term)
            return self.wrap("lam", peeled_vars, term) if peeled_vars else term

        for index, statement in enumerate(statements):
            self.site = statement
            kind = statement["kind"]
            if kind in {"let", "typed_local", "let_pattern", "constant_local"}:
                child_env = self._local_with_facts(
                    statement, child_env, child_facts, scope=scope, premises=tuple(active_facts), record_active=True,
                )
                continue
            if kind in {"assert", "calc"}:
                fact = self._elaborate_assert(statement, child_env, (*active_facts, *child_facts))
                if kind == "assert" and statement["by"] is None and index + 1 < len(statements):
                    observe(self, "HOLDFAST128", statement,
                            "assertion repeats a proof fact already in scope" if fact in child_facts else None)
                child_facts.append(fact)
                continue
            if kind == "proof":
                sub_facts = self._elaborate_proof_statement(
                    self.node(statement["body"], "block"), child_env, (*active_facts, *child_facts)
                )
                child_facts.extend(sub_facts)
                continue
            if kind == "let_else":
                if index == len(statements) - 1:
                    raise self.fail("type", "a pure block requires an explicit terminal return after let-else", statement)
                synthetic = {"kind": "block", "span": by_node["span"], "statements": statements[index:]}
                evaluated = self.block(synthetic, child_env, target_goal, facts=(*active_facts, *child_facts))
                return finish(evaluated.term)
            if index == len(statements) - 1 and kind in {"match", "if", "return", "block"}:
                synthetic = {"kind": "block", "span": by_node["span"], "statements": [statement]}
                evaluated = self.block(synthetic, child_env, target_goal, facts=(*active_facts, *child_facts))
                return finish(evaluated.term)
            raise self.fail("unsupported", f"statement '{kind}' is not supported in an assert 'by' block", statement)

        if not child_facts:
            raise self.fail("type", "assert 'by' block contains no proof steps", by_node)
        goal_eq = self._extract_equality(target_goal)
        if goal_eq is not None and len(child_facts) >= 2:
            goal_type, lhs, rhs = goal_eq
            chained = self._chain_sequence(goal_type, lhs, rhs, tuple(child_facts))
            if chained is not None:
                return finish(chained)
        return finish(
            self._prove_proposition(
                target_goal,
                child_env,
                tuple(child_facts),
                assert_node,
                allow_refl=False,
                include_env=False,
            )
        )

    def _try_domain_solver_goal(
        self: _Elaborator,
        node: Node,
        goal: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> _Binding | None:
        if self._prove_extracted_equality_with_domain_solver(
            goal, environment, facts
        ) or (node["kind"] == "assert" and self._prove_bool_expr_with_domain_solver(self.node(node["value"]), environment)):
            self.used_domain_solver_in_proof = True
            return _Binding(_apps(_constant("Refl"), _BOOL, _term("bool", value=1)), goal)
        return None

    def _inline_nat_bound(
        self: _Elaborator, goal: _Term, environment: dict[str, _Binding], facts: tuple[_Binding, ...], node: Node,
    ) -> _Term | None:
        def comparison(prop: _Term) -> tuple[_Term, _Term, bool, bool] | None:
            equality = self._extract_equality(prop)
            if equality is not None and equality[0] == _BOOL and equality[2].kind == "bool":
                head, args = self.spine(equality[1])
                if len(args) == 2:
                    if head in {_constant("<="), _constant("<")}:
                        return args[0], args[1], head == _constant("<"), bool(equality[2].value)
                    if head in {_constant(">="), _constant(">")}:
                        return args[1], args[0], head == _constant(">"), bool(equality[2].value)
            return None

        def compare(left: _Term, right: _Term) -> _Term | None:
            test = _apps(_constant("<="), left, right)
            if self.whnf(test) == _term("bool", value=1):
                return _apps(_constant("Refl"), _BOOL, test)
            if right.kind == "app" and right.args[0] == _constant("Succ") and self.convertible(left, right.args[1]):
                return _app(_constant("holdfast_nat_leb_succ_self"), left)
            return None

        def common_addend(left: _Term, right: _Term) -> tuple[_Term, _Term, _Term, str] | None:
            left_head, left_args = self.spine(left)
            right_head, right_args = self.spine(right)
            if left_head != _constant("+") or right_head != left_head or len(left_args) != 2 or len(right_args) != 2:
                return None
            if self.convertible(left_args[1], right_args[1]):
                return left_args[0], right_args[0], left_args[1], "right"
            if self.convertible(left_args[0], right_args[0]):
                return left_args[1], right_args[1], left_args[0], "left"
            return None

        target = comparison(goal)
        if target is None or not target[3]:
            return None
        lower, upper, strict, _ = target
        trans = _constant("holdfast_nat_leb_trans")
        scoped_facts = self._expand_fact_bindings((*facts, *environment.values()))

        def comparisons() -> Iterator[tuple[_Term, _Term, _Term]]:
            for fact in scoped_facts:
                source = comparison(fact.type)
                if source is None:
                    continue
                start, end, strict_fact, truth = source
                witness = fact.term
                if not truth:
                    lemma = "holdfast_nat_leb_of_ltb_false" if strict_fact else "holdfast_nat_ltb_of_leb_false"
                    witness = _apps(_constant(lemma), start, end, witness)
                    start, end, strict_fact = end, start, not strict_fact
                operator = "ltb" if strict_fact else "leb"
                while True:
                    edge_start = _app(_constant("Succ"), start) if strict_fact else start
                    # Comparing two successors reduces to comparing their predecessors in Rocq.
                    _, smaller_start = self._peel_nat(self.whnf(edge_start))
                    _, smaller_end = self._peel_nat(self.whnf(end))
                    yield edge_start, end, witness
                    yield _app(_constant("Succ"), edge_start), _app(_constant("Succ"), end), witness
                    if smaller_start is not None and smaller_end is not None:
                        yield smaller_start, smaller_end, witness
                    relative = common_addend(start, end)
                    if relative is None:
                        break
                    start, end, addend, side = relative
                    lemma = _constant(f"holdfast_nat_{operator}_cancel_{side}")
                    witness = _apps(lemma, start, end, addend, witness)

        joins = 0

        def find_path(start: _Term, end: _Term) -> _Term | None:
            nonlocal joins

            def finish(right: _Term, witness: _Term) -> _Term | None:
                if self.convertible(right, end):
                    return witness
                if (suffix := compare(right, end)) is not None:
                    return _apps(trans, start, right, end, witness, suffix)
                return None

            reachable: dict[_Term, _Term] = {}
            edges: list[tuple[_Term, _Term, _Term]] = []
            for left, right, witness in comparisons():
                edges.append((left, right, witness))
                if self.convertible(start, left):
                    result = witness
                elif (prefix := compare(start, left)) is not None:
                    result = _apps(trans, start, left, right, prefix, witness)
                else:
                    continue
                if (proof := finish(right, result)) is not None:
                    return proof
                reachable.setdefault(right, result)

            # Single-premise proofs retain their ordinary elaboration budget.
            pending = deque(reachable)
            while pending:
                middle = pending.popleft()
                for left, right, witness in edges:
                    joins += 1
                    if joins > _MAX_NAT_BOUND_JOINS:
                        proposition = self._assertion_text(node)
                        failure = self.fail(
                            "limit", f"assertion proof search exhausted {_MAX_NAT_BOUND_JOINS} Nat bound joins: "
                            f"{proposition}; supply an explicit proof with 'by'", node,
                        )
                        raise HoleInspection(self).assertion_error(failure, goal, environment, facts)
                    if right in reachable:
                        continue
                    if self.convertible(middle, left):
                        result = _apps(trans, start, middle, right, reachable[middle], witness)
                    elif (bridge := compare(middle, left)) is not None:
                        suffix = _apps(trans, middle, left, right, bridge, witness)
                        result = _apps(trans, start, middle, right, reachable[middle], suffix)
                    else:
                        continue
                    if (proof := finish(right, result)) is not None:
                        return proof
                    reachable[right] = result
                    pending.append(right)
            return None

        lifts: list[_Term] = []
        operator = "ltb" if strict else "leb"
        while True:
            start = _app(_constant("Succ"), lower) if strict else lower
            if (proof := find_path(start, upper)) is not None:
                for lift in reversed(lifts):
                    proof = _app(lift, proof)
                return proof
            relative = common_addend(lower, upper)
            if relative is None:
                return NatDifferenceLogicProver(self).prove(goal, environment, facts, _MAX_NAT_BOUND_JOINS)
            lower, upper, addend, side = relative
            lemma = _constant(f"holdfast_nat_{operator}_add_{side}")
            lifts.append(_apps(lemma, lower, upper, addend))

    def _prove_with_egraph(
        self: _Elaborator,
        goal_type: _Term,
        lhs: _Term,
        rhs: _Term,
        all_facts: tuple[_Binding, ...],
        *,
        allow_refl: bool,
    ) -> _Term | None:
        if not allow_refl and self.resolve(lhs) == self.resolve(rhs):
            return None
        saved = self.snapshot_metas()
        try:
            egraph = VersionedEGraph(self)
            for fact in all_facts:
                extracted = self._extract_equality(fact.type)
                if extracted is None:
                    continue
                eq_type, u, v = extracted
                egraph.assert_equality(eq_type, u, v, fact.term)
                if self.whnf(eq_type) == _BOOL and self.whnf(v) == _term("bool", value=1):
                    uh, ua = self.spine(self.whnf(u))
                    if uh == _constant("eq_nat") and len(ua) == 2:
                        egraph.assert_equality(
                            _NAT,
                            ua[0],
                            ua[1],
                            _apps(_constant("holdfast_nat_eq_of_eqb"), ua[0], ua[1], fact.term),
                        )
                    elif uh in {_constant("eq_bool"), _constant("<==>")} and len(ua) == 2:
                        egraph.assert_equality(
                            _BOOL,
                            ua[0],
                            ua[1],
                            _apps(_constant("holdfast_eq_bool_true"), ua[0], ua[1], fact.term),
                        )
                    elif (
                        uh.kind == "const"
                        and isinstance(uh.value, str)
                        and uh.value.startswith("int_eq_")
                        and len(ua) == 2
                    ):
                        spec = _INT_SPECS.get(uh.value[len("int_eq_") :])
                        if spec is not None:
                            egraph.assert_equality(
                                spec.const,
                                ua[0],
                                ua[1],
                                _apps(_constant("holdfast_int_eq_true"), _term("nat", value=spec.tag), ua[0], ua[1], fact.term),
                            )
            proof = egraph.explain(goal_type, lhs, rhs)
            if proof is not None:
                return proof
            if allow_refl and self._unsolved_metas == 0:
                egraph.intern(lhs)
                egraph.intern(rhs)
                egraph.saturate_equalizer()
                proof = egraph.explain(goal_type, lhs, rhs)
                if proof is not None:
                    return proof
                if self.whnf(goal_type) == _NAT:
                    poly_proof = NatPolynomialEqualityProver(self).prove_equal_mod_egraph(egraph, lhs, rhs)
                    if poly_proof is not None:
                        return poly_proof
            if (slotted_proof := self._prove_with_slotted_egraph(
                goal_type, lhs, rhs, egraph, all_facts, allow_refl=allow_refl,
            )) is not None:
                return slotted_proof
        except HoldFastError:
            pass
        self.restore_metas(saved)
        return None

    def _contains_lambda(self: _Elaborator, term: _Term, depth: int = 0) -> bool:
        if depth > 32:
            return False
        resolved = self.resolve(term)
        if resolved.kind == "lam":
            return True
        return any(self._contains_lambda(arg, depth + 1) for arg in resolved.args)

    def _beta_reduce_term(self: _Elaborator, term: _Term, depth: int = 0) -> _Term:
        if depth > 32:
            return term
        resolved = self.resolve(term)
        if resolved.kind == "app" and len(resolved.args) == 2:
            fn = self._beta_reduce_term(resolved.args[0], depth + 1)
            arg = self._beta_reduce_term(resolved.args[1], depth + 1)
            if fn.kind == "lam":
                reduced = self.substitute(fn.args[1], cast("int", fn.value), arg)
                return self._beta_reduce_term(reduced, depth + 1)
            return resolved if (fn is resolved.args[0] and arg is resolved.args[1]) else _app(fn, arg)
        if resolved.kind == "lam" and len(resolved.args) == 2:
            new_body = self._beta_reduce_term(resolved.args[1], depth + 1)
            return (
                resolved
                if new_body is resolved.args[1]
                else _term("lam", resolved.args[0], new_body, value=resolved.value)
            )
        if not resolved.args or resolved.kind in {"meta", "fix", "pi", "let"}:
            return resolved
        new_args = tuple(self._beta_reduce_term(arg, depth + 1) for arg in resolved.args)
        if all(na is oa for na, oa in zip(new_args, resolved.args, strict=True)):
            return resolved
        return _Term(resolved.kind, resolved.value, new_args)

    def _term_to_slotted_expr(
        self: _Elaborator,
        term: _Term,
        bound: frozenset[int],
        depth: int = 0,
    ) -> SlottedExpr | None:
        if depth > 32:
            return None
        resolved = self.resolve(term)
        kind = resolved.kind
        if kind in {"meta", "fix", "pi", "let"}:
            return None
        if kind == "var":
            vid = cast("int", resolved.value)
            prefix = "__hf_b_" if vid in bound else "__hf_f_"
            return SlottedExpr(kind="var", name=f"{prefix}{vid}")
        if kind == "const":
            return SlottedExpr(kind="const", name=str(resolved.value))
        if kind in {"nat", "bool", "char", "unit"}:
            return SlottedExpr(kind="const", name=f"__{kind}_{resolved.value}")
        if kind == "lam" and len(resolved.args) == 2:
            vid = cast("int", resolved.value)
            body_s = self._term_to_slotted_expr(resolved.args[1], bound | {vid}, depth + 1)
            if body_s is None:
                return None
            return SlottedExpr(kind="lam", binder=f"__hf_b_{vid}", children=(body_s,))
        if kind == "app" and len(resolved.args) == 2:
            fn_s = self._term_to_slotted_expr(resolved.args[0], bound, depth + 1)
            arg_s = self._term_to_slotted_expr(resolved.args[1], bound, depth + 1)
            if fn_s is None or arg_s is None:
                return None
            return SlottedExpr(kind="app", children=(fn_s, arg_s))
        if not resolved.args:
            return SlottedExpr(kind="const", name=f"__{kind}_{resolved.value}")
        acc = SlottedExpr(kind="const", name=f"__op_{kind}_{resolved.value}")
        for arg in resolved.args:
            child_s = self._term_to_slotted_expr(arg, bound, depth + 1)
            if child_s is None:
                return None
            acc = SlottedExpr(kind="app", children=(acc, child_s))
        return acc

    def _prove_with_slotted_egraph(
        self: _Elaborator,
        goal_type: _Term,
        lhs: _Term,
        rhs: _Term,
        egraph: VersionedEGraph,
        all_facts: tuple[_Binding, ...],
        *,
        allow_refl: bool,
    ) -> _Term | None:
        if not allow_refl or self._unsolved_metas != 0:
            return None
        if not (self._contains_lambda(lhs) or self._contains_lambda(rhs)):
            return None
        s_lhs = self._term_to_slotted_expr(lhs, frozenset())
        s_rhs = self._term_to_slotted_expr(rhs, frozenset())
        if s_lhs is None or s_rhs is None:
            return None
        rules: list[SlottedRewriteRule] = []
        for idx, fact in enumerate(all_facts):
            extracted = self._extract_equality(fact.type)
            if extracted is None:
                continue
            _, u, v = extracted
            su = self._term_to_slotted_expr(u, frozenset())
            sv = self._term_to_slotted_expr(v, frozenset())
            if su is not None and sv is not None:
                rules.append(SlottedRewriteRule(f"fact_{idx}_fwd", su, sv, "eq_fact"))
                rules.append(SlottedRewriteRule(f"fact_{idx}_rev", sv, su, "eq_fact_sym"))
        sat = SlottedEGraph().saturate_and_explain(s_lhs, s_rhs, rules=tuple(rules))
        if not sat.equivalent:
            return None
        lhs_beta = self._beta_reduce_term(lhs)
        rhs_beta = self._beta_reduce_term(rhs)
        if self.convertible(lhs, rhs) or self.convertible(lhs_beta, rhs_beta):
            return _apps(_constant("Refl"), goal_type, lhs)
        mid_proof = egraph.explain(goal_type, lhs_beta, rhs_beta)
        if mid_proof is None:
            egraph.intern(lhs_beta)
            egraph.intern(rhs_beta)
            egraph.saturate_equalizer()
            mid_proof = egraph.explain(goal_type, lhs_beta, rhs_beta)
        if mid_proof is None:
            return None
        proof = mid_proof
        cur_left = lhs_beta
        if lhs_beta != lhs:
            if not self.convertible(lhs, lhs_beta):
                return None
            proof = _apps(
                _constant("Trans"),
                goal_type,
                lhs,
                lhs_beta,
                rhs_beta,
                _apps(_constant("Refl"), goal_type, lhs),
                proof,
            )
            cur_left = lhs
        if rhs_beta != rhs:
            if not self.convertible(rhs_beta, rhs):
                return None
            proof = _apps(
                _constant("Trans"),
                goal_type,
                cur_left,
                rhs_beta,
                rhs,
                proof,
                _apps(_constant("Refl"), goal_type, rhs_beta),
            )
        return proof

    def _inline_int_bound(
        self: _Elaborator,
        goal: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> _Term | None:
        saved = self.snapshot_metas()
        try:
            proof = FixedWidthIntOrderProver(self).prove(goal, environment, facts)
            if proof is not None:
                return proof
        except HoldFastError:
            pass
        self.restore_metas(saved)
        return None

    def _inline_order_contradiction(
        self: _Elaborator,
        goal: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> _Term | None:
        saved = self.snapshot_metas()
        try:
            if (nat_contra := NatDifferenceLogicProver(self).find_contradiction(
                goal, environment, facts, _MAX_NAT_BOUND_JOINS,
            )) is not None:
                return nat_contra
        except HoldFastError:
            self.restore_metas(saved)
        self.restore_metas(saved)
        try:
            if (int_contra := FixedWidthIntOrderProver(self).find_contradiction(
                goal, environment, facts,
            )) is not None:
                return int_contra
        except HoldFastError:
            pass
        self.restore_metas(saved)
        return None

    def _assertion_text(self: _Elaborator, node: Node) -> str:
        start, end = cast("list[int]", self.node(node["value"])["span"])
        if node["kind"] == "calc_step":
            start = cast("list[int]", node["span"])[0]
        return self.protocol.source[start:end].decode("utf-8")

    def _elaborate_calc(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], facts: tuple[_Binding, ...],
    ) -> _Binding:
        steps = self.nodes(node["steps"])
        operands = [self.node(node["start"]), *(self.node(step["value"]) for step in steps)]
        operators = [self.operator(step["operator"]) for step in steps]
        # Give leading integer literals the type of the first explicit operand.
        anchor = next((i for i, operand in enumerate(operands) if not self._is_unsuffixed_int_expr(operand)), 0)
        typed = self.expression(operands[anchor], environment)
        domain = typed.type
        self.unify(self.infer(domain), _SORT)
        terms = [typed.term if anchor == 0 else self.check(operands[0], domain, environment)]
        links: list[_Binding] = []
        strongest: _Term | None = None
        mark = len(self.active_facts)
        try:
            for index, (step, op) in enumerate(zip(steps, operators, strict=True), 1):
                self.site = step
                self.reset_budget()
                if self.current_induction is not None:
                    self.induction_facts = (*facts, *links)
                left = terms[-1]
                right = typed.term if index == anchor else self.check(operands[index], domain, environment)
                terms.append(right)
                if op == "==":
                    goal = _apps(_constant("Eq"), domain, left, right)
                else:
                    comparison = self._elaborate_comparison_pair(
                        op, cast("Node", step["operator"]), _Binding(left, domain), _Binding(right, domain),
                        operands[index - 1], operands[index], step,
                    )
                    goal = _apps(_constant("Eq"), _BOOL, comparison.term, _term("bool", value=1))
                    if strongest is None or op in {"<", ">"}:
                        strongest = self.spine(comparison.term)[0]
                link = self._elaborate_assert(step, environment, (*facts, *links), goal=goal)
                links.append(link)
                self.active_facts.extend(self._fact_bool_terms((link,), {}))
        finally:
            del self.active_facts[mark:]
        proofs = [link.term for link in links]
        if strongest is None:
            proof = compose_equalities(domain, terms, proofs)
            return _Binding(proof, _apps(_constant("Eq"), domain, terms[0], terms[-1]))
        proof = compose_order_chain(self.whnf(domain), terms, operators, proofs)
        test = _apps(strongest, terms[0], terms[-1])
        return _Binding(proof, _apps(_constant("Eq"), _BOOL, test, _term("bool", value=1)))

    def _elaborate_assert(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], facts: tuple[_Binding, ...],
        *, goal: _Term | None = None,
    ) -> _Binding:
        saved_facts = self.induction_facts
        if self.current_induction is not None:
            self.induction_facts = facts
        try:
            self.site = node
            self.reset_budget()
            if node["kind"] == "calc":
                result = self._elaborate_calc(node, environment, facts)
            else:
                if goal is None:
                    goal = self.asserted_proposition(self.node(node["value"]), environment)
                result = self._assertion_proof(node, goal, environment, facts)
        finally:
            self.induction_facts = saved_facts
        if self.in_inline_proof:
            free = self.free(result.type) | self.free(result.term)
            if self.hole_inspection is not None and not free.isdisjoint(self.hole_inspection.placeholders):
                # A diagnostic placeholder can inform later goals, but has no exportable witness.
                return result
            if free:
                context = set().union(*(self.free(binding.term) | self.free(binding.type)
                                        for binding in (*facts, *environment.values())))
                if not free <= context:
                    raise self.fail("type", "inline assertion proof refers to a variable outside its context", node)
            pending = list(free)
            while pending:
                more = self.free(self.types[pending.pop()]) - free
                free.update(more)
                pending.extend(more)
            variables = [_term("var", value=index) for index in sorted(free)]
            signature = self.wrap("pi", variables, result.type)
            definition = self.wrap("lam", variables, result.term)
            start, end = cast("list[int]", node["span"])
            name = f"{self.emission_prefix}_assert_{start}_{end}_{len(self.inline_assertions)}"
            witness = f"Definition {name} : {self.render(signature)} :=\n  {self.render(definition)}."
            self.inline_assertions.append(((start, end), witness))
            if self.assertion_inspection is not None and node["kind"] != "calc":
                self.assertion_inspection.observe(start, result.type, environment)
        return result

    def _assertion_proof(
        self: _Elaborator, node: Node, goal: _Term, environment: dict[str, _Binding], facts: tuple[_Binding, ...],
    ) -> _Binding:
        by_raw = node["by"]
        if by_raw is None:
            if self.in_post_env_theorem and not self.in_inline_proof:
                solved = self._try_domain_solver_goal(node, goal, environment, facts)
                if solved is not None:
                    return solved
            saved_prove_m = self.snapshot_metas()
            try:
                term = self._prove_proposition(goal, environment, facts, node)
            except HoldFastError as failure:
                self.restore_metas(saved_prove_m)
                if self.in_inline_proof and failure.kind == "type":
                    proposition = self._assertion_text(node)
                    pending = self.fail(
                        "type", f"assertion could not be established: {proposition}; supply an explicit proof with 'by'", node,
                    )
                    error = HoleInspection(self).assertion_error(pending, goal, environment, facts)
                    elaborate_refinements.equality(self, error, node, goal, environment)
                    raise error from failure
                if self.in_inline_proof:
                    raise
                has_span_env = self.in_post_env_theorem or any(
                    self.spine(self.whnf(b.type))[0] == _constant("Span") for b in environment.values()
                )
                if (
                    self.current_return_type is not None
                    and self._is_prop_type(self.current_return_type)
                    and not has_span_env
                ):
                    raise
                solved = self._try_domain_solver_goal(node, goal, environment, facts)
                if solved is not None:
                    return solved
                raise
        else:
            by_node = self.node(by_raw)
            if by_node["kind"] == "block":
                mark = len(self.active_facts)
                try:
                    term = self._elaborate_by_block(goal, by_node, environment, facts, node)
                finally:
                    del self.active_facts[mark:]
            else:
                term = self._elaborate_by_expression(goal, by_node, environment, facts, node)
        return _Binding(term, goal)

    def _elaborate_proof_statement(
        self: _Elaborator, body_node: Node, environment: dict[str, _Binding], facts: tuple[_Binding, ...]
    ) -> list[_Binding]:
        self.node(body_node, "block")
        statements = self.nodes(body_node["statements"])
        extended = dict(environment)
        new_facts: list[_Binding] = []
        for index, statement in enumerate(statements):
            self.site = statement
            kind = statement["kind"]
            if kind in {"let", "typed_local", "let_pattern", "constant_local"}:
                extended = self._local_with_facts(statement, extended, new_facts)
                continue
            if kind in {"assert", "calc"}:
                fact = self._elaborate_assert(statement, extended, (*facts, *new_facts))
                if kind == "assert" and statement["by"] is None and index + 1 < len(statements):
                    observe(self, "HOLDFAST128", statement,
                            "assertion repeats a proof fact already in scope" if fact in new_facts else None)
                new_facts.append(fact)
                continue
            if kind == "proof":
                sub = self._elaborate_proof_statement(
                    self.node(statement["body"], "block"), extended, (*facts, *new_facts)
                )
                new_facts.extend(sub)
                continue
            raise self.fail("unsupported", f"statement '{kind}' requires the full frontend", statement)
        return new_facts

    def _try_instantiate_existential(
        self: _Elaborator,
        goal_whnf: _Term,
        fact_term: _Term,
        fact_type: _Term,
        environment: dict[str, _Binding],
    ) -> _Term | None:
        saved_ex = self.snapshot_metas()
        ex_layers: list[tuple[_Term, _Term, _Term]] = []
        curr_ex = goal_whnf
        while curr_ex.kind == "ex":
            ex_dom = curr_ex.args[0]
            ex_lam = curr_ex.args[1]
            w_meta = self.meta(ex_dom, environment)
            ex_layers.append((ex_dom, ex_lam, w_meta))
            curr_ex = self.whnf(self.substitute(ex_lam.args[1], cast("int", ex_lam.value), w_meta))
        if self._match_meta_pattern(curr_ex, fact_type) and all(
            self.resolve(wm).kind != "meta" for _, _, wm in ex_layers
        ):
            acc_proof = fact_term
            for k_ex in range(len(ex_layers) - 1, -1, -1):
                dom_k, lam_k, wm_k = ex_layers[k_ex]
                for j_ex in range(k_ex):
                    prev_var_id = cast("int", ex_layers[j_ex][1].value)
                    prev_val = self.resolve(ex_layers[j_ex][2])
                    dom_k = self.substitute(dom_k, prev_var_id, prev_val)
                    lam_k = self.substitute(lam_k, prev_var_id, prev_val)
                acc_proof = _term("ex_intro", dom_k, lam_k, self.resolve(wm_k), acc_proof)
            return acc_proof
        self.restore_metas(saved_ex)
        return None

    def _normalize_if_cond(self: _Elaborator, raw_cond: _Term) -> _Term:
        raw_cond_w = self.whnf(raw_cond)
        cond_head, cond_args = self.spine(raw_cond_w)
        if (
            cond_head.kind == "const"
            and isinstance(cond_head.value, str)
            and cond_head.value.startswith("int_ne_")
            and len(cond_args) == 2
        ):
            eq_name = "int_eq_" + cond_head.value[len("int_ne_") :]
            return _apps(_constant(eq_name), cond_args[0], cond_args[1])
        return raw_cond_w

    def _local_with_facts(
        self: _Elaborator,
        statement: Node,
        environment: dict[str, _Binding],
        facts_list: list[_Binding],
        *,
        record_active: bool = False,
        scope: ExistentialScope | None = None,
        premises: tuple[_Binding, ...] = (),
    ) -> dict[str, _Binding]:
        previous_keys = set(environment)
        if scope is not None and statement["kind"] == "let_pattern":
            extended, evidence = scope.unpack(self, statement, environment, (*premises, *facts_list))
            if evidence is not None:
                facts_list.append(evidence)
                if record_active:
                    self.active_facts.extend(self._fact_bool_terms(self._expand_fact_bindings((evidence,)), extended))
                return extended
        else:
            extended = self.local(statement, environment)
        if (self.in_executable_function and not self.in_inline_proof
                and statement["kind"] in {"let", "typed_local", "var"}):
            name = self.name(statement["name"])
            self._note_runtime_type(statement, extended[name].type)
            if statement["kind"] == "var":
                extended[name] = extended[name].written(statement, "Initialization")
        for new_key in set(extended) - previous_keys:
            bound = extended[new_key]
            if self._is_prop_type(bound.type):
                facts_list.append(bound)
                if record_active:
                    self.active_facts.extend(self._fact_bool_terms((bound,), extended))
        return extended
