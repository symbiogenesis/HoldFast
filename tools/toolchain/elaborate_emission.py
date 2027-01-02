# SPDX-License-Identifier: Apache-2.0
"""Render Gallina terms and discharge or report contract obligations."""

from typing import TYPE_CHECKING, cast

from toolchain.elaborate_types import (
    _BOOL,
    _GALLINA,
    _NAT,
    _UNIT,
    _WORD_SPAN_ELEMENTS,
    Node,
    _apps,
    _Binding,
    _constant,
    _IntSpec,
    _Term,
    _term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _EmissionMixin:
    def _solver_statement(
        self: _Elaborator,
        binders: list[_Term],
        goal: _Term,
        fact_bools: list[_Term],
    ) -> tuple[_Term, bool]:
        """Generalize a solver result over declaration binders.
        For elaboration locals such as loop states, include every visible fact as a premise
        so the statement matches the discharged condition. Return it and whether it generalized.
        """
        bound = {cast("int", v.value) for v in binders}
        extra_ids = set(self.free(goal)) - bound
        premises: list[_Term] = []
        if extra_ids:
            seen: set[_Term] = set()
            for fact in fact_bools:
                if fact in seen:
                    continue
                seen.add(fact)
                premises.append(_apps(_constant("Eq"), _BOOL, fact, _term("bool", value=1)))
                extra_ids |= set(self.free(fact)) - bound
            pending = list(extra_ids)
            while pending:
                index = pending.pop()
                for dependency in set(self.free(self.types[index])) - bound - extra_ids:
                    extra_ids.add(dependency)
                    pending.append(dependency)
        statement = goal
        for premise in reversed(premises):
            statement = self.pi(premise, statement)
        extra_vars = [_term("var", value=index) for index in sorted(extra_ids)]
        statement = self.wrap("pi", [*binders, *extra_vars], statement)
        return statement, bool(extra_ids)

    def _emit_solver_trusted(
        self: _Elaborator,
        emitted: str,
        statement: _Term,
        node: Node,
        reason: str,
        generic_count: int,
    ) -> _Term:
        """Emit a counted axiom with the original obligation.
        Print Assumptions names it. Its marker supplies the ledger's location and reason.
        """
        self.complete(statement)
        axiom = f"holdfast_solver_{emitted}"
        location = self.protocol.error("trust", reason, node)
        self.output.append(
            f"(* holdfast-solver-trust: {emitted} at {location.line}:{location.column}; {reason} *)\n"
            f"Axiom {axiom} : {self.render(statement)}."
        )
        self.constants[axiom] = _Binding(_constant(axiom), statement, generic_count)
        return _constant(axiom)

    def _replace_images(self: _Elaborator, term: _Term, images: list[tuple[_Term, _Term]]) -> _Term:
        """Replace symbolic post-states by the named kernel images of the same effect."""
        if not images:
            return term
        memo: dict[int, _Term] = {}

        def walk(current: _Term) -> _Term:
            key = id(current)
            if key in memo:
                return memo[key]
            resolved = self.resolve(current)
            replaced: _Term | None = None
            for old, new in images:
                if resolved == old:
                    replaced = new
                    break
            if replaced is None:
                children = tuple(walk(child) for child in resolved.args)
                replaced = resolved if children == resolved.args else _Term(resolved.kind, resolved.value, children)
            memo[key] = replaced
            return replaced

        return walk(term)

    def _emit_obligation(
        self: _Elaborator,
        emitted: str,
        binders: list[_Term],
        prop: _Term,
        proof: _Term | None,
        node: Node,
        reason: str,
        generic_count: int,
        fact_bools: list[_Term],
        images: list[tuple[_Term, _Term]] | None = None,
    ) -> None:
        """Emit a contract obligation with a kernel proof or as a solver-trusted assumption."""
        bound = {cast("int", v.value) for v in binders}
        if proof is not None and self.free(prop) <= bound and self.free(proof) <= bound:
            signature = self.wrap("pi", binders, prop)
            definition = self.wrap("lam", binders, self._replace_images(proof, images or []))
            signature = self.complete(signature)
            definition = self.complete(definition)
            self.output.append(f"Definition {emitted} : {self.render(signature)} :=\n  {self.render(definition)}.")
        else:
            facts = [self._replace_images(fact, images or []) for fact in fact_bools]
            signature, generalized = self._solver_statement(binders, prop, facts)
            if generalized:
                reason = f"{reason}; generalized over elaboration-local state with its facts"
            definition = self._emit_solver_trusted(emitted, signature, node, reason, generic_count)
            # The axiom carries the statement; the export's type is inferred from it.
            self.output.append(f"Definition {emitted} :=\n  {self.render(definition)}.")
        self.constants[emitted] = _Binding(_constant(emitted), signature, generic_count)
        self.definitions[emitted] = definition

    def render(self: _Elaborator, term: _Term) -> str:
        memo: dict[int, tuple[_Term, str]] = {}

        def go(node: _Term) -> str:
            if node.kind == "raw":
                return str(node.value)
            tid = id(node)
            cached = memo.get(tid)
            if cached is not None and cached[0] is node:
                return cached[1]
            self.tick()
            resolved = self.resolve(node)
            kind = resolved.kind
            if kind == "raw":
                out = str(resolved.value)
            elif kind == "sort":
                out = "Prop" if resolved.value == -1 else f"Type@{{holdfast_u{resolved.value}}}"
            elif kind == "var":
                out = f"holdfast_v{resolved.value}"
            elif kind == "const":
                name = cast("str", resolved.value)
                if name in _GALLINA:
                    out = _GALLINA[name]
                elif name in self.definitions or name in self.constants:
                    out = name
                else:
                    raise self.fail("protocol", "unmapped internal constant")
            elif kind == "nat":
                out = f"({resolved.value} : Corelib.Init.Datatypes.nat)"
            elif kind == "char":
                out = f"(holdfast_mk_char ({resolved.value} : Corelib.Init.Datatypes.nat))"
            elif kind == "int":
                spec = cast("_IntSpec", self._int_spec(resolved.args[0]))
                int_val = cast("int", resolved.value)
                unsigned = int_val & ((1 << spec.bits) - 1)
                bits_term = "holdfast_bnil"
                for nib_idx in range(0, spec.bits, 4):
                    nib = (unsigned >> nib_idx) & 0xF
                    bits_term = f"(holdfast_x{nib:x} {bits_term})"
                out = f"(@holdfast_mk_int ({spec.tag} : Corelib.Init.Datatypes.nat) {bits_term})"
            elif kind == "bool":
                out = "Corelib.Init.Datatypes.true" if resolved.value else "Corelib.Init.Datatypes.false"
            elif kind == "unit":
                out = "Corelib.Init.Datatypes.tt"
            elif kind == "static":
                value = resolved.args[1] if self.free(resolved) else self.whnf(resolved)
                out = go(value)
            elif kind == "let":
                domain, value, body = resolved.args
                out = f"(let holdfast_v{resolved.value} : {go(domain)} := {go(value)} in {go(body)})"
            elif kind == "fix":
                sig, lam_body, struct_var_term, _ = resolved.args
                binders: list[str] = []
                curr_lam = self.resolve(lam_body)
                curr_sig = self.resolve(sig)
                while curr_lam.kind == "lam" and curr_sig.kind == "pi":
                    domain = curr_lam.args[0]
                    binders.append(f"(holdfast_v{curr_lam.value} : {go(domain)})")
                    curr_lam = self.resolve(curr_lam.args[1])
                    curr_sig = self.resolve(curr_sig.args[1])
                binder_str = " ".join(binders)
                struct_name = f"holdfast_v{struct_var_term.value}"
                out = (
                    f"(fix holdfast_v{resolved.value} {binder_str} {{struct {struct_name}}} : "
                    f"{go(curr_sig)} := {go(curr_lam)})"
                )
            elif kind in {"pi", "lam"}:
                domain, body = resolved.args
                binder = f"holdfast_v{resolved.value} : {go(domain)}"
                out = (f"(forall ({binder}), {go(body)})" if kind == "pi"
                       else f"(fun ({binder}) => {go(body)})")
            elif kind == "app":
                head, arguments = self.spine(resolved)
                rendered_head = go(head)
                if (head.kind == "const" and head.value in {
                    "Span", "Span_Length", "Span_Tag", "Span_PermRead", "Span_CanRead", "Span_Read",
                } and self.resolve(arguments[0]) in _WORD_SPAN_ELEMENTS):
                    self.uses_word_span = True
                    rendered_head = f"holdfast_Word{head.value}"
                prefix = "(@" if (head.kind == "const" and not rendered_head.startswith("(")) else "("
                out = prefix + rendered_head + " " + " ".join(go(value) for value in arguments) + ")"
            elif kind == "prod":
                out = f"(@Corelib.Init.Datatypes.prod {go(resolved.args[0])} {go(resolved.args[1])})"
            elif kind == "pair":
                out = "(@Corelib.Init.Datatypes.pair " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind == "sigT":
                out = f"(@Corelib.Init.Specif.sigT {go(resolved.args[0])} {go(resolved.args[1])})"
            elif kind == "existT":
                out = "(@Corelib.Init.Specif.existT " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind in {"projT1", "projT2"}:
                out = f"(@Corelib.Init.Specif.{kind} " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind in {"ex", "ex_intro", "and", "conj"}:
                out = f"(@Corelib.Init.Logic.{kind} " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind == "sum":
                out = f"(@Corelib.Init.Datatypes.sum {go(resolved.args[0])} {go(resolved.args[1])})"
            elif kind in {"inl", "inr"}:
                out = f"(@Corelib.Init.Datatypes.{kind} " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind == "if":
                _, condition, then_branch, else_branch = resolved.args
                out = f"(if {go(condition)} then {go(then_branch)} else {go(else_branch)})"
            elif kind == "bool_match":
                motive, scrutinee, true_branch, false_branch = resolved.args
                binder = f"holdfast_v{motive.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| Corelib.Init.Datatypes.true => {go(true_branch)} "
                       f"| Corelib.Init.Datatypes.false => {go(false_branch)} end)")
            elif kind == "unit_match":
                motive, scrutinee, body = resolved.args
                binder = f"holdfast_v{motive.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| Corelib.Init.Datatypes.tt => {go(body)} end)")
            elif kind == "pair_match":
                motive, scrutinee, branch = resolved.args
                inner = branch.args[1]
                binder = f"holdfast_v{motive.value}"
                left_binder = f"holdfast_v{branch.value}"
                right_binder = f"holdfast_v{inner.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| @Corelib.Init.Datatypes.pair _ _ {left_binder} {right_binder} => {go(inner.args[1])} end)")
            elif kind == "sigT_match":
                motive, scrutinee, branch = resolved.args
                inner = branch.args[1]
                binder = f"holdfast_v{motive.value}"
                fst_binder = f"holdfast_v{branch.value}"
                snd_binder = f"holdfast_v{inner.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| @Corelib.Init.Specif.existT _ _ {fst_binder} {snd_binder} => {go(inner.args[1])} end)")
            elif kind == "sum_match":
                motive, scrutinee, left_branch, right_branch = resolved.args
                binder = f"holdfast_v{motive.value}"
                left_binder = f"holdfast_v{left_branch.value}"
                right_binder = f"holdfast_v{right_branch.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| @Corelib.Init.Datatypes.inl _ _ {left_binder} => {go(left_branch.args[1])} "
                       f"| @Corelib.Init.Datatypes.inr _ _ {right_binder} => {go(right_branch.args[1])} end)")
            elif kind == "inductive_match":
                motive, scrutinee, *branches = resolved.args
                family = self.inductives_by_type[cast("str", resolved.value)]
                arms: list[str] = []
                for constructor, branch in zip(family.constructors, branches, strict=True):
                    names = ["_"] * len(family.generic_vars)
                    arm = branch
                    for _ in constructor.fields:
                        names.append(f"holdfast_v{arm.value}")
                        arm = arm.args[1]
                    arms.append(f"| @{constructor.ctor_const} {' '.join(names)} => {go(arm)}")
                out = (f"(match {go(scrutinee)} as holdfast_v{motive.value} return {go(motive.args[1])} with "
                       f"{' '.join(arms)} end)")
            elif kind == "nat_match":
                motive, scrutinee, zero_branch, succ_branch = resolved.args
                binder = f"holdfast_v{motive.value}"
                pred_binder = f"holdfast_v{succ_branch.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| Corelib.Init.Datatypes.O => {go(zero_branch)} "
                       f"| Corelib.Init.Datatypes.S {pred_binder} => {go(succ_branch.args[1])} end)")
            elif kind == "nat_index_transport":
                out = "(@Corelib.Init.Logic.eq_rect Corelib.Init.Datatypes.nat " + " ".join(
                    go(value) for value in resolved.args
                ) + ")"
            else:
                raise self.fail("inference", "cannot emit an unresolved term")
            memo[tid] = (node, out)
            return out

        return go(term)

    def _split_and_conjuncts(self: _Elaborator, term: _Term) -> list[_Term]:
        w = self.whnf(term)
        head, args = self.spine(w)
        if head == _constant("&&") and len(args) == 2:
            return [*self._split_and_conjuncts(args[0]), *self._split_and_conjuncts(args[1])]
        return [term]

    def _entailed_by_theorem_facts(
        self: _Elaborator, ens_prop: _Term, _post_env: dict[str, _Binding]
    ) -> bool:
        if not self.final_theorem_facts:
            return False
        prop_eqs: list[tuple[_Term, _Term, _Term]] = []
        bool_conjuncts: list[_Term] = []
        for fact in self.final_theorem_facts:
            saved = self.snapshot_metas()
            if self._try_unify(fact.type, ens_prop):
                return True
            self.restore_metas(saved)
            f_ext = self._extract_equality(fact.type)
            if f_ext is not None:
                f_ty, f_u, f_v = f_ext
                if self.whnf(f_ty) == _BOOL and self.whnf(f_v) == _term("bool", value=1):
                    for c in self._split_and_conjuncts(f_u):
                        bool_conjuncts.append(c)
                        c_w = self.whnf(c)
                        c_h, c_args = self.spine(c_w)
                        if (
                            c_h.kind == "const"
                            and isinstance(c_h.value, str)
                            and (
                                c_h.value in {"eq_nat", "char_eq", "eq_bool"}
                                or c_h.value.startswith("int_eq_")
                            )
                            and len(c_args) == 2
                        ):
                            prop_eqs.append((_UNIT, c_args[0], c_args[1]))
                else:
                    prop_eqs.append((f_ty, f_u, f_v))

        def match_eq(lhs: _Term, rhs: _Term) -> bool:
            lhs_s = self._simplify_span_read_with_facts(lhs, self.active_facts)
            rhs_s = self._simplify_span_read_with_facts(rhs, self.active_facts)
            for _, u, v in prop_eqs:
                u_s = self._simplify_span_read_with_facts(u, self.active_facts)
                v_s = self._simplify_span_read_with_facts(v, self.active_facts)
                for a1, a2 in ((lhs, rhs), (lhs_s, rhs_s)):
                    for b1, b2 in ((u, v), (u_s, v_s)):
                        saved = self.snapshot_metas()
                        if (self._try_unify(a1, b1) and self._try_unify(a2, b2)) or (
                            self._try_unify(a1, b2) and self._try_unify(a2, b1)
                        ):
                            return True
                        self.restore_metas(saved)
            return False

        def match_bool_conjunct(conj: _Term) -> bool:
            for bc in bool_conjuncts:
                saved = self.snapshot_metas()
                if self._try_unify(conj, bc):
                    return True
                self.restore_metas(saved)
            c_w = self.whnf(conj)
            c_h, c_args = self.spine(c_w)
            return (
                c_h.kind == "const"
                and isinstance(c_h.value, str)
                and (
                    c_h.value in {"eq_nat", "char_eq", "eq_bool"}
                    or c_h.value.startswith("int_eq_")
                )
                and len(c_args) == 2
                and match_eq(c_args[0], c_args[1])
            )

        e_ext = self._extract_equality(ens_prop)
        if e_ext is not None:
            e_ty, e_u, e_v = e_ext
            if self.whnf(e_ty) == _BOOL and self.whnf(e_v) == _term("bool", value=1):
                conjs = self._split_and_conjuncts(e_u)
                if conjs and all(match_bool_conjunct(c) for c in conjs):
                    return True
            if match_eq(e_u, e_v):
                return True
        return False

    def _prove_extracted_equality_with_domain_solver(
        self: _Elaborator,
        prop: _Term,
        env: dict[str, _Binding],
        facts: tuple[_Binding, ...] = (),
    ) -> bool:
        extracted = self._extract_equality(prop)
        if extracted is None:
            return False
        eq_ty_w = self.whnf(extracted[0])
        if (
            eq_ty_w == _BOOL
            and self.whnf(extracted[2]) == _term("bool", value=1)
            and self._prove_bool_precondition(extracted[1], env)
        ):
            return True
        if eq_ty_w == _NAT or self._int_spec(eq_ty_w) is not None:
            spec = self._int_spec(eq_ty_w)
            bool_facts = self._expand_bool_facts(
                [*self.active_facts, *self._fact_bool_terms(facts, env)]
            )
            return self._prove_comparison("eq", spec, extracted[1], extracted[2], bool_facts)
        return False

    def _prove_bool_expr_with_domain_solver(
        self: _Elaborator, val_node: Node, env: dict[str, _Binding]
    ) -> bool:
        def _probe() -> bool:
            expr_b = self.expression(val_node, env)
            return self.whnf(expr_b.type) == _BOOL and self._prove_bool_precondition(expr_b.term, env)

        return self.speculative_probe(_probe)
