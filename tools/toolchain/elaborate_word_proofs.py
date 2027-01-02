# SPDX-License-Identifier: Apache-2.0
"""Check word operation preconditions and construct replayable equations for Rocq."""

from collections import deque
from typing import TYPE_CHECKING, Literal, cast

from toolchain.ast import DiagnosticRule
from toolchain.elaborate_holes import WordClause, word_observer
from toolchain.elaborate_solver import _NEGATE_INT_FLIP, _NEGATE_NAT_FLIP
from toolchain.elaborate_types import (
    _INT_SPECS,
    _U8,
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


class _WordProofsMixin:
    def _midpoint_addition(
        self: _Elaborator, left: _Term, right: _Term, facts: list[_Term],
    ) -> Literal["middle", "advance"] | None:
        if self._guarded_midpoint(_apps(_constant("int_add_usize"), left, right), facts) is not None:
            return "middle"
        if right == _int_term(_INT_SPECS["usize"], 1) and self._guarded_midpoint(left, facts) is not None:
            return "advance"
        return None

    def _certify_word_operation(
        self: _Elaborator, operation: str, spec: _IntSpec, operands: tuple[_Term, ...],
        environment: dict[str, _Binding], node: Node,
    ) -> _Binding:
        ordinary = _apps(_constant(f"int_{operation}_{spec.name}"), *operands)
        result = _Binding(ordinary, spec.const)
        start, end = cast("list[int]", node["span"])
        selection = self.require_word_proofs
        if selection is False or (isinstance(selection, frozenset) and (start, end) not in selection):
            return result
        variables = set().union(*(self.free(operand) for operand in operands))
        variable = next(iter(variables)) if len(variables) == 1 else None
        var_spec = self._int_spec(self.types[variable]) if variable is not None else None
        raw = self.render(ordinary)
        args = " ".join(self.render(arg) for arg in operands)
        checked_op = "holdfast_checked_wrap_shl" if operation == "wrap_shl" else f"holdfast_int_chk_{operation}"
        checked = f"({checked_op} {spec.tag} {args})"
        equality = f"{checked} = holdfast_Result_Ok (holdfast_int {spec.tag}) holdfast_ArithmeticError {raw}"
        facts = list(dict.fromkeys([*self.active_facts, *self._fact_bool_terms((), environment)]))
        if not variables:
            statement = equality
            script = "reflexivity."
        elif (operation == "add" and spec == _INT_SPECS["usize"]
              and (step := self._midpoint_addition(operands[0], operands[1], self._expand_bool_facts(facts)))):
            self.uses_midpoint = True
            if step == "middle":
                inputs = "lo (holdfast_int_div 4 (holdfast_int_sub 4 hi lo) (holdfast_nat_to_usize 2))"
                projection = "proj1 H"
            else:
                inputs = "(HoldFastMidpoint.middle lo hi) (holdfast_nat_to_usize 1)"
                projection = "proj2 (proj2 (proj2 H))"
            statement = (f"forall lo hi, holdfast_int_lt 4 lo hi = true -> holdfast_int_chk_add 4 {inputs} = "
                         f"holdfast_Result_Ok (holdfast_int 4) holdfast_ArithmeticError (holdfast_int_add 4 {inputs})")
            script = ("intros lo hi G. pose proof (HoldFastMidpoint.midpoint lo hi G) as H. "
                      f"exact ({projection}).")
        elif (widened := self._widened_byte_equation(operation, spec, operands)) is not None:
            statement, script = widened
        elif operation == "mul" and not spec.signed and (
            product := self._widened_product_equation(spec, operands, facts)
        ) is not None:
            statement, script = product
        elif operation in {"div", "rem"} and spec.const == _U8 and (
            copied := self._copied_byte_equation(operands[1], variables, facts, equality)
        ) is not None:
            statement, script = copied
        elif variable is not None and var_spec is not None and var_spec.bits == 8:
            bound = f"holdfast_v{variable}"
            # Retain comparisons on the symbolic byte as hypotheses in the checked statement.
            guard = _term("bool", value=1)
            for fact in facts:
                comparison = self._parse_cmp_fact(fact)
                if comparison is not None and self.free(fact) <= variables and all(
                    self._word_replay_literal(arg) is not None or (arg.kind == "var" and arg.value == variable)
                    for arg in comparison[2:]
                ):
                    guard = _apps(_constant("&&"), fact, guard)
            guard_text = self.render(guard)
            test = f"(fun {bound} : holdfast_int {var_spec.tag} => if {guard_text} then holdfast_int_agrees {spec.tag} {checked} {raw} else true)"
            statement = f"forall {bound} : holdfast_int {var_spec.tag}, {guard_text} = true -> {equality}"
            script = (f"intros {bound} Hguard. apply holdfast_int_agrees_sound. "
                      f"pose proof (holdfast_every_word_sound {var_spec.tag} {test} eq_refl {bound}) as H. "
                      f"change ((if {guard_text} then holdfast_int_agrees {spec.tag} {checked} {raw} else true) = true) in H. "
                      "now rewrite Hguard in H.")
        else:
            statement, script = self._symbolic_word_equation(operation, spec, operands, variables, facts, equality, node)
        key = (start, end, statement)
        if key not in self.word_proofs:
            name = f"{self.emission_prefix}_word_{start}_{end}_{len(self.word_proofs)}"
            self.word_proofs[key] = f"Lemma {name} : {statement}.\nProof. {script} Qed."
            if (observer := word_observer.get()) is not None:
                symbol = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%"}.get(operation)
                if symbol is not None:
                    observer.append(WordClause(self, (start, end), operands[0], tuple(facts), environment.copy(),
                                               (symbol, spec, operands[1]), name, statement))
        return result

    def _copied_byte_equation(
        self: _Elaborator, divisor: _Term, variables: set[int], facts: list[_Term], equality: str,
    ) -> tuple[str, str] | None:
        """Replay the store lookup under the source bound before abstracting word operands."""
        head, args = self.spine(self.resolve(divisor))
        if head != _constant("Span_Read") or len(args) != 3:
            return None
        elem, span, index = args
        copy_head, copy_args = self.spine(self.resolve(span))
        if copy_head != _constant("Span_CopyPrefix") or len(copy_args) != 4 or index.kind != "int":
            return None
        _, dst, src, count = copy_args
        bound = _INT_SPECS["usize"]
        if not any(self._parse_cmp_fact_shape(f) in {
            ("lt", bound, index, count), ("gt", bound, count, index),
        } for f in self._expand_word_replay_facts(facts)):
            return None
        value = self.whnf(_apps(_constant("Span_Read"), elem, src, index))
        if value.kind != "int" or value.value == 0:
            return None
        names = [f"holdfast_v{v}" for v in sorted(variables)]
        binders = " ".join(f"({name} : {self.render(self.types[v])})"
                           for name, v in zip(names, sorted(variables), strict=True))
        guard = f"holdfast_int_lt 4 {self.render(index)} {self.render(count)}"
        original = self.render(_apps(_constant("Span_Read"), elem, dst, index))
        byte = self.render(value)
        statement = f"forall {binders}, {guard} = true -> {equality}"
        script = (f"intros {' '.join(names)} Hbound. assert (Hread : {self.render(divisor)} = {byte}). "
                  f"{{ change ((if {guard} then {byte} else {original}) = {byte}). now rewrite Hbound. }} "
                  "rewrite Hread. reflexivity.")
        return statement, script

    def _word_replay_literal(self: _Elaborator, term: _Term) -> _Term | None:
        if term.kind == "int":
            return term
        if term.kind == "const" and isinstance(term.value, str):
            binding = self.constants.get(term.value)
            if binding is not None and binding.constant:
                definition = self.definitions.get(term.value)
                if definition is not None and definition.kind == "int":
                    return definition
        return None

    def _widened_byte_equation(
        self: _Elaborator, operation: str, spec: _IntSpec, operands: tuple[_Term, ...],
    ) -> tuple[str, str] | None:
        if operation == "add" and spec.name == "usize":
            literal, widened = operands
        elif operation == "shl" and not spec.signed:
            widened, literal = operands
        else:
            return None
        head, arguments = self.spine(widened)
        value_term = self._word_replay_literal(literal)
        if value_term is None or head != _constant(f"int_from_u8_{spec.name}") or len(arguments) != 1:
            return None
        byte = _INT_SPECS["u8"]
        value = cast("int", value_term.value)
        if operation == "add":
            if value > spec.max_val - byte.max_val:
                return None
            args = f"{self.render(literal)} ({self.render(head)} holdfast_byte)"
        else:
            if not 0 <= value < spec.bits or byte.max_val << value > spec.max_val:
                return None
            args = f"({self.render(head)} holdfast_byte) {self.render(literal)}"
        byte_tag = byte.tag
        ordinary = f"(holdfast_int_{operation} {spec.tag} {args})"
        checked = f"(holdfast_int_chk_{operation} {spec.tag} {args})"
        agrees = f"holdfast_int_agrees {spec.tag} {checked} {ordinary}"
        statement = (f"forall holdfast_byte : holdfast_int {byte_tag}, "
                     f"{checked} = holdfast_Result_Ok (holdfast_int {spec.tag}) holdfast_ArithmeticError {ordinary}")
        script = ("intro holdfast_byte. apply holdfast_int_agrees_sound. "
                  f"exact (holdfast_every_word_sound {byte_tag} (fun holdfast_byte => {agrees}) eq_refl holdfast_byte).")
        return statement, script

    def _widened_product_equation(
        self: _Elaborator, spec: _IntSpec, operands: tuple[_Term, ...], facts: list[_Term],
    ) -> tuple[str, str] | None:
        for index, operand in enumerate(operands):
            head, arguments = self.spine(operand)
            if head.kind != "const" or not isinstance(head.value, str) or len(arguments) != 1:
                continue
            prefix = "int_from_"
            suffix = f"_{spec.name}"
            if not head.value.startswith(prefix) or not head.value.endswith(suffix):
                continue
            source = _INT_SPECS.get(head.value[len(prefix):-len(suffix)])
            factor = operands[1 - index]
            literal = self._word_replay_literal(factor)
            if source is None or source.signed or source.bits > spec.bits or literal is None:
                continue
            value = cast("int", literal.value)
            if value < 0:
                continue
            premise, guard = "", ""
            if source.max_val * value > spec.max_val:
                for fact in self._expand_word_replay_facts(facts):
                    comparison = self._parse_cmp_fact_shape(fact)
                    if comparison is None or comparison[1] != source:
                        continue
                    op, _, subject, bound = comparison
                    if op in {"ge", "gt"}:
                        op, subject, bound = ("le" if op == "ge" else "lt"), bound, subject
                    if op not in {"le", "lt"} or subject != arguments[0]:
                        continue
                    limit = self._word_replay_literal(bound)
                    if limit is None:
                        continue
                    maximum = cast("int", limit.value)
                    if (maximum - int(op == "lt")) * value > spec.max_val:
                        continue
                    rhs = self.render(bound)
                    premise = f"holdfast_int_{op} {source.tag} holdfast_operand {rhs} = true -> "
                    guard = (f"intro G. apply (proj1 (HoldFastWordReplay.{op} {source.tag} _ _ eq_refl)) in G. "
                             f"change (HoldFastWordReplay.unsigned {source.tag} {rhs}) with ({maximum}%Z) in G. ")
                    break
                else:
                    continue
            term = self.render(factor)
            args = [term, term]
            args[index] = f"({self.render(head)} holdfast_operand)"
            params = " ".join(args)
            statement = (f"forall holdfast_operand : holdfast_int {source.tag}, {premise}"
                         f"holdfast_int_chk_mul {spec.tag} {params} = "
                         f"holdfast_Result_Ok _ _ (holdfast_int_mul {spec.tag} {params})")
            script = (f"intro holdfast_operand. {guard}apply HoldFastWordReplay.mul_ok; [reflexivity |]. "
                      "rewrite HoldFastWordReplay.unsigned_from by (reflexivity || (cbn; lia)). "
                      f"pose proof (HoldFastWordReplay.range {source.tag} holdfast_operand) as H. "
                      f"change (HoldFastWordReplay.capacity (holdfast_tag_bits {source.tag})) "
                      f"with ({1 << source.bits}%Z) in H. "
                      f"change (HoldFastWordReplay.capacity (holdfast_tag_bits {spec.tag})) "
                      f"with ({1 << spec.bits}%Z). "
                      f"change (HoldFastWordReplay.unsigned {spec.tag} {term}) with ({value}%Z). lia.")
            return statement, script
        return None

    def _negate_word_replay_bool(self: _Elaborator, term: _Term) -> _Term:
        resolved = self.resolve(term)
        head, args = self.spine(resolved)
        if head == _constant("!") and len(args) == 1:
            return args[0]
        if head == _constant("||") and len(args) == 2:
            return _apps(
                _constant("&&"),
                self._negate_word_replay_bool(args[0]),
                self._negate_word_replay_bool(args[1]),
            )
        if head == _constant("&&") and len(args) == 2:
            return _apps(
                _constant("||"),
                self._negate_word_replay_bool(args[0]),
                self._negate_word_replay_bool(args[1]),
            )
        if head.kind == "const" and isinstance(head.value, str) and len(args) == 2:
            cname = head.value
            if cname in _NEGATE_NAT_FLIP:
                return _apps(_constant(_NEGATE_NAT_FLIP[cname]), args[0], args[1])
            if cname.startswith("int_"):
                prefix, spec_name = cname.rsplit("_", 1)
                if spec_name in _INT_SPECS:
                    op = prefix[4:]
                    if op in _NEGATE_INT_FLIP:
                        return _apps(_constant(f"int_{_NEGATE_INT_FLIP[op]}_{spec_name}"), args[0], args[1])
        return _app(_constant("!"), resolved)

    def _expand_word_replay_facts(self: _Elaborator, facts: list[_Term]) -> list[_Term]:
        """Decompose scoped Boolean facts into comparison atoms without unfolding operands."""
        expanded: list[_Term] = []
        seen: set[_Term] = set()
        queue = deque(facts)
        has_impl = False
        impl_const = _constant("==>")
        while queue:
            item = self.resolve(queue.popleft())
            if item.kind == "if" and len(item.args) == 4:
                cond_t = item.args[1]
                then_r = self.resolve(item.args[2])
                else_r = self.resolve(item.args[3])
                if then_r == _term("bool", value=0):
                    queue.append(self._negate_word_replay_bool(cond_t))
                    queue.append(else_r)
                    continue
                if else_r == _term("bool", value=0):
                    queue.append(cond_t)
                    queue.append(then_r)
                    continue
            head, args = self.spine(item)
            if head == _constant("&&") and len(args) == 2:
                queue.append(args[0])
                queue.append(args[1])
            elif head == _constant("!") and len(args) == 1:
                inner = self.resolve(args[0])
                neg = self._negate_word_replay_bool(inner)
                if neg != item:
                    queue.append(neg)
                else:
                    whnf_inner = self.whnf(inner)
                    if whnf_inner != inner:
                        queue.append(_app(_constant("!"), whnf_inner))
            elif self._parse_cmp_fact_shape(item) is not None:
                if item not in seen:
                    seen.add(item)
                    expanded.append(item)
            else:
                whnf_item = None if (head == impl_const and len(args) == 2) else self.whnf(item)
                if whnf_item is not None and whnf_item != item:
                    queue.append(whnf_item)
                elif item not in seen:
                    seen.add(item)
                    expanded.append(item)
                    if head == impl_const and len(args) == 2:
                        has_impl = True
                    queue.extend(self._slots_predicate_components(head, args))
            if not queue and has_impl:
                has_impl = False
                for f_item in expanded:
                    fh, fa = self.spine(f_item)
                    if fh == impl_const and len(fa) == 2:
                        ant = self.resolve(fa[0])
                        con = self.resolve(fa[1])
                        if (ant in seen or self.whnf(ant) in seen) and con not in seen:
                            seen.add(con)
                            queue.append(con)
                            has_impl = True
        return expanded

    def _symbolic_word_equation(
        self: _Elaborator, operation: str, spec: _IntSpec, operands: tuple[_Term, ...],
        variables: set[int], facts: list[_Term], equality: str, node: Node,
    ) -> tuple[str, str]:
        supported = {"shr", "wrap_shl", "rem", "div", "add", "sub"}
        signed_sum = spec.signed and operation in {"add", "sub"}
        if spec.signed:
            supported.add("neg")
        if operation not in supported:
            raise self.fail("unsupported", "symbolic word replay requires supported primitives on word variables or literals", node)

        operand_specs = (spec, _INT_SPECS["usize"]) if operation in {"shr", "wrap_shl"} else (spec,) * len(operands)
        replay_vars: dict[int, _IntSpec] = {}
        abstracted: dict[_Term, _Term] = {}
        fresh_base = max(self.serial, max(variables, default=-1) + 1)
        abstracted_operands: list[_Term] = []
        for operand, op_spec in zip(operands, operand_specs, strict=True):
            resolved = self.resolve(operand)
            if resolved.kind == "var":
                var = cast("int", resolved.value)
                shape = self._int_spec(self.types[var])
                if shape is None:
                    raise self.fail("unsupported", "symbolic word replay requires represented word operands", node)
                replay_vars[var] = shape
                abstracted_operands.append(resolved)
            elif self._word_replay_literal(resolved) is not None:
                abstracted_operands.append(resolved)
            else:
                replacement = abstracted.get(resolved)
                if replacement is None:
                    fresh_id = fresh_base + len(abstracted)
                    replacement = _term("var", value=fresh_id)
                    abstracted[resolved] = replacement
                    replay_vars[fresh_id] = op_spec
                abstracted_operands.append(replacement)

        if abstracted:
            abs_ordinary = _apps(_constant(f"int_{operation}_{spec.name}"), *abstracted_operands)
            abs_raw = self.render(abs_ordinary)
            abs_args = " ".join(self.render(arg) for arg in abstracted_operands)
            checked_op = "holdfast_checked_wrap_shl" if operation == "wrap_shl" else f"holdfast_int_chk_{operation}"
            abs_checked = f"({checked_op} {spec.tag} {abs_args})"
            equality = f"{abs_checked} = holdfast_Result_Ok (holdfast_int {spec.tag}) holdfast_ArithmeticError {abs_raw}"

        expanded = self._expand_word_replay_facts(facts)
        # A loop guard i < limit certifies i + 1 even when limit is not
        # an operand. Keep that word and its range in the replay telescope.
        if operation == "add" and not spec.signed:
            for fact in expanded:
                cmp = self._parse_cmp_fact_shape(fact)
                if cmp is None or cmp[1] != spec or cmp[0] not in {"lt", "gt"}:
                    continue
                lower, upper = (cmp[2], cmp[3]) if cmp[0] == "lt" else (cmp[3], cmp[2])
                if lower not in operands:
                    continue
                if upper.kind == "var":
                    replay_vars[cast("int", upper.value)] = spec
                elif upper not in abstracted and self.spine(upper)[0] == _constant("Span_Length"):
                    # Retain the guard even when its bound is a projection.
                    # Reuse the same symbol at every occurrence of that length.
                    fresh_id = fresh_base + len(abstracted)
                    abstracted[upper] = _term("var", value=fresh_id)
                    replay_vars[fresh_id] = spec

        binders = []
        arguments = []
        steps = []
        reductions: dict[str, int] = {}
        for var in sorted(replay_vars):
            shape = replay_vars[var]
            name = f"holdfast_v{var}"
            binders.append(f"({name} : holdfast_int {shape.tag})")
            arguments.append(name)
            if signed_sum:
                steps.append(f"pose proof (proj1 (HoldFastWordReplay.signed_parts {shape.tag} {name} eq_refl)) as S{var}.")
                reductions[f"HoldFastWordReplay.half {shape.tag}"] = 1 << (shape.bits - 1)
            else:
                steps.append(f"pose proof (HoldFastWordReplay.range {shape.tag} {name}) as R{var}.")
                reductions[f"HoldFastWordReplay.capacity (holdfast_tag_bits {shape.tag})"] = 1 << shape.bits

        def record_literal(term: _Term) -> None:
            if (value := self._word_replay_literal(term)) is not None:
                shape = cast("_IntSpec", self._int_spec(value.args[0]))
                if signed_sum and shape.signed:
                    reductions[f"HoldFastWordReplay.signed {shape.tag} {self.render(term)}"] = cast("int", value.value)
                else:
                    reductions[f"HoldFastWordReplay.unsigned {shape.tag} {self.render(term)}"] = cast("int", value.value) % (1 << shape.bits)

        for term in abstracted_operands:
            record_literal(term)

        rewrite_map = dict(abstracted)
        if abstracted:
            whnf_counts: dict[_Term, int] = {}
            whnf_terms: dict[_Term, _Term] = {}
            for expr, replacement in abstracted.items():
                w_expr = self.whnf(expr)
                if (
                    w_expr != expr
                    and w_expr not in abstracted
                    and w_expr.kind != "var"
                    and self._word_replay_literal(w_expr) is None
                ):
                    whnf_counts[w_expr] = whnf_counts.get(w_expr, 0) + 1
                    whnf_terms[w_expr] = replacement
            for w_expr, count in whnf_counts.items():
                if count == 1:
                    rewrite_map[w_expr] = whnf_terms[w_expr]

        def rewrite_term(term: _Term) -> _Term:
            if not rewrite_map:
                return term
            resolved = self.resolve(term)
            if resolved in rewrite_map:
                return rewrite_map[resolved]
            if not resolved.args or resolved.kind in {"pi", "lam", "let", "fix"}:
                return resolved
            new_args = tuple(rewrite_term(arg) for arg in resolved.args)
            if all(na is oa for na, oa in zip(new_args, resolved.args, strict=True)):
                return resolved
            return _Term(resolved.kind, resolved.value, new_args)

        premises = []
        replay_var_set = set(replay_vars)
        seen_premises: set[tuple[str, _IntSpec, _Term, _Term]] = set()
        for fact in expanded:
            rewritten = rewrite_term(fact)
            comparison = self._parse_cmp_fact_shape(rewritten)
            if comparison is None or not self.free(rewritten) <= replay_var_set:
                continue
            op, shape, left, right = comparison
            if shape is None or (shape.signed and not signed_sum and op not in {"ne", "eq"}) or any(
                term.kind != "var" and self._word_replay_literal(term) is None for term in (left, right)
            ):
                continue
            cmp_key = (op, shape, left, right)
            if cmp_key in seen_premises:
                continue
            seen_premises.add(cmp_key)
            record_literal(left)
            record_literal(right)
            name = f"G{len(premises)}"
            premises.append(f"{self.render(rewritten)} = true")
            arguments.append(name)
            if op in {"ne", "eq"}:
                lemma = "eqv" if op == "eq" else "ne"
                if signed_sum and shape.signed:
                    lemma = "signed_eqv" if op == "eq" else f"signed_ne {shape.tag} _ _ eq_refl"
                steps.append(f"apply (HoldFastWordReplay.{lemma}) in {name}.")
            else:
                if op in {"gt", "ge"}:
                    left, right = right, left
                lemma = "lt" if op in {"lt", "gt"} else "le"
                order_lemma = f"signed_{lemma}" if shape.signed else lemma
                signed_flag = "" if shape.signed else " eq_refl"
                steps.append(f"apply (proj1 (HoldFastWordReplay.{order_lemma} {shape.tag} {self.render(left)} {self.render(right)}{signed_flag})) in {name}.")
        lemma = f"signed_{operation}" if spec.signed and operation in {"neg", "div", "add", "sub"} else operation
        steps.append(f"apply HoldFastWordReplay.{lemma}_ok.")
        if operation in {"add", "sub", "div", "neg"}:
            steps.append("1: reflexivity.")
        if lemma in {"signed_neg", "signed_div"}:
            reductions[f"HoldFastWordReplay.capacity (Nat.pred (holdfast_tag_bits {spec.tag}))"] = 1 << (spec.bits - 1)
        if operation in {"shr", "wrap_shl"}:
            width = _INT_SPECS["usize"].bits
            reductions[f"HoldFastUnsigned.big (holdfast_nat_to_bits {width} (holdfast_tag_bits {spec.tag})) 0%Z"] = spec.bits
        for expression, value in reductions.items():
            steps.append(f"all: change ({expression}) with (({value})%Z) in *.")
        statement = f"forall {' '.join(binders)}, " + " -> ".join([*premises, equality])
        return statement, f"intros {' '.join(arguments)}. " + " ".join([*steps, "all: lia."])

    def _check_int_arith_precondition(
        self: _Elaborator,
        operator: str,
        spec: _IntSpec,
        left: _Term,
        right: _Term,
        environment: dict[str, _Binding],
        node: Node,
    ) -> None:
        if operator == "+" and not spec.signed:
            def unsigned_upper(term: _Term) -> int:
                value = self.resolve(term)
                if value.kind == "int":
                    return cast("int", value.value)
                head, args = self.spine(value)
                if head.kind == "const" and len(args) == 1 and isinstance(head.value, str):
                    conversion = head.value.split("_")
                    if len(conversion) == 4 and conversion[:2] == ["int", "from"] and conversion[3] == spec.name:
                        return _INT_SPECS[conversion[2]].max_val
                return spec.max_val

            if unsigned_upper(left) + unsigned_upper(right) <= spec.max_val:
                return
        facts = self._expand_bool_facts([*self.active_facts, *self._fact_bool_terms((), environment)])
        l_lo, l_hi, l_ne = self._term_bounds(left, spec, facts)
        r_lo, r_hi, r_ne = self._term_bounds(right, spec, facts)
        if l_lo > l_hi or r_lo > r_hi:
            return
        if operator == "+":
            if spec == _INT_SPECS["usize"] and self._midpoint_addition(left, right, facts) is not None:
                return
            lo = l_lo + r_lo
            hi = l_hi + r_hi
            for fact in facts:
                parsed = self._parse_cmp_fact(fact)
                if parsed is None:
                    continue
                f_op, f_spec, f_l, f_r = parsed
                fl_head, fl_args = self.spine(self.whnf(f_l))
                fr_head, fr_args = self.spine(self.whnf(f_r))
                # Recognize Nat(a) + Nat(b) <= K or a <= K - b
                if (
                    fl_head.kind == "const"
                    and fl_head.value in {"+", f"int_add_{spec.name}"}
                    and len(fl_args) == 2
                    and (
                        (self._same_numeric_subject(fl_args[0], left) and self._same_numeric_subject(fl_args[1], right))
                        or (self._same_numeric_subject(fl_args[0], right) and self._same_numeric_subject(fl_args[1], left))
                    )
                ):
                    _, k_hi, _ = self._term_bounds(f_r, f_spec, facts)
                    if k_hi is None:
                        continue
                    if f_op == "le":
                        hi = min(hi, k_hi)
                    elif f_op == "lt":
                        hi = min(hi, k_hi - 1)
                if (
                    fr_head.kind == "const"
                    and fr_head.value in {"-", f"int_sub_{spec.name}"}
                    and len(fr_args) == 2
                    and (
                        (self._same_numeric_subject(f_l, left) and self._same_numeric_subject(fr_args[1], right))
                        or (self._same_numeric_subject(f_l, right) and self._same_numeric_subject(fr_args[1], left))
                    )
                ):
                    if fr_head.value == "-" and f_op != "lt" and not self._prove_comparison(
                        "le", None, fr_args[1], fr_args[0], facts
                    ):
                        continue
                    _, k_hi, _ = self._term_bounds(fr_args[0], f_spec, facts)
                    if k_hi is None:
                        continue
                    if f_op == "le":
                        hi = min(hi, k_hi)
                    elif f_op == "lt":
                        hi = min(hi, k_hi - 1)
            if not (spec.min_val <= lo and hi <= spec.max_val):
                raise self.fail(
                    "type",
                    f"integer addition on '{spec.name}' may overflow ({lo}..{hi} is not within {spec.min_val}..{spec.max_val}); "
                    "prove the range or use WrappingAdd, SaturatingAdd or CheckedAdd",
                    node,
                )
            return
        if operator == "-":
            lo = l_lo - r_hi
            hi = l_hi - r_lo
            if self._same_numeric_subject(left, right):
                lo, hi = 0, 0
            else:
                if self._prove_comparison("ge", spec, left, right, facts):
                    lo = max(lo, 0)
                if self._prove_comparison("gt", spec, left, right, facts):
                    lo = max(lo, 1)
                if self._prove_comparison("le", spec, left, right, facts):
                    hi = min(hi, 0)
            if not (spec.min_val <= lo and hi <= spec.max_val):
                raise self.fail(
                    "type",
                    f"integer subtraction on '{spec.name}' may overflow ({lo}..{hi} is not within {spec.min_val}..{spec.max_val}); "
                    "prove the range or use WrappingSub, SaturatingSub or CheckedSub",
                    node,
                )
            return
        if operator == "*":
            prods = (l_lo * r_lo, l_lo * r_hi, l_hi * r_lo, l_hi * r_hi)
            lo = min(prods)
            hi = max(prods)
            for fact in facts:
                parsed = self._parse_cmp_fact(fact)
                if parsed is None:
                    continue
                f_op, f_spec, f_l, f_r = parsed
                fl_head, fl_args = self.spine(self.whnf(f_l))
                if (
                    fl_head.kind == "const"
                    and fl_head.value in {"*", f"int_mul_{spec.name}"}
                    and len(fl_args) == 2
                    and (
                        (self._same_numeric_subject(fl_args[0], left) and self._same_numeric_subject(fl_args[1], right))
                        or (self._same_numeric_subject(fl_args[0], right) and self._same_numeric_subject(fl_args[1], left))
                    )
                ):
                    _, k_hi, _ = self._term_bounds(f_r, f_spec, facts)
                    if k_hi is None:
                        continue
                    if f_op == "le":
                        hi = min(hi, k_hi)
                    elif f_op == "lt":
                        hi = min(hi, k_hi - 1)
            if not (spec.min_val <= lo and hi <= spec.max_val):
                raise self.fail(
                    "type",
                    f"integer multiplication on '{spec.name}' may overflow ({lo}..{hi} is not within {spec.min_val}..{spec.max_val}); "
                    "prove the range or use WrappingMul, SaturatingMul or CheckedMul",
                    node,
                )
            return
        if operator in {"/", "%"}:
            nonzero = (
                r_lo > 0
                or r_hi < 0
                or 0 in r_ne
                or self._prove_comparison("ne", spec, right, _int_term(spec, 0), facts)
            )
            if not nonzero:
                raise self.fail(
                    "type",
                    f"integer {'division' if operator == '/' else 'remainder'} on '{spec.name}' requires a proved nonzero divisor; "
                    f"prove divisor != 0 or use {'CheckedDiv' if operator == '/' else 'CheckedRem'}",
                    node,
                    rule=DiagnosticRule.NONZERO_DIVISOR,
                )
            if operator == "/" and spec.signed:
                can_be_min = (
                    l_lo <= spec.min_val <= l_hi
                    and spec.min_val not in l_ne
                    and not self._prove_comparison("ne", spec, left, _int_term(spec, spec.min_val), facts)
                )
                can_be_neg1 = (
                    r_lo <= -1 <= r_hi
                    and -1 not in r_ne
                    and not self._prove_comparison("ne", spec, right, _int_term(spec, -1), facts)
                )
                if can_be_min and can_be_neg1:
                    raise self.fail(
                        "type",
                        f"signed integer division on '{spec.name}' may overflow at {spec.name}.Min / -1; "
                        f"prove dividend != {spec.name}.Min or divisor != -1, or use CheckedDiv",
                        node,
                    )
