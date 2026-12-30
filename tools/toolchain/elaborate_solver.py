# SPDX-License-Identifier: Apache-2.0
"""Bounded arithmetic, comparison, and Boolean precondition solver for HoldFast elaboration."""

from collections import defaultdict, deque
from typing import TYPE_CHECKING, cast, overload

from toolchain.ast import DiagnosticRule, HoldFastError
from toolchain.elaborate_holes import observe_clause
from toolchain.elaborate_types import (
    _BOOL,
    _CHAR,
    _INT_SPECS,
    _NAT,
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

_NEGATE_NAT_FLIP: dict[str, str] = {
    "<": ">=",
    "<=": ">",
    ">": "<=",
    ">=": "<",
    "eq_nat": "ne_nat",
    "ne_nat": "eq_nat",
    "char_lt": "char_ge",
    "char_le": "char_gt",
    "char_gt": "char_le",
    "char_ge": "char_lt",
    "char_eq": "char_ne",
    "char_ne": "char_eq",
    "eq_bool": "ne_bool",
    "ne_bool": "eq_bool",
    "eq_unit": "ne_unit",
    "ne_unit": "eq_unit",
}
_NEGATE_INT_FLIP: dict[str, str] = {"lt": "ge", "le": "gt", "gt": "le", "ge": "lt", "eq": "ne", "ne": "eq"}
_CMP_CONST_MAP: dict[str, str] = {
    "<": "lt",
    "<=": "le",
    ">": "gt",
    ">=": "ge",
    "eq_nat": "eq",
    "ne_nat": "ne",
    "char_lt": "lt",
    "char_le": "le",
    "char_gt": "gt",
    "char_ge": "ge",
    "char_eq": "eq",
    "char_ne": "ne",
}
_INT_CMP_CONST_MAP = {
    f"int_{op}_{spec.name}": (op, spec.name)
    for spec in _INT_SPECS.values()
    for op in _NEGATE_INT_FLIP
}
_SPAN_META_CONSTS = frozenset({"Span_Base", "Span_Length", "Span_Tag", "Span_PermRead", "Span_PermWrite"})
_UNWRAP_UNARY_CONSTS = frozenset({"nat_to_usize", "char_to_nat", "char_to_u32", "char_from_u8"})


def _tighter_upper(a: int | None, b: int | None) -> int | None:
    if a is None:
        return b
    return a if b is None else min(a, b)


class _SolverMixin:
    def _fact_bool_terms(self: _Elaborator, facts: tuple[_Binding, ...] | list[_Binding], environment: dict[str, _Binding]) -> list[_Term]:
        terms: list[_Term] = []
        all_bindings = [
            *facts,
            *(
                b
                for b in environment.values()
                if (self.current_rec_var is None or b.term != self.current_rec_var)
                and self._is_prop_type(b.type)
            ),
        ]
        for fact in all_bindings:
            extracted = self._extract_equality(fact.type)
            if extracted is not None:
                eq_type, u, v = extracted
                eq_type_w = self.whnf(eq_type)
                if eq_type_w == _BOOL:
                    u_w = self.whnf(u)
                    v_w = self.whnf(v)
                    if v_w == _term("bool", value=1):
                        terms.append(u)
                    elif u_w == _term("bool", value=1):
                        terms.append(v)
                    elif v_w == _term("bool", value=0):
                        terms.append(_app(_constant("!"), u))
                    elif u_w == _term("bool", value=0):
                        terms.append(_app(_constant("!"), v))
                elif eq_type_w == _CHAR:
                    terms.append(_apps(_constant("char_eq"), u, v))
                elif self._int_spec(eq_type_w) is not None or eq_type_w == _NAT:
                    spec = self._int_spec(eq_type_w)
                    eq_const = f"int_eq_{spec.name}" if spec is not None else "eq_nat"
                    terms.append(_apps(_constant(eq_const), u, v))
        for vname, b in environment.items():
            if self.current_rec_var is not None and b.term == self.current_rec_var:
                continue
            r_head, r_targs = self.spine(self.whnf(b.type))
            if (
                r_head.kind == "const"
                and isinstance(r_head.value, str)
                and r_head.value in self.records_by_type
            ):
                rinfo = self.records_by_type[r_head.value]
                lifted = self.lifted_invariants.get(vname, set())
                for inv in rinfo.invariants:
                    if inv.name in lifted:
                        continue
                    inst_ty = self._instantiate_record_type(rinfo, r_targs, inv.type)
                    inst_ty = self.substitute(inst_ty, cast("int", inv.self_var.value), b.term)
                    if self.whnf(inst_ty) == _BOOL:
                        inst_t = self._instantiate_record_type(rinfo, r_targs, inv.term)
                        inst_t = self.substitute(inst_t, cast("int", inv.self_var.value), b.term)
                        terms.append(inst_t)
        return terms

    def _negate_bool_term(self: _Elaborator, term: _Term) -> _Term:
        w = self.whnf(term)
        head, args = self.spine(w)
        if head == _constant("!") and len(args) == 1:
            return args[0]
        if head == _constant("||") and len(args) == 2:
            return _apps(_constant("&&"), self._negate_bool_term(args[0]), self._negate_bool_term(args[1]))
        if head == _constant("&&") and len(args) == 2:
            return _apps(_constant("||"), self._negate_bool_term(args[0]), self._negate_bool_term(args[1]))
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
        return _app(_constant("!"), w)

    def _slots_predicate_components(
        self: _Elaborator, head: _Term, args: list[_Term],
    ) -> tuple[_Term, ...]:
        if head == _constant("Slots_LivePrefix") and len(args) == 4:
            elem, cap, slots, count = args
            count_nat = _app(_constant("int_to_nat_usize"), count)
            model = _apps(_constant("Slots_Model"), elem, cap, slots)
            return (
                _apps(_constant("Slots_CanRead"), elem, cap, slots),
                _apps(_constant("<="), count_nat, cap),
                _apps(_constant("int_eq_usize"), _apps(_constant("Slots_LiveCount"), elem, cap, slots), count),
                _apps(_constant("eq_nat"), _apps(_constant("Seq_Count"), elem, model), count_nat),
            )
        if head == _constant("Slots_VacantRange") and len(args) == 5:
            elem, cap, slots, start, stop = args
            return (
                _apps(_constant("Slots_CanWrite"), elem, cap, slots),
                _apps(_constant("int_le_usize"), _apps(_constant("Slots_LiveCount"), elem, cap, slots), start),
                _apps(_constant("int_le_usize"), start, stop),
                _apps(_constant("<="), _app(_constant("int_to_nat_usize"), stop), cap),
            )
        return ()

    def _expand_bool_facts(self: _Elaborator, raw_facts: list[_Term]) -> list[_Term]:
        return self._expand_bool_facts_with_set(raw_facts)[0]

    def _expand_bool_facts_with_set(self: _Elaborator, raw_facts: list[_Term]) -> tuple[list[_Term], set[_Term]]:
        cache_key = (len(self._meta_trail), tuple(raw_facts))
        cached = self._bool_facts_cache.get(cache_key)
        if cached is not None:
            return list(cached[0]), set(cached[1])
        expanded: list[_Term] = []
        seen: set[_Term] = set()
        queue = deque(raw_facts)
        has_impl = False
        impl_const = _constant("==>")
        while queue:
            item = self.whnf(queue.popleft())
            if item.kind in {"sum_match", "pair_match", "unit_match", "sigT_match"} and len(item.args) >= 2:
                scrut_w = self.whnf(item.args[1])
                if scrut_w.kind == "if" and len(scrut_w.args) == 4:
                    item = _term(
                        "if",
                        _BOOL,
                        scrut_w.args[1],
                        _Term(item.kind, item.value, (item.args[0], scrut_w.args[2], *item.args[2:])),
                        _Term(item.kind, item.value, (item.args[0], scrut_w.args[3], *item.args[2:])),
                    )
            if item.kind == "if" and len(item.args) == 4:
                cond_t = item.args[1]
                then_w = self.whnf(item.args[2])
                else_w = self.whnf(item.args[3])
                if then_w == _term("bool", value=0):
                    queue.append(self._negate_bool_term(cond_t))
                    queue.append(else_w)
                    continue
                if else_w == _term("bool", value=0):
                    queue.append(cond_t)
                    queue.append(then_w)
                    continue
            head, args = self.spine(item)
            if head == _constant("&&") and len(args) == 2:
                queue.append(args[0])
                queue.append(args[1])
                continue
            if head == _constant("!") and len(args) == 1:
                inner = self.whnf(args[0])
                i_head, i_args = self.spine(inner)
                if i_head == _constant("||") and len(i_args) == 2:
                    queue.append(self._negate_bool_term(i_args[0]))
                    queue.append(self._negate_bool_term(i_args[1]))
                    continue
                neg = self._negate_bool_term(inner)
                if neg != item:
                    queue.append(neg)
                    continue
            if item not in seen:
                seen.add(item)
                expanded.append(item)
                if head == impl_const and len(args) == 2:
                    has_impl = True
                queue.extend(self._slots_predicate_components(head, args))
        changed = has_impl
        while changed:
            changed = False
            for f_item in list(expanded):
                fh, fa = self.spine(f_item)
                if fh == impl_const and len(fa) == 2:
                    ant = self.whnf(fa[0])
                    con = self.whnf(fa[1])
                    if ant in seen and con not in seen:
                        seen.add(con)
                        expanded.append(con)
                        changed = True
        self._bool_facts_cache[cache_key] = (list(expanded), set(seen))
        return expanded, seen

    def _parse_cmp_fact(self: _Elaborator, fact: _Term) -> tuple[str, _IntSpec | None, _Term, _Term] | None:
        return self._parse_cmp_fact_shape(self.whnf(fact))

    def _parse_cmp_fact_shape(self: _Elaborator, fact: _Term) -> tuple[str, _IntSpec | None, _Term, _Term] | None:
        if fact.kind != "app":
            return None
        operator, right = fact.args
        if operator.kind != "app":
            return None
        head, left = operator.args
        if head.kind != "const" or not isinstance(head.value, str):
            return None
        cname = head.value
        if (op := _CMP_CONST_MAP.get(cname)) is not None:
            return op, None, left, right
        if (int_cmp := _INT_CMP_CONST_MAP.get(cname)) is not None:
            op, name = int_cmp
            return op, _INT_SPECS[name], left, right
        return None

    @overload
    def _term_bounds(
        self: _Elaborator,
        term: _Term,
        spec: _IntSpec,
        facts: list[_Term],
        depth: int = 0,
        visited: frozenset[_Term] = frozenset(),
    ) -> tuple[int, int, set[int]]: ...

    @overload
    def _term_bounds(
        self: _Elaborator,
        term: _Term,
        spec: _IntSpec | None,
        facts: list[_Term],
        depth: int = 0,
        visited: frozenset[_Term] = frozenset(),
    ) -> tuple[int, int | None, set[int]]: ...

    def _term_bounds(
        self: _Elaborator,
        term: _Term,
        spec: _IntSpec | None,
        facts: list[_Term],
        depth: int = 0,
        visited: frozenset[_Term] = frozenset(),
    ) -> tuple[int, int | None, set[int]]:
        lo = spec.min_val if spec is not None else 0
        hi: int | None = spec.max_val if spec is not None else None
        ne_set: set[int] = set()
        w = self.whnf(term)
        if w.kind in {"int", "nat", "char"}:
            val = cast("int", w.value)
            return val, val, set()
        if w.kind == "var" and cast("int", w.value) in self.types and self.whnf(self.types[cast("int", w.value)]) == _CHAR:
            lo = max(lo, 0)
            hi = _tighter_upper(hi, 0x10FFFF)
        if depth > 2 or w in visited:
            return lo, hi, ne_set
        next_visited = visited | {w}
        if w.kind == "if" and len(w.args) == 4:
            t_lo, t_hi, t_ne = self._term_bounds(
                w.args[2], spec, [*facts, w.args[1]], depth + 1, next_visited
            )
            e_lo, e_hi, e_ne = self._term_bounds(
                w.args[3], spec, [*facts, self._negate_bool_term(w.args[1])], depth + 1, next_visited
            )
            lo = max(lo, min(t_lo, e_lo))
            if t_hi is not None and e_hi is not None:
                hi = _tighter_upper(hi, max(t_hi, e_hi))
            ne_set.update(t_ne & e_ne)
        head, args = self.spine(w)
        if head.kind == "const" and isinstance(head.value, str):
            cname = head.value
            if cname == "Succ" and len(args) == 1:
                s_lo, s_hi, _ = self._term_bounds(args[0], None, facts, depth + 1, next_visited)
                lo = max(lo, s_lo + 1)
                if s_hi is not None:
                    hi = _tighter_upper(hi, s_hi + 1)
            elif cname in {"char_to_nat", "char_to_u32"} and len(args) == 1:
                s_lo, s_hi, s_ne = self._term_bounds(args[0], None, facts, depth + 1, next_visited)
                lo = max(lo, s_lo, 0)
                hi = _tighter_upper(_tighter_upper(hi, s_hi), 0x10FFFF)
                ne_set.update(s_ne)
            elif cname == "char_from_u8" and len(args) == 1:
                s_lo, s_hi, s_ne = self._term_bounds(args[0], _INT_SPECS["u8"], facts, depth + 1, next_visited)
                lo = max(lo, s_lo, 0)
                hi = _tighter_upper(hi, min(s_hi, 255))
                ne_set.update(s_ne)
            elif cname.startswith("int_from_") and len(args) == 1:
                src_spec = _INT_SPECS[cname.split("_")[2]]
                s_lo, s_hi, s_ne = self._term_bounds(args[0], src_spec, facts, depth + 1, next_visited)
                lo = max(lo, s_lo)
                hi = _tighter_upper(hi, s_hi)
                ne_set.update(s_ne)
            elif cname.startswith("int_to_nat_") and len(args) == 1:
                src_spec = _INT_SPECS[cname.split("_")[3]]
                s_lo, s_hi, s_ne = self._term_bounds(args[0], src_spec, facts, depth + 1, next_visited)
                lo = max(lo, s_lo)
                hi = _tighter_upper(hi, s_hi)
                ne_set.update(s_ne)
            elif cname == "nat_to_usize" and len(args) == 1:
                s_lo, s_hi, s_ne = self._term_bounds(args[0], None, facts, depth + 1, next_visited)
                lo = max(lo, s_lo)
                hi = _tighter_upper(hi, s_hi)
                ne_set.update(s_ne)
            elif cname == "Seq_Count" and len(args) == 2:
                lo = max(lo, 0)
            elif spec is not None and len(args) == 2:
                if cname == f"int_and_{spec.name}":
                    l_lo, l_hi, _ = self._term_bounds(args[0], spec, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], spec, facts, depth + 1, next_visited)
                    if r_lo == r_hi and r_lo >= 0:
                        lo = max(lo, 0)
                        hi = _tighter_upper(hi, r_lo)
                    if l_lo == l_hi and l_lo >= 0:
                        lo = max(lo, 0)
                        hi = _tighter_upper(hi, l_lo)
                elif cname == f"int_rem_{spec.name}" and not spec.signed:
                    _, r_hi, _ = self._term_bounds(args[1], spec, facts, depth + 1, next_visited)
                    if r_hi > 0:
                        lo = max(lo, 0)
                        hi = _tighter_upper(hi, r_hi - 1)
                elif cname == f"int_shr_{spec.name}":
                    l_lo, l_hi, _ = self._term_bounds(args[0], spec, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], _INT_SPECS["usize"], facts, depth + 1, next_visited)
                    if 0 <= r_lo <= r_hi < spec.bits and (not spec.signed or l_lo >= 0):
                        lo = max(lo, max(0, l_lo) >> r_hi)
                        hi = _tighter_upper(hi, l_hi >> r_lo)
                elif cname == f"int_shl_{spec.name}":
                    l_lo, l_hi, _ = self._term_bounds(args[0], spec, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], _INT_SPECS["usize"], facts, depth + 1, next_visited)
                    if 0 <= r_lo <= r_hi < spec.bits and l_lo >= 0:
                        lo = max(lo, l_lo << r_lo)
                        hi = _tighter_upper(hi, l_hi << r_hi)
                elif cname == f"int_add_{spec.name}":
                    l_lo, l_hi, _ = self._term_bounds(args[0], spec, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], spec, facts, depth + 1, next_visited)
                    lo = max(lo, l_lo + r_lo)
                    hi = _tighter_upper(hi, l_hi + r_hi)
                elif cname == f"int_sub_{spec.name}":
                    l_lo, l_hi, _ = self._term_bounds(args[0], spec, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], spec, facts, depth + 1, next_visited)
                    lo = max(lo, l_lo - r_hi)
                    hi = _tighter_upper(hi, l_hi - r_lo)
                elif cname == f"int_mul_{spec.name}":
                    l_lo, l_hi, _ = self._term_bounds(args[0], spec, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], spec, facts, depth + 1, next_visited)
                    prods = (l_lo * r_lo, l_lo * r_hi, l_hi * r_lo, l_hi * r_hi)
                    lo = max(lo, min(prods))
                    hi = _tighter_upper(hi, max(prods))
            elif spec is None and len(args) == 2:
                if cname == "+":
                    l_lo, l_hi, _ = self._term_bounds(args[0], None, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], None, facts, depth + 1, next_visited)
                    lo = max(lo, l_lo + r_lo)
                    if l_hi is not None and r_hi is not None:
                        hi = _tighter_upper(hi, l_hi + r_hi)
                elif cname == "-":
                    l_lo, l_hi, _ = self._term_bounds(args[0], None, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], None, facts, depth + 1, next_visited)
                    if r_hi is not None:
                        lo = max(0, l_lo - r_hi)
                    if l_hi is not None:
                        hi = _tighter_upper(hi, max(0, l_hi - r_lo))
                elif cname == "*":
                    l_lo, l_hi, _ = self._term_bounds(args[0], None, facts, depth + 1, next_visited)
                    r_lo, r_hi, _ = self._term_bounds(args[1], None, facts, depth + 1, next_visited)
                    lo = max(lo, l_lo * r_lo)
                    if l_hi == 0 or r_hi == 0:
                        hi = 0
                    elif l_hi is not None and r_hi is not None:
                        hi = _tighter_upper(hi, l_hi * r_hi)
        uw = self._unwrap_numeric_subject(w)
        for fact in facts:
            parsed = self._parse_cmp_fact(fact)
            if parsed is None:
                continue
            f_op, f_spec, f_l, f_r = parsed
            ufl = self._unwrap_numeric_subject(f_l)
            ufr = self._unwrap_numeric_subject(f_r)
            if ufl == uw:
                r_lo, r_hi, _ = self._term_bounds(f_r, f_spec, facts, depth + 1, next_visited)
                if f_op == "lt" and r_hi is not None:
                    hi = _tighter_upper(hi, r_hi - 1)
                elif f_op == "le":
                    hi = _tighter_upper(hi, r_hi)
                elif f_op == "gt":
                    lo = max(lo, r_lo + 1)
                elif f_op == "ge":
                    lo = max(lo, r_lo)
                elif f_op == "eq":
                    lo = max(lo, r_lo)
                    hi = _tighter_upper(hi, r_hi)
                elif f_op == "ne" and r_lo == r_hi:
                    ne_set.add(r_lo)
            elif ufr == uw:
                l_lo, l_hi, _ = self._term_bounds(f_l, f_spec, facts, depth + 1, next_visited)
                if f_op == "lt":
                    lo = max(lo, l_lo + 1)
                elif f_op == "le":
                    lo = max(lo, l_lo)
                elif f_op == "gt" and l_hi is not None:
                    hi = _tighter_upper(hi, l_hi - 1)
                elif f_op == "ge":
                    hi = _tighter_upper(hi, l_hi)
                elif f_op == "eq":
                    lo = max(lo, l_lo)
                    hi = _tighter_upper(hi, l_hi)
                elif f_op == "ne" and l_lo == l_hi:
                    ne_set.add(l_lo)
        while lo in ne_set and (hi is None or lo <= hi):
            lo += 1
        while hi is not None and hi in ne_set and hi >= lo:
            hi -= 1
        return lo, hi, ne_set

    def _collapse_span_metadata(self: _Elaborator, term: _Term) -> _Term:
        w = self.whnf(term)
        if w.kind != "app":
            return w
        operator, span = w.args
        if operator.kind != "app":
            return w
        head, elem = operator.args
        if (
            head.kind == "const"
            and isinstance(head.value, str)
            and head.value in _SPAN_META_CONSTS
        ):
            s = self.whnf(span)
            if s.kind == "if" and len(s.args) == 4:
                t_val = self._collapse_span_metadata(_apps(head, elem, s.args[2]))
                e_val = self._collapse_span_metadata(_apps(head, elem, s.args[3]))
                if t_val == e_val:
                    return t_val
        return w

    def _unwrap_numeric_subject(self: _Elaborator, term: _Term, *, normalize_lit: bool = True) -> _Term:
        curr = self._collapse_span_metadata(term)
        while curr.kind == "app":
            operator, right = curr.args
            if (
                operator.kind == "const"
                and isinstance(operator.value, str)
                and (operator.value.startswith(("int_to_nat_", "int_from_")) or operator.value in _UNWRAP_UNARY_CONSTS)
            ):
                curr = self._collapse_span_metadata(right)
                continue
            if operator.kind != "app":
                break
            head, left = operator.args
            if head.kind != "const" or not isinstance(head.value, str):
                break
            if head.value != "+" and not head.value.startswith("int_add_"):
                break
            a0 = self._unwrap_numeric_subject(left, normalize_lit=False)
            a1 = self._unwrap_numeric_subject(right, normalize_lit=False)
            if a0.kind in {"int", "nat"} and a0.value == 0:
                curr = a1
            elif a1.kind in {"int", "nat"} and a1.value == 0:
                curr = a0
            else:
                return _apps(head, a0, a1)
        if normalize_lit and curr.kind in {"nat", "char"}:
            return _int_term(_INT_SPECS["usize"], cast("int", curr.value))
        return curr

    def _extract_base_and_offset_term(self: _Elaborator, term: _Term) -> tuple[_Term, _Term | None]:
        w = self._unwrap_numeric_subject(term)
        if w.kind == "app":
            head, args = self.spine(w)
            if (
                head.kind == "const"
                and isinstance(head.value, str)
                and len(args) == 2
                and (head.value == "+" or head.value.startswith("int_add_"))
            ):
                # A signed sum may fit only because its base offsets the addends.
                # Cancel the immediate left operand without regrouping the rest.
                if head.value != "+" and _INT_SPECS[head.value.removeprefix("int_add_")].signed:
                    return args[0], args[1]
                base_a, rem_a = self._extract_base_and_offset_term(args[0])
                if rem_a is None:
                    return base_a, args[1]
                return base_a, _apps(head, rem_a, args[1])
        return w, None

    def _same_numeric_subject(self: _Elaborator, a: _Term, b: _Term) -> bool:
        return self._unwrap_numeric_subject(a) == self._unwrap_numeric_subject(b)

    def _add_usize_offset(self: _Elaborator, a: _Term, b: _Term) -> _Term:
        zero = _int_term(_INT_SPECS["usize"], 0)
        aw = self.whnf(a)
        bw = self.whnf(b)
        if aw == zero:
            return bw
        if bw == zero:
            return aw
        return self.whnf(_apps(_constant("int_add_usize"), aw, bw))

    def _span_root_and_offset_term(self: _Elaborator, elem: _Term, span_term: _Term) -> tuple[_Term, _Term] | None:
        s = self.whnf(span_term)
        if s.kind == "if":
            return None
        s_head, s_args = self.spine(s)
        if s_head == _constant("Span_AllocZeroed") and len(s_args) == 3:
            return (s, _int_term(_INT_SPECS["usize"], 0))
        step = self._unwrap_span_step(s, include_invalidate=True, include_writes=True)
        if step is not None:
            inner, off_t, _, _ = step
            inner_ro = self._span_root_and_offset_term(elem, inner)
            if off_t is None or inner_ro is None:
                return inner_ro
            return (inner_ro[0], self._add_usize_offset(inner_ro[1], off_t))
        return (s, _int_term(_INT_SPECS["usize"], 0))

    def _simplify_span_read_with_facts(self: _Elaborator, term: _Term, facts: list[_Term]) -> _Term:
        w = self.whnf(term)
        head, args = self.spine(w)
        if head != _constant("Span_Read") or len(args) != 3:
            return w
        elem, s, idx = args
        ro = self._span_root_and_offset_term(elem, s)
        if ro is None:
            return w
        target_root, s_off = ro
        read_off = self._add_usize_offset(s_off, idx)
        usize_spec = _INT_SPECS["usize"]
        zero_u = _int_term(usize_spec, 0)
        curr = self.whnf(s)
        cur_off = s_off
        parents: list[tuple[_Term, _Term]] = []
        for _ in range(32):
            c_head, c_args = self.spine(curr)
            if c_head == _constant("Span_AllocZeroed") and len(c_args) == 3:
                return _int_term(_INT_SPECS["u8"], 0)
            if c_head in {_constant("Span_ReadOnly"), _constant("Span_Invalidate")} and len(c_args) == 2:
                curr = self.whnf(c_args[1])
                continue
            if c_head == _constant("Span_Slice") and len(c_args) == 4:
                if parents:
                    curr, cur_off = parents.pop()
                    continue
                curr = self.whnf(c_args[1])
                curr_ro = self._span_root_and_offset_term(elem, curr)
                if curr_ro is None or curr_ro[0] != target_root:
                    break
                cur_off = curr_ro[1]
                continue
            if c_head == _constant("Span_Restore") and len(c_args) == 3:
                offset = self._span_slice_offset(c_args[2])
                if offset is None:
                    break
                parents.append((self.whnf(c_args[1]), cur_off))
                cur_off = self._add_usize_offset(cur_off, offset)
                curr = self.whnf(c_args[2])
                continue
            if c_head == _constant("Span_Write") and len(c_args) == 4:
                inner, w_idx, val = c_args[1], c_args[2], c_args[3]
                w_off = self._add_usize_offset(cur_off, w_idx)
                if self._prove_comparison("eq", usize_spec, read_off, w_off, facts, simplify_reads=False):
                    return self._simplify_span_read_with_facts(val, facts)
                if self._prove_comparison("ne", usize_spec, read_off, w_off, facts, simplify_reads=False):
                    curr = self.whnf(inner)
                    continue
                break
            if c_head == _constant("Span_Fill") and len(c_args) == 5:
                inner, f_off, count, val = c_args[1], c_args[2], c_args[3], c_args[4]
                lo = self._add_usize_offset(cur_off, f_off)
                hi = self._add_usize_offset(lo, count)
                if self._prove_comparison(
                    "ge", usize_spec, read_off, lo, facts, simplify_reads=False
                ) and self._prove_comparison("lt", usize_spec, read_off, hi, facts, simplify_reads=False):
                    return self._simplify_span_read_with_facts(val, facts)
                if self._prove_comparison(
                    "lt", usize_spec, read_off, lo, facts, simplify_reads=False
                ) or self._prove_comparison("ge", usize_spec, read_off, hi, facts, simplify_reads=False):
                    curr = self.whnf(inner)
                    continue
                break
            if c_head == _constant("Span_CopyPrefix") and len(c_args) == 4:
                dst_s, src_s, count = c_args[1], c_args[2], c_args[3]
                lo = cur_off
                hi = self._add_usize_offset(lo, count)
                if (
                    read_off.kind == "int" and lo.kind == "int"
                    and self._prove_comparison("ge", usize_spec, read_off, lo, facts, simplify_reads=False)
                    and self._prove_comparison("lt", usize_spec, read_off, hi, facts, simplify_reads=False)
                ):
                    delta = cast("int", read_off.value) - cast("int", lo.value)
                    return self._simplify_span_read_with_facts(
                        _apps(_constant("Span_Read"), elem, src_s, _int_term(usize_spec, delta)), facts
                    )
                if self._prove_comparison(
                    "lt", usize_spec, read_off, lo, facts, simplify_reads=False
                ) or self._prove_comparison("ge", usize_spec, read_off, hi, facts, simplify_reads=False):
                    curr = self.whnf(dst_s)
                    continue
                break
            break
        if not parents and self._span_root_and_offset_term(elem, curr) == (target_root, zero_u):
            w = self.whnf(_apps(_constant("Span_Read"), elem, curr, read_off))
        for fact in facts:
            parsed = self._parse_cmp_fact(fact)
            if parsed is None or parsed[0] != "eq":
                continue
            _, _, fl, fr = parsed
            fl_w = self.whnf(fl)
            fr_w = self.whnf(fr)
            if fl_w == w and not self._contains_span_read(fr_w):
                return fr_w
            if fr_w == w and not self._contains_span_read(fl_w):
                return fl_w
        return w

    def _contains_span_read(self: _Elaborator, term: _Term) -> bool:
        t = self.resolve(term)
        if t == _constant("Span_Read"):
            return True
        return any(self._contains_span_read(child) for child in t.args)

    def _simplify_term_with_facts(
        self: _Elaborator, term: _Term, environment: dict[str, _Binding]
    ) -> _Term:
        facts = self._expand_bool_facts([*self.active_facts, *self._fact_bool_terms((), environment)])
        read_rewrites: dict[_Term, _Term] = {}
        for fact in facts:
            parsed = self._parse_cmp_fact(fact)
            if parsed is None or parsed[0] != "eq":
                continue
            _, _, fl, fr = parsed
            fl_w = self.whnf(fl)
            fr_w = self.whnf(fr)
            if self.spine(fl_w)[0] == _constant("Span_Read") and not self._contains_span_read(fr_w):
                read_rewrites[fl_w] = fr_w
            elif self.spine(fr_w)[0] == _constant("Span_Read") and not self._contains_span_read(fl_w):
                read_rewrites[fr_w] = fl_w

        memo: dict[int, tuple[_Term, _Term, bool]] = {}

        def apply_rewrites(cur: _Term) -> tuple[_Term, bool]:
            tid = id(cur)
            if tid in memo:
                return memo[tid][1], memo[tid][2]
            resolved = self.resolve(cur)
            if resolved in read_rewrites:
                repl = read_rewrites[resolved]
                memo[tid] = (cur, repl, True)
                return repl, True
            if self.spine(resolved)[0] == _constant("Span_Read"):
                w_read = self.whnf(resolved)
                if w_read in read_rewrites:
                    repl = read_rewrites[w_read]
                    memo[tid] = (cur, repl, True)
                    return repl, True
            if resolved.kind in {"pi", "lam", "let", "fix"} or not resolved.args:
                memo[tid] = (cur, resolved, False)
                return resolved, False
            new_args: list[_Term] = []
            changed = False
            for child in resolved.args:
                nc, ch = apply_rewrites(child)
                new_args.append(nc)
                changed = changed or ch
            if not changed:
                memo[tid] = (cur, resolved, False)
                return resolved, False
            rebuilt = self.whnf(_Term(resolved.kind, resolved.value, tuple(new_args)))
            if rebuilt in read_rewrites:
                rebuilt = read_rewrites[rebuilt]
            elif self.spine(rebuilt)[0] == _constant("Span_Read"):
                w_reb = self.whnf(rebuilt)
                if w_reb in read_rewrites:
                    rebuilt = read_rewrites[w_reb]
            memo[tid] = (cur, rebuilt, True)
            memo[id(rebuilt)] = (rebuilt, rebuilt, False)
            return rebuilt, True

        def collapse(cur: _Term, depth: int = 0) -> _Term:
            w = self.whnf(cur)
            if read_rewrites:
                rewritten, changed = apply_rewrites(w)
                if changed:
                    w = self.whnf(rewritten)
                    rewritten2, changed2 = apply_rewrites(w)
                    if changed2:
                        w = self.whnf(rewritten2)
            if depth > 12:
                return w
            if w.kind == "if":
                cond = collapse(w.args[1], depth + 1)
                if self._prove_bool_precondition(cond, environment):
                    return collapse(w.args[2], depth + 1)
                if self._prove_bool_precondition(self._negate_bool_term(cond), environment):
                    return collapse(w.args[3], depth + 1)
                t_b = collapse(w.args[2], depth + 1)
                e_b = collapse(w.args[3], depth + 1)
                if t_b == e_b:
                    return t_b
                return _term("if", w.args[0], cond, t_b, e_b)
            return w

        return collapse(term)

    def _xor_canonical_form(
        self: _Elaborator, term: _Term, spec: _IntSpec, facts: list[_Term]
    ) -> tuple[int, tuple[_Term, ...]]:
        mask = 0
        syms: list[_Term] = []
        stack = [self.whnf(term)]
        xor_const = _constant(f"int_xor_{spec.name}")
        while stack:
            cur = self._simplify_span_read_with_facts(self.whnf(stack.pop()), facts)
            if cur.kind == "int":
                mask ^= cast("int", cur.value)
                continue
            h, a = self.spine(cur)
            if h == xor_const and len(a) == 2:
                stack.append(a[1])
                stack.append(a[0])
                continue
            u_cur = self._unwrap_numeric_subject(cur)
            if u_cur in syms:
                syms.remove(u_cur)
            else:
                syms.append(u_cur)
        syms.sort(key=repr)
        return (mask & ((1 << spec.bits) - 1), tuple(syms))

    def _guarded_midpoint(self: _Elaborator, term: _Term, facts: list[_Term]) -> tuple[_Term, _Term] | None:
        """Recognize the half-open midpoint under the matching strict path guard."""
        add, parts = self.spine(self.resolve(term))
        if add != _constant("int_add_usize") or len(parts) != 2:
            return None
        low, half = parts
        div, quotient = self.spine(self.resolve(half))
        spec = _INT_SPECS["usize"]
        if div != _constant("int_div_usize") or len(quotient) != 2 or self.resolve(quotient[1]) != _int_term(spec, 2):
            return None
        sub, bounds = self.spine(self.resolve(quotient[0]))
        if sub != _constant("int_sub_usize") or len(bounds) != 2 or bounds[1] != low:
            return None
        high = bounds[0]
        if any(self._parse_cmp_fact_shape(fact) in {("lt", spec, low, high), ("gt", spec, high, low)}
               for fact in facts):
            return low, high
        return None

    def _prove_comparison(
        self: _Elaborator,
        op_kind: str,
        spec: _IntSpec | None,
        lhs: _Term,
        rhs: _Term,
        facts: list[_Term],
        *,
        simplify_reads: bool = True,
    ) -> bool:
        wl = self._simplify_span_read_with_facts(self.whnf(lhs), facts) if simplify_reads else self.whnf(lhs)
        wr = self._simplify_span_read_with_facts(self.whnf(rhs), facts) if simplify_reads else self.whnf(rhs)
        if wl.kind in {"int", "nat", "char"} and wr.kind in {"int", "nat", "char"}:
            lv = cast("int", wl.value)
            rv = cast("int", wr.value)
            return (
                (op_kind == "lt" and lv < rv)
                or (op_kind == "le" and lv <= rv)
                or (op_kind == "gt" and lv > rv)
                or (op_kind == "ge" and lv >= rv)
                or (op_kind == "eq" and lv == rv)
                or (op_kind == "ne" and lv != rv)
            )
        uwl = self._unwrap_numeric_subject(wl)
        uwr = self._unwrap_numeric_subject(wr)
        if (uwl == uwr or self.convertible(uwl, uwr)) and op_kind in {"le", "ge", "eq"}:
            return True
        xor_lr: tuple[tuple[int, tuple[_Term, ...]], tuple[int, tuple[_Term, ...]]] | None = None
        if spec is not None and op_kind in {"eq", "ne"}:
            mask_l, sym_l = self._xor_canonical_form(uwl, spec, facts)
            mask_r, sym_r = self._xor_canonical_form(uwr, spec, facts)
            xor_lr = ((mask_l, sym_l), (mask_r, sym_r))
            if sym_l == sym_r:
                if op_kind == "eq" and mask_l == mask_r:
                    return True
                if op_kind == "ne" and mask_l != mask_r:
                    return True
        for fact in facts:
            parsed = self._parse_cmp_fact(fact)
            if parsed is None:
                continue
            f_op, f_spec, f_l, f_r = parsed
            ufl = self._unwrap_numeric_subject(f_l)
            ufr = self._unwrap_numeric_subject(f_r)
            can_fwd = (
                op_kind == f_op
                or (op_kind == "le" and f_op in {"lt", "eq"})
                or (op_kind == "ge" and f_op in {"gt", "eq"})
                or (op_kind == "ne" and f_op in {"lt", "gt"})
            )
            if can_fwd and (ufl == uwl or self.convertible(ufl, uwl)) and (ufr == uwr or self.convertible(ufr, uwr)):
                return True
            can_rev = (
                (op_kind == "lt" and f_op == "gt")
                or (op_kind == "le" and f_op in {"ge", "eq"})
                or (op_kind == "gt" and f_op == "lt")
                or (op_kind == "ge" and f_op in {"le", "eq"})
                or (op_kind == "eq" and f_op == "eq")
                or (op_kind == "ne" and f_op in {"ne", "lt", "gt"})
            )
            if can_rev and (ufl == uwr or self.convertible(ufl, uwr)) and (ufr == uwl or self.convertible(ufr, uwl)):
                return True
            if xor_lr is not None and spec is not None and f_spec == spec and f_op == op_kind:
                f_xl = self._xor_canonical_form(ufl, spec, facts)
                f_xr = self._xor_canonical_form(ufr, spec, facts)
                if (f_xl, f_xr) in (xor_lr, (xor_lr[1], xor_lr[0])):
                    return True
        l_lo, l_hi, l_ne = self._term_bounds(wl, spec, facts)
        r_lo, r_hi, r_ne = self._term_bounds(wr, spec, facts)
        if (l_hi is not None and l_lo > l_hi) or (r_hi is not None and r_lo > r_hi):
            # Contradictory active facts (unreachable branch)
            return True
        if op_kind == "lt" and l_hi is not None and l_hi < r_lo:
            return True
        if op_kind == "le" and l_hi is not None and l_hi <= r_lo:
            return True
        if op_kind == "gt" and r_hi is not None and l_lo > r_hi:
            return True
        if op_kind == "ge" and r_hi is not None and l_lo >= r_hi:
            return True
        if op_kind == "eq" and l_lo == l_hi == r_lo == r_hi:
            return True
        if op_kind == "ne":
            if (l_hi is not None and l_hi < r_lo) or (r_hi is not None and r_hi < l_lo):
                return True
            if r_lo == r_hi and r_lo in l_ne:
                return True
            if l_lo == l_hi and l_lo in r_ne:
                return True
        base_l, rem_l = self._extract_base_and_offset_term(wl)
        base_r, rem_r = self._extract_base_and_offset_term(wr)
        if self._same_numeric_subject(base_l, base_r) and (rem_l is not None or rem_r is not None):
            zero = _int_term(spec, 0) if spec is not None else _term("nat", value=0)
            off_l = zero if rem_l is None else rem_l
            off_r = zero if rem_r is None else rem_r
            return self._prove_comparison(op_kind, spec, off_l, off_r, facts)
        zero_t = _int_term(spec, 0) if spec is not None else _term("nat", value=0)
        head_l, args_l = self.spine(wl)
        head_r, args_r = self.spine(wr)
        is_sub_l = (
            head_l.kind == "const"
            and isinstance(head_l.value, str)
            and (head_l.value == "-" or head_l.value.startswith("int_sub_"))
            and len(args_l) == 2
        )
        is_sub_r = (
            head_r.kind == "const"
            and isinstance(head_r.value, str)
            and (head_r.value == "-" or head_r.value.startswith("int_sub_"))
            and len(args_r) == 2
        )
        if (is_sub_r and op_kind == "lt" and wl == zero_t and (spec is None or not spec.signed)
                and self._prove_comparison("lt", spec, args_r[1], args_r[0], facts)):
            return True
        if is_sub_l and self._same_numeric_subject(args_l[0], wr):
            if op_kind == "lt" and self._prove_comparison("gt", spec, args_l[1], zero_t, facts) and self._prove_comparison("gt", spec, args_l[0], zero_t, facts):
                return True
            if op_kind == "le" and self._prove_comparison("ge", spec, args_l[1], zero_t, facts):
                return True
        if is_sub_r and self._same_numeric_subject(wl, args_r[0]):
            if op_kind == "gt" and self._prove_comparison("gt", spec, args_r[1], zero_t, facts) and self._prove_comparison("gt", spec, args_r[0], zero_t, facts):
                return True
            if op_kind == "ge" and self._prove_comparison("ge", spec, args_r[1], zero_t, facts):
                return True
        if is_sub_l and is_sub_r and self._same_numeric_subject(args_l[0], args_r[0]):
            if op_kind == "lt" and self._prove_comparison("gt", spec, args_l[1], args_r[1], facts) and self._prove_comparison("lt", spec, args_r[1], args_l[0], facts):
                return True
            if op_kind == "le" and self._prove_comparison("ge", spec, args_l[1], args_r[1], facts):
                return True
            if op_kind == "gt" and self._prove_comparison("lt", spec, args_l[1], args_r[1], facts) and self._prove_comparison("lt", spec, args_l[1], args_l[0], facts):
                return True
            if op_kind == "ge" and self._prove_comparison("le", spec, args_l[1], args_r[1], facts):
                return True
        is_div_l = (
            head_l.kind == "const"
            and isinstance(head_l.value, str)
            and (head_l.value == "/" or head_l.value.startswith("int_div_"))
            and len(args_l) == 2
        )
        if is_div_l and self._same_numeric_subject(args_l[0], wr):
            two_t = _int_term(spec, 2) if spec is not None else _term("nat", value=2)
            if op_kind == "lt" and self._prove_comparison("ge", spec, args_l[1], two_t, facts) and self._prove_comparison("gt", spec, args_l[0], zero_t, facts):
                return True
            one = _int_term(spec, 1) if spec is not None else _term("nat", value=1)
            if (op_kind == "le" and self._prove_comparison("ge", spec, args_l[1], one, facts)
                    and (spec is None or not spec.signed or self._prove_comparison("ge", spec, args_l[0], zero_t, facts))):
                return True
        # Bounded transitive chaining over active comparison facts
        edges: defaultdict[_Term, list[tuple[_Term, bool]]] = defaultdict(list)
        zero_subj = _int_term(_INT_SPECS["usize"], 0)
        if spec is None or not spec.signed:
            edges[zero_subj].append((uwl, False))
            edges[zero_subj].append((uwr, False))
            if is_sub_l:
                ua_l = self._unwrap_numeric_subject(args_l[0])
                b_lo, _, _ = self._term_bounds(args_l[1], spec, facts)
                a_lo, _, _ = self._term_bounds(args_l[0], spec, facts)
                edges[uwl].append((ua_l, b_lo > 0 and a_lo > 0))
            if is_sub_r:
                ua_r = self._unwrap_numeric_subject(args_r[0])
                b_lo, _, _ = self._term_bounds(args_r[1], spec, facts)
                a_lo, _, _ = self._term_bounds(args_r[0], spec, facts)
                edges[uwr].append((ua_r, b_lo > 0 and a_lo > 0))
            if is_div_l:
                ua_l = self._unwrap_numeric_subject(args_l[0])
                b_lo, _, _ = self._term_bounds(args_l[1], spec, facts)
                a_lo, _, _ = self._term_bounds(args_l[0], spec, facts)
                if b_lo >= 1:
                    edges[uwl].append((ua_l, b_lo >= 2 and a_lo > 0))
        for fact in facts:
            parsed = self._parse_cmp_fact(fact)
            if parsed is None:
                continue
            f_op, f_spec, f_l, f_r = parsed
            ufl = self._unwrap_numeric_subject(f_l)
            ufr = self._unwrap_numeric_subject(f_r)
            if f_spec is None or not f_spec.signed:
                edges[zero_subj].append((ufl, False))
                edges[zero_subj].append((ufr, False))
            # A strict bound at the next index also gives an inclusive
            # bound at the current index. Keep the original edge as well.
            if f_spec == _INT_SPECS["usize"] and f_op in {"lt", "gt"}:
                index, limit = (ufl, f_r) if f_op == "lt" else (ufr, f_l)
                head, operands = self.spine(self.whnf(limit))
                if (head == _constant("int_add_usize") and len(operands) == 2
                        and self.whnf(operands[1]) == _int_term(f_spec, 1)):
                    edges[index].append((self._unwrap_numeric_subject(operands[0]), False))
            if f_op == "lt":
                edges[ufl].append((ufr, True))
            elif f_op == "le":
                edges[ufl].append((ufr, False))
            elif f_op == "gt":
                edges[ufr].append((ufl, True))
            elif f_op == "ge":
                edges[ufr].append((ufl, False))
            elif f_op == "eq":
                edges[ufl].append((ufr, False))
                edges[ufr].append((ufl, False))

        if spec == _INT_SPECS["usize"]:
            for term in (uwl, uwr):
                if (bounds := self._guarded_midpoint(term, facts)) is not None:
                    edges[self._unwrap_numeric_subject(bounds[0])].append((term, False))
                    edges[term].append((self._unwrap_numeric_subject(bounds[1]), True))

        def can_reach(start_node: _Term, target_node: _Term, need_strict: bool) -> bool:
            frontier = deque([(start_node, False, 0)])
            seen: dict[_Term, bool] = {start_node: False}
            while frontier:
                cur_n, has_strict, steps = frontier.popleft()
                if cur_n == target_node and (has_strict or not need_strict):
                    return True
                if steps >= 4:
                    continue
                for nxt_n, edge_strict in edges.get(cur_n, ()):
                    nxt_strict = has_strict or edge_strict
                    if nxt_n not in seen or (nxt_strict and not seen[nxt_n]):
                        seen[nxt_n] = nxt_strict
                        frontier.append((nxt_n, nxt_strict, steps + 1))
            return False

        if op_kind == "lt" and can_reach(uwl, uwr, True):
            return True
        if op_kind == "le" and can_reach(uwl, uwr, False):
            return True
        if op_kind == "gt" and can_reach(uwr, uwl, True):
            return True
        if op_kind == "ge" and can_reach(uwr, uwl, False):
            return True
        if op_kind == "eq" and can_reach(uwl, uwr, False) and can_reach(uwr, uwl, False):
            return True
        if op_kind in {"le", "ge"}:
            add_side = uwl if op_kind == "le" else uwr
            bound_side = uwr if op_kind == "le" else uwl
            lh, la = self.spine(add_side)
            if lh == _constant("Succ") and len(la) == 1:
                if self._prove_comparison("lt", spec, la[0], bound_side, facts):
                    return True
            elif (
                lh.kind == "const"
                and isinstance(lh.value, str)
                and (lh.value == "+" or lh.value.startswith("int_add_"))
                and len(la) == 2
            ):
                if (
                    self.whnf(la[1]).kind in {"nat", "int"}
                    and self.whnf(la[1]).value == 1
                    and self._prove_comparison("lt", spec, la[0], bound_side, facts)
                ):
                    return True
                for fact in facts:
                    parsed = self._parse_cmp_fact(fact)
                    if parsed is None or parsed[0] not in {"le", "lt", "eq"}:
                        continue
                    f_op, _, f_l, f_r = parsed
                    fr_h, fr_a = self.spine(self.whnf(f_r))
                    if (
                        fr_h.kind == "const"
                        and isinstance(fr_h.value, str)
                        and (fr_h.value == "-" or fr_h.value.startswith("int_sub_"))
                        and len(fr_a) == 2
                        and self._same_numeric_subject(fr_a[0], bound_side)
                        and (fr_h.value != "-" or f_op == "lt"
                             or self._prove_comparison("le", None, fr_a[1], fr_a[0], facts))
                        and (
                            (self._same_numeric_subject(f_l, la[0]) and self._same_numeric_subject(fr_a[1], la[1]))
                            or (self._same_numeric_subject(f_l, la[1]) and self._same_numeric_subject(fr_a[1], la[0]))
                        )
                    ):
                        return True
        return bool(op_kind == "ne" and (can_reach(uwl, uwr, True) or can_reach(uwr, uwl, True)))

    def _prove_bool_precondition(
        self: _Elaborator,
        cond: _Term,
        environment: dict[str, _Binding],
        depth: int = 0,
        _facts: tuple[list[_Term], set[_Term]] | None = None,
    ) -> bool:
        w = self._collapse_span_metadata(cond)
        if w == _term("bool", value=1):
            return True
        if w == _term("bool", value=0):
            return False
        if _facts is None:
            facts, fact_set = self._expand_bool_facts_with_set(
                [*self.active_facts, *self._fact_bool_terms((), environment)]
            )
        else:
            facts, fact_set = _facts
        if w in fact_set or cond in fact_set:
            return True
        head, args = self.spine(w)
        if (self.imported_span_origins and len(args) == 2 and args[0] == _U8
                and head in {_constant("Span_Tag"), _constant("Span_PermRead"), _constant("Span_PermWrite")}):
            post, inputs = self.spine(args[1])
            index = self.imported_span_origins.get(str(post.value))
            if post.kind == "const" and index is not None and index < len(inputs):
                original = _apps(head, _U8, inputs[index])
                claim = _apps(_constant("Eq"), _BOOL, w, original)
                evidence = self._expand_fact_bindings(tuple(
                    b for b in environment.values() if self._is_prop_type(b.type)
                ))
                if self._imported_postcondition(claim, evidence) is not None:
                    return self._prove_bool_precondition(original, environment, depth, _facts=(facts, fact_set))
        if head == _constant("&&") and len(args) == 2:
            lhs, rhs = args
            if lhs not in fact_set and not self._prove_bool_precondition(
                lhs, environment, depth, _facts=(facts, fact_set)
            ):
                return False
            if rhs in fact_set:
                return True
            self.active_facts.append(lhs)
            try:
                return self._prove_bool_precondition(rhs, environment, depth)
            finally:
                self.active_facts.pop()
        if head == _constant("||") and len(args) == 2:
            return (
                self._prove_bool_precondition(args[0], environment, depth, _facts=(facts, fact_set))
                or self._prove_bool_precondition(args[1], environment, depth, _facts=(facts, fact_set))
            )
        if head == _constant("==>") and len(args) == 2:
            self.active_facts.append(args[0])
            try:
                return self._prove_bool_precondition(args[1], environment, depth)
            finally:
                self.active_facts.pop()
        if head == _constant("<==>") and len(args) == 2:
            return self._prove_bool_precondition(
                _apps(_constant("==>"), args[0], args[1]), environment, depth
            ) and self._prove_bool_precondition(
                _apps(_constant("==>"), args[1], args[0]), environment, depth
            )
        if head == _constant("!") and len(args) == 1:
            neg = self._negate_bool_term(args[0])
            if neg != w:
                return self._prove_bool_precondition(neg, environment, depth, _facts=(facts, fact_set))
        if head == _constant("eq_unit") and len(args) == 2:
            return True
        if head == _constant("eq_bool") and len(args) == 2 and self.convertible(args[0], args[1]):
            return True
        if head == _constant("Seq_Eq") and len(args) == 4 and self.convertible(args[2], args[3]):
            return True
        if head == _constant("Span_Disjoint") and len(args) == 3:
            a_t, b_t = args[1], args[2]
            if _apps(_constant("Span_Disjoint"), _U8, b_t, a_t) in fact_set:
                return True
            ra, rb = self._root_span(a_t), self._root_span(b_t)
            if (ra, rb) != (a_t, b_t) and (
                _apps(_constant("Span_Disjoint"), _U8, ra, rb) in fact_set
                or _apps(_constant("Span_Disjoint"), _U8, rb, ra) in fact_set
            ):
                return True
            for sa, sb in ((a_t, b_t), (ra, rb)):
                ba = _apps(_constant("Span_Base"), _U8, sa)
                la = _apps(_constant("Span_Length"), _U8, sa)
                bb = _apps(_constant("Span_Base"), _U8, sb)
                lb = _apps(_constant("Span_Length"), _U8, sb)
                for base, length, other in ((ba, la, bb), (bb, lb, ba)):
                    if self._prove_comparison("le", _INT_SPECS["usize"], base, other, facts):
                        distance = _apps(_constant("int_sub_usize"), other, base)
                        if self._prove_comparison("le", _INT_SPECS["usize"], length, distance, facts):
                            return True
        if head == _constant("Slots_Disjoint") and len(args) == 5:
            elem, cap_a, cap_b, a_t, b_t = args
            if _apps(_constant("Slots_Disjoint"), elem, cap_b, cap_a, b_t, a_t) in fact_set:
                return True
            ra, rb = self._root_span(a_t), self._root_span(b_t)
            if (ra, rb) != (a_t, b_t):
                for f_item in facts:
                    fh, fa = self.spine(f_item)
                    if fh == _constant("Slots_Disjoint") and len(fa) == 5:
                        fra, frb = self._root_span(fa[3]), self._root_span(fa[4])
                        if (fra == ra and frb == rb) or (fra == rb and frb == ra):
                            return True
        components = self._slots_predicate_components(head, args)
        if components:
            return all(
                self._prove_bool_precondition(component, environment, depth, _facts=(facts, fact_set))
                for component in components
            )
        if head == _constant("Seq_All") and len(args) == 3:
            elem, seq_t, pred_t = args
            s_head, s_args = self.spine(self.whnf(seq_t))
            if s_head in {_constant("Seq_Take"), _constant("Seq_Skip"), _constant("Seq_Slice")} and len(s_args) >= 2:
                parent_all = self.whnf(_apps(_constant("Seq_All"), elem, s_args[1], pred_t))
                if any(self.convertible(f_item, parent_all) for f_item in facts):
                    return True
            if s_head == _constant("Seq_Take") and len(s_args) == 3:
                parent_seq = s_args[1]
                k_term = self.whnf(s_args[2])
                k_head, k_args = self.spine(k_term)
                prev_k: _Term | None = None
                if (k_head == _constant("Succ") and len(k_args) == 1) or (
                    k_head == _constant("+") and len(k_args) == 2 and self.whnf(k_args[1]) == _term("nat", value=1)
                ):
                    prev_k = k_args[0]
                elif (
                    k_head == _constant("int_to_nat_usize")
                    and len(k_args) == 1
                ):
                    ih, ia = self.spine(self.whnf(k_args[0]))
                    if ih == _constant("int_add_usize") and len(ia) == 2 and self.whnf(ia[1]) == _int_term(_INT_SPECS["usize"], 1):
                        prev_k = _app(_constant("int_to_nat_usize"), ia[0])
                if prev_k is not None:
                    prev_take_all = self.whnf(
                        _apps(_constant("Seq_All"), elem, _apps(_constant("Seq_Take"), elem, parent_seq, prev_k), pred_t)
                    )
                    if any(self.convertible(f_item, prev_take_all) for f_item in facts):
                        d_val = self._sequence_lookup_default(elem, parent_seq)
                        at_term = _apps(_constant("Seq_At"), elem, d_val, parent_seq, prev_k)
                        step_cond = self.whnf(_app(pred_t, at_term))
                        if self._prove_bool_precondition(step_cond, environment):
                            return True
            for f_item in facts:
                fh, fa = self.spine(f_item)
                if fh == _constant("Seq_All") and len(fa) == 3 and self.convertible(fa[2], pred_t):
                    th, ta = self.spine(self.whnf(fa[1]))
                    if th == _constant("Seq_Take") and len(ta) == 3 and self.convertible(ta[1], seq_t):
                        cnt_seq = _apps(_constant("Seq_Count"), elem, seq_t)
                        if self._prove_comparison("eq", None, ta[2], cnt_seq, facts):
                            return True
        seq_at_terms: list[_Term] | None = None
        for f_item in facts:
            fh, fa = self.spine(f_item)
            if fh == _constant("Seq_All") and len(fa) == 3:
                all_elem, all_seq, all_pred = fa
                if seq_at_terms is None:
                    seq_at_terms = self._collect_seq_at_terms(w)
                for sub_t in seq_at_terms:
                    sh, sa = self.spine(sub_t)
                    if sh == _constant("Seq_At") and len(sa) == 4 and self.convertible(sa[2], all_seq):
                        inst_pred = self.whnf(_app(all_pred, sub_t))
                        if inst_pred == w:
                            cnt_seq = _apps(_constant("Seq_Count"), all_elem, all_seq)
                            if self._prove_comparison("lt", None, sa[3], cnt_seq, facts):
                                return True
                    elif sh == _constant("Span_Read") and len(sa) == 3:
                        span_m = self.whnf(_apps(_constant("Span_Model"), sa[0], sa[1]))
                        if self.convertible(span_m, all_seq):
                            inst_pred = self.whnf(_app(all_pred, sub_t))
                            if inst_pred == w:
                                span_len = _apps(_constant("Span_Length"), sa[0], sa[1])
                                if self._prove_comparison("lt", _INT_SPECS["usize"], sa[2], span_len, facts):
                                    return True
                    elif sh == _constant("Slots_Read") and len(sa) == 5:
                        slots_m = self.whnf(_apps(_constant("Slots_Model"), sa[0], sa[1], sa[3]))
                        if self.convertible(slots_m, all_seq):
                            inst_pred = self.whnf(_app(all_pred, sub_t))
                            if inst_pred == w:
                                slots_live = _apps(_constant("Slots_LiveCount"), sa[0], sa[1], sa[3])
                                if self._prove_comparison("lt", _INT_SPECS["usize"], sa[4], slots_live, facts):
                                    return True
        parsed = self._parse_cmp_fact(w)
        if parsed is not None:
            op_kind, spec, lhs, rhs = parsed
            if self._prove_comparison(op_kind, spec, lhs, rhs, facts):
                return True
        if depth <= 12:
            if_cond = self._find_if_condition(w)
            if if_cond is not None:
                b_var = self.fresh(_BOOL)
                b_id = cast("int", b_var.value)
                w_b, rep = self._expose_and_replace_if(w, if_cond, b_var)
                if rep:
                    w_true = self.substitute(w_b, b_id, _term("bool", value=1))
                    w_false = self.substitute(w_b, b_id, _term("bool", value=0))
                    neg_if_cond = self._negate_bool_term(if_cond)
                    if if_cond in fact_set or self.whnf(if_cond) in fact_set:
                        return self._prove_bool_precondition(w_true, environment, depth + 1, _facts=(facts, fact_set))
                    if neg_if_cond in fact_set or self.whnf(neg_if_cond) in fact_set:
                        return self._prove_bool_precondition(w_false, environment, depth + 1, _facts=(facts, fact_set))
                    if self._prove_bool_precondition(if_cond, environment, depth + 1, _facts=(facts, fact_set)):
                        return self._prove_bool_precondition(w_true, environment, depth + 1, _facts=(facts, fact_set))
                    if self._prove_bool_precondition(neg_if_cond, environment, depth + 1, _facts=(facts, fact_set)):
                        return self._prove_bool_precondition(w_false, environment, depth + 1, _facts=(facts, fact_set))
                    self.active_facts.append(if_cond)
                    try:
                        ok_true = self._prove_bool_precondition(w_true, environment, depth + 1)
                    finally:
                        self.active_facts.pop()
                    if ok_true:
                        self.active_facts.append(self._negate_bool_term(if_cond))
                        try:
                            ok_false = self._prove_bool_precondition(w_false, environment, depth + 1)
                        finally:
                            self.active_facts.pop()
                        if ok_false:
                            return True
        return False

    def _collect_seq_at_terms(self: _Elaborator, term: _Term) -> list[_Term]:
        found: list[_Term] = []
        stack = [self.whnf(term)]
        visited: set[int] = set()
        while stack:
            cur = stack.pop()
            if id(cur) in visited:
                continue
            visited.add(id(cur))
            head, args = self.spine(cur)
            if head in {_constant("Seq_At"), _constant("Span_Read"), _constant("Slots_Read")}:
                found.append(cur)
            stack.extend(self.whnf(a) for a in args)
        return found

    def _check_precondition_term(
        self: _Elaborator, req: _Term, environment: dict[str, _Binding], site: Node | None,
        origin: Node | None = None, *, imported: tuple[str, int] | None = None,
    ) -> None:
        req_type = self.whnf(self.infer(req))
        call = site if site is not None else cast("Node", self.site)
        try:
            if req_type == _BOOL:
                if not self._prove_bool_precondition(req, environment):
                    raise self.fail(
                        "type",
                        "call precondition ('requires' clause) could not be established from active facts",
                        site,
                        rule=DiagnosticRule.BOOLEAN_PRECONDITION,
                    )
                return
            self._prove_proposition(req, environment, self.call_guards, call)
        except HoldFastError as error:
            observe_clause(self, error, "precondition", origin or call, req, environment,
                           operation=call if origin is not None else None, imported=imported)
            raise
