# SPDX-License-Identifier: Apache-2.0
"""Check indexed reads, live slice histories and loan disjointness."""

from typing import TYPE_CHECKING, Literal, cast

from toolchain import elaborate_refinements
from toolchain.ast import DiagnosticRule
from toolchain.elaborate_types import (
    _INT_SPECS,
    _NAT,
    _U8,
    _USIZE,
    _WORD_SPAN_ELEMENTS,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _IndexedLocalBorrow,
    _int_term,
    _Term,
    runtime_site,
)

if TYPE_CHECKING:
    from collections.abc import Callable

    from toolchain.elaborate import _Elaborator


class _IndexingMixin:
    def _elaborate_index(self: _Elaborator, node: Node, environment: dict[str, _Binding]) -> _Binding:
        return self._read_indexed_place(node, environment, check_view=True)[0]

    def _read_indexed_place(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], *, check_view: bool = False,
    ) -> tuple[_Binding, _Binding]:
        element, index = self._indexed_element(node, environment, check_view=check_view)
        if self.indexed_local_borrows and self.in_executable_function and not self.in_inline_proof:
            self._record_indexed_read(node, index, environment)
        return element, index

    def _indexed_element(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], *, check_view: bool,
    ) -> tuple[_Binding, _Binding]:
        self.site = node
        recv_node = self.node(node["value"])
        idx_node = self.node(node["index"])
        recv_b = self.expression(recv_node, environment)
        recv_ty = self.whnf(recv_b.type)
        head, targs = self.spine(recv_ty)
        if (head == _constant("Span") and len(targs) == 1
                and ((element := self.whnf(targs[0])) == _U8 or element in _WORD_SPAN_ELEMENTS)):
            idx_t = self.check(idx_node, _USIZE, environment)

            def can_read(span: _Term) -> bool:
                return self._prove_bool_precondition(_apps(_constant("Span_CanRead"), element, span), environment)

            def in_bounds(span: _Term) -> bool:
                length = _apps(_constant("Span_Length"), element, span)
                return self._prove_bool_precondition(_apps(_constant("int_lt_usize"), idx_t, length), environment)

            # A precondition can describe the selected span directly.
            if not can_read(recv_b.term) and not self._every_guarded_span(recv_b.term, environment, can_read):
                raise self.fail("type", "cannot prove Span has valid tag and read permission (Span.CanRead)", node)
            if not in_bounds(recv_b.term) and not self._every_guarded_span(recv_b.term, environment, in_bounds):
                error = self.fail("type", "cannot prove Span index is within Span.Length bounds", node)
                raise elaborate_refinements.span_index(self, error, node, recv_node, idx_node, recv_b.term, idx_t, environment)
            if check_view:
                self._check_span_view_use(recv_b.term, environment, node, use="read")
            return _Binding(_apps(_constant("Span_Read"), element, recv_b.term, idx_t), element), _Binding(idx_t, _USIZE)
        if head == _constant("Slots") and len(targs) == 2:
            elem_t, cap_t = targs
            idx_t = self._slots_usize_arg(idx_node, environment)
            can_r = _apps(_constant("Slots_CanRead"), elem_t, cap_t, recv_b.term)
            if not self._prove_bool_precondition(can_r, environment):
                raise self.fail("type", "cannot prove Slots has valid tag and read permission (Slots.CanRead)", node)
            live_t = _apps(_constant("Slots_LiveCount"), elem_t, cap_t, recv_b.term)
            in_live = _apps(_constant("int_lt_usize"), idx_t, live_t)
            if not self._prove_bool_precondition(in_live, environment):
                raise self.fail(
                    "type",
                    "cannot read from a vacant or out-of-bounds slot; prove index < LiveCount (LivePrefix)",
                    node,
                )
            d_val = self._sequence_lookup_default(elem_t, _apps(_constant("Slots_Model"), elem_t, cap_t, recv_b.term))
            return _Binding(_apps(_constant("Slots_Read"), elem_t, cap_t, d_val, recv_b.term, idx_t), elem_t), _Binding(idx_t, _USIZE)
        if head == _constant("Seq") and len(targs) == 1:
            elem_t = targs[0]
            idx_t = self._seq_nat_arg(idx_node, environment)
            cnt_t = _apps(_constant("Seq_Count"), elem_t, recv_b.term)
            in_bounds = _apps(_constant("<"), idx_t, cnt_t)
            if not self._prove_bool_precondition(in_bounds, environment):
                raise self.fail("type", "cannot prove Seq index is within Seq.Count bounds", node)
            d_val = self._sequence_lookup_default(elem_t, recv_b.term)
            return _Binding(_apps(_constant("Seq_At"), elem_t, d_val, recv_b.term, idx_t), elem_t), _Binding(idx_t, _NAT)
        if head == _constant("Vec") and len(targs) == 2:
            elem_t, len_t = targs
            if not self._is_unsuffixed_int_expr(idx_node):
                saved_idx_m = self.snapshot_metas()
                idx_b = self.expression(idx_node, environment)
                idx_head, _ = self.spine(self.whnf(idx_b.type))
                if idx_head == _constant("Fin"):
                    self.unify(idx_b.type, _app(_constant("Fin"), len_t))
                    return _Binding(_apps(_constant("At"), elem_t, len_t, recv_b.term, idx_b.term), elem_t), idx_b
                self.restore_metas(saved_idx_m)
            idx_t = self._seq_nat_arg(idx_node, environment)
            in_bounds = _apps(_constant("<"), idx_t, len_t)
            if not self._prove_bool_precondition(in_bounds, environment):
                raise self.fail("type", "cannot prove Vec index is within length bounds", node)
            _, predecessor = self._peel_nat(self.whnf(len_t))
            if predecessor is not None:
                finite = _apps(_constant("FiniteOffset"), predecessor, idx_t)
                result = _apps(_constant("At"), elem_t, len_t, recv_b.term, finite)
                return _Binding(result, elem_t), _Binding(idx_t, _NAT)
            d_val = self._default_term_for_type(elem_t)
            return _Binding(_apps(_constant("Vec_At_Nat"), elem_t, len_t, d_val, idx_t, recv_b.term), elem_t), _Binding(idx_t, _NAT)
        raise self.fail(
            "type",
            "indexing requires a Span<byte>, Span<i64>, Span<usize>, Slots<T, capacity>, Seq<T> or Vec<T, n> operand",
            node,
        )

    def _indexed_call_loan(
        self: _Elaborator, target: Node, environment: dict[str, _Binding]
    ) -> tuple[_Binding, _Term]:
        owner = self._unwrap_group(self.node(target["value"]))
        if owner["kind"] != "name":
            raise self.fail("unsupported", "indexed call loans require a named mutable collection", owner)
        _, _, collection = self._resolve_local_borrow_target("ref", owner, environment, target)
        element, index = self._read_indexed_place(target, environment)
        head, targs = self.spine(self.whnf(collection.type))
        if head == _constant("Span"):
            self._check_span_can_write(collection.term, environment, target)
        elif head == _constant("Slots") and not self._prove_bool_precondition(
            _apps(_constant("Slots_CanWrite"), *targs, collection.term), environment
        ):
            raise self.fail("type", "indexed call loan requires Slots.CanWrite", target)
        if index.type not in {_NAT, _USIZE}:
            raise self.fail("unsupported", "indexed call writeback requires a Nat or usize index", target)
        return element, index.term

    def _span_index_in_owner(
        self: _Elaborator, span: _Term, owner: _Term, index: _Term, environment: dict[str, _Binding],
        *, skip_ids: frozenset[int] = frozenset(),
    ) -> _Term | None:
        span = self.whnf(span)
        owner = self.whnf(owner)
        if self._term_contains_restored_view(span):
            return None
        offsets: list[_Term] = []
        length = None
        read_only = False
        while span != owner:
            step = self._unwrap_span_step(span)
            if step is None:
                break
            span, off_t, seg_len, is_ro = step
            if is_ro:
                # ReadOnly preserves a shared operand's backing and footprint.
                read_only = True
            if off_t is not None:
                offsets.append(off_t)
            if length is None and seg_len is not None:
                length = seg_len
        if length is None and read_only:
            length = _apps(_constant("Span_Length"), _U8, span)
        # The checked slice extents and element bound keep the composed index in range.
        displacement = _int_term(_INT_SPECS["usize"], 0)
        for offset in reversed(offsets):
            displacement = self._add_usize_offset(displacement, offset)
        if span != owner and (length is None or not self._span_history_preserves_extent(
            span, owner, displacement, length, environment, skip_ids=skip_ids,
        )):
            return None
        return self._add_usize_offset(displacement, index)

    def _every_guarded_span(
        self: _Elaborator, span: _Term, environment: dict[str, _Binding], check: Callable[[_Term], bool],
    ) -> bool:
        resolved = self.whnf(span)
        if resolved.kind != "if":
            return check(span)
        pending: list[tuple[_Term, tuple[_Term, ...]]] = [(resolved, ())]
        saved_facts = len(self.active_facts)
        try:
            while pending:
                self.tick()
                span, guards = pending.pop()
                self.active_facts[saved_facts:] = guards
                span = self.whnf(span)
                if span.kind == "if":
                    _, condition, then_branch, else_branch = span.args
                    negative = self._negate_bool_term(condition)
                    for guard, opposite, branch in (
                        (condition, negative, then_branch),
                        (negative, condition, else_branch),
                    ):
                        if not self._prove_bool_precondition(opposite, environment):
                            pending.append((branch, (*guards, guard)))
                elif not check(span):
                    return False
            return True
        finally:
            del self.active_facts[saved_facts:]

    def _span_indexed_arguments_disjoint(
        self: _Elaborator, owner: _Term, write_index: _Term, view: _Term, read_index: _Term,
        environment: dict[str, _Binding],
    ) -> bool:
        if self.whnf(self.infer(write_index)) != _USIZE or self.whnf(self.infer(read_index)) != _USIZE:
            return False

        def separate(span: _Term) -> bool:
            index = self._span_index_in_owner(span, owner, read_index, environment)
            return index is not None and self._prove_bool_precondition(
                _apps(_constant("int_ne_usize"), write_index, index), environment,
            )

        return self._every_guarded_span(view, environment, separate)

    def _prove_with_disjunctions(
        self: _Elaborator,
        goal: _Term,
        environment: dict[str, _Binding],
        depth: int = 0,
        used_facts: frozenset[int] = frozenset(),
    ) -> bool:
        if self._prove_bool_precondition(goal, environment):
            return True
        if depth >= 2:
            return False

        def flatten_or(term: _Term) -> list[_Term]:
            w = self.whnf(term)
            h, a = self.spine(w)
            if h == _constant("||") and len(a) == 2:
                return [*flatten_or(a[0]), *flatten_or(a[1])]
            if h == _constant("!") and len(a) == 1:
                inner = self.whnf(a[0])
                ih, ia = self.spine(inner)
                if ih == _constant("&&") and len(ia) == 2:
                    return [
                        *flatten_or(self._negate_bool_term(ia[0])),
                        *flatten_or(self._negate_bool_term(ia[1])),
                    ]
            return [w]

        raw_facts = [*self.active_facts, *self._fact_bool_terms((), environment)]
        disjunctions: list[tuple[int, list[_Term]]] = []
        seen_disj: set[tuple[_Term, ...]] = set()
        for idx, fact in enumerate(raw_facts):
            if idx in used_facts:
                continue
            parts = flatten_or(fact)
            if len(parts) > 1:
                key = tuple(parts)
                if key in seen_disj or any(p in self.active_facts for p in parts):
                    continue
                seen_disj.add(key)
                disjunctions.append((idx, parts))
        for idx, parts in disjunctions:
            saved = len(self.active_facts)
            all_ok = True
            any_feasible = False
            for branch in parts:
                del self.active_facts[saved:]
                if self._prove_bool_precondition(self._negate_bool_term(branch), environment):
                    continue
                any_feasible = True
                self.active_facts.append(branch)
                if not self._prove_with_disjunctions(goal, environment, depth + 1, used_facts | {idx}):
                    all_ok = False
                    break
            del self.active_facts[saved:]
            if all_ok and any_feasible:
                return True
        return False

    def _span_extent_in_owner(
        self: _Elaborator, span: _Term, owner: _Term,
    ) -> tuple[_Term, _Term] | None:
        cur = self.whnf(span)
        owner_w = self.whnf(owner)
        offsets: list[_Term] = []
        length: _Term | None = None
        while cur != owner_w and self._root_span(cur) != cur:
            step = self._unwrap_span_step(cur, include_invalidate=True, include_writes=True)
            if step is None:
                break
            cur, off_t, seg_len, _ = step
            if off_t is not None:
                offsets.append(off_t)
            if length is None and seg_len is not None:
                length = seg_len
        if length is None:
            return None
        displacement = _int_term(_INT_SPECS["usize"], 0)
        for offset in reversed(offsets):
            displacement = self._add_usize_offset(displacement, offset)
        return displacement, length

    def _extents_disjoint_pred(self: _Elaborator, a: _Term, m: _Term, b: _Term, n: _Term) -> _Term:
        zero = _int_term(_INT_SPECS["usize"], 0)
        empty_a = _apps(_constant("int_eq_usize"), m, zero)
        empty_b = _apps(_constant("int_eq_usize"), n, zero)
        before = _apps(_constant("int_le_usize"), self._add_usize_offset(a, m), b)
        after = _apps(_constant("int_le_usize"), self._add_usize_offset(b, n), a)
        return _apps(_constant("||"), _apps(_constant("||"), empty_a, empty_b), _apps(_constant("||"), before, after))

    def _prove_extents_disjoint(
        self: _Elaborator, a: _Term, m: _Term, b: _Term, n: _Term, environment: dict[str, _Binding],
    ) -> bool:
        return self._prove_with_disjunctions(self._extents_disjoint_pred(a, m, b, n), environment)

    def _root_slice_owner(self: _Elaborator, name: str) -> str:
        cur = name
        seen: set[str] = set()
        while cur in self.slice_views and cur not in seen:
            seen.add(cur)
            cur = self.slice_views[cur]
        return cur

    def _check_new_slice_view_disjoint(
        self: _Elaborator, bname: str, slice_term: _Term, parent_name: str,
        environment: dict[str, _Binding], site: Node,
    ) -> None:
        owner_name = self._root_slice_owner(parent_name)
        if owner_name not in environment:
            return
        owner_root = self._root_span(environment[owner_name].term)
        ext_new = self._span_extent_in_owner(slice_term, owner_root)
        if ext_new is None:
            return
        for other_name in list(self.slice_views):
            if other_name == bname or other_name not in self.mutable_locals or other_name not in environment:
                continue
            if self._root_slice_owner(other_name) != owner_name:
                continue
            other_b = environment[other_name]
            if not self._every_guarded_span(
                other_b.term,
                environment,
                lambda s: (
                    (ext_old := self._span_extent_in_owner(s, owner_root)) is not None
                    and self._prove_extents_disjoint(ext_new[0], ext_new[1], ext_old[0], ext_old[1], environment)
                ),
            ):
                raise self.fail(
                    "type",
                    f"cannot prove mutable slice '{bname}' is disjoint from live mutable slice '{other_name}' of '{owner_name}'",
                    site,
                )

    def _argument_interval(self: _Elaborator, extent: tuple[_Term, _Term] | None) -> tuple[int, int] | None:
        if extent is None:
            return None
        start, length = (self.whnf(term) for term in extent)
        if start.kind != "int" or length.kind != "int":
            return None
        offset = cast("int", start.value)
        return offset, offset + cast("int", length.value)

    def _describe_span_argument(
        self: _Elaborator, arg: Node, number: int, name: str, exclusive: bool, owner: str,
        bounds: tuple[int, int] | None,
    ) -> str:
        site = self.protocol.sites.at(runtime_site(arg)[1])
        extent = "[unknown]" if bounds is None else f"[{bounds[0]}..{bounds[1]})"
        mode = "ref" if exclusive else "in"
        return f"argument {number} '{mode} {name}' at {site.line}:{site.column} uses {owner}{extent}"

    def _check_slice_argument_overlap(
        self: _Elaborator, args: list[Node], val_args: list[_Term], environment: dict[str, _Binding],
    ) -> None:
        span_u8 = _app(_constant("Span"), _U8)
        entries: list[tuple[int, str, str, _Term, bool]] = []
        for idx, arg in enumerate(args):
            if idx >= len(val_args):
                break
            arg_val = self._unwrap_group(self.node(arg["value"]))
            arg_mod = (
                cast("str", cast("Node", arg_val["operator"]).get("text"))
                if arg_val["kind"] == "unary" and isinstance(arg_val.get("operator"), dict)
                else None
            )
            if arg_mod not in {"in", "ref"}:
                continue
            target = self._unwrap_group(self.node(arg_val["value"]))
            if target["kind"] != "name":
                continue
            vname = self.name(target["name"])
            if vname not in environment or self.whnf(environment[vname].type) != span_u8:
                continue
            owner_name = self._root_slice_owner(vname)
            entries.append((idx, vname, owner_name, environment[vname].term, arg_mod == "ref"))
        for i, vname_i, owner_i, term_i, is_ref_i in entries:
            for j, vname_j, owner_j, term_j, is_ref_j in entries:
                if i >= j or (not is_ref_i and not is_ref_j):
                    continue
                if owner_i != owner_j or owner_i not in environment:
                    continue
                owner_root = self._root_span(environment[owner_i].term)
                ext_i = (
                    (_int_term(_INT_SPECS["usize"], 0), _apps(_constant("Span_Length"), _U8, term_i))
                    if vname_i == owner_i
                    else self._span_extent_in_owner(term_i, owner_root)
                )
                ext_j = (
                    (_int_term(_INT_SPECS["usize"], 0), _apps(_constant("Span_Length"), _U8, term_j))
                    if vname_j == owner_j
                    else self._span_extent_in_owner(term_j, owner_root)
                )
                if ext_i is not None and ext_j is not None and self._prove_extents_disjoint(
                    ext_i[0], ext_i[1], ext_j[0], ext_j[1], environment
                ):
                    continue
                first = self._argument_interval(ext_i)
                second = self._argument_interval(ext_j)

                left = self._describe_span_argument(args[i], i + 1, vname_i, is_ref_i, owner_i, first)
                right = self._describe_span_argument(args[j], j + 1, vname_j, is_ref_j, owner_j, second)
                details = f"{left}, {right}"
                if first is not None and second is not None:
                    start, end = max(first[0], second[0]), min(first[1], second[1])
                    if start < end:
                        details += f", overlapping bytes {owner_i}[{start}..{end})"
                error = self.fail(
                    "type",
                    f"cannot prove Span slice loan '{vname_i}' is disjoint from argument {j + 1}. {details}",
                    args[i],
                    rule=DiagnosticRule.SPAN_ARGUMENT_DISJOINTNESS,
                )
                error.related_spans = (runtime_site(args[i])[1:], runtime_site(args[j])[1:])
                raise error

    def _record_returned_span_slices(
        self: _Elaborator, emitted: str, variables: list[_Term], result: _Term, body: _Term,
    ) -> None:
        """Publish constant footprints of shared fields without importing the sealed implementation."""
        ty, _ = self.spine(self.whnf(result))
        record = self.records_by_type.get(str(ty.value))
        if record is None or not any(field.readonly_span for field in record.fields):
            return
        self.returned_span_fields[emitted] = tuple(field.proj_const for field in record.fields if field.readonly_span)
        ctor, args = self.spine(self.whnf(body))
        if ctor != _constant(record.ctor_const):
            return
        values = args[len(record.generic_vars):]
        for field, value in zip(record.fields, values, strict=True):
            if not field.readonly_span:
                continue
            view = self.whnf(value)
            owner = self._root_span(view)
            if owner not in variables or not self._is_readonly_span(owner):
                continue
            extent = self._span_extent_in_owner(view, owner)
            if extent is None:
                continue
            offset, width = map(self.whnf, extent)
            if offset.kind == width.kind == "int":
                self.returned_span_slices[emitted, field.proj_const] = (
                    len(variables), variables.index(owner), offset, width,
                )

    def _check_projected_span(
        self: _Elaborator, term: _Term, changed: dict[_Term, tuple[str, _Term]],
        environment: dict[str, _Binding], site: Node, use: Literal["read", "return"],
    ) -> None:
        projection, operands = self.spine(self._root_span(term))
        info = self.record_projections.get(str(projection.value))
        if info is None or not operands or not info[0].fields[info[1]].readonly_span:
            return
        producer, inputs = self.spine(self.whnf(operands[-1]))
        if producer.kind != "const" or str(producer.value) not in self.sealed_bodies:
            return
        summary = self.returned_span_slices.get((str(producer.value), str(projection.value)))
        if summary is not None and len(inputs) == summary[0]:
            _, index, offset, width = summary
            self._check_slice_use(inputs[index], offset, width, changed, environment, site, use=use)
            return
        # Without a precise footprint the entire input may be live.
        for arg in inputs:
            length = _apps(_constant("Span_Length"), _U8, arg)
            self._check_slice_use(arg, _int_term(_INT_SPECS["usize"], 0), length,
                                  changed, environment, site, use=use)

    def _check_span_view_use(
        self: _Elaborator, value: _Term, environment: dict[str, _Binding], site: Node, *,
        use: Literal["read", "return"],
        baseline: dict[str, _Binding] | None = None,
    ) -> None:
        if not self.in_executable_function or self.in_inline_proof:
            return
        span_u8 = _app(_constant("Span"), _U8)
        base_env = baseline if baseline is not None else self.entry_env
        changed_owners = {
            self.whnf(entry.term): (name, self.whnf(environment[name].term))
            for name, entry in base_env.items()
            if (name in self.entry_env and self.entry_env[name].term.kind == "var"
                and self.entry_env[name].term.value in self.ref_parameters
                and name in environment
                and environment[name].term != entry.term and self.whnf(entry.type) == span_u8)
        }
        if not changed_owners:
            return
        # An [authority-free record](elaborate_borrows.py#_type_crosses_modes)
        # cannot return a live view. Avoid expanding every branch of the
        # computation that built it, especially after writing a parser stack.
        if (use == "return" and self.current_return_type is not None
                and self.current_return_type.kind == "const"
                and self.current_return_type.value in self.records_by_type
                and self._type_crosses_modes(self.current_return_type, runtime_represented=True)
                and self.infer(value) == self.current_return_type):
            return
        skip_ids: set[int] = set()
        val_w = self.whnf(value)
        for vname, updates in self.slice_view_own_updates.items():
            if vname in environment and self.whnf(environment[vname].term) == val_w:
                skip_ids.update(updates)
        # A scalar computed from an earlier read is a value snapshot.
        pending: list[tuple[_Term, tuple[_Term, ...], bool]] = [(value, (), False)]
        saved_facts = len(self.active_facts)
        try:
            while pending:
                self.tick()
                payload, guards, readonly = pending.pop()
                self.active_facts[saved_facts:] = guards
                term = self.whnf(payload)
                head, args = self.spine(term)
                self._check_projected_span(term, changed_owners, environment, site, use)
                if head == _constant("Span_ReadOnly") and len(args) == 2:
                    children = (args[1],)
                    readonly = True
                elif head == _constant("Span_Slice") and len(args) == 4:
                    self._check_slice_use(
                        args[1], args[2], args[3], changed_owners, environment, site, use=use, skip_ids=frozenset(skip_ids),
                    )
                    continue
                elif head in {_constant("Span_Write"), _constant("Span_Fill"), _constant("Span_CopyPrefix"), _constant("Span_Restore")} and len(args) >= 2:
                    children = (args[1],)
                elif term.kind == "if":
                    _, condition, then_branch, else_branch = term.args
                    negative = self._negate_bool_term(condition)
                    for guard, opposite, branch in (
                        (condition, negative, then_branch),
                        (negative, condition, else_branch),
                    ):
                        if not self._prove_bool_precondition(opposite, environment):
                            pending.append((branch, (*guards, guard), readonly))
                    continue
                elif use == "read":
                    if readonly:
                        start = _int_term(_INT_SPECS["usize"], 0)
                        length = _apps(_constant("Span_Length"), _U8, term)
                        self._check_slice_use(
                            term, start, length, changed_owners, environment, site, use=use, skip_ids=frozenset(skip_ids),
                        )
                    continue
                elif term.kind in {"pair", "existT", "inl", "inr"}:
                    children = term.args[2:]
                elif (fields := self.returned_span_fields.get(str(head.value))) is not None:
                    # Returning the entire record also forwards every live shared field.
                    children = tuple(_app(_constant(field), term) for field in fields)
                elif record := self.records_by_ctor.get(str(head.value)):
                    children = args[len(record.generic_vars):]
                elif union_ctor := self.unions_by_ctor.get(str(head.value)):
                    union, _ = union_ctor
                    children = args[len(union.generic_vars):]
                else:
                    continue
                pending.extend((child, guards, readonly) for child in children)
        finally:
            del self.active_facts[saved_facts:]

    def _check_slice_use(
        self: _Elaborator, base: _Term, start: _Term, length: _Term, changed_owners: dict[_Term, tuple[str, _Term]],
        environment: dict[str, _Binding], site: Node, *, use: Literal["read", "return"],
        skip_ids: frozenset[int] = frozenset(),
    ) -> None:
        base = self.whnf(base)
        backing: set[_Term] = set()
        decisions: dict[int, _Term] = {}
        pending = [base]
        while pending:
            root = self._root_span(pending.pop())
            if root.kind == "if" and id(root) not in decisions:
                decisions[id(root)] = root
                pending.extend(root.args[2:])
            elif root in changed_owners:
                backing.add(root)
        for root, (name, current) in changed_owners.items():
            if root in backing:
                self._check_slice_history(
                    base, start, length, name, current, environment, site, use=use, skip_ids=skip_ids,
                )

    def _check_slice_history(
        self: _Elaborator, base: _Term, start: _Term, length: _Term, name: str, current: _Term,
        environment: dict[str, _Binding], site: Node, *, use: Literal["read", "return"],
        skip_ids: frozenset[int] = frozenset(),
    ) -> None:
        while base != current:
            step = self._unwrap_span_step(base)
            if step is None:
                break
            base, off_t, _, _ = step
            if off_t is not None:
                start = self._add_usize_offset(off_t, start)
        if not self._span_history_preserves_extent(base, current, start, length, environment, skip_ids=skip_ids):
            goal = "returned slice" if use == "return" else "Span view read"
            raise self.fail("type", f"cannot prove {goal} is disjoint from an update to '{name}'", site)

    def _span_history_preserves_extent(
        self: _Elaborator, base: _Term, current: _Term, start: _Term, length: _Term,
        environment: dict[str, _Binding], *, skip_ids: frozenset[int] = frozenset(),
    ) -> bool:
        one = _int_term(_INT_SPECS["usize"], 1)
        pending: list[tuple[_Term, tuple[_Term, ...]]] = [(current, ())]
        saved_facts = len(self.active_facts)
        try:
            while pending:
                self.tick()
                current, guards = pending.pop()
                self.active_facts[saved_facts:] = guards
                while current != base:
                    self.tick()
                    if current.kind == "if":
                        _, condition, then_branch, else_branch = current.args
                        negative = self._negate_bool_term(condition)
                        for guard, opposite, branch in (
                            (condition, negative, then_branch),
                            (negative, condition, else_branch),
                        ):
                            if not self._prove_bool_precondition(opposite, environment):
                                pending.append((self.whnf(branch), (*guards, guard)))
                        break
                    update, operands = self.spine(current)
                    if id(current) in skip_ids and len(operands) >= 2:
                        current = self.whnf(operands[1])
                        continue
                    if update == _constant("Span_Write") and len(operands) == 4:
                        index = operands[2]
                        if self.whnf(length) == one:
                            separate = _apps(_constant("int_ne_usize"), index, start)
                        else:
                            zero = _int_term(_INT_SPECS["usize"], 0)
                            empty_slice = _apps(_constant("int_eq_usize"), length, zero)
                            end = self._add_usize_offset(start, length)
                            before = _apps(_constant("int_lt_usize"), index, start)
                            after = _apps(_constant("int_le_usize"), end, index)
                            separate = _apps(_constant("||"), empty_slice, _apps(_constant("||"), before, after))
                        idx_facts: list[_Term] = []
                        idx_head, idx_args = self.spine(self.whnf(index))
                        if idx_head == _constant("int_add_usize") and len(idx_args) == 2:
                            b_off, k_off = idx_args
                            idx_facts.append(_apps(_constant("int_le_usize"), b_off, index))
                            cand_queue = [*self.active_facts, *self._fact_bool_terms((), environment)]
                            while cand_queue:
                                f_w = self.whnf(cand_queue.pop())
                                f_h, f_a = self.spine(f_w)
                                if f_h in {_constant("||"), _constant("&&")} and len(f_a) == 2:
                                    cand_queue.extend(f_a)
                                    continue
                                parsed = self._parse_cmp_fact(f_w)
                                if parsed is None:
                                    continue
                                for side in (parsed[2], parsed[3]):
                                    sh, sa = self.spine(self.whnf(side))
                                    if (
                                        sh == _constant("int_add_usize")
                                        and len(sa) == 2
                                        and self._same_cond_term(sa[0], b_off)
                                        and self._prove_bool_precondition(
                                            _apps(_constant("int_lt_usize"), k_off, sa[1]), environment
                                        )
                                    ):
                                        idx_facts.append(_apps(_constant("int_lt_usize"), index, side))
                        saved_idx_len = len(self.active_facts)
                        self.active_facts.extend(idx_facts)
                        try:
                            ok = self._prove_with_disjunctions(separate, environment)
                        finally:
                            del self.active_facts[saved_idx_len:]
                        if ok:
                            current = self.whnf(operands[1])
                            continue
                    if update == _constant("Span_Fill") and len(operands) == 5:
                        _, parent, offset, count, _ = operands
                        if self._prove_extents_disjoint(offset, count, start, length, environment):
                            current = self.whnf(parent)
                            continue
                    if update == _constant("Span_Restore") and len(operands) == 3:
                        _, parent, view = operands
                        ext = self._span_extent_in_owner(view, self._root_span(parent))
                        if ext is not None and self._prove_extents_disjoint(
                            ext[0], ext[1], start, length, environment
                        ):
                            current = self.whnf(parent)
                            continue
                    return False
            return True
        finally:
            del self.active_facts[saved_facts:]

    def _indexed_history_preserves_step(
        self: _Elaborator,
        update_term: _Term,
        expected_parent_at: _Term,
        indices: tuple[tuple[_Term, _Term], ...],
        field_path: tuple[str, ...],
        environment: dict[str, _Binding],
    ) -> bool:
        """Check whether an update term preserves the element at `indices` / `field_path`."""
        cur_u = self.whnf(update_term)
        if not indices:
            return False
        head_0, args_0 = self.spine(cur_u)
        level_idx, level_type = indices[0]
        rest_indices = indices[1:]
        w_idx: _Term | None = None
        w_val: _Term | None = None
        if (
            (head_0 == _constant("Vec_Update") and len(args_0) == 5 and level_type == _NAT)
            or (
                (
                    (head_0 == _constant("Seq_Update") and level_type == _NAT)
                    or (head_0 == _constant("Span_Write") and level_type == _USIZE)
                )
                and len(args_0) == 4
            )
        ):
            w_idx, w_val = args_0[2], args_0[3]
        elif head_0 == _constant("Slots_Write") and len(args_0) == 5 and level_type == _USIZE:
            w_idx, w_val = args_0[3], args_0[4]
        if w_idx is None or w_val is None:
            return False
        ne = _constant("ne_nat") if level_type == _NAT else _constant("int_ne_usize")
        neq_cur = _apps(ne, w_idx, level_idx)
        if self._prove_with_disjunctions(neq_cur, environment):
            return True
        if rest_indices:
            saved = len(self.active_facts)
            # Check disjunctively: either outer index differs or inner update preserves rest.
            disj_terms: list[_Term] = [neq_cur]
            sub_u = self.whnf(w_val)
            expected_sub = self.whnf(expected_parent_at)
            ok_chain = True
            for r_idx, r_ty in rest_indices:
                sh, sa = self.spine(sub_u)
                s_w_idx: _Term | None = None
                s_w_val: _Term | None = None
                s_recv: _Term | None = None
                next_expected: _Term | None = None
                if sh == _constant("Vec_Update") and len(sa) == 5 and r_ty == _NAT:
                    s_w_idx, s_w_val, s_recv = sa[2], sa[3], sa[4]
                    next_expected = _apps(
                        _constant("Vec_At_Nat"),
                        sa[0],
                        sa[1],
                        self._default_term_for_type(sa[0]),
                        s_w_idx,
                        s_recv,
                    )
                elif sh == _constant("Seq_Update") and len(sa) == 4 and r_ty == _NAT:
                    s_w_idx, s_w_val, s_recv = sa[2], sa[3], sa[1]
                    next_expected = _apps(
                        _constant("Seq_At"),
                        sa[0],
                        self._sequence_lookup_default(sa[0], s_recv),
                        s_recv,
                        s_w_idx,
                    )
                elif sh == _constant("Span_Write") and len(sa) == 4 and r_ty == _USIZE:
                    s_w_idx, s_w_val, s_recv = sa[2], sa[3], sa[1]
                    next_expected = _apps(_constant("Span_Read"), sa[0], s_recv, s_w_idx)
                elif sh == _constant("Slots_Write") and len(sa) == 5 and r_ty == _USIZE:
                    s_w_idx, s_w_val, s_recv = sa[3], sa[4], sa[2]
                    sd = self._sequence_lookup_default(
                        sa[0], _apps(_constant("Slots_Model"), sa[0], sa[1], s_recv)
                    )
                    next_expected = _apps(_constant("Slots_Read"), sa[0], sa[1], sd, s_recv, s_w_idx)
                if (
                    s_w_idx is None
                    or s_w_val is None
                    or s_recv is None
                    or next_expected is None
                    or self.whnf(s_recv) != expected_sub
                ):
                    ok_chain = False
                    break
                s_ne = _constant("ne_nat") if r_ty == _NAT else _constant("int_ne_usize")
                disj_terms.append(_apps(s_ne, s_w_idx, r_idx))
                sub_u = self.whnf(s_w_val)
                expected_sub = self.whnf(next_expected)
            if ok_chain:
                combined = disj_terms[0]
                for dt in disj_terms[1:]:
                    combined = _apps(_constant("||"), combined, dt)
                if self._prove_with_disjunctions(combined, environment):
                    del self.active_facts[saved:]
                    return True
            del self.active_facts[saved:]
        if field_path:
            wh_val = self.whnf(w_val)
            vh, va = self.spine(wh_val)
            if vh.kind == "const" and isinstance(vh.value, str) and vh.value in self.records_by_ctor:
                rinfo = self.records_by_ctor[vh.value]
                f_idx = next(
                    (k for k, rf in enumerate(rinfo.fields) if rf.name == field_path[0]),
                    None,
                )
                if f_idx is not None:
                    arg_idx = len(rinfo.generic_vars) + f_idx
                    if arg_idx < len(va):
                        rf = rinfo.fields[f_idx]
                        f_val = va[arg_idx]
                        fh, fa = self.spine(f_val)
                        if (
                            fh == _constant(rf.proj_const)
                            and fa
                            and self.whnf(fa[-1]) == self.whnf(expected_parent_at)
                        ):
                            return True
        return False

    def _indexed_history_preserves_index(
        self: _Elaborator, base: _Term, current: _Term, index: _Term, index_type: _Term,
        environment: dict[str, _Binding],
        *,
        field_path: tuple[str, ...] = (),
        nested_indices: tuple[
            tuple[Literal["vec", "seq", "span", "slots"], _Term, _Term, tuple[_Term, ...], _Term],
            ...,
        ] = (),
    ) -> bool:
        zero = _int_term(_INT_SPECS["usize"], 0)
        one = _int_term(_INT_SPECS["usize"], 1)
        pending: list[tuple[_Term, _Term, tuple[_Term, ...]]] = [(self.whnf(current), self.whnf(base), ())]
        saved_facts = len(self.active_facts)
        try:
            while pending:
                self.tick()
                cur, base_term, guards = pending.pop()
                self.active_facts[saved_facts:] = guards
                while cur != base_term:
                    self.tick()
                    if cur.kind == "if" and base_term.kind == "if" and cur.args[1] == base_term.args[1]:
                        condition = cur.args[1]
                        negative = self._negate_bool_term(condition)
                        for guard, opposite, cur_b, base_b in (
                            (condition, negative, cur.args[2], base_term.args[2]),
                            (negative, condition, cur.args[3], base_term.args[3]),
                        ):
                            if not self._prove_bool_precondition(opposite, environment):
                                pending.append((self.whnf(cur_b), self.whnf(base_b), (*guards, guard)))
                        break
                    if cur.kind == "if":
                        _, condition, then_branch, else_branch = cur.args
                        negative = self._negate_bool_term(condition)
                        for guard, opposite, branch in (
                            (condition, negative, then_branch),
                            (negative, condition, else_branch),
                        ):
                            if not self._prove_bool_precondition(opposite, environment):
                                pending.append((self.whnf(branch), base_term, (*guards, guard)))
                        break
                    update, operands = self.spine(cur)
                    if (
                        update == _constant("Vec_Update")
                        and len(operands) == 5
                        and index_type == _NAT
                    ):
                        if self._prove_with_disjunctions(_apps(_constant("ne_nat"), operands[2], index), environment):
                            cur = self.whnf(operands[4])
                            continue
                        if nested_indices or field_path:
                            elem_t, len_t = operands[0], operands[1]
                            d_val = self._default_term_for_type(elem_t)
                            parent_at = _apps(_constant("Vec_At_Nat"), elem_t, len_t, d_val, operands[2], operands[4])
                            all_indices = ((index, index_type), *((ni[1], ni[2]) for ni in nested_indices))
                            if self._indexed_history_preserves_step(
                                cur, parent_at, all_indices, field_path, environment
                            ):
                                cur = self.whnf(operands[4])
                                continue
                    if (
                        update == _constant("Seq_Update")
                        and len(operands) == 4
                        and index_type == _NAT
                    ):
                        if self._prove_with_disjunctions(_apps(_constant("ne_nat"), operands[2], index), environment):
                            cur = self.whnf(operands[1])
                            continue
                        if nested_indices or field_path:
                            elem_t = operands[0]
                            d_val = self._sequence_lookup_default(elem_t, operands[1])
                            parent_at = _apps(_constant("Seq_At"), elem_t, d_val, operands[1], operands[2])
                            all_indices = ((index, index_type), *((ni[1], ni[2]) for ni in nested_indices))
                            if self._indexed_history_preserves_step(
                                cur, parent_at, all_indices, field_path, environment
                            ):
                                cur = self.whnf(operands[1])
                                continue
                    if (
                        update == _constant("Span_Write")
                        and len(operands) == 4
                        and index_type == _USIZE
                        and self._prove_with_disjunctions(
                            _apps(_constant("int_ne_usize"), operands[2], index), environment
                        )
                    ):
                        cur = self.whnf(operands[1])
                        continue
                    if (
                        update == _constant("Slots_Write")
                        and len(operands) == 5
                        and index_type == _USIZE
                    ):
                        if self._prove_with_disjunctions(
                            _apps(_constant("int_ne_usize"), operands[3], index), environment
                        ):
                            cur = self.whnf(operands[2])
                            continue
                        if nested_indices or field_path:
                            elem_t, cap_t = operands[0], operands[1]
                            d_val = self._sequence_lookup_default(
                                elem_t, _apps(_constant("Slots_Model"), elem_t, cap_t, operands[2])
                            )
                            parent_at = _apps(_constant("Slots_Read"), elem_t, cap_t, d_val, operands[2], operands[3])
                            all_indices = ((index, index_type), *((ni[1], ni[2]) for ni in nested_indices))
                            if self._indexed_history_preserves_step(
                                cur, parent_at, all_indices, field_path, environment
                            ):
                                cur = self.whnf(operands[2])
                                continue
                    if update == _constant("Span_Fill") and len(operands) == 5 and index_type == _USIZE:
                        _, parent, offset, count, _ = operands
                        empty = _apps(_constant("int_eq_usize"), count, zero)
                        before = _apps(_constant("int_le_usize"), self._add_usize_offset(offset, count), index)
                        after = _apps(_constant("int_le_usize"), self._add_usize_offset(index, one), offset)
                        if any(self._prove_with_disjunctions(fact, environment) for fact in (empty, before, after)):
                            cur = self.whnf(parent)
                            continue
                    return False
            return True
        finally:
            del self.active_facts[saved_facts:]

    def _indexed_positions_disjoint(
        self: _Elaborator, info: _IndexedLocalBorrow, positions: tuple[tuple[_Term, _Term], ...],
        environment: dict[str, _Binding],
    ) -> bool:
        borrowed = ((info.index_term, info.index_type), *((idx, ty) for _, idx, ty, _, _ in info.nested_indices))
        goal = None
        for (first, ty), (second, other_ty) in zip(borrowed, positions, strict=False):
            if ty == other_ty:
                distinct = _apps(_constant("ne_nat" if ty == _NAT else "int_ne_usize"), first, second)
                goal = distinct if goal is None else _apps(_constant("||"), goal, distinct)
        return goal is not None and self._prove_with_disjunctions(goal, environment)

    def _record_indexed_read(
        self: _Elaborator, node: Node, index: _Binding, environment: dict[str, _Binding],
    ) -> None:
        # Check with the terms and facts at the access. The CFG determines which grants are live.
        self.indexed_read_positions[runtime_site(node)] = index
        positions = [(index.term, index.type)]
        root = self._unwrap_group(self.node(node["value"]))
        while root["kind"] == "index":
            outer = self.indexed_read_positions[runtime_site(root)]
            positions.append((outer.term, outer.type))
            root = self._unwrap_group(self.node(root["value"]))
        if root["kind"] != "name":
            return
        owner = self.name(root["name"])
        ordered = tuple(reversed(positions))
        for info in self.indexed_local_borrows.values():
            if info.mode != "ref" or info.owner != owner:
                continue
            key = (runtime_site(node), runtime_site(info.site))
            proved = self._indexed_positions_disjoint(info, ordered, environment)
            if key in self.indexed_read_checks:
                proved = proved and self.indexed_read_checks[key][0]
            fields = info.field_path if len(positions) == 1 + len(info.nested_indices) else ()
            self.indexed_read_checks[key] = proved, fields

    def _check_indexed_local_borrow_access(
        self: _Elaborator, bname: str, environment: dict[str, _Binding], site: Node | None,
    ) -> None:
        info = self.indexed_local_borrows[bname]
        if info.owner not in environment:
            raise self.fail("name", f"unknown identifier '{info.owner}'", site or info.site)
        owner_term = self.whnf(environment[info.owner].term)
        if not self._indexed_history_preserves_index(
            info.owner_term,
            owner_term,
            info.index_term,
            info.index_type,
            environment,
            field_path=info.field_path,
            nested_indices=info.nested_indices,
        ):
            raise self.fail(
                "type",
                f"cannot prove indexed borrow '{bname}' remains valid after update to owner '{info.owner}'",
                site or info.site,
            )
        saved_facts = len(self.active_facts)
        try:
            for peer in self.indexed_borrow_peers:
                if peer.birth_id <= info.birth_id or peer.owner != info.owner:
                    continue
                if info.mode != "ref" and peer.mode != "ref":
                    continue
                del self.active_facts[saved_facts:]
                if any(
                    self._prove_bool_precondition(self._negate_bool_term(guard), environment)
                    for guard in peer.guards
                ):
                    continue
                self.active_facts.extend(peer.guards)
                if not self._places_overlap(info.field_path, peer.field_path):
                    continue
                positions = ((peer.index_term, peer.index_type), *((idx, ty) for _, idx, ty, _, _ in peer.nested_indices))
                if self._indexed_positions_disjoint(info, positions, environment):
                    continue
                raise self.fail(
                    "type",
                    f"cannot prove indexed borrow '{bname}' is disjoint from overlapping borrow of '{info.owner}'",
                    site or info.site,
                )
        finally:
            del self.active_facts[saved_facts:]

    def _check_indexed_argument_overlap(
        self: _Elaborator, args: list[Node], positions: dict[int, _Term], shared_positions: dict[int, _Term],
        environment: dict[str, _Binding],
    ) -> None:
        eff_positions = dict(positions)
        eff_shared = dict(shared_positions)
        exclusive_whole_indices: set[int] = set()
        for idx, arg in enumerate(args):
            arg_val = self._unwrap_group(self.node(arg["value"]))
            arg_mod = (
                cast("str", cast("Node", arg_val["operator"]).get("text"))
                if arg_val["kind"] == "unary" and isinstance(arg_val.get("operator"), dict)
                else None
            )
            target = self._unwrap_group(self.node(arg_val["value"])) if arg_mod in {"in", "ref", "out", "move"} else arg_val
            if idx not in eff_positions and idx not in eff_shared and target["kind"] == "name":
                tname = self.name(target["name"])
                if tname in self.indexed_local_borrows:
                    info = self.indexed_local_borrows[tname]
                    if arg_mod == "ref":
                        eff_positions[idx] = info.index_term
                    else:
                        eff_shared[idx] = info.index_term
                elif arg_mod in {"ref", "out", "move"}:
                    exclusive_whole_indices.add(idx)
        if not eff_positions and not eff_shared:
            return
        places: list[tuple[str | None, set[str], set[_Term], bool]] = []
        for arg in args:
            place = self._unwrap_group(self.node(arg["value"]))
            if place["kind"] == "unary":
                place = self._unwrap_group(self.node(place["value"]))
            while place["kind"] in {"index", "member"}:
                place = self._unwrap_group(self.node(place["value"]))
            raw_name = self.name(place["name"]) if place["kind"] == "name" else None
            if raw_name in self.indexed_local_borrows:
                name: str | None = self.indexed_local_borrows[raw_name].owner
            else:
                name = raw_name
            root = self.local_borrows[name][1] if name in self.local_borrows else name
            collection = environment.get(name) if name is not None else None
            ancestry: set[str] = set()
            parent = root
            while parent is not None and parent not in ancestry:
                ancestry.add(parent)
                parent = self.slice_views.get(parent)
            backing: set[_Term] = set()
            is_view = root in self.slice_views
            if collection is not None and self.spine(self.whnf(collection.type))[0] == _constant("Span"):
                pending = [collection.term]
                while pending:
                    span = self.whnf(pending.pop())
                    is_view = is_view or self.spine(span)[0] in {_constant("Span_Slice"), _constant("Span_ReadOnly")}
                    base = self._root_span(span)
                    if base in backing:
                        continue
                    backing.add(base)
                    # A conditional owner update can retain the view's old backing.
                    if base.kind == "if":
                        pending.extend(base.args[2:])
            places.append((name, ancestry, backing, is_view))
        for i, pos in eff_positions.items():
            name, ancestry, backing, is_view = places[i]
            for j, (other_name, other_ancestry, other_backing, other_is_view) in enumerate(places):
                if i == j or (not (ancestry & other_ancestry) and not (backing & other_backing)):
                    continue
                other = eff_positions.get(j, eff_shared.get(j))
                if (other is not None and name != other_name and j in eff_shared and not is_view
                        and name is not None and ancestry == {name}
                        and other_name is not None and other_is_view and not self.last_call_updates):
                    if self._span_indexed_arguments_disjoint(
                        environment[name].term, pos, environment[other_name].term, other, environment,
                    ):
                        continue
                elif (
                    other is not None
                    and not self.last_call_updates
                    and name != other_name
                    and name is not None
                    and other_name is not None
                    and (is_view or (other_is_view and j not in eff_shared))
                ):
                    owner_name = self._root_slice_owner(name)
                    if owner_name == self._root_slice_owner(other_name) and owner_name in environment:
                        owner_term = environment[owner_name].term
                        p_i = pos if name == owner_name else self._span_index_in_owner(
                            environment[name].term,
                            owner_term,
                            pos,
                            environment,
                            skip_ids=frozenset(self.slice_view_own_updates.get(name, ())),
                        )
                        p_j = other if other_name == owner_name else self._span_index_in_owner(
                            environment[other_name].term,
                            owner_term,
                            other,
                            environment,
                            skip_ids=frozenset(self.slice_view_own_updates.get(other_name, ())),
                        )
                        if (
                            p_i is not None
                            and p_j is not None
                            and self._prove_with_disjunctions(_apps(_constant("int_ne_usize"), p_i, p_j), environment)
                        ):
                            continue
                elif other is not None and name == other_name:
                    index_type = self.whnf(self.infer(pos))
                    ne = _constant("ne_nat") if index_type == _NAT else _constant("int_ne_usize")
                    if self.whnf(self.infer(other)) == index_type and self._prove_with_disjunctions(
                        _apps(ne, pos, other), environment
                    ):
                        continue
                root = self.local_borrows[name][1] if name in self.local_borrows else name
                owner = self.slice_views.get(root, root) if root is not None else root
                raise self.fail("type", f"cannot prove indexed loan of '{owner}' is disjoint from argument {j + 1}", args[i])
        for i in eff_shared:
            arg_val = self._unwrap_group(self.node(args[i]["value"]))
            target = self._unwrap_group(self.node(arg_val["value"])) if arg_val["kind"] == "unary" else arg_val
            if target["kind"] != "name" or self.name(target["name"]) not in self.indexed_local_borrows:
                continue
            name, ancestry, backing, _ = places[i]
            for j in exclusive_whole_indices:
                if i == j:
                    continue
                _, other_ancestry, other_backing, _ = places[j]
                if (ancestry & other_ancestry) or (backing & other_backing):
                    raise self.fail("type", f"cannot prove indexed loan of '{name}' is disjoint from argument {j + 1}", args[i])

    def _check_indexed_call_loans(
        self: _Elaborator, args: list[Node], positions: dict[int, _Term], shared_positions: dict[int, _Term],
        environment: dict[str, _Binding],
    ) -> None:
        self._check_indexed_argument_overlap(args, positions, shared_positions, environment)
        for i in shared_positions:
            argument = self._unwrap_group(self.node(args[i]["value"]))
            target = self._unwrap_group(self.node(argument["value"]))
            receiver = self._unwrap_group(self.node(target["value"]))
            binding = environment.get(self.name(receiver["name"]))
            if binding is not None and self.whnf(binding.type) == _app(_constant("Span"), _U8):
                self._check_span_view_use(binding.term, environment, target, use="read")

    def _nat_or_usize_index(
        self: _Elaborator, idx_node: Node, environment: dict[str, _Binding], container_name: str
    ) -> _Term:
        if self._is_unsuffixed_int_expr(idx_node):
            return self.check(idx_node, _NAT, environment)
        idx_b = self.expression(idx_node, environment)
        idx_w = self.whnf(idx_b.type)
        if idx_w == _NAT:
            return idx_b.term
        if idx_w == _USIZE:
            return _app(_constant("int_to_nat_usize"), idx_b.term)
        raise self.fail("type", f"{container_name} index must have type Nat or usize", idx_node)
