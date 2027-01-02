# SPDX-License-Identifier: Apache-2.0
"""Check assignments and thread operand writes through the caller's environment."""

from collections.abc import Callable, Generator
from contextlib import contextmanager
from dataclasses import replace
from typing import TYPE_CHECKING, Literal, cast

from toolchain import elaborate_refinements
from toolchain.elaborate_protocol import _ASSIGN_OPERATORS
from toolchain.elaborate_types import (
    _BOOL,
    _U8,
    _USIZE,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _RecordInfo,
    _Term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _WritesMixin:
    def _check_record_invariants(
        self: _Elaborator,
        record_info: _RecordInfo,
        type_args: list[_Term],
        rec_term: _Term,
        environment: dict[str, _Binding],
        site: Node | None,
        *,
        only_clauses: set[str] | None = None,
        exclude_clauses: set[str] | None = None,
    ) -> None:
        if not record_info.invariants:
            return
        for inv in record_info.invariants:
            if only_clauses is not None and inv.name not in only_clauses:
                continue
            if exclude_clauses is not None and inv.name in exclude_clauses:
                continue
            inst_term = self._instantiate_record_type(record_info, type_args, inv.term)
            inst_term = self.substitute(inst_term, cast("int", inv.self_var.value), rec_term)
            inst_type = self._instantiate_record_type(record_info, type_args, inv.type)
            inst_type = self.substitute(inst_type, cast("int", inv.self_var.value), rec_term)
            clause_label = "" if inv.name.startswith("__anon_") else f" '{inv.name}'"
            if self.whnf(inst_type) == _BOOL:
                if not self._prove_bool_precondition(inst_term, environment):
                    raise self.fail(
                        "type",
                        f"record '{record_info.name}' invariant{clause_label} could not be established",
                        site if site is not None else self.site,
                    )
            else:
                self._prove_proposition(
                    inst_term,
                    environment,
                    (),
                    site if site is not None else cast("Node", self.site),
                )

    def _restore_slice_view_to_parent(
        self: _Elaborator,
        view_name: str,
        new_view_term: _Term,
        updated: dict[str, _Binding],
        *,
        span_write_idx: _Term | None = None,
        span_write_val: _Term | None = None,
    ) -> None:
        if view_name not in self.slice_views:
            return
        parent_name = self.slice_views[view_name]
        if parent_name not in updated:
            return
        p_b = updated[parent_name]
        if span_write_idx is not None and span_write_val is not None:
            offset = self._span_slice_offset(new_view_term)
            if offset is None:
                offset = _apps(
                    _constant("int_sub_usize"),
                    _apps(_constant("Span_Base"), _U8, new_view_term),
                    _apps(_constant("Span_Base"), _U8, p_b.term),
                )
            span_write_idx = self._add_usize_offset(offset, span_write_idx)
            new_parent_term = _apps(_constant("Span_Write"), _U8, p_b.term, span_write_idx, span_write_val)
        else:
            new_parent_term = _apps(_constant("Span_Restore"), _U8, p_b.term, new_view_term)
        updated[parent_name] = _Binding(new_parent_term, p_b.type)
        self.slice_view_own_updates.setdefault(view_name, set()).add(id(new_parent_term))
        if parent_name in self.slice_views:
            self._restore_slice_view_to_parent(
                parent_name,
                new_parent_term,
                updated,
                span_write_idx=span_write_idx,
                span_write_val=span_write_val,
            )

    def _check_slots_write(
        self: _Elaborator,
        slots: _Term,
        elem_t: _Term,
        cap_t: _Term,
        idx_t: _Term,
        updated: dict[str, _Binding],
        site: Node,
    ) -> None:
        can_w = _apps(_constant("Slots_CanWrite"), elem_t, cap_t, slots)
        if not self._prove_bool_precondition(can_w, updated):
            raise self.fail(
                "type",
                "cannot prove Slots has valid tag and write permission (Slots.CanWrite)",
                site,
            )
        live_t = _apps(_constant("Slots_LiveCount"), elem_t, cap_t, slots)
        lt_live = _apps(_constant("int_lt_usize"), idx_t, live_t)
        eq_live = _apps(_constant("int_eq_usize"), idx_t, live_t)
        cap_u = self._slots_cap_usize_term(cap_t)
        lt_cap = (
            _apps(_constant("int_lt_usize"), idx_t, cap_u)
            if self.whnf(cap_u).kind == "int"
            else _apps(_constant("<"), _app(_constant("int_to_nat_usize"), idx_t), cap_t)
        )
        if not (
            self._prove_bool_precondition(lt_live, updated)
            or (
                self._prove_bool_precondition(eq_live, updated)
                and self._prove_bool_precondition(lt_cap, updated)
            )
        ):
            raise self.fail(
                "type",
                "cannot prove Slots indexed write is in bounds (index < LiveCount or (index == LiveCount and index < capacity))",
                site,
            )

    def _build_collection_element_write(
        self: _Elaborator,
        col_b: _Binding,
        idx_node: Node,
        rhs_b_fn: Callable[[_Term], _Term],
        updated: dict[str, _Binding],
        site: Node,
    ) -> _Binding:
        cur_type = self.whnf(col_b.type)
        head, type_args = self.spine(cur_type)
        if head == _constant("Span") and len(type_args) == 1 and self.whnf(type_args[0]) == _U8:
            idx_t = self.check(idx_node, _USIZE, updated)
            self._check_span_can_write(col_b.term, updated, site)
            len_t = _apps(_constant("Span_Length"), _U8, col_b.term)
            in_bounds = _apps(_constant("int_lt_usize"), idx_t, len_t)
            if not self._prove_bool_precondition(in_bounds, updated):
                raise self.fail(
                    "type",
                    "cannot prove Span indexed write is in bounds (index < span.Length)",
                    site,
                )
            old_elem = _apps(_constant("Span_Read"), _U8, col_b.term, idx_t)
            rhs_t = rhs_b_fn(old_elem)
            return _Binding(_apps(_constant("Span_Write"), _U8, col_b.term, idx_t, rhs_t), col_b.type)
        if head == _constant("Slots") and len(type_args) == 2:
            elem_t, cap_t = type_args[0], type_args[1]
            idx_t = self._slots_usize_arg(idx_node, updated)
            self._check_slots_write(col_b.term, elem_t, cap_t, idx_t, updated, site)
            d_val = self._sequence_lookup_default(elem_t, _apps(_constant("Slots_Model"), elem_t, cap_t, col_b.term))
            old_elem = _apps(_constant("Slots_Read"), elem_t, cap_t, d_val, col_b.term, idx_t)
            rhs_t = rhs_b_fn(old_elem)
            return _Binding(_apps(_constant("Slots_Write"), elem_t, cap_t, col_b.term, idx_t, rhs_t), col_b.type)
        if head == _constant("Seq") and len(type_args) == 1:
            elem_t = type_args[0]
            cnt_t = _apps(_constant("Seq_Count"), elem_t, col_b.term)
            idx_nat = self._nat_or_usize_index(idx_node, updated, "Seq")
            in_bounds = _apps(_constant("<"), idx_nat, cnt_t)
            if not self._prove_bool_precondition(in_bounds, updated):
                raise self.fail(
                    "type",
                    "cannot prove Seq indexed write is in bounds (index < seq.Count)",
                    site,
                )
            d_val = self._sequence_lookup_default(elem_t, col_b.term)
            old_elem = _apps(_constant("Seq_At"), elem_t, d_val, col_b.term, idx_nat)
            rhs_t = rhs_b_fn(old_elem)
            return _Binding(_apps(_constant("Seq_Update"), elem_t, col_b.term, idx_nat, rhs_t), col_b.type)
        if head == _constant("Vec") and len(type_args) == 2:
            elem_t, len_t = type_args[0], type_args[1]
            idx_nat = self._nat_or_usize_index(idx_node, updated, "Vec")
            in_bounds = _apps(_constant("<"), idx_nat, len_t)
            if not self._prove_bool_precondition(in_bounds, updated):
                raise self.fail(
                    "type",
                    "cannot prove Vec indexed write is in bounds (index < n)",
                    site,
                )
            d_val = self._default_term_for_type(elem_t)
            old_elem = _apps(_constant("Vec_At_Nat"), elem_t, len_t, d_val, idx_nat, col_b.term)
            rhs_t = rhs_b_fn(old_elem)
            return _Binding(_apps(_constant("Vec_Update"), elem_t, len_t, idx_nat, rhs_t, col_b.term), col_b.type)
        raise self.fail(
            "type",
            "indexed assignment target must have type Span<byte>, Slots<T, capacity>, Seq<T> or Vec<T, n>",
            site,
        )

    def _elaborate_assignment(self: _Elaborator, statement: Node, extended: dict[str, _Binding]) -> dict[str, _Binding]:
        self.site = statement
        target = self._unwrap_group(self.node(statement["target"]))
        self._note_runtime_write(target)
        raw_op = statement["operator"]
        if (
            not isinstance(raw_op, dict)
            or not isinstance(raw_op.get("text"), str)
            or raw_op["text"] not in _ASSIGN_OPERATORS
        ):
            raise self.fail("protocol", "expected a supported assignment operator", statement)
        op = cast("str", raw_op["text"])
        val_node = self.node(statement["value"])
        rhs_expr: Node = val_node if op == "=" else {
            "kind": "binary",
            "span": statement["span"],
            "operator": {"text": op[:-1], "span": raw_op["span"]},
            "left": target,
            "right": val_node,
        }
        updated = dict(extended)
        if target["kind"] == "name":
            tname = self.name(target["name"])
            if tname not in updated:
                raise self.fail("name", f"unknown identifier '{tname}'", target)
            if op == "=" and self._is_reborrow_assignment(tname, val_node):
                if tname in self.frozen_collections:
                    raise self.fail("type", f"cannot mutate collection '{tname}' while iterating over it", statement)
                return self._elaborate_reborrow_assignment(tname, val_node, updated, statement)
            if tname in self.frozen_collections:
                raise self.fail("type", f"cannot mutate collection '{tname}' while iterating over it", statement)
            if tname in self.local_borrows and self.local_borrows[tname][0] not in {"ref", "shared_ref"}:
                raise self.fail(
                    "type",
                    f"cannot assign through shared 'in' borrow '{tname}' (write-through-shared)",
                    target,
                )
            if tname in self.indexed_local_borrows and self.indexed_local_borrows[tname].mode != "ref":
                raise self.fail(
                    "type",
                    f"cannot assign through shared 'in' borrow '{tname}' (write-through-shared)",
                    target,
                )
            if (
                tname not in self.mutable_locals
                and tname not in self.shared_ref_locals
                and tname not in self.prophecy_borrows
            ):
                raise self.fail(
                    "type",
                    f"cannot assign to immutable binding '{tname}'; declare it with 'var' or 'ref'",
                    target,
                )
            if tname in self.invalidated_prophecy_borrows:
                raise self.fail(
                    "type",
                    f"cannot use returned borrow '{tname}' after owner '{self.invalidated_prophecy_borrows[tname]}' was mutated (conflicting-access)",
                    target,
                )
            if tname not in self.prophecy_borrows:
                self._invalidate_prophecy_borrows_for_owner(tname)
            if tname in self.active_lambda_outer_mutables:
                raise self.fail("type", f"cannot mutate outer variable '{tname}' inside higher-ranked callback", statement)
            if tname in self.local_borrows:
                self._refresh_local_borrows(updated, target)
            elif tname in self.indexed_local_borrows:
                self._check_indexed_local_borrow_access(tname, updated, target)
            cur_b = updated[tname]
            if self._is_readonly_span(cur_b.term):
                raise self.fail("type", f"cannot mutate a read-only 'in' parameter '{tname}'", target)
            if op == "=":
                prev_assign_target = self._in_lifted_target_assignment
                self._in_lifted_target_assignment = tname
                try:
                    rhs_term = self.check(val_node, cur_b.type, updated)
                finally:
                    self._in_lifted_target_assignment = prev_assign_target
                self._consume_call_updates(updated, statement)
                self.uninitialized_out_params.discard(tname)
            else:
                if tname in self.uninitialized_out_params:
                    raise self.fail(
                        "type",
                        f"cannot apply compound assignment '{op}' to uninitialized 'out' parameter '{tname}'",
                        target,
                    )
                rhs_term = self.check(rhs_expr, cur_b.type, updated)
                self._consume_call_updates(updated, statement)
            if (rhs_hr := self._term_hr_region(rhs_term, updated)) is not None:
                cur_hr = self.local_value_regions.get(tname)
                if cur_hr is None or cur_hr[1] != rhs_hr:
                    raise self.fail(
                        "type",
                        f"cannot assign value from higher-ranked callback region to outer binding '{tname}'",
                        statement,
                    )
            if tname in self.prophecy_borrows:
                self._apply_prophecy_write(tname, _Binding(rhs_term, cur_b.type), updated, statement)
                return updated
            if self._write_through_borrow(tname, _Binding(rhs_term, cur_b.type), updated, statement):
                return updated
            rec_head, rec_targs = self.spine(self.whnf(cur_b.type))
            if (
                rec_head.kind == "const"
                and isinstance(rec_head.value, str)
                and rec_head.value in self.records_by_type
            ):
                rinfo = self.records_by_type[rec_head.value]
                lifted = self.lifted_invariants.get(tname, set())
                self._check_record_invariants(
                    rinfo, rec_targs, rhs_term, updated, statement, exclude_clauses=lifted
                )
            elif (
                rec_head.kind == "const"
                and isinstance(rec_head.value, str)
                and rec_head.value in self.unions_by_type
            ):
                uinfo = self.unions_by_type[rec_head.value]
                self._check_union_tag_preserved(tname, cur_b.term, rhs_term, uinfo, updated)
            self._clear_partial_move_on_write(tname, ())
            updated[tname] = _Binding(rhs_term, cur_b.type).written(statement, "Assignment writes", updated[tname])
            if tname in self.shared_ref_locals:
                if not self._is_shape_stable_type(cur_b.type) and tname not in {
                    p.owner for p in self.proved_tag_preserved_places
                }:
                    raise self.fail(
                        "type",
                        f"unstable write through 'shared ref' binding '{tname}' requires a shape-stable or tag-preserved proof (unstable-shared-mut-write)",
                        statement,
                    )
                self._purge_overlapping_facts_on_shared_write(tname, (), None, updated)
                self._refresh_shared_mut_aliases(tname, updated, statement)
            else:
                self._refresh_local_borrows(updated, statement)
            return updated
        if target["kind"] == "member":
            recv_node = self._unwrap_group(self.node(target["value"]))
            fname = self.name(target["name"])
            index_chain: list[Node] | None = None
            if recv_node["kind"] == "index":
                index_chain = []
                while recv_node["kind"] == "index":
                    index_chain.append(recv_node)
                    recv_node = self._unwrap_group(self.node(recv_node["value"]))
                index_chain.reverse()
            if recv_node["kind"] != "name":
                raise self.fail("type", "member assignment requires a named record variable target", target)
            rname = self.name(recv_node["name"])
            if rname not in updated:
                raise self.fail("name", f"unknown identifier '{rname}'", recv_node)
            if rname in self.frozen_collections:
                raise self.fail("type", f"cannot mutate collection '{rname}' while iterating over it", statement)
            if rname in self.uninitialized_out_params:
                raise self.fail(
                    "type",
                    f"cannot mutate field '{fname}' of uninitialized 'out' parameter '{rname}'; initialize the whole value first",
                    target,
                )
            # Only a direct field write can use the shared ref alias refresh below.
            writable_modes = ("ref", "shared_ref") if index_chain is None else ("ref",)
            if (
                rname in self.local_borrows and self.local_borrows[rname][0] not in writable_modes
            ) or (
                rname in self.indexed_local_borrows and self.indexed_local_borrows[rname].mode != "ref"
            ):
                raise self.fail(
                    "type",
                    f"cannot mutate field '{fname}' through shared 'in' borrow '{rname}' (write-through-shared)",
                    target,
                )
            if rname not in self.mutable_locals and not (index_chain is None and rname in self.shared_ref_locals):
                raise self.fail(
                    "type",
                    f"cannot mutate field '{fname}' of immutable record '{rname}'; declare it with 'var' or 'ref'",
                    target,
                )
            if rname in self.local_borrows:
                self._refresh_local_borrows(updated, target)
            elif rname in self.indexed_local_borrows:
                self._check_indexed_local_borrow_access(rname, updated, target)
            cur_b = updated[rname]
            if self._is_readonly_span(cur_b.term):
                raise self.fail("type", f"cannot mutate a read-only 'in' parameter '{rname}'", target)
            if index_chain is not None:
                rhs_b_val = self.expression(rhs_expr, updated)
                self._consume_call_updates(updated, statement)

                def apply_member_at_chain(col_b: _Binding, chain_idx: int) -> _Binding:
                    if chain_idx == len(index_chain):
                        rec_type_m = self.whnf(col_b.type)
                        m_head, m_targs = self.spine(rec_type_m)
                        if (
                            m_head.kind != "const"
                            or not isinstance(m_head.value, str)
                            or m_head.value not in self.records_by_type
                        ):
                            raise self.fail("type", f"member assignment target '{rname}' must be a record", target)
                        record_info_m = self.records_by_type[m_head.value]
                        f_index = next((idx for idx, rf in enumerate(record_info_m.fields) if rf.name == fname), None)
                        if f_index is None:
                            raise self.fail("name", f"record '{record_info_m.name}' has no mutable field '{fname}'", target)
                        final_fields_m: list[_Term] = []
                        for idx, rf in enumerate(record_info_m.fields):
                            ftype = self._instantiate_record_type(record_info_m, m_targs, rf.type)
                            for j in range(idx):
                                ftype = self.substitute(ftype, cast("int", record_info_m.fields[j].var.value), final_fields_m[j])
                            if idx == f_index:
                                self.unify(rhs_b_val.type, ftype)
                                final_fields_m.append(rhs_b_val.term)
                            else:
                                old_ftype = self._instantiate_record_field_type(record_info_m, m_targs, idx, col_b.term)
                                if not self._try_unify(old_ftype, ftype):
                                    raise self.fail(
                                        "type",
                                        f"field assignment changes an index that field '{rf.name}' depends on; use 'with' to update dependent fields together",
                                        statement,
                                    )
                                final_fields_m.append(_apps(_constant(rf.proj_const), *m_targs, col_b.term))
                        new_rec = _apps(_constant(record_info_m.ctor_const), *m_targs, *final_fields_m)
                        self._check_record_invariants(record_info_m, m_targs, new_rec, updated, statement)
                        return _Binding(new_rec, col_b.type)
                    idx_node_cur = self.node(index_chain[chain_idx]["index"])
                    cur_head, cur_targs = self.spine(self.whnf(col_b.type))
                    if (
                        (cur_head == _constant("Vec") and len(cur_targs) == 2)
                        or (cur_head == _constant("Seq") and len(cur_targs) == 1)
                        or (cur_head == _constant("Slots") and len(cur_targs) == 2)
                    ):
                        sub_ty = cur_targs[0]
                    else:
                        raise self.fail("type", "indexed record assignment requires Vec, Seq, or Slots", target)
                    return self._build_collection_element_write(
                        col_b,
                        idx_node_cur,
                        lambda old_elem: apply_member_at_chain(_Binding(old_elem, sub_ty), chain_idx + 1).term,
                        updated,
                        statement,
                    )

                new_col_m = apply_member_at_chain(cur_b, 0)
                if self._write_through_borrow(rname, new_col_m, updated, statement):
                    return updated
                updated[rname] = new_col_m
                self._refresh_local_borrows(updated, statement)
                return updated
            rec_type = self.whnf(cur_b.type)
            head, type_args = self.spine(rec_type)
            if head.kind != "const" or not isinstance(head.value, str) or head.value not in self.records_by_type:
                raise self.fail("type", f"member assignment target '{rname}' must be a record", target)
            record_info = self.records_by_type[head.value]
            field_index = next((idx for idx, rf in enumerate(record_info.fields) if rf.name == fname), None)
            if field_index is None:
                raise self.fail("name", f"record '{record_info.name}' has no mutable field '{fname}'", target)
            final_fields: list[_Term] = []
            for idx, rf in enumerate(record_info.fields):
                ftype = self._instantiate_record_type(record_info, type_args, rf.type)
                for j in range(idx):
                    ftype = self.substitute(ftype, cast("int", record_info.fields[j].var.value), final_fields[j])
                if idx == field_index:
                    final_fields.append(self.check(rhs_expr, ftype, updated))
                else:
                    old_ftype = self._instantiate_record_field_type(record_info, type_args, idx, cur_b.term)
                    if not self._try_unify(old_ftype, ftype):
                        raise self.fail(
                            "type",
                            f"field assignment changes an index that field '{rf.name}' depends on; use 'with' to update dependent fields together",
                            statement,
                        )
                    final_fields.append(_apps(_constant(rf.proj_const), *type_args, cur_b.term))
            self._consume_call_updates(updated, statement)
            new_rec_term = _apps(_constant(record_info.ctor_const), *type_args, *final_fields)
            self._check_field_write_invariants(rname, record_info, type_args, new_rec_term, updated, statement)
            if self._write_through_borrow(rname, _Binding(new_rec_term, cur_b.type), updated, statement):
                return updated
            self._clear_partial_move_on_write(rname, (fname,))
            self._invalidate_prophecy_borrows_for_owner(rname)
            updated[rname] = _Binding(new_rec_term, cur_b.type)
            if rname in self.shared_ref_locals:
                self._purge_overlapping_facts_on_shared_write(rname, (fname,), None, updated)
                self._refresh_shared_mut_aliases(rname, updated, statement)
            else:
                self._refresh_local_borrows(updated, statement)
            return updated
        if target["kind"] == "index":
            recv_node = self._unwrap_group(self.node(target["value"]))
            idx_node = self.node(target["index"])
            index_chain_i: list[Node] | None = None
            if recv_node["kind"] == "index":
                index_chain_i = [target]
                while recv_node["kind"] == "index":
                    index_chain_i.append(recv_node)
                    recv_node = self._unwrap_group(self.node(recv_node["value"]))
                index_chain_i.reverse()
            if recv_node["kind"] != "name":
                raise self.fail("type", "indexed assignment requires a named mutable variable target", target)
            rname = self.name(recv_node["name"])
            if rname not in updated:
                raise self.fail("name", f"unknown identifier '{rname}'", recv_node)
            if rname in self.frozen_collections:
                raise self.fail("type", f"cannot mutate collection '{rname}' while iterating over it", statement)
            if rname in self.uninitialized_out_params:
                raise self.fail(
                    "type",
                    f"cannot mutate indexed element of uninitialized 'out' parameter '{rname}'; initialize the whole value first",
                    target,
                )
            if rname in self.indexed_local_borrows:
                if self.indexed_local_borrows[rname].mode != "ref":
                    raise self.fail(
                        "type",
                        f"cannot mutate indexed element through shared 'in' borrow '{rname}' (write-through-shared)",
                        target,
                    )
                self._check_indexed_local_borrow_access(rname, updated, target)
            if rname not in self.mutable_locals:
                raise self.fail(
                    "type",
                    f"cannot mutate indexed element of immutable binding '{rname}'; declare it with 'var' or 'ref'",
                    target,
                )
            cur_b = updated[rname]
            if self._is_readonly_span(cur_b.term):
                raise self.fail("type", f"cannot mutate a read-only 'in' parameter '{rname}'", target)
            if index_chain_i is not None:
                rhs_b_i = self.expression(rhs_expr, updated)
                self._consume_call_updates(updated, statement)

                def apply_nested_write(col_b: _Binding, chain_idx: int) -> _Binding:
                    idx_cur = self.node(index_chain_i[chain_idx]["index"])
                    cur_h, cur_ta = self.spine(self.whnf(col_b.type))
                    if chain_idx == len(index_chain_i) - 1:
                        expected_elem = _U8 if cur_h == _constant("Span") else cur_ta[0]
                        self.unify(rhs_b_i.type, expected_elem)
                        return self._build_collection_element_write(
                            col_b, idx_cur, lambda _old: rhs_b_i.term, updated, statement
                        )
                    if cur_h not in {_constant("Vec"), _constant("Seq"), _constant("Slots")}:
                        raise self.fail(
                            "type",
                            "nested indexed assignment target must have outer type Vec, Seq, or Slots",
                            target,
                        )
                    sub_ty = cur_ta[0]
                    return self._build_collection_element_write(
                        col_b,
                        idx_cur,
                        lambda old_elem: apply_nested_write(_Binding(old_elem, sub_ty), chain_idx + 1).term,
                        updated,
                        statement,
                    )

                new_nested = apply_nested_write(cur_b, 0)
                if self._write_through_borrow(rname, new_nested, updated, statement):
                    return updated
                updated[rname] = new_nested
                return updated
            cur_type = self.whnf(cur_b.type)
            head, type_args = self.spine(cur_type)
            span_idx_t: _Term | None = None
            span_rhs_t: _Term | None = None
            if head == _constant("Span") and len(type_args) == 1 and self.whnf(type_args[0]) == _U8:
                if op == "=":
                    span_idx_t = self.check(idx_node, _USIZE, updated)
                    span_rhs_t = self.check(val_node, _U8, updated)
                else:
                    old, index = self._read_indexed_place(target, updated, check_view=True)
                    span_idx_t = index.term
                    if self.in_executable_function:
                        self._note_runtime_type(target, old.type)
                    right = _Binding(self.check(val_node, _U8, updated), _U8)
                    span_rhs_t = self._numeric_binary(rhs_expr, op[:-1], old, right, updated).term
                self._check_span_can_write(cur_b.term, updated, statement)
                len_t = _apps(_constant("Span_Length"), _U8, cur_b.term)
                in_bounds = _apps(_constant("int_lt_usize"), span_idx_t, len_t)
                if not self._prove_bool_precondition(in_bounds, updated):
                    error = self.fail(
                        "type",
                        "cannot prove Span indexed write is in bounds (index < span.Length)",
                        statement,
                    )
                    raise elaborate_refinements.span_index(self, error, statement, recv_node, idx_node,
                                                           cur_b.term, span_idx_t, updated)
                new_col_b = _Binding(
                    _apps(_constant("Span_Write"), _U8, cur_b.term, span_idx_t, span_rhs_t), cur_b.type,
                    write=cur_b.write,
                )
            elif head == _constant("Slots") and len(type_args) == 2:
                elem_t, cap_t = type_args[0], type_args[1]
                idx_t = self._slots_usize_arg(idx_node, updated)
                rhs_t = self.check(rhs_expr, elem_t, updated)
                self._check_slots_write(cur_b.term, elem_t, cap_t, idx_t, updated, statement)
                new_col_b = _Binding(
                    _apps(_constant("Slots_Write"), elem_t, cap_t, cur_b.term, idx_t, rhs_t), cur_b.type
                )
            elif head == _constant("Seq") and len(type_args) == 1:
                elem_t = type_args[0]
                cnt_t = _apps(_constant("Seq_Count"), elem_t, cur_b.term)
                idx_nat = self._nat_or_usize_index(idx_node, updated, "Seq")
                rhs_t = self.check(rhs_expr, elem_t, updated)
                in_bounds = _apps(_constant("<"), idx_nat, cnt_t)
                if not self._prove_bool_precondition(in_bounds, updated):
                    raise self.fail(
                        "type",
                        "cannot prove Seq indexed write is in bounds (index < seq.Count)",
                        statement,
                    )
                new_col_b = _Binding(
                    _apps(_constant("Seq_Update"), elem_t, cur_b.term, idx_nat, rhs_t), cur_b.type
                )
            elif head == _constant("Vec") and len(type_args) == 2:
                elem_t, len_t = type_args[0], type_args[1]
                idx_nat = self._nat_or_usize_index(idx_node, updated, "Vec")
                rhs_t = self.check(rhs_expr, elem_t, updated)
                in_bounds = _apps(_constant("<"), idx_nat, len_t)
                if not self._prove_bool_precondition(in_bounds, updated):
                    raise self.fail(
                        "type",
                        "cannot prove Vec indexed write is in bounds (index < n)",
                        statement,
                    )
                new_col_b = _Binding(
                    _apps(_constant("Vec_Update"), elem_t, len_t, idx_nat, rhs_t, cur_b.term), cur_b.type
                )
            else:
                raise self.fail(
                    "type",
                    "indexed assignment target must have type Span<byte>, Slots<T, capacity>, Seq<T> or Vec<T, n>",
                    target,
                )
            self._consume_call_updates(updated, statement)
            if self._write_through_borrow(rname, new_col_b, updated, statement):
                return updated
            updated[rname] = new_col_b
            if head == _constant("Span") and rname in self.slice_views:
                self._restore_slice_view_to_parent(
                    rname, new_col_b.term, updated, span_write_idx=span_idx_t, span_write_val=span_rhs_t
                )
            return updated
        raise self.fail("type", "assignment target must be a mutable local variable or record field", target)

    @staticmethod
    def _extract_ref_or_var_name(arg_node: Node) -> tuple[str | None, bool]:
        val = arg_node.get("value") if arg_node.get("kind") == "argument" else arg_node
        while isinstance(val, dict) and val.get("kind") == "group":
            val = val.get("value")
        if not isinstance(val, dict):
            return None, False
        if (
            val.get("kind") == "unary"
            and isinstance(val.get("operator"), dict)
            and cast("Node", val["operator"]).get("text") == "ref"
        ):
            inner = val.get("value")
            while isinstance(inner, dict) and inner.get("kind") == "group":
                inner = inner.get("value")
            if isinstance(inner, dict) and inner.get("kind") == "name" and isinstance(inner.get("name"), dict):
                return cast("str", cast("Node", inner["name"]).get("text")), True
            return None, True
        if val.get("kind") == "name" and isinstance(val.get("name"), dict):
            return cast("str", cast("Node", val["name"]).get("text")), False
        return None, False

    def _check_field_write_invariants(
        self: _Elaborator, name: str, record: _RecordInfo, args: list[_Term], term: _Term,
        updated: dict[str, _Binding], site: Node,
    ) -> None:
        # Whole-record aliases check the owner's unlifted clauses during writeback.
        if name in self.local_borrows and not self.local_borrows[name][2]:
            return
        self._check_record_invariants(
            record, args, term, updated, site, exclude_clauses=self.lifted_invariants.get(name, set())
        )

    def _write_through_borrow(
        self: _Elaborator,
        bname: str,
        new_binding: _Binding,
        updated: dict[str, _Binding],
        site_node: Node,
    ) -> bool:
        if bname in self.indexed_local_borrows:
            self._apply_indexed_borrow_write(bname, new_binding, updated, site_node)
            return True
        if bname not in self.local_borrows:
            return False
        bmode, owner_name, field_path = self.local_borrows[bname]
        if bmode not in {"ref", "shared_ref"}:
            raise self.fail(
                "type",
                f"cannot mutate through shared 'in' borrow '{bname}' (write-through-shared)",
                site_node,
            )
        if owner_name not in updated:
            raise self.fail("name", f"unknown identifier '{owner_name}'", site_node)
        if not field_path:
            rec_head, rec_targs = self.spine(self.whnf(new_binding.type))
            if (
                rec_head.kind == "const"
                and isinstance(rec_head.value, str)
                and rec_head.value in self.records_by_type
            ):
                rinfo = self.records_by_type[rec_head.value]
                lifted = self.lifted_invariants.get(owner_name, set()) | self.lifted_invariants.get(bname, set())
                self._check_record_invariants(
                    rinfo, rec_targs, new_binding.term, updated, site_node, exclude_clauses=lifted
                )
            if site_node["kind"] == "assignment" and new_binding.write is None:
                new_binding = new_binding.written(site_node, f"Assignment through '{bname}' writes", updated[owner_name])
            updated[owner_name] = new_binding
            if owner_name in self.slice_views:
                parent_name = self.slice_views[owner_name]
                if parent_name in updated:
                    p_b = updated[parent_name]
                    updated[parent_name] = _Binding(
                        _apps(_constant("Span_Restore"), _U8, p_b.term, new_binding.term), p_b.type
                    )
        else:
            owner_b = updated[owner_name]
            lifted = self.lifted_invariants.get(owner_name, set()) | self.lifted_invariants.get(bname, set())
            new_rec_term = self._update_record_field_path(
                owner_b.term,
                owner_b.type,
                field_path,
                new_binding.term,
                updated,
                site_node,
                exclude_clauses=lifted,
            )
            updated[owner_name] = _Binding(new_rec_term, owner_b.type)
        if owner_name in self.indexed_local_borrows:
            self._apply_indexed_borrow_write(owner_name, updated[owner_name], updated, site_node)
        self._clear_partial_move_on_write(owner_name, field_path)
        if bmode == "shared_ref" or owner_name in self.shared_ref_locals:
            written_ty = updated[owner_name].type if not field_path else new_binding.type
            if not self._is_shape_stable_type(written_ty) and owner_name not in {
                p.owner for p in self.proved_tag_preserved_places
            }:
                raise self.fail(
                    "type",
                    f"unstable write through 'shared ref' binding '{bname}' requires a shape-stable or tag-preserved proof (unstable-shared-mut-write)",
                    site_node,
                )
            self._purge_overlapping_facts_on_shared_write(owner_name, field_path, None, updated)
            self._refresh_shared_mut_aliases(owner_name, updated, site_node)
        else:
            self._refresh_local_borrows(updated, site_node)
        return True

    def _apply_indexed_borrow_write(
        self: _Elaborator,
        bname: str,
        new_binding: _Binding,
        updated: dict[str, _Binding],
        site_node: Node,
    ) -> None:
        info = self.indexed_local_borrows[bname]
        if info.mode != "ref":
            raise self.fail(
                "type",
                f"cannot mutate through shared 'in' borrow '{bname}' (write-through-shared)",
                site_node,
            )
        if info.owner not in updated:
            raise self.fail("name", f"unknown identifier '{info.owner}'", site_node)
        self._check_indexed_local_borrow_access(bname, updated, site_node)
        owner_b = updated[info.owner]

        def read_collection_at(
            ckind: Literal["vec", "seq", "span", "slots"],
            targs: tuple[_Term, ...],
            col_term: _Term,
            idx_t: _Term,
        ) -> _Term:
            if ckind == "vec":
                d_val = self._default_term_for_type(targs[0])
                return _apps(_constant("Vec_At_Nat"), targs[0], targs[1], d_val, idx_t, col_term)
            if ckind == "seq":
                d_val = self._sequence_lookup_default(targs[0], col_term)
                return _apps(_constant("Seq_At"), targs[0], d_val, col_term, idx_t)
            if ckind == "span":
                return _apps(_constant("Span_Read"), _U8, col_term, idx_t)
            d_val = self._sequence_lookup_default(
                targs[0], _apps(_constant("Slots_Model"), targs[0], targs[1], col_term)
            )
            return _apps(_constant("Slots_Read"), targs[0], targs[1], d_val, col_term, idx_t)

        def write_collection_at(
            ckind: Literal["vec", "seq", "span", "slots"],
            targs: tuple[_Term, ...],
            col_term: _Term,
            idx_t: _Term,
            val_t: _Term,
        ) -> _Term:
            if ckind == "vec":
                return _apps(_constant("Vec_Update"), *targs, idx_t, val_t, col_term)
            if ckind == "seq":
                return _apps(_constant("Seq_Update"), *targs, col_term, idx_t, val_t)
            if ckind == "span":
                return _apps(_constant("Span_Write"), *targs, col_term, idx_t, val_t)
            return _apps(_constant("Slots_Write"), *targs, col_term, idx_t, val_t)

        def build_updated_leaf(cur_elem: _Term, cur_ty: _Term, fpath: tuple[str, ...]) -> _Term:
            if not fpath:
                return new_binding.term
            r_head, r_targs = self.spine(self.whnf(cur_ty))
            if r_head.kind != "const" or not isinstance(r_head.value, str) or r_head.value not in self.records_by_type:
                raise self.fail("type", f"borrowed element of '{info.owner}' is not a record", site_node)
            record_info = self.records_by_type[r_head.value]
            f_idx = next((k for k, rf in enumerate(record_info.fields) if rf.name == fpath[0]), None)
            if f_idx is None:
                raise self.fail("name", f"record '{record_info.name}' has no field '{fpath[0]}'", site_node)
            final_fields: list[_Term] = []
            for k, rf in enumerate(record_info.fields):
                proj = _apps(_constant(rf.proj_const), *r_targs, cur_elem)
                if k == f_idx:
                    ft = self._instantiate_record_field_type(record_info, r_targs, k, cur_elem)
                    final_fields.append(build_updated_leaf(proj, ft, fpath[1:]))
                else:
                    final_fields.append(proj)
            new_rec = _apps(_constant(record_info.ctor_const), *r_targs, *final_fields)
            self._check_record_invariants(record_info, r_targs, new_rec, updated, site_node)
            return new_rec

        def build_nested(
            col_term: _Term,
            levels: tuple[tuple[Literal["vec", "seq", "span", "slots"], _Term, _Term, tuple[_Term, ...], _Term], ...],
        ) -> _Term:
            ckind, idx_t, _, targs, elem_ty = levels[0]
            if len(levels) == 1:
                if info.field_path:
                    old_leaf = read_collection_at(ckind, targs, col_term, idx_t)
                    leaf_val = build_updated_leaf(old_leaf, elem_ty, info.field_path)
                else:
                    leaf_val = new_binding.term
                return write_collection_at(ckind, targs, col_term, idx_t, leaf_val)
            sub_col = read_collection_at(ckind, targs, col_term, idx_t)
            updated_sub = build_nested(sub_col, levels[1:])
            return write_collection_at(ckind, targs, col_term, idx_t, updated_sub)

        all_levels = (
            (info.collection_kind, info.index_term, info.index_type, info.type_args, info.elem_type),
            *info.nested_indices,
        )
        new_owner_term = build_nested(owner_b.term, all_levels)
        new_owner_b = _Binding(new_owner_term, owner_b.type)
        if not self._write_through_borrow(info.owner, new_owner_b, updated, site_node):
            updated[info.owner] = new_owner_b
            if info.collection_kind == "span" and info.owner in self.slice_views:
                self._restore_slice_view_to_parent(
                    info.owner,
                    new_owner_term,
                    updated,
                    span_write_idx=info.index_term if not info.nested_indices and not info.field_path else None,
                    span_write_val=new_binding.term if not info.nested_indices and not info.field_path else None,
                )
            self._refresh_local_borrows(updated, site_node)
        updated[bname] = new_binding
        self.indexed_local_borrows[bname] = replace(info, owner_term=self.whnf(updated[info.owner].term))
        if not self.in_inline_proof:
            self.runtime_writes.add(self.slice_views.get(info.owner, info.owner))

    def _note_runtime_access(self: _Elaborator, target: Node, footprint: set[str]) -> None:
        if self.in_inline_proof:
            return
        place = self._unwrap_group(target)
        while place["kind"] in {"member", "index", "argument", "unary"}:
            place = self._unwrap_group(self.node(place["value"]))
        if place["kind"] == "name":
            name = self.name(place["name"])
            if name in self.indexed_local_borrows:
                name = self.indexed_local_borrows[name].owner
            if name in self.local_borrows:
                name = self.local_borrows[name][1]
            footprint.add(self.slice_views.get(name, name))

    def _note_runtime_write(self: _Elaborator, target: Node) -> None:
        if self.in_inline_proof:
            raise self.fail("type", "an erased proof cannot write through a runtime place", target)
        self._note_runtime_access(target, self.runtime_writes)

    def _record_call_update(
        self: _Elaborator, target: Node, value: _Binding, *, writes: bool = True, index: _Term | None = None
    ) -> None:
        if self.in_inline_proof:
            raise self.fail("type", "an erased proof cannot update a runtime loan", target)
        if writes:
            self._note_runtime_write(target)
        if self.guard_value:
            raise self.fail("unsupported", "a pattern guard used as a value cannot model a mutable loan update; "
                            "use an if statement", target)
        if writes:
            self.last_call_updates.append((target, value, index))

    def _consume_call_updates(
        self: _Elaborator, updated: dict[str, _Binding], site: Node
    ) -> None:
        if not self.last_call_updates:
            return
        pending = self.last_call_updates
        self.last_call_updates = []
        self._apply_call_updates(updated, site, pending)

    @contextmanager
    def _operand_environment(
        self: _Elaborator, environment: dict[str, _Binding], site: Node,
    ) -> Generator[dict[str, _Binding]]:
        """Expose earlier writes to this operand and keep them for statement writeback."""
        earlier = self.last_call_updates
        self.last_call_updates = []
        try:
            current = dict(environment)
            self._apply_call_updates(current, site, earlier)
            yield current
            earlier.extend(self.last_call_updates)
        finally:
            self.last_call_updates = earlier

    def _operand_root(self: _Elaborator, target: Node) -> tuple[str, Node]:
        root = self._unwrap_group(target)
        while root["kind"] in {"argument", "unary", "index", "member"}:
            root = self._unwrap_group(self.node(root["value"]))
        if root["kind"] != "name":
            raise self.fail("unsupported", "conditional write needs a named outer place", target)
        return self.name(root["name"]), root

    def _join_operand_updates(
        self: _Elaborator, environment: dict[str, _Binding], site: Node, condition: _Term,
        then_updates: list[tuple[Node, _Binding, _Term | None]],
        else_updates: list[tuple[Node, _Binding, _Term | None]],
    ) -> None:
        """A skipped branch retains the value from just after the condition."""
        if not then_updates and not else_updates:
            return
        targets: dict[str, Node] = {}
        for target, _, _ in (*then_updates, *else_updates):
            name, root = self._operand_root(target)
            if name not in environment:
                raise self.fail("unsupported", "conditional write needs a named outer place", target)
            if name in self.uninitialized_out_params:
                raise self.fail("type", f"conditional write can leave 'out' parameter '{name}' uninitialized", target)
            targets[name] = root
        with self._operand_environment(environment, site) as current:
            then_env, else_env = dict(current), dict(current)
            self._apply_call_updates(then_env, site, then_updates)
            self._apply_call_updates(else_env, site, else_updates)
            for name, root in targets.items():
                left, right = then_env[name], else_env[name]
                self.unify(left.type, right.type)
                term = self._branch_value(left.type, condition, left.term, right.term, (), ())
                self.last_call_updates.append((root, _Binding(term, left.type), None))

    def _apply_call_updates(
        self: _Elaborator, updated: dict[str, _Binding], site: Node,
        pending: list[tuple[Node, _Binding, _Term | None]],
    ) -> None:
        for arg_node, new_b, position in pending:
            if position is not None:
                owner = self._unwrap_group(self.node(arg_node["value"]))
                collection = updated[self.name(owner["name"])]
                head, targs = self.spine(self.whnf(collection.type))
                if head == _constant("Vec"):
                    term = _apps(_constant("Vec_Update"), *targs, position, new_b.term, collection.term)
                else:
                    update = {"Span": "Span_Write", "Slots": "Slots_Write", "Seq": "Seq_Update"}[str(head.value)]
                    term = _apps(_constant(update), *targs, collection.term, position, new_b.term)
                self._apply_ref_target_update(owner, _Binding(term, collection.type), updated, site)
            elif not self._apply_ref_target_update(arg_node, new_b, updated, site):
                raise self.fail("unsupported", "cannot restore this call's exclusive loan target", arg_node)

    def _apply_ref_target_update(
        self: _Elaborator, arg_node: Node, new_binding: _Binding, updated: dict[str, _Binding], site: Node
    ) -> bool:
        val = arg_node.get("value") if arg_node.get("kind") == "argument" else arg_node
        while isinstance(val, dict) and val.get("kind") == "group":
            val = val.get("value")
        if (
            isinstance(val, dict)
            and val.get("kind") == "unary"
            and isinstance(val.get("operator"), dict)
            and cast("Node", val["operator"]).get("text") in {"ref", "in", "out"}
        ):
            val = val.get("value")
            while isinstance(val, dict) and val.get("kind") == "group":
                val = val.get("value")
        if not isinstance(val, dict):
            return False
        if val.get("kind") == "out_variable":
            vname = self.name(val["name"])
            self.bind_local(updated, vname, new_binding)
            if val.get("immutable") is True:
                self.mutable_locals.discard(vname)
            else:
                self.mutable_locals.add(vname)
            return True
        if val.get("kind") == "name" and isinstance(val.get("name"), dict):
            vname = cast("str", cast("Node", val["name"]).get("text"))
            if vname in updated:
                if vname in self.frozen_collections:
                    raise self.fail("type", f"cannot mutate frozen collection '{vname}'", site)
                if self._write_through_borrow(vname, new_binding, updated, site):
                    return True
                self.uninitialized_out_params.discard(vname)
                if (updated[vname].write is not None
                        and elaborate_refinements.length_parent(self, new_binding.term) is updated[vname].term):
                    new_binding = replace(new_binding, write=updated[vname].write)
                updated[vname] = new_binding
                if vname in self.slice_views:
                    self._restore_slice_view_to_parent(vname, new_binding.term, updated)
                self._refresh_local_borrows(updated, site)
                return True
            return False
        if val.get("kind") == "member" and isinstance(val.get("name"), dict) and isinstance(val.get("value"), dict):
            recv = self._unwrap_group(cast("Node", val["value"]))
            fname = cast("str", cast("Node", val["name"]).get("text"))
            if recv.get("kind") == "name" and isinstance(recv.get("name"), dict):
                rname = cast("str", cast("Node", recv["name"]).get("text"))
                if rname in updated:
                    if rname in self.uninitialized_out_params:
                        raise self.fail(
                            "type",
                            f"cannot partially initialize 'out' parameter '{rname}' before whole-value assignment",
                            site,
                        )
                    if rname in self.frozen_collections:
                        raise self.fail("type", f"cannot mutate frozen collection '{rname}'", site)
                    if rname not in self.mutable_locals:
                        raise self.fail(
                            "type",
                            f"cannot mutate field '{fname}' of immutable record '{rname}'; declare it with 'var' or 'ref'",
                            site,
                        )
                    cur_b = updated[rname]
                    rec_type = self.whnf(cur_b.type)
                    head, type_args = self.spine(rec_type)
                    if (
                        head.kind == "const"
                        and isinstance(head.value, str)
                        and head.value in self.records_by_type
                    ):
                        record_info = self.records_by_type[head.value]
                        field_index = next(
                            (idx for idx, rf in enumerate(record_info.fields) if rf.name == fname), None
                        )
                        if field_index is not None:
                            final_fields: list[_Term] = []
                            for idx, rf in enumerate(record_info.fields):
                                if idx == field_index:
                                    final_fields.append(new_binding.term)
                                else:
                                    final_fields.append(_apps(_constant(rf.proj_const), *type_args, cur_b.term))
                            new_rec_term = _apps(_constant(record_info.ctor_const), *type_args, *final_fields)
                            self._check_field_write_invariants(rname, record_info, type_args, new_rec_term, updated, site)
                            if self._write_through_borrow(rname, _Binding(new_rec_term, cur_b.type), updated, site):
                                return True
                            updated[rname] = _Binding(new_rec_term, cur_b.type)
                            self._refresh_local_borrows(updated, site)
                            return True
        return False
