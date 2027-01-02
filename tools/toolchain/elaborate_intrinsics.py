# SPDX-License-Identifier: Apache-2.0
"""Check built-in operations on cells, spans, sequences, slots and machine integers."""

from typing import TYPE_CHECKING, cast

from toolchain import elaborate_refinements
from toolchain.elaborate_flow_lints import checked_operation
from toolchain.elaborate_types import (
    _BOOL,
    _INT_SPECS,
    _NAT,
    _PROP,
    _SORT,
    _U8,
    _USIZE,
    Node,
    _allows_from_conversion,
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


class _IntrinsicsMixin:
    def _check_cell_value_payload(self: _Elaborator, value_type: _Term, site: Node) -> None:
        if not self._type_crosses_modes(value_type):
            raise self.fail("type", "cell value operation requires a deeply immutable, authority-free payload", site)

    def _check_cell_write_projections(self: _Elaborator, receiver: _Term, site: Node) -> None:
        head, args = self.spine(receiver)
        while head.kind == "const" and args and (projection := self.record_projections.get(str(head.value))):
            record, index = projection
            fields = self.record_field_borrows.get(record.type_const, ())
            if index < len(fields) and fields[index][1] == "in":
                raise self.fail("type", f"cannot mutate a cell through read-only 'in' field '{fields[index][0]}'", site)
            head, args = self.spine(args[-1])

    def _root_span(self: _Elaborator, span_term: _Term) -> _Term:
        curr = self.whnf(span_term)
        while curr.kind == "app":
            head, args = self.spine(curr)
            if head.kind != "const" or not isinstance(head.value, str):
                break
            sname = head.value
            if sname in {
                "Span_ReadOnly",
                "Span_Invalidate",
                "Span_Write",
                "Span_Fill",
                "Span_Slice",
                "Span_CopyPrefix",
                "Span_Restore",
                "Span_ReplaceStore",
            } and len(args) >= 2:
                curr = self.whnf(args[1])
            elif sname in {"Slots_Write", "Slots_TransferSource", "Slots_TransferDest"} and len(args) >= 3:
                curr = self.whnf(args[2])
            elif sname == "Slots_CopyRepresentation" and len(args) == 6:
                curr = self.whnf(args[4])
            else:
                break
        return curr

    def _is_readonly_span(self: _Elaborator, span_term: _Term) -> bool:
        root = self._root_span(span_term)
        if root.kind == "var" and cast("int", root.value) in self.readonly_span_vars:
            return True
        if root.kind == "app":
            head, _ = self.spine(root)
            if head.kind == "const" and isinstance(head.value, str) and head.value in self.record_projections:
                rinfo, fidx = self.record_projections[head.value]
                if rinfo.fields[fidx].readonly_span:
                    return True
        return False

    def _check_span_can_read(
        self: _Elaborator, span_term: _Term, environment: dict[str, _Binding], site: Node
    ) -> None:
        cond = _apps(_constant("Span_CanRead"), _U8, span_term)
        if not self._prove_bool_precondition(cond, environment):
            raise self.fail(
                "type",
                "cannot prove Span has valid tag and read permission (Span.CanRead)",
                site,
            )

    def _check_span_can_write(
        self: _Elaborator, span_term: _Term, environment: dict[str, _Binding], site: Node
    ) -> None:
        if self._is_readonly_span(span_term):
            raise self.fail("type", "cannot mutate a read-only 'in Span<byte>' borrow", site)
        cond = _apps(_constant("Span_CanWrite"), _U8, span_term)
        if not self._prove_bool_precondition(cond, environment):
            raise self.fail(
                "type",
                "cannot prove Span has valid tag and write permission (Span.CanWrite)",
                site,
            )

    def _check_span_disjoint(
        self: _Elaborator, dst_term: _Term, src_term: _Term, environment: dict[str, _Binding], site: Node,
        *, operation: str = "Span.CopyPrefix",
    ) -> None:
        direct_ab = _apps(_constant("Span_Disjoint"), _U8, dst_term, src_term)
        direct_ba = _apps(_constant("Span_Disjoint"), _U8, src_term, dst_term)
        if self._prove_bool_precondition(direct_ab, environment) or self._prove_bool_precondition(
            direct_ba, environment
        ):
            return
        root_dst = self._root_span(dst_term)
        root_src = self._root_span(src_term)
        if root_dst != root_src:
            root_ab = _apps(_constant("Span_Disjoint"), _U8, root_dst, root_src)
            root_ba = _apps(_constant("Span_Disjoint"), _U8, root_src, root_dst)
            if self._prove_bool_precondition(root_ab, environment) or self._prove_bool_precondition(
                root_ba, environment
            ):
                return
        raise self.fail(
            "type",
            f"cannot prove {operation} source and destination extents are disjoint",
            site,
        )

    def _check_span_extent(
        self: _Elaborator, member: str, span: _Term, offset: _Term, count: _Term,
        environment: dict[str, _Binding], node: Node,
    ) -> None:
        self._check_int_arith_precondition("+", _INT_SPECS["usize"], offset, count, environment, node)
        end = _apps(_constant("int_add_usize"), offset, count)
        length = _apps(_constant("Span_Length"), _U8, span)
        if not self._prove_bool_precondition(_apps(_constant("int_le_usize"), end, length), environment):
            raise self.fail("type", f"cannot prove Span.{member} subrange (offset + count <= Span.Length) is in bounds", node)

    def _elaborate_span_intrinsic(
        self: _Elaborator,
        node: Node,
        member_name: str,
        call_args: list[Node],
        environment: dict[str, _Binding],
    ) -> _Binding:
        self.site = node
        for arg_node in call_args:
            self.node(arg_node, "argument")
            if arg_node["label"] is not None:
                raise self.fail("name", f"Span.{member_name} does not accept labeled arguments", arg_node)
        arg_nodes = [self._unwrap_group(self.node(a["value"])) for a in call_args]
        span_u8 = _app(_constant("Span"), _U8)
        if member_name == "StablePairs":
            if len(arg_nodes) != 4:
                raise self.fail("type", "Span.StablePairs expects entry and exit key and payload spans", node)
            spans = [self.check(arg, span_u8, environment) for arg in arg_nodes]
            for span in spans:
                self._check_span_can_read(span, environment, node)
            self.uses_pairs = True
            if "Span_StablePairs" not in self.constants:
                signature = _PROP
                for _ in spans:
                    signature = self.pi(span_u8, signature)
                self.constants["Span_StablePairs"] = _Binding(_constant("Span_StablePairs"), signature)
            return _Binding(_apps(_constant("Span_StablePairs"), *spans), _PROP)
        if member_name == "AllocZeroed":
            if len(arg_nodes) == 1:
                base_t = _int_term(_INT_SPECS["usize"], 0)
                cap_t = self.check(arg_nodes[0], _USIZE, environment)
            elif len(arg_nodes) == 2:
                self.phase_uses.append((node, "Span.AllocZeroed(base, length) is a specification constructor and cannot fabricate a capability from an integer address in an executable function"))
                base_t = self.check(arg_nodes[0], _USIZE, environment)
                cap_t = self.check(arg_nodes[1], _USIZE, environment)
            else:
                raise self.fail("type", f"Span.AllocZeroed expects 1 or 2 arguments, got {len(arg_nodes)}", node)
            return _Binding(_apps(_constant("Span_AllocZeroed"), _U8, base_t, cap_t), span_u8)
        raise self.fail("name", f"unknown Span intrinsic 'Span.{member_name}'", node)

    def _elaborate_span_method(
        self: _Elaborator,
        node: Node,
        recv_b: _Binding,
        member_name: str,
        call_args: list[Node],
        environment: dict[str, _Binding],
    ) -> _Binding:
        self.site = node
        for arg_node in call_args:
            self.node(arg_node, "argument")
            if arg_node["label"] is not None:
                raise self.fail("name", f"Span.{member_name} does not accept labeled arguments", arg_node)
        raw_arg_nodes = [self._unwrap_group(self.node(a["value"])) for a in call_args]
        arg_nodes = [
            self._unwrap_group(self.node(n["value"]))
            if (
                n["kind"] == "unary"
                and isinstance(n.get("operator"), dict)
                and cast("Node", n["operator"]).get("text") in {"ref", "in"}
            )
            else n
            for n in raw_arg_nodes
        ]
        span_u8 = _app(_constant("Span"), _U8)
        s_t = recv_b.term
        if member_name in {"ReadOnly", "Invalidate"}:
            if arg_nodes:
                raise self.fail("type", f"Span.{member_name} expects 0 arguments, got {len(arg_nodes)}", node)
            return _Binding(_apps(_constant(f"Span_{member_name}"), _U8, s_t), span_u8)
        if member_name == "Disjoint":
            if len(arg_nodes) != 1:
                raise self.fail("type", f"Span.Disjoint expects 1 argument, got {len(arg_nodes)}", node)
            b_t = self.check(arg_nodes[0], span_u8, environment)
            return _Binding(_apps(_constant("Span_Disjoint"), _U8, s_t, b_t), _BOOL)
        if member_name == "Write":
            if len(arg_nodes) != 2:
                raise self.fail("type", f"Span.Write expects 2 arguments, got {len(arg_nodes)}", node)
            idx_t = self.check(arg_nodes[0], _USIZE, environment)
            val_t = self.check(arg_nodes[1], _U8, environment)
            self._check_span_can_write(s_t, environment, node)
            len_t = _apps(_constant("Span_Length"), _U8, s_t)
            in_bounds = _apps(_constant("int_lt_usize"), idx_t, len_t)
            if not self._prove_bool_precondition(in_bounds, environment):
                error = self.fail("type", "cannot prove Span.Write index is within Span.Length bounds", node)
                callee = self._unwrap_group(self.node(node["callee"]))
                if callee["kind"] == "member":
                    elaborate_refinements.span_index(self, error, node, self.node(callee["value"]),
                                                     arg_nodes[0], s_t, idx_t, environment)
                raise error
            return _Binding(_apps(_constant("Span_Write"), _U8, s_t, idx_t, val_t), span_u8)
        if member_name == "Fill":
            if len(arg_nodes) != 3:
                raise self.fail("type", f"Span.Fill expects 3 arguments, got {len(arg_nodes)}", node)
            off_t = self.check(arg_nodes[0], _USIZE, environment)
            cnt_t = self.check(arg_nodes[1], _USIZE, environment)
            val_t = self.check(arg_nodes[2], _U8, environment)
            self._check_span_can_write(s_t, environment, node)
            self._check_span_extent(member_name, s_t, off_t, cnt_t, environment, node)
            return _Binding(_apps(_constant("Span_Fill"), _U8, s_t, off_t, cnt_t, val_t), span_u8)
        if member_name == "Slice":
            if len(arg_nodes) != 2:
                raise self.fail("type", f"Span.Slice expects 2 arguments, got {len(arg_nodes)}", node)
            off_t = self.check(arg_nodes[0], _USIZE, environment)
            cnt_t = self.check(arg_nodes[1], _USIZE, environment)
            self._check_span_can_read(s_t, environment, node)
            self._check_span_extent(member_name, s_t, off_t, cnt_t, environment, node)
            return _Binding(_apps(_constant("Span_Slice"), _U8, s_t, off_t, cnt_t), span_u8)
        if member_name == "CopyPrefix":
            if len(arg_nodes) != 2:
                raise self.fail("type", f"Span.CopyPrefix expects 2 arguments, got {len(arg_nodes)}", node)
            src_t = self.check(arg_nodes[0], span_u8, environment)
            cnt_t = self.check(arg_nodes[1], _USIZE, environment)
            self._check_span_can_write(s_t, environment, node)
            self._check_span_can_read(src_t, environment, node)
            self._check_span_view_use(src_t, environment, node, use="read")
            dst_len = _apps(_constant("Span_Length"), _U8, s_t)
            src_len = _apps(_constant("Span_Length"), _U8, src_t)
            if not self._prove_bool_precondition(_apps(_constant("int_le_usize"), cnt_t, dst_len), environment):
                raise self.fail("type", "cannot prove Span.CopyPrefix count <= dst.Length", node)
            if not self._prove_bool_precondition(_apps(_constant("int_le_usize"), cnt_t, src_len), environment):
                raise self.fail("type", "cannot prove Span.CopyPrefix count <= src.Length", node)
            self._check_span_disjoint(s_t, src_t, environment, node)
            return _Binding(_apps(_constant("Span_CopyPrefix"), _U8, s_t, src_t, cnt_t), span_u8)
        if member_name == "Restore":
            if len(arg_nodes) != 1:
                raise self.fail("type", f"Span.Restore expects 1 argument, got {len(arg_nodes)}", node)
            view_t = self.check(arg_nodes[0], span_u8, environment)
            self._check_span_can_write(s_t, environment, node)
            origin = self.whnf(view_t)
            while True:
                head, args = self.spine(origin)
                if head == _constant("Span_Slice"):
                    break
                if (head.kind != "const" or head.value not in {
                        "Span_ReadOnly", "Span_Invalidate", "Span_Write", "Span_Fill", "Span_CopyPrefix", "Span_Restore",
                } or len(args) < 2):
                    raise self.fail("type", "Span.Restore requires a slice derived from its parent", node)
                origin = self.whnf(args[1])
            parent_head, parent_args = self.spine(self.whnf(s_t))
            already_restored = (parent_head == _constant("Span_Restore") and len(parent_args) == 3
                                and self._same_cond_term(parent_args[2], view_t))
            same_root = self._same_cond_term(self._root_span(args[1]), self._root_span(s_t))
            if not already_restored and not self._same_cond_term(args[1], s_t) and not same_root:
                raise self.fail("type", "Span.Restore requires a slice derived from its parent", node)
            self.restored_view_terms.add(self.whnf(view_t))
            return _Binding(_apps(_constant("Span_Restore"), _U8, s_t, view_t), span_u8)
        raise self.fail("name", f"unknown Span method '{member_name}'", node)

    def _seq_nat_arg(self: _Elaborator, arg_node: Node, environment: dict[str, _Binding]) -> _Term:
        if self._is_unsuffixed_int_expr(arg_node):
            return self.check(arg_node, _NAT, environment)
        arg_b = self.expression(arg_node, environment)
        ty_w = self.whnf(arg_b.type)
        if ty_w == _NAT:
            return arg_b.term
        spec = self._int_spec(ty_w)
        if spec is not None and not spec.signed:
            val_w = self.whnf(arg_b.term)
            if val_w.kind == "int":
                return _term("nat", value=max(0, cast("int", val_w.value)))
            return _app(_constant(f"int_to_nat_{spec.name}"), arg_b.term)
        raise self.fail("type", "sequence index or count must be Nat or an unsigned integer", arg_node)

    def _elaborate_seq_intrinsic(
        self: _Elaborator,
        node: Node,
        member_name: str,
        gen_args: list[Node],
        call_args: list[Node],
        environment: dict[str, _Binding],
    ) -> _Binding:
        self.site = node
        for arg_node in call_args:
            self.node(arg_node, "argument")
            if arg_node["label"] is not None:
                raise self.fail("name", f"Seq.{member_name} does not accept labeled arguments", arg_node)
        arg_nodes = [self.node(a["value"]) for a in call_args]
        if member_name == "Empty":
            if arg_nodes:
                raise self.fail("type", f"Seq.Empty expects 0 arguments, got {len(arg_nodes)}", node)
            if len(gen_args) > 1:
                raise self.fail("type", "Seq.Empty accepts at most 1 generic type argument", node)
            elem_t = self.type(gen_args[0], environment) if gen_args else self.meta(_SORT, environment)
            return _Binding(_app(_constant("Seq_Empty"), elem_t), _app(_constant("Seq"), elem_t))
        if member_name == "Singleton":
            if len(arg_nodes) != 1:
                raise self.fail("type", f"Seq.Singleton expects 1 argument, got {len(arg_nodes)}", node)
            if len(gen_args) > 1:
                raise self.fail("type", "Seq.Singleton accepts at most 1 generic type argument", node)
            if gen_args:
                elem_t = self.type(gen_args[0], environment)
                val_t = self.check(arg_nodes[0], elem_t, environment)
            else:
                val_b = self.expression(arg_nodes[0], environment)
                elem_t, val_t = val_b.type, val_b.term
            return _Binding(_apps(_constant("Seq_Singleton"), elem_t, val_t), _app(_constant("Seq"), elem_t))
        raise self.fail("name", f"unknown Seq intrinsic 'Seq.{member_name}'", node)

    def _elaborate_seq_method(
        self: _Elaborator,
        node: Node,
        recv_b: _Binding,
        elem_t: _Term,
        member_name: str,
        call_args: list[Node],
        environment: dict[str, _Binding],
    ) -> _Binding:
        self.site = node
        for arg_node in call_args:
            self.node(arg_node, "argument")
            if arg_node["label"] is not None:
                raise self.fail("name", f"Seq.{member_name} does not accept labeled arguments", arg_node)
        arg_nodes = [self.node(a["value"]) for a in call_args]
        seq_ty = _app(_constant("Seq"), elem_t)
        cnt_t = _apps(_constant("Seq_Count"), elem_t, recv_b.term)
        if member_name == "At":
            if len(arg_nodes) != 1:
                raise self.fail("type", f"Seq.At expects 1 argument, got {len(arg_nodes)}", node)
            idx_t = self._seq_nat_arg(arg_nodes[0], environment)
            in_bounds = _apps(_constant("<"), idx_t, cnt_t)
            if not self._prove_bool_precondition(in_bounds, environment):
                raise self.fail("type", "cannot prove Seq.At index is within Seq.Count bounds", node)
            d_val = self._sequence_lookup_default(elem_t, recv_b.term)
            return _Binding(_apps(_constant("Seq_At"), elem_t, d_val, recv_b.term, idx_t), elem_t)
        if member_name == "Update":
            if len(arg_nodes) != 2:
                raise self.fail("type", f"Seq.Update expects 2 arguments, got {len(arg_nodes)}", node)
            idx_t = self._seq_nat_arg(arg_nodes[0], environment)
            val_t = self.check(arg_nodes[1], elem_t, environment)
            in_bounds = _apps(_constant("<"), idx_t, cnt_t)
            if not self._prove_bool_precondition(in_bounds, environment):
                raise self.fail("type", "cannot prove Seq.Update index is within Seq.Count bounds", node)
            return _Binding(_apps(_constant("Seq_Update"), elem_t, recv_b.term, idx_t, val_t), seq_ty)
        if member_name == "Append":
            if len(arg_nodes) != 1:
                raise self.fail("type", f"Seq.Append expects 1 argument, got {len(arg_nodes)}", node)
            other_t = self.check(arg_nodes[0], seq_ty, environment)
            return _Binding(_apps(_constant("Seq_Append"), elem_t, recv_b.term, other_t), seq_ty)
        if member_name in {"Take", "Skip"}:
            if len(arg_nodes) != 1:
                raise self.fail("type", f"Seq.{member_name} expects 1 argument, got {len(arg_nodes)}", node)
            n_t = self._seq_nat_arg(arg_nodes[0], environment)
            in_bounds = _apps(_constant("<="), n_t, cnt_t)
            if not self._prove_bool_precondition(in_bounds, environment):
                raise self.fail("type", f"cannot prove Seq.{member_name} count <= Seq.Count", node)
            return _Binding(_apps(_constant(f"Seq_{member_name}"), elem_t, recv_b.term, n_t), seq_ty)
        if member_name == "Slice":
            if len(arg_nodes) != 2:
                raise self.fail("type", f"Seq.Slice expects 2 arguments, got {len(arg_nodes)}", node)
            off_t = self._seq_nat_arg(arg_nodes[0], environment)
            len_t = self._seq_nat_arg(arg_nodes[1], environment)
            in_bounds = _apps(_constant("<="), _apps(_constant("+"), off_t, len_t), cnt_t)
            if not self._prove_bool_precondition(in_bounds, environment):
                raise self.fail(
                    "type", "cannot prove Seq.Slice subrange (offset + count <= Seq.Count) is in bounds", node
                )
            return _Binding(_apps(_constant("Seq_Slice"), elem_t, recv_b.term, off_t, len_t), seq_ty)
        if member_name == "Contains":
            if len(arg_nodes) != 1:
                raise self.fail("type", f"Seq.Contains expects 1 argument, got {len(arg_nodes)}", node)
            val_t = self.check(arg_nodes[0], elem_t, environment)
            x_var = self.fresh(elem_t)
            eq_body = self._structural_eq_bool(elem_t, x_var, val_t, node)
            pred_lam = _term("lam", elem_t, eq_body, value=x_var.value)
            return _Binding(_apps(_constant("Seq_Any"), elem_t, recv_b.term, pred_lam), _BOOL)
        if member_name in {"All", "Any"}:
            if len(arg_nodes) != 1:
                raise self.fail("type", f"Seq.{member_name} expects 1 predicate argument, got {len(arg_nodes)}", node)
            pred_t = self.check(arg_nodes[0], self.pi(elem_t, _BOOL), environment)
            return _Binding(_apps(_constant(f"Seq_{member_name}"), elem_t, recv_b.term, pred_t), _BOOL)
        raise self.fail("name", f"Seq has no method '{member_name}'", node)

    def _unwrap_ref_expr_node(self: _Elaborator, node: Node) -> Node:
        unwrapped = self._unwrap_group(node)
        if (
            unwrapped["kind"] == "unary"
            and isinstance(unwrapped.get("operator"), dict)
            and cast("Node", unwrapped["operator"]).get("text") in {"ref", "in"}
        ):
            return self._unwrap_group(self.node(unwrapped["value"]))
        return node

    def _slots_usize_arg(self: _Elaborator, arg_node: Node, environment: dict[str, _Binding]) -> _Term:
        if self._is_unsuffixed_int_expr(arg_node):
            return self.check(arg_node, _USIZE, environment)
        arg_b = self.expression(arg_node, environment)
        ty_w = self.whnf(arg_b.type)
        if ty_w == _USIZE:
            return arg_b.term
        spec = self._int_spec(ty_w)
        if spec is not None and not spec.signed and _allows_from_conversion(spec, _INT_SPECS["usize"]):
            return _app(_constant(f"int_from_{spec.name}_usize"), arg_b.term)
        if ty_w == _NAT:
            val_w = self.whnf(arg_b.term)
            if val_w.kind == "nat":
                return _int_term(_INT_SPECS["usize"], cast("int", val_w.value))
            return _app(_constant("nat_to_usize"), arg_b.term)
        raise self.fail("type", "Slots index or count must have type usize", arg_node)

    def _slots_cap_usize_term(self: _Elaborator, cap_t: _Term) -> _Term:
        cap_w = self.whnf(cap_t)
        if cap_w.kind == "nat":
            return _int_term(_INT_SPECS["usize"], cast("int", cap_w.value))
        if cap_w.kind == "int":
            return cap_w
        head, args = self.spine(cap_w)
        if head == _constant("int_to_nat_usize") and len(args) == 1:
            return args[0]
        return _app(_constant("nat_to_usize"), cap_t)

    def _require_slots_binding(self: _Elaborator, arg_node: Node, environment: dict[str, _Binding]) -> tuple[_Binding, _Term, _Term]:
        inner_node = self._unwrap_ref_expr_node(arg_node)
        b = self.expression(inner_node, environment)
        ty_w = self.whnf(b.type)
        head, args = self.spine(ty_w)
        if head != _constant("Slots") or len(args) != 2:
            raise self.fail("type", "expected a Slots<T, capacity> operand", arg_node)
        return b, args[0], args[1]

    def _require_relocatable_element(self: _Elaborator, element: _Term, site: Node) -> None:
        if not self._type_crosses_modes(element, runtime_represented=True):
            raise self.fail(
                "unsupported",
                "bulk relocation requires a mode-crossing represented value type "
                "(authority-bearing types, loans, cells, and unconstrained generics cannot relocate without a checked law)",
                site,
            )

    def _check_slots_disjoint(
        self: _Elaborator,
        elem_t: _Term,
        cap_a: _Term,
        s_a: _Term,
        cap_b: _Term,
        s_b: _Term,
        environment: dict[str, _Binding],
        site: Node,
    ) -> None:
        cond_ab = _apps(_constant("Slots_Disjoint"), elem_t, cap_a, cap_b, s_a, s_b)
        cond_ba = _apps(_constant("Slots_Disjoint"), elem_t, cap_b, cap_a, s_b, s_a)
        if self._prove_bool_precondition(cond_ab, environment) or self._prove_bool_precondition(
            cond_ba, environment
        ):
            return
        ra = self._root_span(s_a)
        rb = self._root_span(s_b)
        if (ra, rb) != (s_a, s_b):
            r_ab = _apps(_constant("Slots_Disjoint"), elem_t, cap_a, cap_b, ra, rb)
            r_ba = _apps(_constant("Slots_Disjoint"), elem_t, cap_b, cap_a, rb, ra)
            if self._prove_bool_precondition(r_ab, environment) or self._prove_bool_precondition(
                r_ba, environment
            ):
                return
        raise self.fail(
            "type",
            "cannot prove source and destination Slots extents are disjoint (Slots.Disjoint)",
            site,
        )

    def _slots_rep_equal(self: _Elaborator, elem: _Term, dst_cap: _Term, src_cap: _Term,
                         dst: _Term, src: _Term, count: _Term, node: Node) -> _Term:
        left, right = self.fresh(elem), self.fresh(elem)
        eq = self._structural_eq_bool(elem, left, right, node)
        comparator = _term("lam", elem, _term("lam", elem, eq, value=right.value), value=left.value)
        return _apps(_constant("Slots_RepEqual"), elem, dst_cap, src_cap, comparator, dst, src, count)

    def _elaborate_slots_intrinsic(
        self: _Elaborator,
        node: Node,
        member_name: str,
        gen_args: list[Node],
        call_args: list[Node],
        environment: dict[str, _Binding],
        *,
        receiver: _Binding | None = None,
    ) -> _Binding:
        self.site = node
        allowed_labels = {
            "source", "src", "destination", "dst", "count", "slots",
            "index", "value", "start", "end", "base",
        }
        for arg_node in call_args:
            self.node(arg_node, "argument")
            if arg_node["label"] is not None:
                lbl = self.name(arg_node["label"])
                if lbl not in allowed_labels:
                    raise self.fail("name", f"Slots.{member_name} does not accept label '{lbl}'", arg_node)
        arg_nodes = [self.node(a["value"]) for a in call_args]
        if member_name == "AllocVacant":
            if len(arg_nodes) > 1:
                raise self.fail("type", f"Slots.AllocVacant expects at most 1 argument (base), got {len(arg_nodes)}", node)
            if gen_args:
                if len(gen_args) != 2:
                    raise self.fail("type", "Slots.AllocVacant expects <T, capacity> generic arguments", node)
                elem_t = self.type(gen_args[0], environment)
                cap_t = self.argument(gen_args[1], _NAT, environment)
            else:
                elem_t = self.meta(_SORT, environment)
                cap_t = self.meta(_NAT, environment)
                if self.expected_call_type is not None:
                    self._try_unify(_apps(_constant("Slots"), elem_t, cap_t), self.expected_call_type)
            index = self.whnf(cap_t)
            cap_head, _ = self.spine(index)
            representable = _apps(_constant("<="), index, _term("nat", value=_INT_SPECS["usize"].max_val))
            if cap_head != _constant("int_to_nat_usize") and not self._prove_bool_precondition(representable, environment):
                raise self.fail("type", "Slots capacity must be proved representable as usize", node)
            base_t = (
                self._slots_usize_arg(arg_nodes[0], environment)
                if arg_nodes
                else _int_term(_INT_SPECS["usize"], 0)
            )
            return _Binding(
                _apps(_constant("Slots_AllocVacant"), elem_t, cap_t, base_t),
                _apps(_constant("Slots"), elem_t, cap_t),
            )
        if member_name == "LivePrefix":
            if receiver is not None:
                if len(arg_nodes) not in {1, 2}:
                    raise self.fail("type", "Slots.LivePrefix expects (count) or (0, count) arguments on a receiver", node)
                _, elem_t, cap_t = self.spine(self.whnf(receiver.type))[0], *self.spine(self.whnf(receiver.type))[1]
                s_b = receiver
                if len(arg_nodes) == 2:
                    st_w = self.whnf(self._slots_usize_arg(arg_nodes[0], environment))
                    if st_w != _int_term(_INT_SPECS["usize"], 0):
                        raise self.fail("type", "LivePrefix start index must be 0", node)
                cnt_t = self._slots_usize_arg(arg_nodes[-1], environment)
            else:
                if len(arg_nodes) not in {2, 3}:
                    raise self.fail("type", "LivePrefix expects (slots, count) or (slots, 0, count) arguments", node)
                s_b, elem_t, cap_t = self._require_slots_binding(arg_nodes[0], environment)
                if len(arg_nodes) == 3:
                    st_w = self.whnf(self._slots_usize_arg(arg_nodes[1], environment))
                    if st_w != _int_term(_INT_SPECS["usize"], 0):
                        raise self.fail("type", "LivePrefix start index must be 0", node)
                cnt_t = self._slots_usize_arg(arg_nodes[-1], environment)
            return _Binding(_apps(_constant("Slots_LivePrefix"), elem_t, cap_t, s_b.term, cnt_t), _BOOL)
        if member_name in {"VacantRange", "VacantSuffix"}:
            if receiver is not None:
                _, elem_t, cap_t = self.spine(self.whnf(receiver.type))[0], *self.spine(self.whnf(receiver.type))[1]
                s_b = receiver
                if member_name == "VacantSuffix":
                    if len(arg_nodes) != 1:
                        raise self.fail("type", "Slots.VacantSuffix expects 1 start argument", node)
                    start_t = self._slots_usize_arg(arg_nodes[0], environment)
                    end_t = self._slots_cap_usize_term(cap_t)
                else:
                    if len(arg_nodes) != 2:
                        raise self.fail("type", "Slots.VacantRange expects (start, end) arguments", node)
                    start_t = self._slots_usize_arg(arg_nodes[0], environment)
                    end_t = self._slots_usize_arg(arg_nodes[1], environment)
            elif member_name == "VacantSuffix":
                if len(arg_nodes) != 2:
                    raise self.fail("type", "VacantSuffix expects (slots, start) arguments", node)
                s_b, elem_t, cap_t = self._require_slots_binding(arg_nodes[0], environment)
                start_t = self._slots_usize_arg(arg_nodes[1], environment)
                end_t = self._slots_cap_usize_term(cap_t)
            else:
                if len(arg_nodes) != 3:
                    raise self.fail("type", "VacantRange expects (slots, start, end) arguments", node)
                s_b, elem_t, cap_t = self._require_slots_binding(arg_nodes[0], environment)
                start_t = self._slots_usize_arg(arg_nodes[1], environment)
                end_t = self._slots_usize_arg(arg_nodes[2], environment)
            return _Binding(
                _apps(_constant("Slots_VacantRange"), elem_t, cap_t, s_b.term, start_t, end_t), _BOOL
            )
        if member_name == "PrefixModel":
            if receiver is not None:
                if len(arg_nodes) != 1:
                    raise self.fail("type", "Slots.PrefixModel expects 1 count argument on a receiver", node)
                _, elem_t, cap_t = self.spine(self.whnf(receiver.type))[0], *self.spine(self.whnf(receiver.type))[1]
                s_b = receiver
                cnt_t = self._slots_usize_arg(arg_nodes[0], environment)
            else:
                if len(arg_nodes) != 2:
                    raise self.fail("type", "PrefixModel expects (slots, count) arguments", node)
                s_b, elem_t, cap_t = self._require_slots_binding(arg_nodes[0], environment)
                cnt_t = self._slots_usize_arg(arg_nodes[1], environment)
            return _Binding(
                _apps(_constant("PrefixModel"), elem_t, cap_t, s_b.term, cnt_t),
                _app(_constant("Seq"), elem_t),
            )
        if member_name == "Disjoint":
            if len(arg_nodes) != 2:
                raise self.fail("type", "Slots.Disjoint expects 2 Slots arguments", node)
            sa_b, elem_a, cap_a = self._require_slots_binding(arg_nodes[0], environment)
            sb_b, elem_b, cap_b = self._require_slots_binding(arg_nodes[1], environment)
            self.unify(elem_a, elem_b)
            return _Binding(
                _apps(_constant("Slots_Disjoint"), elem_a, cap_a, cap_b, sa_b.term, sb_b.term), _BOOL
            )
        if member_name == "RepEqual":
            if len(arg_nodes) != 3:
                raise self.fail("type", "Slots.RepEqual expects (dst, src, count) arguments", node)
            sa_b, elem_a, cap_a = self._require_slots_binding(arg_nodes[0], environment)
            sb_b, elem_b, cap_b = self._require_slots_binding(arg_nodes[1], environment)
            self.unify(elem_a, elem_b)
            cnt_t = self._slots_usize_arg(arg_nodes[2], environment)
            return _Binding(self._slots_rep_equal(elem_a, cap_a, cap_b, sa_b.term, sb_b.term, cnt_t, node), _BOOL)
        if member_name == "Read":
            if receiver is not None:
                if len(arg_nodes) != 1:
                    raise self.fail("type", "Slots.Read expects 1 index argument on a receiver", node)
                _, elem_t, cap_t = self.spine(self.whnf(receiver.type))[0], *self.spine(self.whnf(receiver.type))[1]
                s_b = receiver
                idx_t = self._slots_usize_arg(arg_nodes[0], environment)
            else:
                if len(arg_nodes) != 2:
                    raise self.fail("type", "Slots.Read expects (slots, index) arguments", node)
                s_b, elem_t, cap_t = self._require_slots_binding(arg_nodes[0], environment)
                idx_t = self._slots_usize_arg(arg_nodes[1], environment)
            can_r = _apps(_constant("Slots_CanRead"), elem_t, cap_t, s_b.term)
            if not self._prove_bool_precondition(can_r, environment):
                raise self.fail("type", "cannot prove Slots has valid tag and read permission (Slots.CanRead)", node)
            live_t = _apps(_constant("Slots_LiveCount"), elem_t, cap_t, s_b.term)
            in_live = _apps(_constant("int_lt_usize"), idx_t, live_t)
            if not self._prove_bool_precondition(in_live, environment):
                raise self.fail(
                    "type",
                    "cannot read from a vacant or out-of-bounds slot; prove index < LiveCount (LivePrefix)",
                    node,
                )
            d_val = self._sequence_lookup_default(elem_t, _apps(_constant("Slots_Model"), elem_t, cap_t, s_b.term))
            return _Binding(_apps(_constant("Slots_Read"), elem_t, cap_t, d_val, s_b.term, idx_t), elem_t)
        if member_name == "Write":
            if receiver is not None:
                if len(arg_nodes) != 2:
                    raise self.fail("type", "Slots.Write expects (index, value) arguments on a receiver", node)
                _, elem_t, cap_t = self.spine(self.whnf(receiver.type))[0], *self.spine(self.whnf(receiver.type))[1]
                s_b = receiver
                idx_t = self._slots_usize_arg(arg_nodes[0], environment)
                val_t = self.check(arg_nodes[1], elem_t, environment)
            else:
                if len(arg_nodes) != 3:
                    raise self.fail("type", "Slots.Write expects (slots, index, value) arguments", node)
                s_b, elem_t, cap_t = self._require_slots_binding(arg_nodes[0], environment)
                idx_t = self._slots_usize_arg(arg_nodes[1], environment)
                val_t = self.check(arg_nodes[2], elem_t, environment)
            if self._is_readonly_span(s_b.term):
                raise self.fail("type", "cannot write to a read-only 'in Slots' borrow", node)
            can_w = _apps(_constant("Slots_CanWrite"), elem_t, cap_t, s_b.term)
            if not self._prove_bool_precondition(can_w, environment):
                raise self.fail("type", "cannot prove Slots has valid tag and write permission (Slots.CanWrite)", node)
            live_t = _apps(_constant("Slots_LiveCount"), elem_t, cap_t, s_b.term)
            eq_live = _apps(_constant("int_eq_usize"), idx_t, live_t)
            cap_u = self._slots_cap_usize_term(cap_t)
            lt_cap = (
                _apps(_constant("int_lt_usize"), idx_t, cap_u)
                if self.whnf(cap_u).kind == "int"
                else _apps(_constant("<"), _app(_constant("int_to_nat_usize"), idx_t), cap_t)
            )
            if not (
                self._prove_bool_precondition(eq_live, environment)
                and self._prove_bool_precondition(lt_cap, environment)
            ):
                raise self.fail(
                    "type",
                    "cannot write to a non-vacant or out-of-bounds slot; prove VacantRange at index (index == LiveCount and index < capacity)",
                    node,
                )
            return _Binding(
                _apps(_constant("Slots_Write"), elem_t, cap_t, s_b.term, idx_t, val_t), s_b.type
            )
        if member_name == "Push":
            if receiver is not None:
                if len(arg_nodes) != 1:
                    raise self.fail("type", "Slots.Push expects 1 value argument on a receiver", node)
                _, elem_t, cap_t = self.spine(self.whnf(receiver.type))[0], *self.spine(self.whnf(receiver.type))[1]
                s_b = receiver
                val_t = self.check(arg_nodes[0], elem_t, environment)
            else:
                if len(arg_nodes) != 2:
                    raise self.fail("type", "Slots.Push expects (slots, value) arguments", node)
                s_b, elem_t, cap_t = self._require_slots_binding(arg_nodes[0], environment)
                val_t = self.check(arg_nodes[1], elem_t, environment)
            if self._is_readonly_span(s_b.term):
                raise self.fail("type", "cannot push to a read-only 'in Slots' borrow", node)
            can_w = _apps(_constant("Slots_CanWrite"), elem_t, cap_t, s_b.term)
            if not self._prove_bool_precondition(can_w, environment):
                raise self.fail("type", "cannot prove Slots has valid tag and write permission (Slots.CanWrite)", node)
            live_t = _apps(_constant("Slots_LiveCount"), elem_t, cap_t, s_b.term)
            cap_u = self._slots_cap_usize_term(cap_t)
            lt_cap = (
                _apps(_constant("int_lt_usize"), live_t, cap_u)
                if self.whnf(cap_u).kind == "int"
                else _apps(_constant("<"), _app(_constant("int_to_nat_usize"), live_t), cap_t)
            )
            if not self._prove_bool_precondition(lt_cap, environment):
                raise self.fail(
                    "type",
                    "cannot prove Slots.Push stays within capacity (LiveCount < capacity); unsafe reallocation is disallowed",
                    node,
                )
            return _Binding(
                _apps(_constant("Slots_Write"), elem_t, cap_t, s_b.term, live_t, val_t), s_b.type
            )
        if member_name == "Clear":
            if receiver is not None:
                if arg_nodes:
                    raise self.fail("type", "Slots.Clear expects no arguments on a receiver", node)
                _, elem_t, cap_t = self.spine(self.whnf(receiver.type))[0], *self.spine(self.whnf(receiver.type))[1]
                s_b = receiver
            else:
                if len(arg_nodes) != 1:
                    raise self.fail("type", "Slots.Clear expects 1 Slots argument", node)
                s_b, elem_t, cap_t = self._require_slots_binding(arg_nodes[0], environment)
            if self._is_readonly_span(s_b.term):
                raise self.fail("type", "cannot clear a read-only 'in Slots' borrow", node)
            base_t = _apps(_constant("Slots_Base"), elem_t, cap_t, s_b.term)
            return _Binding(_apps(_constant("Slots_AllocVacant"), elem_t, cap_t, base_t), s_b.type)
        if member_name == "CopyRepresentation":
            if len(arg_nodes) != 3:
                raise self.fail("type", "CopyRepresentation expects (src, dst, count) arguments", node)
            src_b, elem_src, cap_src = self._require_slots_binding(arg_nodes[0], environment)
            dst_b, elem_dst, cap_dst = self._require_slots_binding(arg_nodes[1], environment)
            self.unify(elem_src, elem_dst)
            self._require_relocatable_element(elem_src, node)
            cnt_t = self._slots_usize_arg(arg_nodes[2], environment)
            if self._is_readonly_span(dst_b.term):
                raise self.fail("type", "cannot copy representation into a read-only 'in Slots' destination", node)
            src_live = _apps(_constant("Slots_LivePrefix"), elem_src, cap_src, src_b.term, cnt_t)
            if not self._prove_bool_precondition(src_live, environment):
                raise self.fail(
                    "type",
                    "cannot prove CopyRepresentation source has LivePrefix(src, count)",
                    node,
                )
            zero_u = _int_term(_INT_SPECS["usize"], 0)
            dst_vacant = _apps(_constant("Slots_VacantRange"), elem_dst, cap_dst, dst_b.term, zero_u, cnt_t)
            if not self._prove_bool_precondition(dst_vacant, environment):
                raise self.fail(
                    "type",
                    "cannot prove CopyRepresentation destination has VacantRange(dst, 0, count)",
                    node,
                )
            self._check_slots_disjoint(elem_src, cap_src, src_b.term, cap_dst, dst_b.term, environment, node)
            return _Binding(
                _apps(
                    _constant("Slots_CopyRepresentation"),
                    elem_src,
                    cap_src,
                    cap_dst,
                    src_b.term,
                    dst_b.term,
                    cnt_t,
                ),
                dst_b.type,
            )
        if member_name == "TransferType":
            if len(arg_nodes) != 3:
                raise self.fail("type", "TransferType expects (ref src, ref dst, count) arguments", node)
            src_b, elem_src, cap_src = self._require_slots_binding(arg_nodes[0], environment)
            dst_b, elem_dst, cap_dst = self._require_slots_binding(arg_nodes[1], environment)
            self.unify(elem_src, elem_dst)
            self._require_relocatable_element(elem_src, node)
            if gen_args:
                if len(gen_args) != 1:
                    raise self.fail("type", "TransferType accepts at most 1 generic type argument <T>", node)
                ann_elem = self.type(gen_args[0], environment)
                self.unify(elem_src, ann_elem)
            cnt_t = self._slots_usize_arg(arg_nodes[2], environment)
            if self._is_readonly_span(src_b.term) or self._is_readonly_span(dst_b.term):
                raise self.fail("type", "TransferType requires mutable source and destination Slots", node)
            src_can_w = _apps(_constant("Slots_CanWrite"), elem_src, cap_src, src_b.term)
            if not self._prove_bool_precondition(src_can_w, environment):
                raise self.fail("type", "cannot prove TransferType source has write permission (Slots.CanWrite)", node)
            src_live = _apps(_constant("Slots_LivePrefix"), elem_src, cap_src, src_b.term, cnt_t)
            if not self._prove_bool_precondition(src_live, environment):
                raise self.fail("type", "cannot prove TransferType source has LivePrefix(src, count)", node)
            zero_u = _int_term(_INT_SPECS["usize"], 0)
            dst_vacant = _apps(_constant("Slots_VacantRange"), elem_dst, cap_dst, dst_b.term, zero_u, cnt_t)
            if not self._prove_bool_precondition(dst_vacant, environment):
                raise self.fail(
                    "type", "cannot prove TransferType destination has VacantRange(dst, 0, count)", node
                )
            self._check_slots_disjoint(elem_src, cap_src, src_b.term, cap_dst, dst_b.term, environment, node)
            copy_head, copy_args = self.spine(self.whnf(dst_b.term))
            has_copy = (copy_head == _constant("Slots_CopyRepresentation") and len(copy_args) == 6
                        and self.convertible(copy_args[3], src_b.term) and self.convertible(copy_args[5], cnt_t))
            # Equal prefixes cannot establish [copy provenance](../rocq/runtime_ownership.v#slots_rep_equal).
            if not has_copy:
                raise self.fail(
                    "type",
                    "TransferType requires CopyRepresentation from the current source with the same count",
                    node,
                )
            return _Binding(
                _apps(
                    _constant("Slots_TransferType"),
                    elem_src,
                    cap_src,
                    cap_dst,
                    src_b.term,
                    dst_b.term,
                    cnt_t,
                ),
                _term("prod", src_b.type, dst_b.type),
            )
        raise self.fail("name", f"unknown Slots intrinsic 'Slots.{member_name}'", node)

    @staticmethod
    def _dotted_member_path(node: Node) -> str | None:
        if node["kind"] == "name" and isinstance(node.get("name"), dict):
            text = cast("Node", node["name"]).get("text")
            return text if isinstance(text, str) else None
        if node["kind"] == "member" and isinstance(node.get("name"), dict) and isinstance(node.get("value"), dict):
            prefix = _IntrinsicsMixin._dotted_member_path(cast("Node", node["value"]))
            suffix = cast("Node", node["name"]).get("text")
            if prefix is not None and isinstance(suffix, str):
                return f"{prefix}.{suffix}"
        return None

    def _check_missing_export(self: _Elaborator, member: Node, environment: dict[str, _Binding]) -> None:
        """Once qualified lookup fails, distinguish an import from a value receiver."""
        receiver = self.node(member["value"])
        if receiver["kind"] == "name":
            alias = self.name(receiver["name"])
            if alias in self.module_aliases and alias not in environment:
                name = self.name(member["name"])
                raise self.fail("name", f"import '{alias}' has no visible declaration '{alias}.{name}'",
                                cast("Node", member["name"]))

    def _resolve_int_type_receiver(self: _Elaborator, node: Node, environment: dict[str, _Binding]) -> _IntSpec | None:
        path = self._dotted_member_path(node)
        if path is None or path.split(".", 1)[0] in environment:
            return None
        binding = self.globals.get(path)
        return self._int_spec(binding.term) if binding is not None and binding.type == _SORT else None

    def _elaborate_int_intrinsic(
        self: _Elaborator,
        name: str,
        arg_nodes: list[Node],
        environment: dict[str, _Binding],
        node: Node,
        *,
        receiver: _Binding | None = None,
        expected_spec: _IntSpec | None = None,
    ) -> _Binding:
        for arg_n in arg_nodes:
            self.node(arg_n, "argument")
        val_nodes = [self.node(a["value"]) for a in arg_nodes]
        unary_ops = {"WrappingNeg": "wrap_neg", "SaturatingNeg": "sat_neg", "CheckedNeg": "chk_neg"}
        shift_ops = {
            "ShiftLeft": "shl",
            "ShiftRight": "shr",
            "WrappingShiftLeft": "wrap_shl",
            "CheckedShiftLeft": "chk_shl",
            "CheckedShiftRight": "chk_shr",
        }
        binary_ops = {
            "WrappingAdd": "wrap_add",
            "WrappingSub": "wrap_sub",
            "WrappingMul": "wrap_mul",
            "SaturatingAdd": "sat_add",
            "SaturatingSub": "sat_sub",
            "SaturatingMul": "sat_mul",
            "CheckedAdd": "chk_add",
            "CheckedSub": "chk_sub",
            "CheckedMul": "chk_mul",
            "CheckedDiv": "chk_div",
            "CheckedRem": "chk_rem",
        }
        is_checked = name.startswith("Checked")
        ae_const = _constant("holdfast_ArithmeticError")
        res_const = _constant("holdfast_Result")
        if name in unary_ops:
            if receiver is not None:
                if val_nodes:
                    raise self.fail("type", f"'{name}' expects no additional arguments when called on a receiver", node)
                op_binding = receiver
            else:
                if len(val_nodes) != 1:
                    raise self.fail("type", f"'{name}' expects 1 integer argument, got {len(val_nodes)}", node)
                if expected_spec is not None:
                    op_binding = _Binding(
                        self.check(val_nodes[0], expected_spec.const, environment), expected_spec.const
                    )
                else:
                    op_binding = self.expression(val_nodes[0], environment)
            spec = self._int_spec(op_binding.type)
            if spec is None or (expected_spec is not None and spec.name != expected_spec.name):
                raise self.fail("type", f"'{name}' requires a fixed-width integer operand", node)
            ret_type = _apps(res_const, spec.const, ae_const) if is_checked else spec.const
            return _Binding(_app(_constant(f"int_{unary_ops[name]}_{spec.name}"), op_binding.term), ret_type)
        if name in shift_ops:
            if receiver is not None:
                if len(val_nodes) != 1:
                    raise self.fail("type", f"'{name}' expects 1 shift-count argument when called on a receiver", node)
                lhs_binding = receiver
                count_node = val_nodes[0]
            else:
                if len(val_nodes) != 2:
                    raise self.fail("type", f"'{name}' expects (value, count) arguments, got {len(val_nodes)}", node)
                if expected_spec is not None:
                    lhs_binding = _Binding(
                        self.check(val_nodes[0], expected_spec.const, environment), expected_spec.const
                    )
                else:
                    lhs_binding = self.expression(val_nodes[0], environment)
                count_node = val_nodes[1]
            spec = self._int_spec(lhs_binding.type)
            if spec is None or (expected_spec is not None and spec.name != expected_spec.name):
                raise self.fail("type", f"'{name}' requires a fixed-width integer value operand", node)
            count_term = self.check(count_node, _USIZE, environment)
            if not is_checked:
                facts = self._expand_bool_facts([*self.active_facts, *self._fact_bool_terms((), environment)])
                c_lo, c_hi, _ = self._term_bounds(count_term, _INT_SPECS["usize"], facts)
                if c_lo <= c_hi:
                    count_ok = c_lo >= 0 and (
                        c_hi < spec.bits
                        or self._prove_comparison(
                            "lt",
                            _INT_SPECS["usize"],
                            count_term,
                            _int_term(_INT_SPECS["usize"], spec.bits),
                            facts,
                        )
                    )
                    if not count_ok:
                        raise self.fail(
                            "type",
                            f"'{name}' on '{spec.name}' requires shift count < {spec.bits}; "
                            f"prove count < {spec.bits} or use Checked{name.removeprefix('Wrapping')}",
                            node,
                        )
                    if name == "ShiftLeft":
                        v_lo, v_hi, _ = self._term_bounds(lhs_binding.term, spec, facts)
                        eff_lo = max(0, c_lo)
                        eff_hi = min(c_hi, spec.bits - 1)
                        shifted = (v_lo << eff_lo, v_lo << eff_hi, v_hi << eff_lo, v_hi << eff_hi)
                        s_lo, s_hi = min(shifted), max(shifted)
                        if not (spec.min_val <= s_lo and s_hi <= spec.max_val):
                            raise self.fail(
                                "type",
                                f"ShiftLeft on '{spec.name}' may overflow ({s_lo}..{s_hi} is not within {spec.min_val}..{spec.max_val}); "
                                "prove the range or use WrappingShiftLeft or CheckedShiftLeft",
                                node,
                            )
                return self._certify_word_operation(shift_ops[name], spec, (lhs_binding.term, count_term), environment, node)
            ret_type = _apps(res_const, spec.const, ae_const)
            return _Binding(_apps(_constant(f"int_{shift_ops[name]}_{spec.name}"), lhs_binding.term, count_term), ret_type)
        # Binary total/checked arithmetic
        if receiver is not None:
            if len(val_nodes) != 1:
                raise self.fail("type", f"'{name}' expects 1 right-hand argument when called on a receiver", node)
            lhs_b = receiver
            rhs_b = _Binding(self.check(val_nodes[0], lhs_b.type, environment), lhs_b.type)
        else:
            if len(val_nodes) != 2:
                raise self.fail("type", f"'{name}' expects 2 integer arguments, got {len(val_nodes)}", node)
            if expected_spec is not None:
                lhs_b = _Binding(self.check(val_nodes[0], expected_spec.const, environment), expected_spec.const)
                rhs_b = _Binding(self.check(val_nodes[1], expected_spec.const, environment), expected_spec.const)
            elif self._is_unsuffixed_int_expr(val_nodes[0]) and not self._is_unsuffixed_int_expr(val_nodes[1]):
                rhs_b = self.expression(val_nodes[1], environment)
                lhs_b = _Binding(self.check(val_nodes[0], rhs_b.type, environment), rhs_b.type)
            elif self._is_unsuffixed_int_expr(val_nodes[1]) and not self._is_unsuffixed_int_expr(val_nodes[0]):
                lhs_b = self.expression(val_nodes[0], environment)
                rhs_b = _Binding(self.check(val_nodes[1], lhs_b.type, environment), lhs_b.type)
            else:
                lhs_b = self.expression(val_nodes[0], environment)
                rhs_b = self.expression(val_nodes[1], environment)
        self.unify(lhs_b.type, rhs_b.type)
        spec = self._int_spec(lhs_b.type)
        if spec is None or (expected_spec is not None and spec.name != expected_spec.name):
            raise self.fail("type", f"'{name}' requires fixed-width integer operands", node)
        ret_type = _apps(res_const, spec.const, ae_const) if is_checked else spec.const
        if name == "CheckedAdd":
            checked_operation(self, node, environment, ((lhs_b.term, spec), (rhs_b.term, spec)), spec, name)
        return _Binding(
            _apps(_constant(f"int_{binary_ops[name]}_{spec.name}"), lhs_b.term, rhs_b.term), ret_type
        )
