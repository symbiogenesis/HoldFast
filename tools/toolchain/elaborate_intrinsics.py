# SPDX-License-Identifier: Apache-2.0
"""Span, Seq, Slots, fixed-width integer intrinsics, and expression elaboration for HoldFast."""

from collections import deque
from dataclasses import replace
from typing import TYPE_CHECKING, Literal, cast

from toolchain import elaborate_refinements, loans
from toolchain.ast import DiagnosticRule, HoldFastError
from toolchain.elaborate_flow_lints import checked_operation, report, short_circuit
from toolchain.elaborate_holes import WordClause, observe_clause, word_observer
from toolchain.elaborate_solver import _NEGATE_INT_FLIP, _NEGATE_NAT_FLIP
from toolchain.elaborate_types import (
    _BOOL,
    _CHAR,
    _INT_INTRINSICS,
    _INT_SPECS,
    _NAT,
    _PROP,
    _SORT,
    _U8,
    _UNIT,
    _USIZE,
    _WORD_SPAN_ELEMENTS,
    Node,
    _allows_from_conversion,
    _app,
    _apps,
    _Binding,
    _constant,
    _IndexedLocalBorrow,
    _int_term,
    _InterfaceInfo,
    _InterfaceMethodSpec,
    _IntSpec,
    _parse_numeric_magnitude,
    _RecordInfo,
    _RecordMethod,
    _Term,
    _term,
    runtime_site,
)
from toolchain.package_navigation import Site

if TYPE_CHECKING:
    from collections.abc import Callable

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

    def _interface_type_receiver(
        self: _Elaborator, receiver: Node, environment: dict[str, _Binding],
    ) -> _Term | None:
        base = self.node(receiver["value"]) if receiver["kind"] == "generic_application" else receiver
        name = self._dotted_member_path(base)
        if name is None or ("." in name and name.split(".", 1)[0] in environment):
            return None
        binding = environment.get(name, self.globals.get(name))
        if binding is None:
            return None
        arguments = self.nodes(receiver["arguments"]) if receiver["kind"] == "generic_application" else []
        kind = self.whnf(binding.type)
        for _ in arguments:
            if kind.kind != "pi":
                return None
            kind = self.whnf(kind.args[1])
        if kind.kind != "sort":
            return None
        name_node = cast("Node", base["name"])
        type_node = {"kind": "type", "name": {**name_node, "text": name},
                     "arguments": arguments, "span": receiver["span"]}
        result = self.type(type_node, environment)
        if self.navigation is not None:
            head, _ = self.spine(self.resolve(binding.term))
            self.navigation.reference(self.module_name, name_node, head.value)
        return result

    def _select_interface_method_call(
        self: _Elaborator,
        node: Node,
        implementing_type: _Term,
        method: str,
        gen_args: list[Node],
        receiver: _Binding | None,
        call_args: list[Node],
        environment: dict[str, _Binding],
    ) -> _Binding | None:
        arity = len(call_args) + (receiver is not None)
        candidates: list[_InterfaceInfo] = []
        for iface in {value.name: value for value in self.interfaces.values()}.values():
            spec = iface.methods.get(method)
            if spec is None or (0 if spec.nullary else len(spec.param_vars)) != arity:
                continue
            with self.speculative_metas():
                available = any(
                    name == iface.name and method in witness and self._try_unify(args[0], implementing_type)
                    for (name, args), witness in self.active_interface_witnesses.items()
                ) or any(
                    self._match_impl_arguments(instance, (implementing_type,), environment) is not None
                    for instance in self.impls.get(iface.name, [])
                )
            if available:
                candidates.append(iface)
        if not candidates:
            return None
        if len(candidates) > 1:
            names = ", ".join(sorted(iface.name for iface in candidates))
            raise self.fail("type", f"ambiguous interface method '{method}' for the implementing type: {names}", node)
        iface = candidates[0]
        return self._elaborate_interface_method_call(
            node, iface, iface.methods[method], implementing_type, gen_args, receiver, call_args, environment,
        )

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

    def _elaborate_interface_method_call(
        self: _Elaborator,
        node: Node,
        iface: _InterfaceInfo,
        mspec: _InterfaceMethodSpec,
        implementing_type: _Term,
        method_gen_args: list[Node],
        pre_evaluated_recv: _Binding | None,
        call_args: list[Node],
        environment: dict[str, _Binding],
        *, cleanup_site: Node | None = None,
    ) -> _Binding:
        self.site = node
        if method_gen_args and len(method_gen_args) != len(mspec.generic_vars):
            raise self.fail(
                "type",
                f"interface method '{mspec.name}' expects {len(mspec.generic_vars)} generic arguments, got {len(method_gen_args)}",
                node,
            )
        type_args = [implementing_type]
        for idx, gv in enumerate(iface.generic_vars[1:], start=1):
            dom = self._instantiate_generic_type(iface.generic_vars[:idx], type_args, self.types[cast("int", gv.value)])
            type_args.append(self.meta(dom, environment))
        m_gen_args: list[_Term] = []
        for idx, mgv in enumerate(mspec.generic_vars):
            dom = self._instantiate_generic_type(
                iface.generic_vars, type_args, self.types[cast("int", mgv.value)]
            )
            dom = self._instantiate_generic_type(mspec.generic_vars[:idx], m_gen_args, dom)
            value = self.argument(method_gen_args[idx], dom, environment) if method_gen_args else self.meta(dom, environment)
            m_gen_args.append(value)
        arg_terms: list[_Term] = []
        effect_arguments = list(call_args)
        loan_targets: dict[int, tuple[Node, _Term]] = {}
        indices: dict[int, _Term] = {}
        shared_indices: dict[int, _Term] = {}
        seen_loan_names: set[str] = set()
        all_arg_var_names: set[str] = set()
        out_loan_names: set[str] = set()
        if mspec.nullary:
            if pre_evaluated_recv is not None or call_args:
                got_n = (1 if pre_evaluated_recv is not None else 0) + len(call_args)
                raise self.fail(
                    "type",
                    f"interface method '{iface.name}.{mspec.name}' expects 0 arguments, got {got_n}",
                    node,
                )
            arg_terms.append(_term("unit"))
            if self.expected_call_type is not None:
                expected_ret = self._instantiate_generic_type(
                    iface.generic_vars, type_args, mspec.return_type
                )
                for mgv, mgt in zip(mspec.generic_vars, m_gen_args, strict=True):
                    expected_ret = self.substitute(expected_ret, cast("int", mgv.value), mgt)
                self._try_unify(expected_ret, self.expected_call_type)
        else:
            total_given = (1 if pre_evaluated_recv is not None else 0) + len(call_args)
            if total_given != len(mspec.param_vars):
                raise self.fail(
                    "type",
                    f"interface method '{iface.name}.{mspec.name}' expects {len(mspec.param_vars)} arguments, got {total_given}",
                    node,
                )
            labeled_seen = False
            for idx, pvar in enumerate(mspec.param_vars):
                p_dom = self._instantiate_generic_type(
                    iface.generic_vars, type_args, self.types[cast("int", pvar.value)]
                )
                for mgv, mgt in zip(mspec.generic_vars, m_gen_args, strict=True):
                    p_dom = self.substitute(p_dom, cast("int", mgv.value), mgt)
                for j in range(idx):
                    p_dom = self.substitute(p_dom, cast("int", mspec.param_vars[j].value), arg_terms[j])
                if idx == 0 and pre_evaluated_recv is not None:
                    receiver_mode = mspec.param_modifiers[0]
                    if receiver_mode == "shared_ref":
                        raise self.fail("type", "a 'shared ref' interface parameter requires a type-qualified call with an explicit 'shared ref' argument", node)
                    if receiver_mode == "owned":
                        raise self.fail("type", "an 'owned' interface parameter requires a type-qualified call with an explicit 'move' argument", node)
                    callee = self.node(node["callee"])
                    if callee["kind"] == "generic_application":
                        callee = self.node(callee["value"])
                    target = self._unwrap_group(self.node(callee["value"]))
                    effect_arguments.insert(0, {"kind": "argument", "span": target["span"], "value": target})
                    if receiver_mode in {"ref", "out", "in"}:
                        self.checked_receivers[tuple(cast("list[int]", node["span"]))] = loans._Receiver(
                            "shared" if receiver_mode == "in" else "exclusive",
                            None,
                            mspec.returns_receiver_loan,
                            two_phase=receiver_mode == "ref",
                        )
                    if receiver_mode in {"ref", "out"}:
                        # A [computed receiver](../../docs/language/loan-analysis.md#two-phase-receiver-trial)
                        # owns a fresh temporary. No reference to it may survive the call.
                        producer = self.node(target["callee"]) if target["kind"] == "call" else None
                        producer_name = (
                            self.name(producer["name"]) if producer is not None and producer["kind"] == "name" else ""
                        )
                        binding = environment.get(producer_name) or self.globals.get(producer_name)
                        signature = self.fn_region_signatures.get(str(binding.term.value)) if binding else None
                        temporary = (
                            receiver_mode == "ref" and target["kind"] == "call"
                            and signature is not None and signature.return_qualifiers.modifier is None
                            and self.in_executable_function and not self.in_inline_proof
                            and not mspec.returns_receiver_loan
                            and self._int_spec(mspec.return_type) is not None
                            and self._type_crosses_modes(pre_evaluated_recv.type, runtime_represented=True)
                        )
                        if target["kind"] == "name":
                            target_name = self.name(target["name"])
                            if target_name in self.readonly_in_params or self._is_readonly_span(environment[target_name].term):
                                raise self.fail("type", f"cannot pass read-only 'in' parameter '{target_name}' as '{receiver_mode}' receiver", target)
                            if target_name in self.frozen_collections:
                                raise self.fail("type", f"cannot pass frozen collection '{target_name}' as '{receiver_mode}' receiver", target)
                            if target_name not in self.mutable_locals:
                                raise self.fail("type", f"a '{receiver_mode}' interface receiver requires a mutable local", target)
                            if receiver_mode == "out":
                                out_loan_names.add(target_name)
                        elif not temporary:
                            self._resolve_local_borrow_target(receiver_mode, target, environment, target)
                        if not temporary:
                            loan_targets[idx] = (target, p_dom)
                    self.unify(pre_evaluated_recv.type, p_dom)
                    if receiver_mode is None:
                        self._check_value_copy(target, pre_evaluated_recv.type)
                    arg_terms.append(pre_evaluated_recv.term)
                    continue
                arg_node = call_args[idx - (1 if pre_evaluated_recv is not None else 0)]
                self.node(arg_node, "argument")
                if arg_node["label"] is not None:
                    if pre_evaluated_recv is not None:
                        raise self.fail(
                            "name",
                            "labeled arguments are not supported on receiver-syntax interface calls",
                            arg_node,
                        )
                    labeled_seen = True
                    lbl = self.name(arg_node["label"])
                    if lbl != mspec.param_labels[idx]:
                        raise self.fail(
                            "name",
                            f"expected argument label '{mspec.param_labels[idx]}', got '{lbl}'",
                            arg_node,
                        )
                elif labeled_seen:
                    raise self.fail(
                        "name",
                        "positional arguments cannot follow a labeled argument",
                        arg_node,
                    )
                p_mod = mspec.param_modifiers[idx]
                is_out_param = p_mod == "out"
                is_ref_param = p_mod == "ref"
                arg_val_node = self._unwrap_group(self.node(arg_node["value"]))
                if arg_val_node["kind"] == "out_variable":
                    if not is_out_param:
                        raise self.fail("type", "inline 'out' local requires an 'out' parameter", arg_val_node)
                    raise self.fail("unsupported", "inline 'out' local requires a checked callee output value", arg_val_node)
                arg_mod = (
                    cast("Node", arg_val_node["operator"]).get("text")
                    if (
                        arg_val_node["kind"] == "unary"
                        and isinstance(arg_val_node.get("operator"), dict)
                        and cast("Node", arg_val_node["operator"]).get("text") in {"ref", "in", "out", "move", "shared_ref"}
                    )
                    else None
                )
                self._check_argument_mode(p_mod, arg_mod, arg_node)
                if arg_mod == "shared_ref":
                    target = self._unwrap_group(self.node(arg_val_node["value"]))
                    if target["kind"] != "name":
                        raise self.fail("unsupported", "'shared ref' interface arguments require a named place", target)
                    name = self.name(target["name"])
                    self._check_shared_ref_target(name, environment, target)
                    if name in all_arg_var_names:
                        raise self.fail("type", f"overlapping loan for '{name}' in call", arg_node)
                    seen_loan_names.add(name)
                    all_arg_var_names.add(name)
                    loan_targets[idx] = (target, p_dom)
                    borrowed = self.expression(target, environment)
                    self.unify(borrowed.type, p_dom)
                    arg_terms.append(borrowed.term)
                    continue
                if arg_mod == "out":
                    arg_ident_node = self._unwrap_group(self.node(arg_val_node["value"]))
                    if arg_ident_node["kind"] != "name":
                        raise self.fail(
                            "type", "'out' argument target must be a mutable local or loan variable", arg_node
                        )
                    arg_vname = self.name(arg_ident_node["name"])
                    if arg_vname not in self.mutable_locals:
                        raise self.fail(
                            "type", f"cannot pass immutable binding '{arg_vname}' as an 'out' argument", arg_node
                        )
                    if arg_vname in all_arg_var_names:
                        raise self.fail("type", f"overlapping loan for '{arg_vname}' in call", arg_node)
                    seen_loan_names.add(arg_vname)
                    all_arg_var_names.add(arg_vname)
                    out_loan_names.add(arg_vname)
                    target_b = self.lookup(arg_vname, environment)
                    self.site = arg_node
                    self.unify(target_b.type, p_dom)
                    arg_terms.append(target_b.term)
                    loan_targets[idx] = (arg_ident_node, p_dom)
                else:
                    arg_ident_node = (
                        self._unwrap_group(self.node(arg_val_node["value"]))
                        if arg_mod in {"ref", "in", "move"}
                        else arg_val_node
                    )
                    if arg_mod in {"ref", "in"} and arg_ident_node["kind"] == "index":
                        if is_ref_param:
                            element, indices[idx] = self._indexed_call_loan(arg_ident_node, environment)
                            loan_targets[idx] = (arg_ident_node, p_dom)
                        else:
                            named = self._unwrap_group(self.node(arg_ident_node["value"]))["kind"] == "name"
                            element, index = self._read_indexed_place(arg_ident_node, environment, check_view=not named)
                            if named:
                                shared_indices[idx] = index.term
                        self.unify(element.type, p_dom)
                        arg_terms.append(element.term)
                        continue
                    if is_ref_param and arg_ident_node["kind"] != "name":
                        self._resolve_local_borrow_target("ref", arg_ident_node, environment, arg_node)
                        loan_targets[idx] = (arg_ident_node, p_dom)
                    if arg_ident_node["kind"] == "name":
                        arg_vname = self.name(arg_ident_node["name"])
                        if is_ref_param or arg_mod == "ref":
                            if arg_vname not in self.mutable_locals:
                                raise self.fail(
                                    "type",
                                    f"cannot pass immutable binding '{arg_vname}' as a 'ref' argument",
                                    arg_node,
                                )
                            if arg_vname in all_arg_var_names:
                                raise self.fail("type", f"overlapping loan for '{arg_vname}' in call", arg_node)
                            seen_loan_names.add(arg_vname)
                            loan_targets[idx] = (arg_ident_node, p_dom)
                        elif arg_mod == "move":
                            if arg_vname in all_arg_var_names:
                                raise self.fail(
                                    "type",
                                    f"cannot use or borrow '{arg_vname}' after it was moved in the same call (use-after-owner-move)",
                                    arg_node,
                                )
                            seen_loan_names.add(arg_vname)
                        elif arg_vname in seen_loan_names:
                            raise self.fail("type", f"overlapping loan for '{arg_vname}' in call", arg_node)
                        all_arg_var_names.add(arg_vname)
                    val_node = (
                        arg_ident_node
                        if arg_mod in {"ref", "in"}
                        else self.node(arg_node["value"])
                    )
                    if self.whnf(p_dom).kind == "meta" or arg_mod in {"ref", "in"}:
                        arg_b = self.expression(val_node, environment)
                        self.unify(p_dom, arg_b.type)
                        if arg_mod is None:
                            self._check_value_copy(val_node, arg_b.type)
                        arg_terms.append(arg_b.term)
                    else:
                        arg_terms.append(self.check(val_node, p_dom, environment))
        resolved_targs = tuple(self.whnf(t) for t in type_args)
        concrete_assoc = self.impl_assoc_types.get((iface.name, resolved_targs))
        if concrete_assoc is None:
            for (iname, targs), assoc_map in self.impl_assoc_types.items():
                if iname == iface.name and len(targs) == len(resolved_targs) and all(
                    self._try_unify(t1, t2) for t1, t2 in zip(targs, resolved_targs, strict=True)
                ):
                    concrete_assoc = assoc_map
                    break
        assoc_specs = self.interface_assoc_types.get(iface.name, {})
        if self.expected_call_type is not None:
            expected_ret = self._instantiate_generic_type(iface.generic_vars, type_args, mspec.return_type)
            for mgv, mgt in zip(mspec.generic_vars, m_gen_args, strict=True):
                expected_ret = self.substitute(expected_ret, cast("int", mgv.value), mgt)
            for j, pv in enumerate(mspec.param_vars):
                expected_ret = self.substitute(expected_ret, cast("int", pv.value), arg_terms[j])
            if concrete_assoc is not None:
                for aname, aspec in assoc_specs.items():
                    if aspec.abstract_var.kind == "var" and aname in concrete_assoc:
                        expected_ret = self.substitute(
                            expected_ret, cast("int", aspec.abstract_var.value), concrete_assoc[aname].rhs_type
                        )
            self._try_unify(expected_ret, self.expected_call_type)
        offset = int(pre_evaluated_recv is not None)
        self._check_indexed_call_loans(
            call_args, {i - offset: pos for i, pos in indices.items()},
            {i - offset: pos for i, pos in shared_indices.items()}, environment,
        )
        witness_dict, ensures_dict = self._resolve_single_interface_witness(
            iface.name, resolved_targs, environment, node
        )
        fn_term = witness_dict[mspec.name].term
        if self.navigation is not None:
            callee = self._unwrap_group(self.node(node["callee"]))
            if callee["kind"] == "generic_application":
                callee = self._unwrap_group(self.node(callee["value"]))
            if callee["kind"] in {"name", "member"}:
                self.navigation.references.add((Site.at(self.module_name, cast("Node", callee["name"])),
                                                self.navigation.methods[iface.name, mspec.name]))
        all_spec_vars = [*iface.generic_vars, *mspec.generic_vars, *mspec.param_vars]
        all_call_vals = [*resolved_targs, *m_gen_args, *arg_terms]
        for _, req_t in mspec.preconditions:
            inst_req = req_t
            for sv, cv in zip(all_spec_vars, all_call_vals, strict=True):
                inst_req = self.substitute(inst_req, cast("int", sv.value), cv)
            self._check_precondition_term(inst_req, environment, node)
        fn_head, fn_partial_args = self.spine(self.resolve(fn_term))
        emitted = str(fn_head.value)
        known = fn_head.kind == "const" and emitted in self.local_effect_invocations
        if fn_head.kind == "const":
            self._record_runtime_call_target(cleanup_site or node, emitted)
        if (known and cleanup_site is not None and self._contains_borrow_or_region_type(implementing_type)
                and (self.callable_effect_reads[emitted] or self.callable_effect_writes[emitted])):
            known = False
        if known:
            self._check_call_effects(fn_head, [*fn_partial_args, *m_gen_args], effect_arguments, arg_terms, node)
            for index in self.callable_effect_reads[emitted]:
                self._note_runtime_access(effect_arguments[index], self.runtime_reads)
            if pre_evaluated_recv is not None and 0 in self.callable_effect_writes[emitted]:
                receiver_site = tuple(cast("list[int]", node["span"]))
                resolved = self.checked_receivers.get(receiver_site)
                if resolved is not None and resolved.two_phase:
                    self.checked_receivers[receiver_site] = replace(resolved, projections=((),))
        elif not self.in_inline_proof:
            if self.static_forbidden is not None:
                raise self.fail("type", "static evaluation requires a call with an empty effect footprint", node)
            self.static_effect_sites.append(node)
            if (self.active_effect_calls is not None or self.inferred_effect_calls is not None
                    or self.active_forbidden_rules or self.in_effects_block):
                self._unresolved_effect_call(
                    f"interface dispatch to '{mspec.name}' requires a checked closed footprint for this implementation", node,
                )
        res_term = _apps(fn_term, *m_gen_args)
        for index, arg in enumerate(arg_terms):
            res_term = _app(res_term, arg)
            if (known and index < len(effect_arguments) and mspec.param_modifiers[index] in {"in", "ref", "shared_ref"}
                    and index not in self.callable_effect_reads[emitted] and index not in self.callable_effect_writes[emitted]):
                place = self._unwrap_group(self.node(effect_arguments[index]["value"]))
                if place["kind"] == "unary":
                    place = self._unwrap_group(self.node(place["value"]))
                if place["kind"] == "name":
                    if cleanup_site is None:
                        self.unread_loan_sites.add(runtime_site(place))
                    self.unread_loan_applications.add(res_term)
        res_type = mspec.return_type
        for sv, cv in zip(all_spec_vars, all_call_vals, strict=True):
            res_type = self.substitute(res_type, cast("int", sv.value), cv)
        if concrete_assoc is not None:
            for aname, aspec in assoc_specs.items():
                if aspec.abstract_var.kind == "var" and aname in concrete_assoc:
                    res_type = self.substitute(
                        res_type, cast("int", aspec.abstract_var.value), concrete_assoc[aname].rhs_type
                    )
        for vname in out_loan_names:
            self.uninitialized_out_params.discard(vname)
        u_param_ids: tuple[int, ...] = ()
        idx_to_term: dict[int, _Term] = {}
        if fn_head.kind == "const" and isinstance(fn_head.value, str):
            u_param_ids, idx_to_term = self.callable_ref_updates.get(fn_head.value, ((), {}))
        full_call_args = [*fn_partial_args, *m_gen_args, *arg_terms]
        prophecy_owners: list[str] = []
        for idx, (t_node, t_dom) in loan_targets.items():
            if t_node["kind"] == "name":
                prophecy_owners.append(self.name(t_node["name"]))
            if known and idx not in self.callable_effect_writes[emitted]:
                continue
            if idx in idx_to_term and len(full_call_args) >= len(u_param_ids):
                upd_term = idx_to_term[idx]
                for pid, aval in zip(u_param_ids, full_call_args, strict=False):
                    upd_term = self.substitute(upd_term, pid, aval)
            else:
                upd_term = self.fresh(t_dom)
            self._record_call_update(t_node, _Binding(upd_term, t_dom), index=indices.get(idx))
        if mspec.name in ensures_dict:
            rem_m_ids, ens_props = ensures_dict[mspec.name]
            rem_vals = [*m_gen_args, *arg_terms]
            for ens_t in ens_props:
                inst_ens = ens_t
                for pid, aval in zip(rem_m_ids, rem_vals, strict=True):
                    inst_ens = self.substitute(inst_ens, pid, aval)
                self.active_facts.append(self.whnf(inst_ens))
        if prophecy_owners and self._is_prophecy_pair_type(res_type) is not None:
            self._record_prophecy_call_result(res_term, res_type, tuple(prophecy_owners), False)
            if offset == 0 and len(loan_targets) == len(prophecy_owners) == 1 and concrete_assoc is not None:
                [owner_index] = loan_targets
                if mspec.param_modifiers[owner_index] == "ref" and any(
                    assoc_specs[name].abstract_var == mspec.return_type and definition.qual.modifier == "ref"
                    for name, definition in concrete_assoc.items() if name in assoc_specs
                ):
                    self.checked_returned_ref_args[tuple(cast("list[int]", node["span"]))] = owner_index
        return _Binding(res_term, res_type)

    def _elaborate_record_method_call(
        self: _Elaborator,
        node: Node,
        rinfo: _RecordInfo,
        rmethod: _RecordMethod,
        rec_targs: list[_Term],
        recv_b: _Binding,
        gen_args: list[Node],
        call_args: list[Node],
        environment: dict[str, _Binding],
        recv_node: Node | None = None,
    ) -> _Binding:
        self.site = node
        receiver_post = rmethod.receiver_post_const
        if receiver_post is not None and recv_node is None:
            raise self.fail("unsupported", "an exclusive receiver view call requires a value receiver", node)
        if recv_node is not None:
            self.checked_receivers[tuple(cast("list[int]", node["span"]))] = loans._Receiver(
                "exclusive" if receiver_post is not None else "shared", None, rmethod.returns_receiver_loan,
                two_phase=receiver_post is not None,
                scalar_result=bool(rmethod.receiver_fields),
                projections=tuple((name,) for name in rmethod.receiver_fields) or None,
            )
            if rmethod.reads_receiver:
                self._note_runtime_access(recv_node, self.runtime_reads)
            unwrapped_recv = self._unwrap_group(recv_node)
            if receiver_post is not None:
                if not self.in_executable_function or unwrapped_recv["kind"] != "name":
                    raise self.fail("unsupported", "an exclusive receiver view call requires a named mutable receiver", recv_node)
                if self.name(unwrapped_recv["name"]) in self.indexed_local_borrows:
                    raise self.fail("unsupported", "exclusive receiver view writeback through an indexed loan is unsupported", recv_node)
                self._resolve_local_borrow_target("ref", unwrapped_recv, environment, recv_node)
            if unwrapped_recv["kind"] == "name":
                r_vname = self.name(unwrapped_recv["name"])
                lifted_set = self.lifted_invariants.get(r_vname)
                if lifted_set is not None and len(lifted_set) > 0:
                    clause_n = min(lifted_set)
                    raise self.fail(
                        "type",
                        f"cannot call method on record '{r_vname}' while invariant '{clause_n}' is lifted",
                        node,
                    )
        term = rmethod.binding.term
        value_type = rmethod.binding.type
        for r_targ in rec_targs:
            value_type = self.whnf(value_type)
            if value_type.kind != "pi":
                raise self.fail("type", "invalid record method generic telescope", node)
            term = _app(term, r_targ)
            value_type = self.substitute(value_type.args[1], cast("int", value_type.value), r_targ)
        if gen_args and len(gen_args) != rmethod.method_generics:
            raise self.fail(
                "type",
                f"expected {rmethod.method_generics} explicit generic arguments on '{rinfo.name}.{rmethod.name}', got {len(gen_args)}",
                node,
            )
        for idx in range(rmethod.method_generics):
            value_type = self.whnf(value_type)
            if value_type.kind != "pi":
                raise self.fail("type", "invalid record method generic telescope", node)
            domain = value_type.args[0]
            g_arg = self.argument(gen_args[idx], domain, environment) if gen_args else self.meta(domain, environment)
            term = _app(term, g_arg)
            value_type = self.substitute(value_type.args[1], cast("int", value_type.value), g_arg)
        value_type = self.whnf(value_type)
        if value_type.kind != "pi":
            raise self.fail("type", "invalid record method receiver parameter", node)
        term = _app(term, recv_b.term)
        if (recv_node is not None and rmethod.method_const in self.callable_has_effects
                and not rmethod.reads_receiver and not rmethod.writes_receiver):
            place = self._unwrap_group(recv_node)
            if place["kind"] == "name":
                self.unread_loan_sites.add(runtime_site(place))
                self.unread_loan_applications.add(term)
        value_type = self.substitute(value_type.args[1], cast("int", value_type.value), recv_b.term)
        if not call_args and rmethod.method_const in self.callable_preconditions:
            _, partial_args = self.spine(term)
            full_args = [*partial_args, _term("unit")]
            for param_ids, req_term in self.callable_preconditions[rmethod.method_const]:
                if len(full_args) >= len(param_ids):
                    inst_req = req_term
                    for pid, arg_val in zip(param_ids, full_args, strict=False):
                        inst_req = self.substitute(inst_req, pid, arg_val)
                    self._check_precondition_term(inst_req, environment, node)
        result = self.apply(_Binding(term, value_type), call_args, environment)
        if receiver_post is not None and recv_node is not None:
            head, args = self.spine(self.resolve(result.term))
            if head != _constant(rmethod.method_const) or len(call_args) != len(rmethod.param_labels):
                raise self.fail("unsupported", "an exclusive receiver view call requires all runtime arguments", node)
            post = _apps(_constant(receiver_post), *args)
            for index, record_field in enumerate(rinfo.fields):
                if record_field.name not in rmethod.receiver_fields:
                    continue
                target = {"kind": "member", "value": recv_node, "span": recv_node["span"],
                          "name": {"text": record_field.name, "span": recv_node["span"]}}
                post_field = _apps(_constant(record_field.proj_const), *rec_targs, post)
                field_type = self._instantiate_record_field_type(rinfo, rec_targs, index, post)
                self._record_call_update(target, _Binding(post_field, field_type), writes=rmethod.writes_receiver)
        if len(call_args) == len(rmethod.param_labels):
            self._record_runtime_call_target(node, rmethod.method_const)
        return result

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

    def expression(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], *, standalone_call: bool = False
    ) -> _Binding:
        if self.in_executable_function and not self.in_inline_proof and self.last_call_updates:
            with self._operand_environment(environment, node) as current:
                return self.expression(node, current, standalone_call=standalone_call)
        binding = self._expression(node, environment, standalone_call=standalone_call)
        if self.in_executable_function and not self.in_inline_proof:
            self._note_runtime_type(node, binding.type)
        if self.specification_values:
            resolved, _ = self.spine(self.resolve(binding.term))
            if resolved.kind == "const" and str(resolved.value) in self.specification_values:
                self.phase_uses.append((node, self.specification_values[str(resolved.value)]))
        if binding.type.kind != "pi":
            return binding
        signature = binding.type
        while signature.kind == "pi":
            if cast("int", signature.value) in self.fn_contracts:
                raise self.fail("unsupported", "a higher-order callable with a contracted Fn parameter requires a direct call", node)
            signature = self.whnf(signature.args[1])
        head, supplied = self.spine(self.resolve(binding.term))
        if head.kind == "const":
            if self._has_static_effects(str(head.value)):
                self.static_effect_sites.append(node)
            requirements = self.callable_preconditions.get(str(head.value), [])
            record = self.records_by_ctor.get(str(head.value))
            if record is not None and record.invariants:
                raise self.fail("type", "a constructor with invariants requires a direct call or a checked wrapper", node)
        elif head.kind == "var":
            requirements = self.var_preconditions.get(cast("int", head.value), [])
        else:
            return binding
        for parameters, requirement in requirements:
            if len(supplied) >= len(parameters):
                continue
            remaining = self.whnf(binding.type)
            values = list(supplied)
            for _ in parameters[len(supplied):]:
                if remaining.kind != "pi":
                    raise self.fail("type", "callable adaptation requires a complete parameter telescope", node)
                fresh = self.fresh(remaining.args[0])
                values.append(fresh)
                remaining = self.whnf(self.substitute(remaining.args[1], cast("int", remaining.value), fresh))
            instantiated = requirement
            for parameter, argument in zip(parameters, values, strict=True):
                instantiated = self.substitute(instantiated, parameter, argument)
            try:
                self._check_precondition_term(instantiated, environment, node)
            except HoldFastError as error:
                if error.kind != "type":
                    raise
                raise self.fail("type", "callback precondition is stronger than the Fn signature: use a checked wrapper", node) from error
        return binding

    def _expression(
        self: _Elaborator, node: Node, environment: dict[str, _Binding], *, standalone_call: bool = False
    ) -> _Binding:
        self.tick()
        self.site = node
        kind = node["kind"]
        if kind == "guard_scope":
            return self.expression(self.node(node["value"]), self._guard_environment(node, environment))
        if kind == "guard_proposition":
            return _Binding(self.asserted_proposition(self.node(node["value"]), environment), _PROP)
        if kind == "guard_block_state":
            return self._guard_block_state(node, environment)
        if kind == "guard_return":
            result = self.branch(self.node(node["body"]), environment, cast("_Term | None", node["expected"]),
                                 facts=cast("tuple[_Binding, ...]", node["facts"]))
            return self._pack_guard_state(cast("tuple[str, ...]", node["mutable"]), self.final_ref_bindings, result)
        if kind == "guard_resume":
            resume = cast("Callable[[bool, dict[str, _Binding]], _Term]", node["resume"])
            return _Binding(resume(cast("bool", node["truth"]), environment), cast("_Term", node["type"]))
        if kind == "nat":
            mag = _parse_numeric_magnitude(cast("str", node["value"]))
            suffix = cast("str", node["suffix"])
            if suffix:
                canonical = "u8" if suffix == "byte" else suffix
                spec = _INT_SPECS.get(canonical)
                if spec is None:
                    raise self.fail("type", f"unknown integer literal suffix '{suffix}'", node)
                if not spec.min_val <= mag <= spec.max_val:
                    raise self.fail(
                        "type",
                        f"integer literal {mag} is out of range for '{spec.name}' ({spec.min_val}..{spec.max_val})",
                        node,
                    )
                return _Binding(_int_term(spec, mag), spec.const)
            return _Binding(_term("nat", value=mag), _NAT)
        if kind == "hole":
            if self.hole_inspection is not None:
                return self.hole_inspection.observe(node, None, environment)
            raise self.fail("inference", "unfinished named proof hole; provide an explicit term")
        if kind == "bool":
            return _Binding(_term("bool", value=int(cast("bool", node["value"]))), _BOOL)
        if kind == "character":
            cp = self._decode_char_literal(cast("str", node["value"]), node)
            return _Binding(_term("char", value=cp), _CHAR)
        if kind == "unit":
            return _Binding(_term("unit"), _UNIT)
        if kind == "index":
            return self._elaborate_index(node, environment)
        if kind == "string":
            return self._bytes_binding(self._decode_string_literal(cast("str", node["value"]), node))
        if kind == "interpolated_string":
            raise self.fail(
                "type",
                "interpolated format template requires a .Write(...) destination buffer",
                node,
            )
        if kind == "member":
            recv_node = self.node(node["value"])
            member_name = self.name(node["name"])
            type_spec = self._resolve_int_type_receiver(recv_node, environment)
            if type_spec is not None:
                if member_name == "Min":
                    return _Binding(_int_term(type_spec, type_spec.min_val), type_spec.const)
                if member_name == "Max":
                    return _Binding(_int_term(type_spec, type_spec.max_val), type_spec.const)
                if member_name == "Bits":
                    return _Binding(_term("nat", value=type_spec.bits), _NAT)
                raise self.fail(
                    "name", f"integer type '{type_spec.name}' has no associated member '{member_name}'", node
                )
            full_path = self._dotted_member_path(node)
            if full_path is not None and full_path in self.inaccessible_private_symbols:
                mod_origin = self.inaccessible_private_symbols[full_path]
                raise self.fail(
                    "name",
                    f"cannot access private declaration '{full_path}' from module '{mod_origin}'",
                    node,
                )
            if (
                full_path is not None
                and full_path in self.globals
                and full_path.split(".", 1)[0] not in environment
            ):
                if full_path in self.union_ctors and not self.union_ctors[full_path][1].fields:
                    return self.apply(self.lookup(full_path, environment), [], environment)
                qualified = self.lookup(full_path, environment)
                if self.navigation is not None:
                    head, _ = self.spine(self.resolve(qualified.term))
                    self.navigation.reference(self.module_name, node["name"], head.value)
                return qualified
            self._check_missing_export(node, environment)
            prev_suppress = self._suppress_moved_owner_check
            if (member_path := self._split_member_path(node)) is not None:
                self._check_path_not_moved(member_path[0], member_path[1], node)
                self._suppress_moved_owner_check = member_path[0]
            try:
                receiver = self.expression(recv_node, environment)
            finally:
                self._suppress_moved_owner_check = prev_suppress
            if self.in_executable_function and self._dotted_member_path(self._unwrap_group(recv_node)) is None:
                paths = self._result_paths("", receiver.type)
                selected = f".{member_name}"
                if any(path != selected and not path.startswith(selected + ".") for path in paths):
                    raise self.fail("type", "unexamined Result in temporary receiver: bind it before selecting a field", recv_node)
            return self._project_member(receiver, member_name, node, environment)
        if kind in {"name", "operator"}:
            name = self.operator(node["name"]) if kind == "operator" else self.name(node["name"])
            if kind == "name" and self.in_executable_function and not self.in_inline_proof and name in environment:
                self.runtime_local_name_sites.add(runtime_site(node))
            if kind == "name" and name in self.uninitialized_out_params:
                raise self.fail("type", f"cannot read uninitialized 'out' parameter '{name}'", node)
            if kind == "name" and name != self._suppress_moved_owner_check:
                self._check_path_not_moved(name, (), node)
            if kind == "name" and name in self.invalidated_prophecy_borrows:
                raise self.fail(
                    "type",
                    f"cannot use returned borrow '{name}' after owner '{self.invalidated_prophecy_borrows[name]}' was mutated (conflicting-access)",
                    node,
                )
            if name == "Type":
                return _Binding(_SORT, _term("sort", value=1))
            if name == "Prop":
                return _Binding(_PROP, _SORT)
            if name == "_":
                value_type = self.meta(_SORT, environment)
                return _Binding(self.meta(value_type, environment), value_type)
            if kind == "name" and name not in environment and name in self.records:
                if self.static_forbidden is not None and id(self.records[name].ctor_binding) in self.static_forbidden:
                    raise self.fail("type", f"constant initializer depends on nonstatic binding '{name}'")
                return self.instantiate(self.records[name].ctor_binding, environment)
            if kind == "name" and name not in environment and name in self.union_ctors and not self.union_ctors[name][1].fields:
                return self.apply(self.lookup(name, environment), [], environment)
            found = self.lookup(name, environment)
            if self.navigation is not None:
                head, _ = self.spine(self.resolve(found.term))
                if head.kind in {"var", "const"}:
                    self.navigation.reference(self.module_name, node["name"], head.value)
            if found.term.kind == "var" and cast("int", found.term.value) in self.ghost_parameters:
                self.phase_uses.append((node, f"erased parameter '{name}' cannot determine an executable value"))
            if kind == "name" and name in environment and name in self.local_borrows:
                _mode, owner_name, field_path = self.local_borrows[name]
                if owner_name in environment:
                    return self._project_borrow_binding(owner_name, field_path, environment, node)
            return found
        if kind == "group":
            return self.expression(self.node(node["value"]), environment)
        if kind == "type_expression":
            value = self.type(self.node(node["type"]), environment)
            return _Binding(value, self.infer(value))
        if kind == "tuple":
            elements = self.nodes(node["values"])
            values = [self.expression(value, environment) for value in elements]
            for element, binding in zip(elements, values, strict=True):
                self._check_value_copy(element, binding.type)
            if len(values) < 2:
                raise self.fail("protocol", "a product requires at least two components")
            result = values[-1]
            for value in reversed(values[:-1]):
                result = _Binding(_term("pair", value.type, result.type, value.term, result.term), _term("prod", value.type, result.type))
            return result
        if kind == "generic_application":
            target = self.node(node["value"])
            target_name = self._dotted_member_path(target)
            if target_name is None:
                raise self.fail("unsupported", "explicit generics require a declared callable name")
            if target["kind"] == "member":
                prefix = target_name.split(".", 1)[0]
                if prefix in environment or (target_name not in self.records and prefix not in self.module_aliases):
                    raise self.fail("unsupported", "explicit generics require a declared callable name", target)
            if target_name not in environment and target_name in self.records:
                binding = self.records[target_name].ctor_binding
            else:
                binding = self.lookup(target_name, environment, raw=True)
                if target["kind"] == "member" and not binding.generics:
                    raise self.fail("unsupported", "explicit generics require a generic declaration", target)
            instantiated = self.instantiate(binding, environment, self.nodes(node["arguments"]))
            if self.navigation is not None:
                head, _ = self.spine(self.resolve(binding.term))
                self.navigation.reference(self.module_name, target["name"], head.value)
            if target_name not in environment and target_name in self.union_ctors and not self.union_ctors[target_name][1].fields:
                return self.apply(instantiated, [], environment)
            return instantiated
        if kind == "call":
            callee = self.node(node["callee"])
            call_args = self.nodes(node["arguments"])
            declared: set[str] = set()
            for arg in call_args:
                target = self.node(arg["value"])
                if target["kind"] == "out_variable":
                    if not standalone_call:
                        raise self.fail("type", "inline 'out' local requires a standalone call statement", target)
                    name = self.name(target["name"])
                    if name == "_":
                        raise self.fail("name", "inline 'out' local requires a named output local", target)
                    if name in environment or name in declared:
                        raise self.fail("name", f"inline 'out' local requires a fresh local name; '{name}' is already bound", target)
                    declared.add(name)
            if callee["kind"] == "generic_application":
                base_callee = self.node(callee["value"])
                gen_args = self.nodes(callee["arguments"])
            else:
                base_callee = callee
                gen_args = []
            if base_callee["kind"] == "member":
                self.checked_receivers[tuple(cast("list[int]", node["span"]))] = None
                full_callee_path = self._dotted_member_path(base_callee)
                if (
                    full_callee_path is not None
                    and full_callee_path in self.union_ctors
                    and full_callee_path.split(".", 1)[0] not in environment
                    and not self.union_ctors[full_callee_path][1].fields
                ):
                    raise self.fail(
                        "type",
                        f"nullary union constructor '{full_callee_path}' must be written bare without '()' (write '{full_callee_path}')",
                        node,
                    )
                if (
                    full_callee_path is not None
                    and full_callee_path.split(".", 1)[0] not in environment
                    and (full_callee_path in self.globals or full_callee_path in self.inaccessible_private_symbols)
                ):
                    if callee["kind"] == "member" and full_callee_path in self.records:
                        binding = self.records[full_callee_path].ctor_binding
                        if self.static_forbidden is not None and id(binding) in self.static_forbidden:
                            raise self.fail("type", f"constant initializer depends on nonstatic binding '{full_callee_path}'")
                        if self.navigation is not None:
                            self.navigation.reference(self.module_name, base_callee["name"], binding.term.value)
                        return self.apply(self.instantiate(binding, environment), call_args, environment)
                    return self.apply(
                        self._expression(self._unwrap_group(callee), environment), call_args, environment, source_call=node,
                    )
                receiver = self.node(base_callee["value"])
                member_name = self.name(base_callee["name"])
                recv_for_method: _Binding | None = None
                iface_receiver = self.node(receiver["value"]) if receiver["kind"] == "generic_application" else receiver
                iface_path = self._dotted_member_path(iface_receiver)
                if iface_path is not None and iface_path.split(".", 1)[0] not in environment:
                    receiver_record = self.records.get(iface_path)
                    record_method = receiver_record.methods.get(member_name) if receiver_record is not None else None
                    if record_method is not None and record_method.receiver_fields:
                        raise self.fail("unsupported", "a named receiver view method requires a value receiver", base_callee)
                if iface_path in self.interfaces and iface_path.split(".", 1)[0] not in environment:
                    raise self.fail("name", "interface calls use the implementing type or a value receiver", node)
                if receiver["kind"] == "name" and self.name(receiver["name"]) == "Seq" and "Seq" not in environment:
                    return self._elaborate_seq_intrinsic(node, member_name, gen_args, call_args, environment)
                if receiver["kind"] == "name" and self.name(receiver["name"]) == "Slots" and "Slots" not in environment:
                    return self._elaborate_slots_intrinsic(node, member_name, gen_args, call_args, environment)
                if receiver["kind"] == "name" and self.name(receiver["name"]) in {"LocalCell", "BorrowCell"} and self.name(receiver["name"]) not in environment:
                    cell_kind = self.name(receiver["name"])
                    self._ensure_cell_prelude(cell_kind)
                    if member_name == "New":
                        if len(call_args) != 1:
                            raise self.fail("type", f"{cell_kind}.New expects 1 value argument", node)
                        self.node(call_args[0], "argument")
                        val_b = self.expression(self.node(call_args[0]["value"]), environment)
                        self._check_cell_value_payload(val_b.type, node)
                        return _Binding(
                            _apps(_constant(f"holdfast_{cell_kind}_New"), val_b.type, val_b.term),
                            _app(_constant(cell_kind), val_b.type),
                        )
                    raise self.fail("name", f"unknown constructor '{cell_kind}.{member_name}'", node)
                dst_spec = None
                char_type = False
                if not gen_args:
                    tb_empty_cap: Node | None = None
                    is_tb_type = False
                    if (
                        receiver["kind"] == "name"
                        and self.name(receiver["name"]) == "TextBuilder"
                        and "TextBuilder" not in environment
                    ):
                        is_tb_type = True
                    elif receiver["kind"] == "generic_application" and "TextBuilder" not in environment:
                        base_recv = self.node(receiver["value"])
                        if base_recv["kind"] == "name" and self.name(base_recv["name"]) == "TextBuilder":
                            is_tb_type = True
                            cap_args = self.nodes(receiver["arguments"])
                            if len(cap_args) != 1:
                                raise self.fail("type", f"TextBuilder expects 1 capacity argument, got {len(cap_args)}", receiver)
                            tb_empty_cap = cap_args[0]
                    if is_tb_type:
                        if member_name != "Empty":
                            raise self.fail("name", f"unknown TextBuilder constructor 'TextBuilder.{member_name}'", node)
                        if call_args:
                            raise self.fail("type", f"TextBuilder.Empty expects 0 arguments, got {len(call_args)}", node)
                        cap_t = self.meta(_NAT, environment) if tb_empty_cap is None else self.check(tb_empty_cap, _NAT, environment)
                        if self.in_executable_function and not self.in_inline_proof:
                            self.pending_text_builder_capacities.append((runtime_site(node), cap_t))
                        return _Binding(
                            _apps(_constant("EmptyBuilder"), cap_t, _term("unit")),
                            _app(_constant("TextBuilder"), cap_t),
                        )
                    if receiver["kind"] == "name" and self.name(receiver["name"]) == "Span" and "Span" not in environment:
                        return self._elaborate_span_intrinsic(node, member_name, call_args, environment)
                    char_type = receiver["kind"] == "name" and self.name(receiver["name"]) == "char" and "char" not in environment
                    if char_type and member_name in {"From", "TryFrom"}:
                        if len(call_args) != 1:
                            raise self.fail("type", f"'char.{member_name}' expects 1 argument, got {len(call_args)}", node)
                        self.node(call_args[0], "argument")
                        src_b = self.expression(self.node(call_args[0]["value"]), environment)
                        src_w = self.whnf(src_b.type)
                        if member_name == "From":
                            if src_w == _CHAR:
                                return _Binding(src_b.term, _CHAR)
                            if src_w == _U8:
                                return _Binding(_app(_constant("char_from_u8"), src_b.term), _CHAR)
                            raise self.fail(
                                "type",
                                "'char.From' requires a byte/u8 or char operand; use 'char.TryFrom' for u32 or Nat",
                                node,
                            )
                        res_const = _constant("holdfast_Result")
                        ce_const = _constant("holdfast_ConversionError")
                        ret_type = _apps(res_const, _CHAR, ce_const)
                        src_spec = self._int_spec(src_w)
                        if src_spec is not None and src_spec.name == "u32":
                            return _Binding(_app(_constant("char_try_from_u32"), src_b.term), ret_type)
                        if src_w == _NAT:
                            return _Binding(_app(_constant("char_try_from_Nat"), src_b.term), ret_type)
                        raise self.fail("type", "'char.TryFrom' requires a u32 or Nat operand", node)
                    dst_spec = self._resolve_int_type_receiver(receiver, environment)
                    if dst_spec is not None:
                        if member_name in {"From", "TryFrom"}:
                            if len(call_args) != 1:
                                raise self.fail(
                                    "type",
                                    f"'{dst_spec.name}.{member_name}' expects 1 argument, got {len(call_args)}",
                                    node,
                                )
                            self.node(call_args[0], "argument")
                            src_b = self.expression(self.node(call_args[0]["value"]), environment)
                            src_spec = self._int_spec(src_b.type)
                            if member_name == "From":
                                if dst_spec.name == "u32" and self.whnf(src_b.type) == _CHAR:
                                    return _Binding(_app(_constant("char_to_u32"), src_b.term), dst_spec.const)
                                if src_spec is None:
                                    raise self.fail(
                                        "type",
                                        f"'{dst_spec.name}.From' requires a fixed-width integer operand; use '{dst_spec.name}.TryFrom' for Nat",
                                        node,
                                    )
                                if not _allows_from_conversion(src_spec, dst_spec):
                                    raise self.fail(
                                        "type",
                                        f"'{dst_spec.name}.From' does not accept '{src_spec.name}' because the conversion may narrow or change sign; "
                                        f"use '{dst_spec.name}.TryFrom'",
                                        node,
                                    )
                                if src_spec.name == dst_spec.name:
                                    return _Binding(src_b.term, dst_spec.const)
                                return _Binding(
                                    _app(_constant(f"int_from_{src_spec.name}_{dst_spec.name}"), src_b.term),
                                    dst_spec.const,
                                )
                            res_const = _constant("holdfast_Result")
                            ce_const = _constant("holdfast_ConversionError")
                            ret_type = _apps(res_const, dst_spec.const, ce_const)
                            if src_spec is not None:
                                checked_operation(self, node, environment, ((src_b.term, src_spec),),
                                                  dst_spec, "TryFrom")
                                return _Binding(
                                    _app(_constant(f"int_try_from_{src_spec.name}_{dst_spec.name}"), src_b.term),
                                    ret_type,
                                )
                            if self.whnf(src_b.type) == _NAT:
                                checked_operation(self, node, environment, ((src_b.term, None),),
                                                  dst_spec, "TryFrom")
                                return _Binding(
                                    _app(_constant(f"int_try_from_Nat_{dst_spec.name}"), src_b.term),
                                    ret_type,
                                )
                            raise self.fail(
                                "type",
                                f"'{dst_spec.name}.TryFrom' requires a fixed-width integer or Nat operand",
                                node,
                            )
                        if member_name in _INT_INTRINSICS:
                            return self._elaborate_int_intrinsic(
                                member_name, call_args, environment, node, expected_spec=dst_spec
                            )
                    if self._dotted_member_path(receiver) == "HoldFast.Numerics" and member_name in _INT_INTRINSICS:
                        return self._elaborate_int_intrinsic(member_name, call_args, environment, node)
                if any(member_name in iface.methods for iface in self.interfaces.values()):
                    implementing_type = self._interface_type_receiver(receiver, environment)
                    if implementing_type is not None:
                        method_call = self._select_interface_method_call(
                            node, implementing_type, member_name, gen_args, None, call_args, environment,
                        )
                        if method_call is not None:
                            return method_call
                        raise self.fail("type", f"no interface method '{member_name}' applies to the implementing type and argument count", node)
                if char_type:
                    raise self.fail("name", f"unknown char intrinsic 'char.{member_name}'", node)
                if dst_spec is not None:
                    raise self.fail("name", f"integer type '{dst_spec.name}' has no associated function '{member_name}'", node)
                self._check_missing_export(base_callee, environment)
                if not gen_args and (
                    member_name in _INT_INTRINSICS
                    or member_name in {"At", "Update", "Append", "Take", "Skip", "Slice", "Contains", "All", "Any"}
                    or member_name in {"LivePrefix", "VacantRange", "VacantSuffix", "PrefixModel", "Read", "Write", "Push", "Clear"}
                    or member_name in {"Get", "Set"}
                    or member_name in {"ReadOnly", "Invalidate", "Disjoint", "Fill", "CopyPrefix", "Restore"}
                ):
                    recv_b = self.expression(receiver, environment)
                    recv_for_method = recv_b
                    if self._int_spec(recv_b.type) is not None and member_name in _INT_INTRINSICS:
                        return self._elaborate_int_intrinsic(
                            member_name, call_args, environment, node, receiver=recv_b
                        )
                    recv_head, recv_targs = self.spine(self.whnf(recv_b.type))
                    if recv_head == _constant("TextBuilder") and len(recv_targs) == 1 and member_name == "Write":
                        return self._format_write(node, receiver, recv_b, recv_targs[0], call_args, environment)
                    if (
                        recv_head == _constant("Span")
                        and len(recv_targs) == 1
                        and self.whnf(recv_targs[0]) == _U8
                        and member_name in {"ReadOnly", "Invalidate", "Disjoint", "Write", "Fill", "Slice", "CopyPrefix", "Restore"}
                    ):
                        return self._elaborate_span_method(
                            node, recv_b, member_name, call_args, environment
                        )
                    if recv_head == _constant("Seq") and len(recv_targs) == 1:
                        return self._elaborate_seq_method(
                            node, recv_b, recv_targs[0], member_name, call_args, environment
                        )
                    if recv_head in {_constant("LocalCell"), _constant("BorrowCell")} and len(recv_targs) == 1:
                        cell_name = str(recv_head.value)
                        elem_t = recv_targs[0]
                        self._ensure_cell_prelude(cell_name)
                        if (cell_name == "LocalCell" and member_name == "Get") or (cell_name == "BorrowCell" and member_name == "Read"):
                            if call_args:
                                raise self.fail("type", f"{cell_name}.{member_name} expects 0 arguments", node)
                            self._check_cell_value_payload(elem_t, node)
                            self.checked_receivers[tuple(cast("list[int]", node["span"]))] = loans._Receiver(
                                "shared", None, False, scalar_result=True,
                            )
                            fn_c = "Get" if cell_name == "LocalCell" else "Read"
                            return _Binding(_apps(_constant(f"holdfast_{cell_name}_{fn_c}"), elem_t, recv_b.term), elem_t)
                        if (cell_name == "LocalCell" and member_name == "Set") or (cell_name == "BorrowCell" and member_name == "Write"):
                            if len(call_args) != 1:
                                raise self.fail("type", f"{cell_name}.{member_name} expects 1 value argument", node)
                            target = self._unwrap_group(receiver)
                            place = (
                                (self.name(target["name"]), ())
                                if target["kind"] == "name" else self._split_member_path(target)
                            )
                            if place is not None and place[0] in self.readonly_in_params:
                                raise self.fail("type", f"cannot mutate a cell through read-only 'in' binding '{place[0]}'", target)
                            self._check_cell_write_projections(recv_b.term, target)
                            self._check_cell_value_payload(elem_t, node)
                            self.node(call_args[0], "argument")
                            new_val_t = self.check(self.node(call_args[0]["value"]), elem_t, environment)
                            fn_c = "Set" if cell_name == "LocalCell" else "Write"
                            new_cell = _Binding(
                                _apps(_constant(f"holdfast_{cell_name}_{fn_c}"), elem_t, recv_b.term, new_val_t),
                                recv_b.type,
                            )
                            self.checked_receivers[tuple(cast("list[int]", node["span"]))] = loans._Receiver(
                                "shared_mut", None, False, projections=((),),
                            )
                            self._record_call_update(receiver, new_cell, writes=True)
                            if place is not None:
                                self._purge_overlapping_facts_on_shared_write(*place, None, environment)
                            return _Binding(_term("unit"), _UNIT)
                    if (
                        recv_head == _constant("Slots")
                        and len(recv_targs) == 2
                        and member_name in {"LivePrefix", "VacantRange", "VacantSuffix", "PrefixModel", "Read", "Write", "Push", "Clear"}
                    ):
                        self.checked_receivers[tuple(cast("list[int]", node["span"]))] = loans._Receiver(
                            "exclusive" if member_name in {"Write", "Push", "Clear"} else "shared",
                            None,
                            False,
                            two_phase=member_name in {"Write", "Push", "Clear"},
                        )
                        res_b = self._elaborate_slots_intrinsic(
                            node, member_name, gen_args, call_args, environment, receiver=recv_b
                        )
                        if member_name in {"Push", "Clear"}:
                            unw_recv = self._unwrap_group(receiver)
                            if unw_recv["kind"] == "name":
                                rname = self.name(unw_recv["name"])
                                if member_name == "Push":
                                    self.proved_no_realloc_places.append(loans.Place(rname))
                                self._record_call_update(receiver, res_b, writes=True)
                                return _Binding(_term("unit"), _UNIT)
                        return res_b
                if recv_for_method is None:
                    recv_for_method = self.expression(receiver, environment)
                rm_head, rm_targs = self.spine(self.whnf(recv_for_method.type))
                if (
                    rm_head.kind == "const"
                    and isinstance(rm_head.value, str)
                    and rm_head.value in self.records_by_type
                    and member_name in self.records_by_type[rm_head.value].methods
                ):
                    rinfo = self.records_by_type[rm_head.value]
                    rmethod = rinfo.methods[member_name]
                    if rmethod.private_to is not None and rmethod.private_to != self.module_name:
                        raise self.fail("name", f"cannot access private method '{member_name}' of module '{rmethod.private_to}'", node)
                    return self._elaborate_record_method_call(
                        node,
                        rinfo,
                        rmethod,
                        rm_targs,
                        recv_for_method,
                        gen_args,
                        call_args,
                        environment,
                        recv_node=receiver,
                    )
                method_call = self._select_interface_method_call(
                    node, recv_for_method.type, member_name, gen_args, recv_for_method, call_args, environment,
                )
                if method_call is not None:
                    return method_call
                if gen_args:
                    raise self.fail("unsupported", "explicit generics require a declared callable name", callee)
                return self.apply(
                    self._project_member(recv_for_method, member_name, base_callee, environment),
                    call_args, environment, source_call=node,
                )
            if base_callee["kind"] == "name":
                cname = self.name(base_callee["name"])
                if (
                    cname not in environment
                    and cname in self.union_ctors
                    and not self.union_ctors[cname][1].fields
                ):
                    raise self.fail(
                        "type",
                        f"nullary union constructor '{cname}' must be written bare without '()' (write '{cname}')",
                        node,
                    )
                if cname == "old" and ("old" not in environment or node.get("implicit_snapshot")) and not gen_args:
                    if len(call_args) != 1:
                        raise self.fail("type", f"'old(...)' expects 1 argument, got {len(call_args)}", node)
                    self.node(call_args[0], "argument")
                    if call_args[0]["label"] is not None:
                        raise self.fail("name", "'old(...)' does not accept labeled arguments", call_args[0])
                    if not self.entry_env:
                        raise self.fail("type", "'old(...)' requires an enclosing callable pre-state", node)
                    old_val_node = self.node(call_args[0]["value"])
                    unwrapped_old = self._unwrap_group(old_val_node)
                    while unwrapped_old["kind"] in {"member", "index"}:
                        unwrapped_old = self._unwrap_group(self.node(unwrapped_old["value"]))
                    if unwrapped_old["kind"] == "name" and self.name(unwrapped_old["name"]) in self.out_param_names:
                        raise self.fail(
                            "type",
                            f"cannot use 'old(...)' on write-only 'out' parameter '{self.name(unwrapped_old['name'])}'",
                            node,
                        )
                    saved_uninit_old = set(self.uninitialized_out_params)
                    self.uninitialized_out_params = set(self.out_param_names)
                    try:
                        return self.expression(old_val_node, self.entry_env)
                    finally:
                        self.uninitialized_out_params = saved_uninit_old
                if cname == "final" and "final" not in environment and not gen_args:
                    if len(call_args) != 1:
                        raise self.fail(
                            "type",
                            f"'final(...)' expects 1 argument, got {len(call_args)}",
                            node,
                        )
                    self.node(call_args[0], "argument")
                    if call_args[0]["label"] is not None:
                        raise self.fail(
                            "name",
                            "'final(...)' does not accept labeled arguments",
                            call_args[0],
                        )
                    if not self.post_env and not self.in_post_env_theorem:
                        raise self.fail(
                            "type",
                            "'final(...)' requires an enclosing post-state contract",
                            node,
                        )
                    final_env = {**environment, **self.post_env} if self.post_env else environment
                    return self.expression(self.node(call_args[0]["value"]), final_env)
                if (
                    cname in {"LivePrefix", "VacantRange", "VacantSuffix", "PrefixModel", "CopyRepresentation", "TransferType"}
                    and cname not in environment
                    and cname not in self.globals
                ):
                    return self._elaborate_slots_intrinsic(node, cname, gen_args, call_args, environment)
                if not gen_args and cname == "Nat" and "Nat" not in environment:
                    if len(call_args) != 1:
                        raise self.fail("type", f"'Nat(...)' expects 1 argument, got {len(call_args)}", node)
                    self.node(call_args[0], "argument")
                    arg_b = self.expression(self.node(call_args[0]["value"]), environment)
                    src_spec = self._int_spec(arg_b.type)
                    if src_spec is not None:
                        if src_spec.signed:
                            raise self.fail(
                                "type",
                                f"'Nat(...)' total injection requires an unsigned integer operand, got signed '{src_spec.name}'",
                                node,
                            )
                        return _Binding(_app(_constant(f"int_to_nat_{src_spec.name}"), arg_b.term), _NAT)
                    if self.whnf(arg_b.type) == _NAT:
                        return arg_b
                    if self.whnf(arg_b.type) == _CHAR:
                        return _Binding(_app(_constant("char_to_nat"), arg_b.term), _NAT)
                    raise self.fail(
                        "type", "'Nat(...)' conversion requires an unsigned fixed-width integer or char operand", node
                    )
                if not gen_args and cname in _INT_INTRINSICS and cname not in environment and cname not in self.globals:
                    return self._elaborate_int_intrinsic(cname, call_args, environment, node)
            target = self._expression(self._unwrap_group(callee), environment)
            application = self.apply(target, call_args, environment, source_call=node)
            target_head, _ = self.spine(self.resolve(target.term))
            if self.borrow_origin_observations is not None and target_head.kind == "const":
                call_start = cast("list[int]", node["span"])[0]
                if target_head.value == "holdfast_Result_Ok":
                    self.borrow_origin_constructors[call_start] = "Ok"
                elif target_head.value == "holdfast_Result_Err":
                    self.borrow_origin_constructors[call_start] = "Err"
            if target_head.kind == "const" and str(target_head.value) in self.declaration_sites:
                self.call_declarations[cast("list[int]", node["span"])[0]] = self.declaration_sites[str(target_head.value)]
            if (target_head.kind == "const" and str(target_head.value) in self.scalar_callables
                    and self.whnf(application.type).kind != "pi"):
                self.checked_scalar_calls.add(tuple(cast("list[int]", node["span"])))
            return application
        if kind in {"lambda", "typed_lambda"}:
            return self.lambda_(node, environment)
        if kind == "let_expression":
            return self.expression(self.node(node["body"]), self.local(self.node(node["binding"]), environment))
        if kind == "if_expression":
            return self.if_expression(node, environment)
        if kind == "with_expression":
            return self.with_expression(node, environment)
        if kind == "is":
            return self._is_expression(node, environment)
        if kind == "match_expression":
            return self.match(node, environment, expression_arms=True)
        if kind == "block":
            return self.block(node, environment)
        if kind == "binary":
            return self._elaborate_binary(node, environment)
        if kind == "comparison_chain":
            return self._elaborate_comparison_chain(node, environment)
        if kind == "pipe":
            return self._elaborate_pipe(node, environment)
        if kind == "pipe_placeholder":
            return self._elaborate_pipe_placeholder(node, environment)
        if kind == "unary":
            return self._elaborate_unary(node, environment)
        if kind == "propagate":
            ret_type = self.current_return_type if self.current_return_type is not None else _UNIT
            return _Binding(
                self._elaborate_propagate(node, environment, ret_type, lambda _name, val, _env: val.term),
                ret_type,
            )
        raise self.fail("unsupported", f"expression '{kind}' requires the full frontend")

    def _guarded_proposition(
        self: _Elaborator, node: Node, guard: Node, body: Node, environment: dict[str, _Binding],
        *, universal: bool, promote_bool: bool,
    ) -> _Term:
        guarded = self._binding_guard(node, guard, body, environment, _PROP, fallback_truth=universal,
                                      prefer_bool=node["kind"] == "quantifier" and promote_bool)
        if guarded is not None:
            return guarded
        premise = self._elaborate_proposition(guard, environment, promote_bool=promote_bool)
        facts = self._fact_bool_terms((_Binding(_term("unit"), premise),), environment) if promote_bool else []
        start = len(self.active_facts)
        self.active_facts.extend(facts)
        try:
            conclusion = self._elaborate_proposition(body, environment, promote_bool=promote_bool)
        finally:
            del self.active_facts[start:]
        return self.pi(premise, conclusion) if universal else _term("and", premise, conclusion)

    def _elaborate_proposition(
        self: _Elaborator,
        node: Node,
        environment: dict[str, _Binding],
        *,
        promote_bool: bool,
    ) -> _Term:
        self.site = node
        if node["kind"] == "group":
            return self._elaborate_proposition(self.node(node["value"]), environment, promote_bool=promote_bool)
        if node["kind"] == "let_expression":
            return self._elaborate_proposition(
                self.node(node["body"]),
                self.local(self.node(node["binding"]), environment),
                promote_bool=promote_bool,
            )
        if node["kind"] == "pipe":
            return self._elaborate_pipe(
                node, environment, expected=_PROP, in_prop=True, promote_bool=promote_bool
            ).term
        if node["kind"] == "binary":
            operator = self.operator(node["operator"])
            if operator == "==":
                left_node = self.node(node["left"])
                right_node = self.node(node["right"])
                if self._is_unsuffixed_int_expr(left_node) and not self._is_unsuffixed_int_expr(right_node):
                    right_b = self.expression(right_node, environment)
                    left_t = self.check(left_node, right_b.type, environment)
                    self.unify(self.infer(right_b.type), _SORT)
                    return _apps(_constant("Eq"), right_b.type, left_t, right_b.term)
                left = self.expression(left_node, environment)
                right = self.check(right_node, left.type, environment)
                self.unify(self.infer(left.type), _SORT)
                return _apps(_constant("Eq"), left.type, left.term, right)
            if operator == "==>":
                return self._guarded_proposition(node, self.node(node["left"]), self.node(node["right"]),
                                                 environment, universal=True, promote_bool=promote_bool)
        if node["kind"] == "quantifier":
            quant = node["quantifier"]
            variables, extended = self.telescope([], self.nodes(node["parameters"]), environment)
            value = self.node(node["value"])
            if node.get("guard") is None:
                body = self._elaborate_proposition(value, extended, promote_bool=promote_bool)
            else:
                body = self._guarded_proposition(node, self.node(node["guard"]), value, extended,
                                                 universal=quant == "forall", promote_bool=promote_bool)
            if quant == "forall":
                return self.wrap("pi", variables, body)
            result = body
            for variable in reversed(variables):
                domain = self.types[cast("int", variable.value)]
                result = _term("ex", domain, _term("lam", domain, result, value=variable.value))
            return result
        value = self.expression(node, environment)
        if promote_bool:
            value_type = self.whnf(value.type)
            if value_type == _PROP:
                return value.term
            if value_type == _BOOL:
                return _apps(_constant("Eq"), _BOOL, value.term, _term("bool", value=1))
        self.unify(value.type, _PROP)
        return value.term

    def proposition(self: _Elaborator, node: Node, environment: dict[str, _Binding]) -> _Term:
        return self._elaborate_proposition(node, environment, promote_bool=True)

    @staticmethod
    def _has_free_pipe_placeholder(node: object) -> bool:
        pending: list[object] = [node]
        while pending:
            cur = pending.pop()
            if isinstance(cur, dict):
                kind = cur.get("kind")
                if kind == "pipe_placeholder":
                    return True
                if kind == "pipe":
                    pending.append(cur.get("left"))
                    continue
                pending.extend(cur.values())
            elif isinstance(cur, list):
                pending.extend(cur)
        return False

    def _elaborate_pipe_placeholder(
        self: _Elaborator, node: Node, environment: dict[str, _Binding]
    ) -> _Binding:
        if "$" not in environment:
            raise self.fail("name", "'$' pipeline placeholder is only valid on the right-hand side of '|>'", node)
        self._check_path_not_moved("$", (), node)
        return environment["$"]

    def _elaborate_pipe(
        self: _Elaborator,
        node: Node,
        environment: dict[str, _Binding],
        *,
        expected: _Term | None = None,
        in_prop: bool = False,
        promote_bool: bool = False,
    ) -> _Binding:
        self.site = node
        left_node = self.node(node["left"])
        right_node = self.node(node["right"])
        if not self._has_free_pipe_placeholder(right_node):
            raise self.fail(
                "type", "pipeline right-hand side must reference the piped value with '$'", right_node
            )
        lhs_b = self.expression(left_node, environment)
        self._check_value_copy(left_node, lhs_b.type)
        pipe_var = self.fresh(lhs_b.type)
        pipe_env = dict(environment)
        pipe_env["$"] = _Binding(pipe_var, lhs_b.type)
        saved_moved = self.partially_moved_fields.pop("$", None)
        saved_borrow = self.local_borrows.pop("$", None)
        try:
            if in_prop:
                rhs_term = self._elaborate_proposition(right_node, pipe_env, promote_bool=promote_bool)
                rhs_b = _Binding(rhs_term, _PROP)
            elif expected is not None:
                rhs_term = self.check(right_node, expected, pipe_env)
                rhs_b = _Binding(rhs_term, expected)
            else:
                rhs_b = self.expression(right_node, pipe_env)
        finally:
            self.partially_moved_fields.pop("$", None)
            self.local_borrows.pop("$", None)
            if saved_moved is not None:
                self.partially_moved_fields["$"] = saved_moved
            if saved_borrow is not None:
                self.local_borrows["$"] = saved_borrow
        lam_term = _term("lam", lhs_b.type, rhs_b.term, value=pipe_var.value)
        result_ty = self.substitute(rhs_b.type, cast("int", pipe_var.value), lhs_b.term)
        return _Binding(_app(lam_term, lhs_b.term), result_ty)
