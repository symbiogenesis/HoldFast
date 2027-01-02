# SPDX-License-Identifier: Apache-2.0
"""Dispatch expression and proposition elaboration in the current checking context."""

from typing import TYPE_CHECKING, cast

from toolchain import loans
from toolchain.ast import HoldFastError
from toolchain.elaborate_flow_lints import checked_operation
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
    Node,
    _allows_from_conversion,
    _app,
    _apps,
    _Binding,
    _constant,
    _int_term,
    _parse_numeric_magnitude,
    _Term,
    _term,
    runtime_site,
)

if TYPE_CHECKING:
    from collections.abc import Callable

    from toolchain.elaborate import _Elaborator


class _ExpressionsMixin:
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
