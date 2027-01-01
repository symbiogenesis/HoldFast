# SPDX-License-Identifier: Apache-2.0
"""Lower the [Stage 0 clients](../README.md#stage-0-client-exports) to capability IR.

Check the emitted rule families against the [Rocq model](../rocq/native_stage0_ir.v).
"""

from __future__ import annotations

import copy
import json
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Final, cast

from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.elaborate_types import _INT_SPECS, CheckedElaboration, RuntimeSignature
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes
from toolchain.surface_syntax import expanded_cases
lazy from toolchain import native_stage0_validation

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
NATIVE_STAGE0_IR_V: Final = TOOLS_DIR / "rocq" / "native_stage0_ir.v"

RULE_FAMILIES: Final[tuple[str, ...]] = (
    "value",
    "read",
    "write",
    "capability",
    "sequence",
    "branch",
    "loop",
    "frame",
    "call",
)
_OP_FAMILIES: Final = {
    op: family
    for family, ops in {
        "value": ("val_assign", "ret", "const_unit", "const_nat", "const_int", "const_character", "const_bool",
                  "construct_union", "construct_value", "var", "scalar_unary", "scalar_binary", "scalar_intrinsic"),
        "read": ("mem_read", "read_field", "cap_disjoint"),
        "write": ("mem_write", "place_write", "mem_fill", "mem_copyprefix"),
        "capability": ("cap_move", "cap_spill", "cap_reload", "cap_borrow", "cap_narrow", "cap_attenuate",
                       "cap_invalidate", "loan_acquire", "loan_restore"),
        "sequence": ("seq", "nop", "proof_ghost", "eval_stmt"),
        "branch": ("branch", "branch_arm", "branch_match", "fail_exit", "short_circuit_branch", "pattern_test"),
        "loop": ("loop_bounded", "loop_break", "loop_continue"),
        "frame": ("frame",),
        "call": ("call_static",),
    }.items()
    for op in ops
}

NATIVE_STAGE0_IR_THEOREMS: Final[tuple[str, ...]] = (
    "stage0_erasure_preserves_semantics",
    "stage0_frame_preserves_disjoint_store",
    "stage0_capability_no_forgery",
    "stage0_loop_bounded_terminates",
    "stage0_branch_restores_loans_every_exit",
    "stage0_census_rejects_unknown_op",
    "stage0_call_preserves_caller_frame",
    "stage0_integer_spill_breaks_tag_refused",
)

_FIRST_SLICE_PATH: Final = Path("examples/first_slice.hf")
_COPY_SERVICE_PATH: Final = Path("examples/copy_service.hf")
_UNSIGNED: Final = frozenset(name for name, spec in _INT_SPECS.items() if not spec.signed)

type _Constants = dict[str, dict[str, object]]

_NUMERIC_VALUE_INTRINSICS: Final[frozenset[str]] = frozenset({
    "CheckedAdd",
    "CheckedSub",
    "CheckedMul",
    "CheckedNeg",
    "CheckedDiv",
    "CheckedRem",
    "CheckedShiftLeft",
    "CheckedShiftRight",
    "WrappingAdd",
    "WrappingSub",
    "WrappingMul",
    "WrappingNeg",
    "WrappingShiftLeft",
    "SaturatingAdd",
    "SaturatingSub",
    "SaturatingMul",
    "SaturatingNeg",
    "ShiftLeft",
    "ShiftRight",
    "From",
    "TryFrom",
})

_CHILD_KEYS: Final[tuple[str, ...]] = (
    "body",
    "then",
    "else",
    "expr",
    "value",
    "left",
    "right",
    "cond",
    "cap",
    "index",
    "target",
    "src",
    "scrutinee",
    "start",
    "end",
)

_CHILD_LIST_KEYS: Final[tuple[str, ...]] = ("stmts", "args", "arms")


class Stage0IRRefusalError(ValueError):
    """Refusal raised when Stage-0 IR violates closed-grammar or safety invariants."""

    def __init__(self, control: str, site_id: str, reason: str, *,
                 stage: str | None = None, span: list[int] | None = None) -> None:
        self.control = control
        self.site_id = site_id
        self.reason = reason
        self.stage = stage
        self.span = span
        where = f"{stage} " if stage is not None else ""
        super().__init__(f"{where}[{control}] site {site_id}: {reason}")


def _node_text(node: object) -> str:
    if isinstance(node, str):
        return node
    if isinstance(node, dict):
        if isinstance(node.get("text"), str):
            return cast("str", node["text"])
        if isinstance(node.get("name"), dict):
            return _node_text(node["name"])
    raise ValueError(f"expected named AST node, got {node!r}")


def _unwrap_group(node: dict[str, object]) -> dict[str, object]:
    cur = node
    while cur.get("kind") == "group" and isinstance(cur.get("value"), dict):
        cur = cast("dict[str, object]", cur["value"])
    return cur


def _unwrap_arg(node: object) -> dict[str, object]:
    if not isinstance(node, dict):
        raise TypeError(f"expected AST node dict, got {node!r}")
    if node.get("kind") == "argument" and isinstance(node.get("value"), dict):
        return cast("dict[str, object]", node["value"])
    return cast("dict[str, object]", node)


def _dotted_path(node: dict[str, object]) -> str | None:
    cur = _unwrap_group(node)
    kind = cur.get("kind")
    if kind == "name":
        return _node_text(cur)
    if kind == "member" and isinstance(cur.get("value"), dict):
        prefix = _dotted_path(cast("dict[str, object]", cur["value"]))
        if prefix is not None:
            return f"{prefix}.{_node_text(cur['name'])}"
    return None


def _type_contains_capability(
    type_node: object,
    capability_records: set[str],
    records_by_name: Mapping[str, dict[str, object]],
    seen: set[str] | None = None,
) -> bool:
    if not isinstance(type_node, dict):
        return False
    kind = str(type_node.get("kind", ""))
    while kind in {"group_type", "type_argument", "modified_type"}:
        inner = type_node.get("type")
        if not isinstance(inner, dict):
            return False
        type_node = inner
        kind = str(type_node.get("kind", ""))
    if kind == "tuple_type":
        return any(
            _type_contains_capability(item, capability_records, records_by_name, seen)
            for item in cast("list[object]", type_node.get("types", []))
        )
    if kind != "type":
        return False
    name = _node_text(type_node.get("name"))
    if name in {"Span", "Slots"}:
        return True
    if name in capability_records:
        return True
    visited = set() if seen is None else set(seen)
    if name in visited:
        return False
    visited.add(name)
    for arg in cast("list[object]", type_node.get("arguments", [])):
        if _type_contains_capability(arg, capability_records, records_by_name, visited):
            return True
    record_node = records_by_name.get(name)
    if record_node is not None:
        for field_node in cast("list[dict[str, object]]", record_node.get("fields", [])):
            if _type_contains_capability(field_node.get("type"), capability_records, records_by_name, visited):
                return True
    return False


def _is_capability_type(runtime_type: str | None, capability_records: set[str]) -> bool:
    if runtime_type is None:
        return False
    return (
        runtime_type in {"Span", "Slots"}
        or runtime_type in capability_records
        or runtime_type.startswith(("Span<", "Slots<"))
    )


class _Stage0FunctionLowerer:
    """Translate one HoldFast executable declaration into Stage-0 capability IR."""

    def __init__(
        self,
        module_name: str,
        decl: dict[str, object],
        signature: RuntimeSignature,
        checked: CheckedElaboration,
        capability_records: set[str],
        records_by_name: Mapping[str, dict[str, object]],
        union_constructors: set[str],
        function_names_by_site: Mapping[int, str],
        *,
        schema: int,
        constants: _Constants,
        emit_proof_ghosts: bool,
    ) -> None:
        self.module_name = module_name
        self.decl = decl
        self.signature = signature
        self.checked = checked
        self.capability_records = capability_records
        self.records_by_name = records_by_name
        self.union_constructors = union_constructors
        self.function_names_by_site = function_names_by_site
        self.schema = schema
        self.constants = constants
        self.emit_proof_ghosts = emit_proof_ghosts
        self.function_name = _node_text(decl["name"])
        self._site_counter = 0
        self._ghost_counter = 0
        self.spill_slots: list[dict[str, object]] = []
        self._slot_by_name: dict[str, dict[str, object]] = {}
        self.erased_proof_sites: list[dict[str, object]] = []

    def _next_site_id(self, ast_node: dict[str, object] | None, tag: str, *, ghost: bool = False) -> str:
        if ghost:
            self._ghost_counter += 1
            seq = f"g{self._ghost_counter}"
        else:
            self._site_counter += 1
            seq = str(self._site_counter)
        span = ast_node.get("span") if ast_node is not None else None
        if isinstance(span, list) and len(span) == 2:
            return f"{self.module_name}.{self.function_name}@{span[0]}:{span[1]}#{tag}:{seq}"
        return f"{self.module_name}.{self.function_name}#{tag}:{seq}"

    def _allocate_slot(self, name: str, slot_kind: str, runtime_type: str) -> dict[str, object]:
        if name in self.constants:
            raise Stage0IRRefusalError("ambiguous_constant", self.function_name, f"slot shadows module constant {name}")
        existing = self._slot_by_name.get(name)
        if existing is not None:
            if self.schema == 2:
                raise Stage0IRRefusalError("ambiguous_binding", self.function_name, f"binding reuses slot {name}")
            return existing
        slot = {
            "slot": len(self.spill_slots),
            "name": name,
            "slot_kind": slot_kind,
            "type": runtime_type,
        }
        self.spill_slots.append(slot)
        self._slot_by_name[name] = slot
        return slot

    def _span_of(self, node: dict[str, object]) -> list[int]:
        raw = node.get("span")
        if isinstance(raw, list) and len(raw) == 2:
            return [int(raw[0]), int(raw[1])]
        return [0, 0]

    def _runtime_type(self, node: dict[str, object]) -> str | None:
        span = node.get("span")
        if isinstance(span, list) and len(span) == 2:
            key = (str(node.get("kind", "")), int(span[0]), int(span[1]))
            return self.checked.runtime.value_types.get(key)
        return None

    def lower_function(self) -> dict[str, object]:
        parameter_metadata: list[dict[str, object]] = []
        for param in cast("list[dict[str, object]]", self.decl.get("parameters", [])):
            type_node = param.get("type")
            modifier = self._param_modifier(type_node)
            if modifier == "ghost" or param.get("name") is None:
                continue
            parameter_name = _node_text(param["name"])
            needs_capability_slot = _type_contains_capability(type_node, self.capability_records, self.records_by_name)
            runtime_type = next(
                (param_type for name, param_type in self.signature.parameters
                 if name == parameter_name and param_type is not None),
                "unknown",
            )
            if _is_capability_type(runtime_type, self.capability_records):
                needs_capability_slot = True
            slot_kind = "cap" if needs_capability_slot else "int"
            slot = self._allocate_slot(parameter_name, slot_kind, runtime_type)
            parameter_metadata.append({
                "name": parameter_name,
                "mode": modifier or "byval",
                "slot": slot["slot"],
                "slot_kind": slot_kind,
                "type": runtime_type,
            })

        body_node = cast("dict[str, object]", self.decl["body"])
        body_ir = self._lower_block(body_node, active_loans=[])

        function_span = self._span_of(self.decl)
        frame_node: dict[str, object] = {
            "op": "frame",
            "rule_family": "frame",
            "site_id": self._next_site_id(self.decl, "frame"),
            "span": function_span,
            "function": self.function_name,
            "dynamic_allocation": False,
            "spill_slots": list(self.spill_slots),
            "integer_capability_spills": 0,
            "loan_disciplined": True,
            "body": body_ir,
        }
        return {
            "name": self.function_name,
            "span": function_span,
            "parameters": parameter_metadata,
            "result_type": self.signature.result or "Unit",
            "frame": frame_node,
        }

    def _param_modifier(self, type_node: object) -> str | None:
        cur = type_node
        while isinstance(cur, dict) and cur.get("kind") in {"group_type", "type_argument"}:
            cur = cur.get("type")
        if isinstance(cur, dict) and cur.get("kind") == "modified_type":
            return cast("str | None", cur.get("modifier"))
        return None

    def _lower_block(self, block_node: dict[str, object], active_loans: list[str]) -> dict[str, object]:
        statements = cast("list[dict[str, object]]", block_node.get("statements", []))
        return self._lower_statements(statements, block_node, active_loans)

    def _lower_pattern(self, pattern: dict[str, object], scrutinee: dict[str, object] | None = None) -> dict[str, object]:
        """Preserve the constructor and positional payload slots for the checked client patterns."""
        kind = pattern["kind"]
        if self.schema == 1:
            return {"pattern_kind": kind}
        if kind != "constructor_pattern":
            raise Stage0IRRefusalError("unsupported_pattern", self.function_name, f"unsupported pattern {kind}")
        constructor = _node_text(pattern["name"])
        bindings: list[dict[str, object] | None] = []
        for arg in cast("list[dict[str, object]]", pattern["arguments"]):
            if arg["kind"] == "wildcard_pattern":
                bindings.append(None)
                continue
            # A successful integer conversion binds its target width. Other
            # payloads need their own checked representation before allocation.
            if (arg["kind"] != "binding_pattern" or constructor != "Ok" or scrutinee is None
                    or scrutinee.get("op") != "scalar_intrinsic" or scrutinee.get("intrinsic") != "TryFrom"):
                raise Stage0IRRefusalError("unsupported_payload", self.function_name, f"unsupported {constructor} payload")
            target = cast("dict[str, object]", scrutinee["target"])
            runtime_type = str(target.get("name"))
            if target["op"] != "var" or runtime_type not in _UNSIGNED:
                raise Stage0IRRefusalError("unsupported_conversion", self.function_name, "expected unsigned TryFrom")
            bindings.append(self._allocate_slot(_node_text(arg["name"]), "int", runtime_type))
        return {"pattern_kind": kind, "ctor": constructor, "bindings": bindings}

    def _lower_statements(
        self,
        statements: Sequence[dict[str, object]],
        owner_node: dict[str, object],
        active_loans: list[str],
    ) -> dict[str, object]:
        emitted: list[dict[str, object]] = []
        block_loans = list(active_loans)
        for statement in statements:
            emitted.extend(self._lower_statement(statement, block_loans))
        return {
            "op": "seq",
            "rule_family": "sequence",
            "site_id": self._next_site_id(owner_node, "seq"),
            "span": self._span_of(owner_node),
            "stmts": emitted,
        }

    def _lower_statement(self, statement: dict[str, object], active_loans: list[str]) -> list[dict[str, object]]:
        statement_kind = str(statement.get("kind", ""))
        span = self._span_of(statement)

        if statement_kind in {"assert", "proof"}:
            self.erased_proof_sites.append({
                "declaration": self.function_name,
                "kind": statement_kind,
                "span": span,
            })
            if not self.emit_proof_ghosts:
                return []
            return [{
                "op": "proof_ghost",
                "rule_family": "sequence",
                "site_id": self._next_site_id(statement, f"ghost_{statement_kind}", ghost=True),
                "span": span,
                "ghost_kind": statement_kind,
            }]

        if statement_kind in {"let", "var", "typed_local"}:
            variable_name = _node_text(statement["name"])
            value_node = _unwrap_arg(statement["value"])
            value_ir = self._lower_expr(value_node)
            runtime_type = self._runtime_type(value_node) or self._runtime_type(statement) or "scalar"
            needs_capability_slot = (
                _is_capability_type(runtime_type, self.capability_records)
                or value_ir.get("rule_family") == "capability"
                or _type_contains_capability(statement.get("type"), self.capability_records, self.records_by_name)
            )
            slot_kind = "cap" if needs_capability_slot else "int"
            slot = self._allocate_slot(variable_name, slot_kind, runtime_type)
            if needs_capability_slot:
                assign_node: dict[str, object] = {
                    "op": "cap_move",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(statement, "cap_bind"),
                    "span": span,
                    "dst": variable_name,
                    "slot": slot["slot"],
                    "slot_kind": "cap",
                    "expr": value_ir,
                }
                spill_node: dict[str, object] = {
                    "op": "cap_spill",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(statement, "cap_spill"),
                    "span": span,
                    "src": variable_name,
                    "slot": slot["slot"],
                    "slot_kind": "cap",
                }
                return [assign_node, spill_node]
            return [{
                "op": "val_assign",
                "rule_family": "value",
                "site_id": self._next_site_id(statement, "val_bind"),
                "span": span,
                "dst": variable_name,
                "slot": slot["slot"],
                "slot_kind": "int",
                "expr": value_ir,
            }]

        if statement_kind == "assignment":
            target = _unwrap_group(cast("dict[str, object]", statement["target"]))
            operator = _node_text(statement["operator"])
            if target.get("kind") == "index" and operator != "=":
                raise Stage0IRRefusalError(
                    "indexed_compound_assignment", self._next_site_id(statement, "mem_write"),
                    f"mem_write cannot represent the indexed read required by '{operator}'",
                )
            value_node = _unwrap_arg(statement["value"])
            value_ir = self._lower_expr(value_node)
            if target.get("kind") == "index":
                capability_ir = self._lower_expr(_unwrap_arg(target["value"]))
                index_ir = self._lower_expr(_unwrap_arg(target["index"]))
                return [{
                    "op": "mem_write",
                    "rule_family": "write",
                    "site_id": self._next_site_id(statement, "mem_write"),
                    "span": span,
                    "cap": capability_ir,
                    "index": index_ir,
                    "value": value_ir,
                }]
            target_path = _dotted_path(target) or str(target.get("kind", "place"))
            return [{
                "op": "place_write",
                "rule_family": "write",
                "site_id": self._next_site_id(statement, "place_write"),
                "span": span,
                "place": target_path,
                "operator": operator,
                "value": value_ir,
            }]

        if statement_kind == "expression_statement":
            value_node = _unwrap_group(_unwrap_arg(statement["value"]))
            expr_ir = self._lower_expr(value_node)
            return [{
                "op": "eval_stmt",
                "rule_family": "sequence",
                "site_id": self._next_site_id(statement, "eval_stmt"),
                "span": span,
                "expr": expr_ir,
            }]

        if statement_kind == "if":
            condition_ir = self._lower_expr(_unwrap_group(cast("dict[str, object]", statement["condition"])))
            then_raw = cast("dict[str, object]", statement["then"])
            then_ir = (
                self._lower_block(then_raw, active_loans)
                if then_raw.get("kind") == "block"
                else self._lower_statements([then_raw], then_raw, active_loans)
            )
            else_raw = statement.get("else")
            if isinstance(else_raw, dict):
                else_ir = (
                    self._lower_block(else_raw, active_loans)
                    if else_raw.get("kind") == "block"
                    else self._lower_statements([else_raw], else_raw, active_loans)
                )
            else:
                else_ir = {
                    "op": "nop",
                    "rule_family": "sequence",
                    "site_id": self._next_site_id(statement, "else_nop"),
                    "span": span,
                }
            return [{
                "op": "branch",
                "rule_family": "branch",
                "site_id": self._next_site_id(statement, "branch"),
                "span": span,
                "cond": condition_ir,
                "then": then_ir,
                "else": else_ir,
                "loans_balanced": True,
                "all_exits_restore_loans": True,
            }]

        if statement_kind == "match":
            scrutinee_ir = self._lower_expr(_unwrap_arg(statement["value"]))
            arms_ir: list[dict[str, object]] = []
            for case_node in expanded_cases(cast("list[dict[str, object]]", statement.get("cases", []))):
                pattern = self._lower_pattern(cast("dict[str, object]", case_node["pattern"]), scrutinee_ir)
                if self.schema == 1:
                    # The reviewed v1 receipt records an opaque arm here.
                    arm_body = {
                        "op": "nop",
                        "rule_family": "sequence",
                        "site_id": self._next_site_id(case_node, "arm_nop"),
                        "span": self._span_of(case_node),
                    }
                else:
                    if case_node.get("guard") is not None:
                        raise Stage0IRRefusalError("guarded_arm", self.function_name, "guarded arms require predicate lowering")
                    arm_statement, = cast("list[dict[str, object]]", case_node["statements"])
                    arm_body = (
                        self._lower_block(arm_statement, active_loans)
                        if arm_statement["kind"] == "block"
                        else self._lower_statements([arm_statement], case_node, active_loans)
                    )
                arms_ir.append({
                    "op": "branch_arm",
                    "rule_family": "branch",
                    "site_id": self._next_site_id(case_node, "branch_arm"),
                    "span": self._span_of(case_node),
                    **pattern,
                    "body": arm_body,
                    "loans_restored": True,
                })
            return [{
                "op": "branch_match",
                "rule_family": "branch",
                "site_id": self._next_site_id(statement, "match"),
                "span": span,
                "scrutinee": scrutinee_ir,
                "arms": arms_ir,
                "loans_balanced": True,
                "all_exits_restore_loans": True,
            }]

        if statement_kind == "foreach":
            index_name = _node_text(statement["name"])
            self._allocate_slot(index_name, "int", "usize")
            range_node = cast("dict[str, object]", statement["range"])
            start_ir = self._lower_expr(_unwrap_arg(range_node["start"]))
            end_ir = self._lower_expr(_unwrap_arg(range_node["end"]))
            ghost_nodes: list[dict[str, object]] = []
            for contract in cast("list[dict[str, object]]", statement.get("contracts", [])):
                contract_span = self._span_of(contract)
                role = str(contract.get("role", "invariant"))
                self.erased_proof_sites.append({
                    "declaration": self.function_name,
                    "kind": role,
                    "span": contract_span,
                })
                if self.emit_proof_ghosts:
                    ghost_nodes.append({
                        "op": "proof_ghost",
                        "rule_family": "sequence",
                        "site_id": self._next_site_id(contract, f"ghost_{role}", ghost=True),
                        "span": contract_span,
                        "ghost_kind": role,
                    })
            body_ir = self._lower_block(cast("dict[str, object]", statement["body"]), active_loans)
            loop_node: dict[str, object] = {
                "op": "loop_bounded",
                "rule_family": "loop",
                "site_id": self._next_site_id(statement, "foreach"),
                "span": span,
                "iter": index_name,
                "start": start_ir,
                "end": end_ir,
                "bounded": True,
                "bound_kind": "finite_range",
                "loans_restored_per_iter": True,
                "body": body_ir,
            }
            return [*ghost_nodes, loop_node]

        if statement_kind == "while":
            contracts = cast("list[dict[str, object]]", statement.get("contracts", []))
            has_decreases = any(clause.get("role") == "decreases" for clause in contracts)
            while_ghosts: list[dict[str, object]] = []
            for contract in contracts:
                contract_span = self._span_of(contract)
                role = str(contract.get("role", "invariant"))
                self.erased_proof_sites.append({
                    "declaration": self.function_name,
                    "kind": role,
                    "span": contract_span,
                })
                if self.emit_proof_ghosts:
                    while_ghosts.append({
                        "op": "proof_ghost",
                        "rule_family": "sequence",
                        "site_id": self._next_site_id(contract, f"ghost_{role}", ghost=True),
                        "span": contract_span,
                        "ghost_kind": role,
                    })
            condition_ir = self._lower_expr(_unwrap_arg(statement["condition"]))
            body_ir = self._lower_block(cast("dict[str, object]", statement["body"]), active_loans)
            while_loop: dict[str, object] = {
                "op": "loop_bounded",
                "rule_family": "loop",
                "site_id": self._next_site_id(statement, "while"),
                "span": span,
                "cond": condition_ir,
                "bounded": has_decreases,
                "bound_kind": "decreases_measure" if has_decreases else "unbounded",
                "loans_restored_per_iter": True,
                "body": body_ir,
            }
            return [*while_ghosts, while_loop]

        if statement_kind == "return":
            return_value = statement.get("value")
            value_ir: dict[str, object]
            is_error_exit = False
            if return_value is None:
                value_ir = {
                    "op": "const_unit",
                    "rule_family": "value",
                    "site_id": self._next_site_id(statement, "unit"),
                    "span": span,
                }
            else:
                unwrapped = _unwrap_group(_unwrap_arg(return_value))
                value_ir = self._lower_expr(unwrapped)
                if (
                    unwrapped.get("kind") == "call"
                    and _dotted_path(cast("dict[str, object]", unwrapped.get("callee", {}))) == "Err"
                ):
                    is_error_exit = True
            if is_error_exit:
                return [{
                    "op": "fail_exit",
                    "rule_family": "branch",
                    "site_id": self._next_site_id(statement, "fail_exit"),
                    "span": span,
                    "value": value_ir,
                    "loans_restored": not active_loans,
                    "pending_loans": list(active_loans),
                }]
            return [{
                "op": "ret",
                "rule_family": "value",
                "site_id": self._next_site_id(statement, "ret"),
                "span": span,
                "value": value_ir,
                "loans_restored": not active_loans,
            }]

        if statement_kind == "block":
            return [self._lower_block(statement, active_loans)]

        if statement_kind in {"break", "continue"}:
            return [{
                "op": f"loop_{statement_kind}",
                "rule_family": "loop",
                "site_id": self._next_site_id(statement, statement_kind),
                "span": span,
            }]

        return [{
            "op": f"unknown_stmt:{statement_kind}",
            "rule_family": "unknown",
            "site_id": self._next_site_id(statement, "unknown_stmt"),
            "span": span,
        }]

    def _lower_expr(self, expr: object) -> dict[str, object]:
        node = _unwrap_group(_unwrap_arg(expr))
        expression_kind = str(node.get("kind", ""))
        span = self._span_of(node)

        if expression_kind in {"nat", "bool", "character", "unit"}:
            return {
                "op": f"const_{expression_kind}",
                "rule_family": "value",
                "site_id": self._next_site_id(node, f"const_{expression_kind}"),
                "span": span,
                "literal": node.get("value"),
            }

        if expression_kind == "name":
            name = _node_text(node)
            if name in self.constants:
                constant = self.constants[name]
                return {
                    "op": "const_nat",
                    "rule_family": "value",
                    "site_id": self._next_site_id(node, "constant"),
                    "span": span,
                    "constant": name,
                    "type": constant["type"],
                    "literal": constant["literal"],
                }
            if name in self.union_constructors:
                return {
                    "op": "construct_union",
                    "rule_family": "value",
                    "site_id": self._next_site_id(node, "ctor"),
                    "span": span,
                    "ctor": name,
                }
            if self.schema == 2 and name not in self._slot_by_name and name not in _INT_SPECS:
                raise Stage0IRRefusalError("unbound_name", self.function_name, f"no runtime slot or constant for {name}")
            return {
                "op": "var",
                "rule_family": "value",
                "site_id": self._next_site_id(node, "var"),
                "span": span,
                "name": name,
            }

        if expression_kind == "unary":
            operator = _node_text(node.get("operator"))
            inner = self._lower_expr(_unwrap_arg(node["value"]))
            if operator in {"in", "ref", "out", "move"}:
                return {
                    "op": "cap_borrow",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(node, f"borrow_{operator}"),
                    "span": span,
                    "mode": operator,
                    "expr": inner,
                }
            return {
                "op": "scalar_unary",
                "rule_family": "value",
                "site_id": self._next_site_id(node, "unary"),
                "span": span,
                "operator": operator,
                "expr": inner,
            }

        if expression_kind == "binary":
            operator = _node_text(node.get("operator"))
            left_ir = self._lower_expr(_unwrap_arg(node["left"]))
            right_ir = self._lower_expr(_unwrap_arg(node["right"]))
            if operator in {"&&", "||"}:
                return {
                    "op": "short_circuit_branch",
                    "rule_family": "branch",
                    "site_id": self._next_site_id(node, "short_circuit"),
                    "span": span,
                    "operator": operator,
                    "left": left_ir,
                    "right": right_ir,
                    "loans_balanced": True,
                    "all_exits_restore_loans": True,
                }
            return {
                "op": "scalar_binary",
                "rule_family": "value",
                "site_id": self._next_site_id(node, "binary"),
                "span": span,
                "operator": operator,
                "left": left_ir,
                "right": right_ir,
            }

        if expression_kind == "index":
            capability_ir = self._lower_expr(_unwrap_arg(node["value"]))
            index_ir = self._lower_expr(_unwrap_arg(node["index"]))
            return {
                "op": "mem_read",
                "rule_family": "read",
                "site_id": self._next_site_id(node, "mem_read"),
                "span": span,
                "cap": capability_ir,
                "index": index_ir,
            }

        if expression_kind == "member":
            member_name = _node_text(node["name"])
            path = _dotted_path(node)
            if path is not None and path in self.union_constructors:
                return {
                    "op": "construct_union",
                    "rule_family": "value",
                    "site_id": self._next_site_id(node, "ctor"),
                    "span": span,
                    "ctor": path,
                }
            receiver_ir = self._lower_expr(_unwrap_arg(node["value"]))
            return {
                "op": "read_field",
                "rule_family": "read",
                "site_id": self._next_site_id(node, f"member_{member_name}"),
                "span": span,
                "field": member_name,
                "target": receiver_ir,
            }

        if expression_kind == "is":
            value_ir = self._lower_expr(_unwrap_arg(node["value"]))
            pattern_node = cast("dict[str, object]", node.get("pattern", {}))
            return {
                "op": "pattern_test",
                "rule_family": "branch",
                "site_id": self._next_site_id(node, "is"),
                "span": span,
                "value": value_ir,
                **self._lower_pattern(pattern_node),
                "loans_balanced": True,
                "all_exits_restore_loans": True,
            }

        if expression_kind == "call":
            return self._lower_call(node)

        return {
            "op": f"unknown_expr:{expression_kind}",
            "rule_family": "unknown",
            "site_id": self._next_site_id(node, "unknown_expr"),
            "span": span,
        }

    def _lower_call(self, call_node: dict[str, object]) -> dict[str, object]:
        span = self._span_of(call_node)
        callee = _unwrap_group(cast("dict[str, object]", call_node.get("callee", {})))
        raw_args = [_unwrap_arg(argument) for argument in cast("list[object]", call_node.get("arguments", []))]
        args_ir = [self._lower_expr(argument) for argument in raw_args]

        if callee.get("kind") == "member":
            method_name = _node_text(callee["name"])
            receiver_ir = self._lower_expr(_unwrap_arg(callee["value"]))
            if method_name == "Slice":
                return {
                    "op": "cap_narrow",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(call_node, "cap_slice"),
                    "span": span,
                    "cap": receiver_ir,
                    "args": args_ir,
                    "bounds_checked": True,
                    "widens_bounds": False,
                }
            if method_name == "ReadOnly":
                return {
                    "op": "cap_attenuate",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(call_node, "cap_readonly"),
                    "span": span,
                    "cap": receiver_ir,
                    "keep_read": True,
                    "keep_write": False,
                    "raises_perms": False,
                }
            if method_name == "Invalidate":
                return {
                    "op": "cap_invalidate",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(call_node, "cap_invalidate"),
                    "span": span,
                    "cap": receiver_ir,
                    "raises_perms": False,
                }
            if method_name == "Disjoint":
                return {
                    "op": "cap_disjoint",
                    "rule_family": "read",
                    "site_id": self._next_site_id(call_node, "cap_disjoint"),
                    "span": span,
                    "cap": receiver_ir,
                    "args": args_ir,
                }
            if method_name in {"Fill", "CopyPrefix", "Write"}:
                return {
                    "op": f"mem_{method_name.lower()}",
                    "rule_family": "write",
                    "site_id": self._next_site_id(call_node, f"span_{method_name.lower()}"),
                    "span": span,
                    "cap": receiver_ir,
                    "args": args_ir,
                }
            if method_name in _NUMERIC_VALUE_INTRINSICS:
                return {
                    "op": "scalar_intrinsic",
                    "rule_family": "value",
                    "site_id": self._next_site_id(call_node, f"intrinsic_{method_name}"),
                    "span": span,
                    "intrinsic": method_name,
                    "target": receiver_ir,
                    "args": args_ir,
                }

        callee_name = _dotted_path(callee)
        if callee_name in {"Ok", "Err"} or callee_name in self.records_by_name or callee_name in self.union_constructors:
            return {
                "op": "construct_value",
                "rule_family": "value",
                "site_id": self._next_site_id(call_node, f"ctor_{callee_name}"),
                "span": span,
                "ctor": callee_name,
                "args": args_ir,
            }

        call_site = span[0]
        target_site = self.checked.call_declarations.get(call_site)
        resolved_name = (
            self.function_names_by_site.get(target_site, callee_name or "<static>")
            if target_site is not None else (callee_name or "<static>")
        )
        return {
            "op": "call_static",
            "rule_family": "call",
            "site_id": self._next_site_id(call_node, f"call_{resolved_name}"),
            "span": span,
            "callee": resolved_name,
            "args": args_ir,
            "preserves_caller_frame": True,
        }


def _collect_ir_nodes(node: object) -> list[dict[str, object]]:
    """Collect every IR node dict in deterministic pre-order traversal."""
    nodes: list[dict[str, object]] = []
    if isinstance(node, dict):
        nodes.append(node)
        for key in _CHILD_KEYS:
            child = node.get(key)
            if child is not None and not (key in {"src", "target"} and isinstance(child, str)):
                nodes.extend(_collect_ir_nodes(child))
        for list_key in _CHILD_LIST_KEYS:
            children = node.get(list_key)
            if list_key in node:
                if not isinstance(children, list):
                    raise Stage0IRRefusalError("unknown_ir_op_refused", str(node.get("site_id")), "expected IR node list")
                for item in children:
                    nodes.extend(_collect_ir_nodes(item))
    elif isinstance(node, list):
        for item in node:
            nodes.extend(_collect_ir_nodes(item))
    else:
        raise Stage0IRRefusalError("unknown_ir_op_refused", "<unknown-site>", "expected IR node")
    return nodes


def erase_ir_proofs(ir_doc: Mapping[str, object]) -> tuple[dict[str, object], int]:
    """Erase all proof_ghost IR nodes and proof-declaration metadata from a Stage-0 IR module."""
    removed = 0

    def _erase_node(node: dict[str, object]) -> dict[str, object]:
        nonlocal removed
        cloned: dict[str, object] = {}
        for key, value in node.items():
            if key in _CHILD_KEYS and isinstance(value, dict) and "op" in value:
                cloned[key] = _erase_node(value)
            elif key in _CHILD_LIST_KEYS and isinstance(value, list):
                kept: list[object] = []
                for item in value:
                    if isinstance(item, dict) and item.get("op") == "proof_ghost":
                        removed += 1
                        continue
                    kept.append(_erase_node(item) if isinstance(item, dict) and "op" in item else copy.deepcopy(item))
                cloned[key] = kept
            else:
                cloned[key] = copy.deepcopy(value)
        return cloned

    erased_functions: list[dict[str, object]] = []
    for function in cast("list[dict[str, object]]", ir_doc.get("functions", [])):
        erased_frame = _erase_node(cast("dict[str, object]", function["frame"]))
        erased_functions.append({
            "name": function["name"],
            "span": list(cast("list[int]", function["span"])),
            "parameters": copy.deepcopy(function["parameters"]),
            "result_type": function["result_type"],
            "frame": erased_frame,
        })

    erased_doc: dict[str, object] = {
        "schema": ir_doc["schema"],
        "scope": ir_doc["scope"],
        "module": ir_doc["module"],
        "source_path": ir_doc["source_path"],
        "source_sha256": ir_doc["source_sha256"],
        "functions": erased_functions,
    }
    if ir_doc["schema"] == 2:
        erased_doc["constants"] = copy.deepcopy(ir_doc["constants"])
    return erased_doc, removed


type _FrameRows = list[tuple[dict[str, object], list[dict[str, object]]]]


def _frame_rows(ir_doc: Mapping[str, object]) -> _FrameRows:
    """Keep one preorder per function for the duration of a validation."""
    functions = cast("list[dict[str, object]]", ir_doc.get("functions", []))
    return [(function, _collect_ir_nodes(function.get("frame"))) for function in functions]


def run_closed_census(ir_doc: Mapping[str, object]) -> dict[str, object]:
    """Run the closed 9-family constructor census across all emitted Stage-0 IR nodes."""
    return _run_closed_census(_frame_rows(ir_doc))


def _run_closed_census(rows: _FrameRows) -> dict[str, object]:
    counts: dict[str, int] = dict.fromkeys(RULE_FAMILIES, 0)
    unknown_sites: list[dict[str, str]] = []
    total_nodes = 0

    for _, nodes in rows:
        for node in nodes:
            total_nodes += 1
            rule_family = str(node.get("rule_family", "unknown"))
            site_id = str(node.get("site_id", "<unknown-site>"))
            op = str(node.get("op", "<unknown-op>"))
            if _OP_FAMILIES.get(op) != rule_family:
                unknown_sites.append({"site_id": site_id, "op": op, "rule_family": rule_family})
            else:
                counts[rule_family] += 1

    if unknown_sites:
        first = unknown_sites[0]
        raise Stage0IRRefusalError(
            "unknown_ir_op_refused",
            first["site_id"],
            f"constructor {first['op']!r} (rule_family={first['rule_family']!r}) is outside the closed 9-family Stage-0 grammar",
        )

    return {
        "closed_families": list(RULE_FAMILIES),
        "family_counts": counts,
        "total_nodes": total_nodes,
        "unknown_sites": unknown_sites,
    }


def verify_purecap_frames(ir_doc: Mapping[str, object]) -> dict[str, object]:
    """Verify purecap frame discipline: zero dynamic allocation and zero integer capability spills."""
    return _verify_purecap_frames(_frame_rows(ir_doc))


def _verify_purecap_frames(rows: _FrameRows) -> dict[str, object]:
    total_cap_slots = 0
    total_int_slots = 0

    for function, nodes in rows:
        frame = cast("dict[str, object]", function["frame"])
        frame_site = str(frame.get("site_id", function.get("name", "<frame>")))
        if frame.get("dynamic_allocation") is not False:
            raise Stage0IRRefusalError(
                "dynamic_frame_alloc_refused",
                frame_site,
                "Stage-0 purecap frame forbids dynamic stack or heap allocation",
            )
        slot_kinds: dict[int, str] = {}
        for slot in cast("list[dict[str, object]]", frame.get("spill_slots", [])):
            slot_index = slot.get("slot")
            slot_kind = str(slot.get("slot_kind"))
            if type(slot_index) is not int or slot_index != len(slot_kinds):
                raise Stage0IRRefusalError(
                    "integer_capability_spill_refused",
                    frame_site,
                    f"frame requires contiguous slots starting at zero, expected {len(slot_kinds)}, got {slot_index!r}",
                )
            if slot_kind not in {"int", "cap"}:
                raise Stage0IRRefusalError(
                    "integer_capability_spill_refused", frame_site, f"invalid frame slot kind {slot_kind!r}"
                )
            slot_kinds[slot_index] = slot_kind
            if slot_kind == "cap":
                total_cap_slots += 1
            else:
                total_int_slots += 1

        for node in nodes:
            op = str(node.get("op", ""))
            site_id = str(node.get("site_id", frame_site))
            if op in {"cap_spill", "cap_reload"} or (op == "cap_move" and "slot" in node):
                slot_index = node.get("slot")
                declared_kind = slot_kinds.get(slot_index) if type(slot_index) is int else None
                node_kind = str(node.get("slot_kind", declared_kind))
                if declared_kind != "cap" or node_kind != "cap":
                    raise Stage0IRRefusalError(
                        "integer_capability_spill_refused",
                        site_id,
                        f"{op} targets slot {slot_index} with slot_kind={declared_kind!r}, breaking CHERI capability tag",
                    )

    return {
        "passed": True,
        "dynamic_allocation_sites": [],
        "integer_capability_spill_sites": [],
        "functions_checked": len(rows),
        "total_cap_slots": total_cap_slots,
        "total_int_slots": total_int_slots,
    }


def verify_capability_discipline(ir_doc: Mapping[str, object]) -> None:
    """Verify no Stage-0 capability node widens bounds, raises permissions, or forges tags."""
    _verify_capability_discipline(_frame_rows(ir_doc))


def _verify_capability_discipline(rows: _FrameRows) -> None:
    for _, nodes in rows:
        for node in nodes:
            if node.get("rule_family") != "capability":
                continue
            site_id = str(node.get("site_id", "<cap-site>"))
            op = str(node.get("op", ""))
            if op in {"cap_widen", "cap_forge_int", "cap_raise_perm"} or node.get("widens_bounds") is True:
                raise Stage0IRRefusalError(
                    "capability_bound_widening_refused",
                    site_id,
                    f"capability op {op!r} widens bounds or escalates authority beyond source capability",
                )
            if node.get("raises_perms") is True:
                raise Stage0IRRefusalError(
                    "capability_bound_widening_refused",
                    site_id,
                    f"capability op {op!r} raises permissions beyond source capability",
                )
            if op == "cap_narrow" and node.get("bounds_checked") is not True:
                raise Stage0IRRefusalError(
                    "capability_bound_widening_refused",
                    site_id,
                    "cap_narrow lacks proved sub-range representability and bounds check",
                )


def verify_bounded_loops(ir_doc: Mapping[str, object]) -> None:
    """Verify every loop node carries finite range or ranking/decreases bound evidence."""
    _verify_bounded_loops(_frame_rows(ir_doc))


def _verify_bounded_loops(rows: _FrameRows) -> None:
    for _, nodes in rows:
        for node in nodes:
            if node.get("rule_family") != "loop":
                continue
            op = str(node.get("op", ""))
            if op in {"loop_break", "loop_continue"}:
                continue
            site_id = str(node.get("site_id", "<loop-site>"))
            if node.get("bounded") is not True:
                raise Stage0IRRefusalError(
                    "unbounded_loop_refused",
                    site_id,
                    f"loop {op!r} lacks explicit finite bound or decreases ranking measure",
                )


def _loan_flow(node: dict[str, object], active: frozenset[int]) -> frozenset[int] | None:
    """Track explicit IR loans along each reachable path. None denotes a function exit."""
    op = node["op"]
    site = str(node.get("site_id", "<loan-site>"))

    def refuse(reason: str) -> Stage0IRRefusalError:
        return Stage0IRRefusalError("missing_error_exit_restoration_refused", site, reason)

    if op in {"loan_acquire", "loan_restore"}:
        loan = node.get("loan")
        if type(loan) is not int or loan < 0 or (loan in active) != (op == "loan_restore"):
            raise refuse(f"invalid {op} for loan {loan}")
        return active ^ {loan}
    if op in {"fail_exit", "ret"}:
        if active:
            raise refuse(f"{op} leaves active loans {sorted(active)}")
        return None
    if op == "seq":
        for child in cast("list[dict[str, object]]", node.get("stmts", [])):
            result = _loan_flow(child, active)
            if result is None:
                return None
            active = result
        return active
    if op in {"branch", "branch_match"}:
        arms = [node.get("then"), node.get("else")] if op == "branch" else node.get("arms")
        if not isinstance(arms, list) or not arms:
            raise refuse("missing branch arms")
        returns = True
        for arm in arms:
            if not isinstance(arm, dict):
                raise refuse("missing branch arm")
            result = _loan_flow(arm, active)
            if result is not None:
                if result != active:
                    raise refuse("branch does not restore entry loans")
                returns = False
        return None if returns else active
    if op in {"frame", "branch_arm", "loop_bounded"} and isinstance(body := node.get("body"), dict):
        result = _loan_flow(body, active)
        if op == "loop_bounded":
            if result is not None and result != active:
                raise refuse("loop does not restore entry loans")
            return active
        return result
    return active


def verify_branch_loan_restoration(ir_doc: Mapping[str, object]) -> None:
    """Verify every branch and error/failure exit restores borrowed loans."""
    _verify_branch_loan_restoration(_frame_rows(ir_doc))


def _verify_branch_loan_restoration(rows: _FrameRows) -> None:
    for function, nodes in rows:
        for node in nodes:
            site_id = str(node.get("site_id", "<branch-site>"))
            op = str(node.get("op", ""))
            if op in {"fail_exit", "ret"} and (
                node.get("loans_restored") is not True or node.get("pending_loans", []) != []
            ):
                raise Stage0IRRefusalError(
                    "missing_error_exit_restoration_refused",
                    site_id,
                    f"{op} leaves borrowed capability loans unrestored",
                )
            if (
                op in {"branch", "branch_match", "short_circuit_branch", "pattern_test"}
                and (node.get("all_exits_restore_loans") is not True or node.get("loans_balanced") is not True)
            ):
                raise Stage0IRRefusalError(
                    "missing_error_exit_restoration_refused",
                    site_id,
                    f"{op} fails to restore active loans on every ordinary and error exit",
                )
            if op == "branch_arm" and node.get("loans_restored") is not True:
                raise Stage0IRRefusalError(
                    "missing_error_exit_restoration_refused",
                    site_id,
                    "match arm fails to restore borrowed capability loans",
                )
        frame = cast("dict[str, object]", function["frame"])
        outstanding = _loan_flow(frame, frozenset())
        if outstanding is not None and outstanding:
            raise Stage0IRRefusalError(
                "missing_error_exit_restoration_refused", str(frame.get("site_id")), "function leaves active loans",
            )


def _validate_stage0_ir(ir_doc: Mapping[str, object], *, stage: str = "erased",
                        exported: bool = True) -> tuple[dict[str, object], dict[str, object]]:
    """Check the schema 2 export grammar, then the invariants shared with schema 1 and synthetic terms."""
    if exported:
        native_stage0_validation.check_module(ir_doc, stage)
    rows = _frame_rows(ir_doc)
    if not exported and stage != "pre-erasure":
        for _, nodes in rows:
            for node in nodes:
                if node.get("op") == "proof_ghost":
                    raise Stage0IRRefusalError("unerased_proof", str(node.get("site_id")),
                                               "proof marker survived erasure", stage=stage,
                                               span=cast("list[int] | None", node.get("span")))
    try:
        census = _run_closed_census(rows)
        frame_check = _verify_purecap_frames(rows)
        _verify_capability_discipline(rows)
        _verify_bounded_loops(rows)
        _verify_branch_loan_restoration(rows)
    except Stage0IRRefusalError as error:
        span = next((node.get("span") for _, nodes in rows for node in nodes
                     if node.get("site_id") == error.site_id), None)
        raise Stage0IRRefusalError(error.control, error.site_id, error.reason, stage=stage,
                                   span=cast("list[int] | None", span)) from error
    return census, frame_check


def _build_ir_module(
    source_rel: str,
    ast_root: dict[str, object],
    checked: CheckedElaboration,
    *,
    schema: int,
    emit_proof_ghosts: bool,
) -> tuple[dict[str, object], list[dict[str, object]], list[dict[str, object]]]:
    module_name = _node_text(ast_root["name"])
    decls = cast("list[dict[str, object]]", ast_root.get("declarations", []))

    records_by_name: dict[str, dict[str, object]] = {}
    union_constructors: set[str] = set()
    erased_proof_decls: list[dict[str, object]] = []
    function_names_by_site: dict[int, str] = {}
    constants: _Constants = {}

    for decl in decls:
        declaration_kind = str(decl.get("kind", ""))
        if declaration_kind == "constant" and schema == 2:
            name = _node_text(decl["name"])
            value = _unwrap_group(cast("dict[str, object]", decl["value"]))
            runtime_type = _node_text(decl["type"])
            if value["kind"] != "nat" or runtime_type not in _UNSIGNED:
                raise Stage0IRRefusalError("unsupported_constant", name, "expected an unsigned integer literal")
            constants[name] = {"type": runtime_type, "literal": value["value"], "span": decl["span"]}
        elif declaration_kind == "record":
            records_by_name[_node_text(decl["name"])] = decl
        elif declaration_kind == "union":
            union_name = _node_text(decl["name"])
            for ctor in cast("list[dict[str, object]]", decl.get("constructors", [])):
                constructor_name = _node_text(ctor["name"])
                union_constructors.add(constructor_name)
                union_constructors.add(f"{union_name}.{constructor_name}")
        elif declaration_kind in {"theorem", "lemma", "definition"}:
            erased_proof_decls.append({
                "name": _node_text(decl["name"]),
                "kind": declaration_kind,
                "span": list(cast("list[int]", decl["span"])),
            })
        elif declaration_kind == "function":
            site = cast("list[int]", decl["span"])[0]
            function_names_by_site[site] = _node_text(decl["name"])

    capability_records: set[str] = set()
    changed = True
    while changed:
        changed = False
        for record_name, record_node in records_by_name.items():
            if record_name in capability_records:
                continue
            for field_node in cast("list[dict[str, object]]", record_node.get("fields", [])):
                if _type_contains_capability(field_node.get("type"), capability_records, records_by_name):
                    capability_records.add(record_name)
                    changed = True
                    break

    functions: list[dict[str, object]] = []
    erased_proof_sites: list[dict[str, object]] = []
    for decl in decls:
        if decl.get("kind") != "function" or decl.get("body") is None:
            continue
        site = cast("list[int]", decl["span"])[0]
        function_name = _node_text(decl["name"])
        signature = checked.runtime.signatures.get(site)
        if signature is None:
            raise ValueError(f"function {function_name!r} in {source_rel} lacks a checked runtime signature")
        lowerer = _Stage0FunctionLowerer(
            module_name,
            decl,
            signature,
            checked,
            capability_records,
            records_by_name,
            union_constructors,
            function_names_by_site,
            schema=schema,
            constants=constants,
            emit_proof_ghosts=emit_proof_ghosts,
        )
        functions.append(lowerer.lower_function())
        erased_proof_sites.extend(lowerer.erased_proof_sites)

    ir_doc: dict[str, object] = {
        "schema": schema,
        "scope": f"holdfast-native-stage0-ir-v{schema}",
        "module": module_name,
        "source_path": source_rel,
        "source_sha256": checked.source_sha256,
        "functions": functions,
    }
    if schema == 2:
        ir_doc["constants"] = constants
    return ir_doc, erased_proof_decls, erased_proof_sites


def lower_source_to_stage0_ir(root: Path, source_path: Path, *, schema: int = 1) -> dict[str, object]:
    """Parse, elaborate, lower to Stage-0 capability IR, census, and check proof erasure."""
    if type(schema) is not int or schema not in (1, 2):
        raise ValueError("expected Stage-0 IR schema 1 or 2")
    resolved = source_path if source_path.is_absolute() else root / source_path
    try:
        source_rel = resolved.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        source_rel = str(source_path)

    source = parser.read_source(resolved)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    return lower_checked_to_stage0_ir(source_rel, elaborate.elaborate(source, parsed), schema=schema)


def lower_checked_to_stage0_ir(source_rel: str, checked: CheckedElaboration, *, schema: int) -> dict[str, object]:
    """Use the same elaboration for a source-site query and both Stage 0 exports."""
    if type(schema) is not int or schema not in (1, 2):
        raise ValueError("expected Stage-0 IR schema 1 or 2")
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"{source_rel} relies on solver axioms: {ledger}")

    envelope = json.loads(checked.syntax)
    ast_root = cast("dict[str, object]", envelope.get("ast", envelope))
    if ast_root.get("kind") != "surface_file":
        raise ValueError(f"expected surface_file AST root in {source_rel}, got {ast_root.get('kind')!r}")

    full_ir, erased_proof_decls, erased_proof_sites = _build_ir_module(
        source_rel, ast_root, checked, schema=schema, emit_proof_ghosts=True,
    )
    direct_erased_ir, _, _ = _build_ir_module(
        source_rel, ast_root, checked, schema=schema, emit_proof_ghosts=False,
    )

    pre_census, frame_check = _validate_stage0_ir(full_ir, stage="pre-erasure", exported=schema == 2)
    erased_ir, ghost_nodes_removed = erase_ir_proofs(full_ir)
    post_census, post_frame_check = _validate_stage0_ir(erased_ir, stage="erased", exported=schema == 2)
    if post_frame_check != frame_check:
        raise ValueError(f"proof erasure altered purecap frame check for {source_rel}")

    erased_bytes_from_full = canonical_bytes(erased_ir)
    erased_bytes_direct = canonical_bytes(direct_erased_ir)
    if erased_bytes_from_full != erased_bytes_direct:
        raise ValueError(f"proof erasure invariance failed for {source_rel}")

    return {
        "schema": schema,
        "scope": full_ir["scope"],
        "module": full_ir["module"],
        "source_path": source_rel,
        "source_sha256": checked.source_sha256,
        "erased_proof_declarations": erased_proof_decls,
        "erased_proof_sites": erased_proof_sites,
        "functions": erased_ir["functions"],
        "pre_erasure_ir": full_ir,
        "erased_ir": erased_ir,
        "census": post_census,
        "pre_erasure_census": pre_census,
        "purecap_frame_check": frame_check,
        "proof_erasure": {
            "byte_identical": True,
            "erased_ir_sha256": sha256_bytes(erased_bytes_from_full),
            "ghost_nodes_removed": ghost_nodes_removed,
        },
    }


def _exercise_negative_controls(base_ir: Mapping[str, object]) -> list[dict[str, object]]:
    """Mutate a valid Stage-0 IR module in 5 independent ways and verify every refusal."""
    results: list[dict[str, object]] = []

    def _first_function_statements(doc: dict[str, object]) -> tuple[str, list[dict[str, object]]]:
        function = cast("list[dict[str, object]]", doc["functions"])[0]
        frame = cast("dict[str, object]", function["frame"])
        body = cast("dict[str, object]", frame["body"])
        stmts = cast("list[dict[str, object]]", body["stmts"])
        return str(function["name"]), stmts

    def _expect_refusal(control_name: str, mutated: dict[str, object]) -> None:
        try:
            _validate_stage0_ir(mutated, exported=False)
        except Stage0IRRefusalError as refusal:
            if refusal.control != control_name:
                raise AssertionError(
                    f"negative control {control_name!r} triggered wrong refusal {refusal.control!r}: {refusal.reason}"
                ) from refusal
            results.append({
                "name": control_name,
                "refused": True,
                "site_id": refusal.site_id,
                "reason": refusal.reason,
            })
        else:
            raise AssertionError(f"negative control {control_name!r} unexpectedly passed Stage-0 validation")

    # 1. Unknown IR constructor outside the 9 closed rule families
    unknown_op_ir = copy.deepcopy(dict(base_ir))
    function_name, stmts = _first_function_statements(unknown_op_ir)
    stmts.insert(0, {
        "op": "vector_shuffle_lane",
        "rule_family": "unknown",
        "site_id": f"{function_name}@neg:unknown_op",
        "span": [0, 0],
    })
    _expect_refusal("unknown_ir_op_refused", unknown_op_ir)

    # 2. Capability bound widening / permission escalation
    widened_bounds_ir = copy.deepcopy(dict(base_ir))
    function_name, stmts = _first_function_statements(widened_bounds_ir)
    stmts.insert(0, {
        "op": "cap_narrow",
        "rule_family": "capability",
        "site_id": f"{function_name}@neg:cap_bound_widen",
        "span": [0, 0],
        "bounds_checked": False,
        "widens_bounds": True,
    })
    _expect_refusal("capability_bound_widening_refused", widened_bounds_ir)

    # 3. Spilling a capability into an integer slot
    integer_spill_ir = copy.deepcopy(dict(base_ir))
    function = cast("list[dict[str, object]]", integer_spill_ir["functions"])[0]
    frame = cast("dict[str, object]", function["frame"])
    slots = cast("list[dict[str, object]]", frame["spill_slots"])
    integer_slot = next(
        (int(cast("int", slot["slot"])) for slot in slots if slot.get("slot_kind") == "int"),
        len(slots),
    )
    if integer_slot == len(slots):
        slots.append({"slot": integer_slot, "name": "_neg_int_slot", "slot_kind": "int", "type": "usize"})
    _, stmts = _first_function_statements(integer_spill_ir)
    stmts.insert(0, {
        "op": "cap_spill",
        "rule_family": "capability",
        "site_id": f"{function['name']}@neg:int_cap_spill",
        "span": [0, 0],
        "src": "pkt",
        "slot": integer_slot,
        "slot_kind": "int",
    })
    _expect_refusal("integer_capability_spill_refused", integer_spill_ir)

    # 4. Data-dependent unbounded loop without decreases/finite-range evidence
    unbounded_loop_ir = copy.deepcopy(dict(base_ir))
    function_name, stmts = _first_function_statements(unbounded_loop_ir)
    stmts.insert(0, {
        "op": "loop_bounded",
        "rule_family": "loop",
        "site_id": f"{function_name}@neg:unbounded_loop",
        "span": [0, 0],
        "bounded": False,
        "bound_kind": "unbounded",
        "body": {
            "op": "nop",
            "rule_family": "sequence",
            "site_id": f"{function_name}@neg:loop_body",
            "span": [0, 0],
        },
    })
    _expect_refusal("unbounded_loop_refused", unbounded_loop_ir)

    # 5. Missing loan restoration on error/failure exit
    unrestored_loan_ir = copy.deepcopy(dict(base_ir))
    function_name, stmts = _first_function_statements(unrestored_loan_ir)
    stmts.insert(0, {
        "op": "branch",
        "rule_family": "branch",
        "site_id": f"{function_name}@neg:missing_err_restore",
        "span": [0, 0],
        "loans_balanced": False,
        "all_exits_restore_loans": False,
        "then": {
            "op": "fail_exit",
            "rule_family": "branch",
            "site_id": f"{function_name}@neg:fail_exit_unrestored",
            "span": [0, 0],
            "loans_restored": False,
        },
        "else": {
            "op": "nop",
            "rule_family": "sequence",
            "site_id": f"{function_name}@neg:else_nop",
            "span": [0, 0],
        },
    })
    _expect_refusal("missing_error_exit_restoration_refused", unrestored_loan_ir)

    return results


def qualify_native_stage0_ir(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Qualify Q25dd Stage-0 native capability IR with Rocq/rocqchk and both release clients."""
    rocq_text = NATIVE_STAGE0_IR_V.read_text(encoding="utf-8")
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"native_stage0_ir.v must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            [("native_stage0_ir.v", rocq_text.encode("utf-8"))],
            audit_imports=("native_stage0_ir",),
            theorem_refs=[f"NativeStage0IR.{name}" for name in NATIVE_STAGE0_IR_THEOREMS],
            module_name="NativeStage0IR",
            audit_filename="AuditNativeStage0IR.v",
            prefix="holdfast-native-stage0-ir-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in NativeStage0IR: {axioms}")
        rocq_verified = True

    first_slice_rep = lower_source_to_stage0_ir(root, _FIRST_SLICE_PATH)
    copy_service_rep = lower_source_to_stage0_ir(root, _COPY_SERVICE_PATH)
    negative_controls = _exercise_negative_controls(
        cast("dict[str, object]", first_slice_rep["erased_ir"]),
    )

    def _client_summary(report: Mapping[str, object]) -> dict[str, object]:
        return {
            "module": report["module"],
            "source_path": report["source_path"],
            "source_sha256": report["source_sha256"],
            "function_count": len(cast("list[object]", report["functions"])),
            "function_names": [function["name"] for function in cast("list[dict[str, object]]", report["functions"])],
            "erased_proof_declaration_count": len(cast("list[object]", report["erased_proof_declarations"])),
            "erased_proof_site_count": len(cast("list[object]", report["erased_proof_sites"])),
            "census": report["census"],
            "pre_erasure_census": report["pre_erasure_census"],
            "purecap_frame_check": report["purecap_frame_check"],
            "proof_erasure": report["proof_erasure"],
        }

    return {
        "schema": 1,
        "scope": "holdfast-native-stage0-ir-v1",
        "item": "Q25dd",
        "accepted": True,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(NATIVE_STAGE0_IR_THEOREMS),
        "rule_families": list(RULE_FAMILIES),
        "clients": {
            "first_slice": _client_summary(first_slice_rep),
            "copy_service": _client_summary(copy_service_rep),
        },
        "negative_controls": negative_controls,
        "interim_compiler_retired": False,
        "production_admission": False,
        "open_prerequisites": {
            "freehold_m1_10_selection": "FreeHold M1.10 native compiler route selection remains open",
            "Q25dh": "target codegen, register allocation validation, and Sail simulation remain open",
            "Q25dk": "self-hosting bootstrap and seed retirement remain open",
        },
    }


def main(argv: list[str] | None = None) -> int:
    from toolchain.cli.holdfast_parser import run_subcommand

    return run_subcommand("check-native-ir", argv)


if __name__ == "__main__":
    raise SystemExit(main())
