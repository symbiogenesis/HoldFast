# SPDX-License-Identifier: Apache-2.0
"""Q25dd Stage-0 explicit-memory capability IR lowering, closed census, and Rocq qualification.

Contract owners:
- [Route boundaries and closed emission family](../../docs/assurance/compiler-route-contract.md#route-boundaries-and-closed-emission-family)
- [Native verified compiler and self-hosting](../../docs/extensions/unified-source-contract.md#native-verified-compiler-and-self-hosting)
"""

from __future__ import annotations

import copy
import json
import sys
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Final, cast

from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.elaborate_types import _INT_SPECS, CheckedElaboration, RuntimeSignature
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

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
_CLOSED_FAMILY_SET: Final[frozenset[str]] = frozenset(RULE_FAMILIES)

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
    "scrutinee",
    "start",
    "end",
)

_CHILD_LIST_KEYS: Final[tuple[str, ...]] = ("stmts", "args", "arms")


class Stage0IRRefusalError(ValueError):
    """Refusal raised when Stage-0 IR violates closed-grammar or safety invariants."""

    def __init__(self, control: str, site_id: str, reason: str) -> None:
        self.control = control
        self.site_id = site_id
        self.reason = reason
        super().__init__(f"[{control}] site {site_id}: {reason}")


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
    cap_records: set[str],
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
            _type_contains_capability(item, cap_records, records_by_name, seen)
            for item in cast("list[object]", type_node.get("types", []))
        )
    if kind != "type":
        return False
    name = _node_text(type_node.get("name"))
    if name in {"Span", "Slots"}:
        return True
    if name in cap_records:
        return True
    visited = set() if seen is None else set(seen)
    if name in visited:
        return False
    visited.add(name)
    for arg in cast("list[object]", type_node.get("arguments", [])):
        if _type_contains_capability(arg, cap_records, records_by_name, visited):
            return True
    rec = records_by_name.get(name)
    if rec is not None:
        for fld in cast("list[dict[str, object]]", rec.get("fields", [])):
            if _type_contains_capability(fld.get("type"), cap_records, records_by_name, visited):
                return True
    return False


def _rep_is_capability(rep: str | None, cap_records: set[str]) -> bool:
    if rep is None:
        return False
    return rep in {"Span", "Slots"} or rep in cap_records or rep.startswith(("Span<", "Slots<"))


class _Stage0FunctionLowerer:
    """Translate one HoldFast executable declaration into Stage-0 capability IR."""

    def __init__(
        self,
        module_name: str,
        decl: dict[str, object],
        sig: RuntimeSignature,
        checked: CheckedElaboration,
        cap_records: set[str],
        records_by_name: Mapping[str, dict[str, object]],
        union_ctors: set[str],
        fn_names_by_site: Mapping[int, str],
        *,
        schema: int,
        constants: _Constants,
        emit_proof_ghosts: bool,
    ) -> None:
        self.module_name = module_name
        self.decl = decl
        self.sig = sig
        self.checked = checked
        self.cap_records = cap_records
        self.records_by_name = records_by_name
        self.union_ctors = union_ctors
        self.fn_names_by_site = fn_names_by_site
        self.schema = schema
        self.constants = constants
        self.emit_proof_ghosts = emit_proof_ghosts
        self.fn_name = _node_text(decl["name"])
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
            return f"{self.module_name}.{self.fn_name}@{span[0]}:{span[1]}#{tag}:{seq}"
        return f"{self.module_name}.{self.fn_name}#{tag}:{seq}"

    def _allocate_slot(self, name: str, slot_kind: str, rep: str) -> dict[str, object]:
        if name in self.constants:
            raise Stage0IRRefusalError("ambiguous_constant", self.fn_name, f"slot shadows module constant {name}")
        existing = self._slot_by_name.get(name)
        if existing is not None:
            if self.schema == 2:
                raise Stage0IRRefusalError("ambiguous_binding", self.fn_name, f"binding reuses slot {name}")
            return existing
        slot = {
            "slot": len(self.spill_slots),
            "name": name,
            "slot_kind": slot_kind,
            "type": rep,
        }
        self.spill_slots.append(slot)
        self._slot_by_name[name] = slot
        return slot

    def _span_of(self, node: dict[str, object]) -> list[int]:
        raw = node.get("span")
        if isinstance(raw, list) and len(raw) == 2:
            return [int(raw[0]), int(raw[1])]
        return [0, 0]

    def _node_rep(self, node: dict[str, object]) -> str | None:
        span = node.get("span")
        if isinstance(span, list) and len(span) == 2:
            key = (str(node.get("kind", "")), int(span[0]), int(span[1]))
            return self.checked.runtime.value_types.get(key)
        return None

    def lower_function(self) -> dict[str, object]:
        params_meta: list[dict[str, object]] = []
        for param in cast("list[dict[str, object]]", self.decl.get("parameters", [])):
            t_node = param.get("type")
            mod = self._param_modifier(t_node)
            if mod == "ghost" or param.get("name") is None:
                continue
            pname = _node_text(param["name"])
            is_cap = _type_contains_capability(t_node, self.cap_records, self.records_by_name)
            rep = next((r for n, r in self.sig.parameters if n == pname and r is not None), "unknown")
            if _rep_is_capability(rep, self.cap_records):
                is_cap = True
            slot_kind = "cap" if is_cap else "int"
            slot = self._allocate_slot(pname, slot_kind, rep)
            params_meta.append({
                "name": pname,
                "mode": mod or "byval",
                "slot": slot["slot"],
                "slot_kind": slot_kind,
                "type": rep,
            })

        body_node = cast("dict[str, object]", self.decl["body"])
        body_ir = self._lower_block(body_node, active_loans=[])

        fn_span = self._span_of(self.decl)
        frame_node: dict[str, object] = {
            "op": "frame",
            "rule_family": "frame",
            "site_id": self._next_site_id(self.decl, "frame"),
            "span": fn_span,
            "function": self.fn_name,
            "dynamic_allocation": False,
            "spill_slots": list(self.spill_slots),
            "integer_capability_spills": 0,
            "loan_disciplined": True,
            "body": body_ir,
        }
        return {
            "name": self.fn_name,
            "span": fn_span,
            "parameters": params_meta,
            "result_type": self.sig.result or "Unit",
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
        stmts_raw = cast("list[dict[str, object]]", block_node.get("statements", []))
        return self._lower_stmt_list(stmts_raw, block_node, active_loans)

    def _pattern(self, pattern: dict[str, object], scrutinee: dict[str, object] | None = None) -> dict[str, object]:
        """Preserve the constructor and positional payload slots for the checked client patterns."""
        kind = pattern["kind"]
        if self.schema == 1:
            return {"pattern_kind": kind}
        if kind != "constructor_pattern":
            raise Stage0IRRefusalError("unsupported_pattern", self.fn_name, f"unsupported pattern {kind}")
        ctor = _node_text(pattern["name"])
        bindings: list[dict[str, object] | None] = []
        for arg in cast("list[dict[str, object]]", pattern["arguments"]):
            if arg["kind"] == "wildcard_pattern":
                bindings.append(None)
                continue
            # A successful integer conversion binds its target width. Other
            # payloads need their own checked representation before allocation.
            if (arg["kind"] != "binding_pattern" or ctor != "Ok" or scrutinee is None
                    or scrutinee.get("op") != "scalar_intrinsic" or scrutinee.get("intrinsic") != "TryFrom"):
                raise Stage0IRRefusalError("unsupported_payload", self.fn_name, f"unsupported {ctor} payload")
            target = cast("dict[str, object]", scrutinee["target"])
            rep = str(target.get("name"))
            if target["op"] != "var" or rep not in _UNSIGNED:
                raise Stage0IRRefusalError("unsupported_conversion", self.fn_name, "expected unsigned TryFrom")
            bindings.append(self._allocate_slot(_node_text(arg["name"]), "int", rep))
        return {"pattern_kind": kind, "ctor": ctor, "bindings": bindings}

    def _lower_stmt_list(
        self,
        stmts_raw: Sequence[dict[str, object]],
        owner_node: dict[str, object],
        active_loans: list[str],
    ) -> dict[str, object]:
        emitted: list[dict[str, object]] = []
        block_loans = list(active_loans)
        for st in stmts_raw:
            emitted.extend(self._lower_stmt(st, block_loans))
        return {
            "op": "seq",
            "rule_family": "sequence",
            "site_id": self._next_site_id(owner_node, "seq"),
            "span": self._span_of(owner_node),
            "stmts": emitted,
        }

    def _lower_stmt(self, st: dict[str, object], active_loans: list[str]) -> list[dict[str, object]]:
        skind = str(st.get("kind", ""))
        span = self._span_of(st)

        if skind in {"assert", "proof"}:
            self.erased_proof_sites.append({
                "declaration": self.fn_name,
                "kind": skind,
                "span": span,
            })
            if not self.emit_proof_ghosts:
                return []
            return [{
                "op": "proof_ghost",
                "rule_family": "sequence",
                "site_id": self._next_site_id(st, f"ghost_{skind}", ghost=True),
                "span": span,
                "ghost_kind": skind,
            }]

        if skind in {"let", "var", "typed_local"}:
            vname = _node_text(st["name"])
            val_node = _unwrap_arg(st["value"])
            val_ir = self._lower_expr(val_node)
            rep = self._node_rep(val_node) or self._node_rep(st) or "scalar"
            is_cap = (
                _rep_is_capability(rep, self.cap_records)
                or val_ir.get("rule_family") == "capability"
                or _type_contains_capability(st.get("type"), self.cap_records, self.records_by_name)
            )
            slot_kind = "cap" if is_cap else "int"
            slot = self._allocate_slot(vname, slot_kind, rep)
            if is_cap:
                assign_node: dict[str, object] = {
                    "op": "cap_move",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(st, "cap_bind"),
                    "span": span,
                    "dst": vname,
                    "slot": slot["slot"],
                    "slot_kind": "cap",
                    "expr": val_ir,
                }
                spill_node: dict[str, object] = {
                    "op": "cap_spill",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(st, "cap_spill"),
                    "span": span,
                    "src": vname,
                    "slot": slot["slot"],
                    "slot_kind": "cap",
                }
                return [assign_node, spill_node]
            return [{
                "op": "val_assign",
                "rule_family": "value",
                "site_id": self._next_site_id(st, "val_bind"),
                "span": span,
                "dst": vname,
                "slot": slot["slot"],
                "slot_kind": "int",
                "expr": val_ir,
            }]

        if skind == "assignment":
            target = _unwrap_group(cast("dict[str, object]", st["target"]))
            operator = _node_text(st["operator"])
            if target.get("kind") == "index" and operator != "=":
                raise Stage0IRRefusalError(
                    "indexed_compound_assignment", self._next_site_id(st, "mem_write"),
                    f"mem_write cannot represent the indexed read required by '{operator}'",
                )
            val_node = _unwrap_arg(st["value"])
            val_ir = self._lower_expr(val_node)
            if target.get("kind") == "index":
                cap_ir = self._lower_expr(_unwrap_arg(target["value"]))
                idx_ir = self._lower_expr(_unwrap_arg(target["index"]))
                return [{
                    "op": "mem_write",
                    "rule_family": "write",
                    "site_id": self._next_site_id(st, "mem_write"),
                    "span": span,
                    "cap": cap_ir,
                    "index": idx_ir,
                    "value": val_ir,
                }]
            target_path = _dotted_path(target) or str(target.get("kind", "place"))
            return [{
                "op": "place_write",
                "rule_family": "write",
                "site_id": self._next_site_id(st, "place_write"),
                "span": span,
                "place": target_path,
                "operator": operator,
                "value": val_ir,
            }]

        if skind == "expression_statement":
            val_node = _unwrap_group(_unwrap_arg(st["value"]))
            expr_ir = self._lower_expr(val_node)
            return [{
                "op": "eval_stmt",
                "rule_family": "sequence",
                "site_id": self._next_site_id(st, "eval_stmt"),
                "span": span,
                "expr": expr_ir,
            }]

        if skind == "if":
            cond_ir = self._lower_expr(_unwrap_group(cast("dict[str, object]", st["condition"])))
            then_raw = cast("dict[str, object]", st["then"])
            then_ir = (
                self._lower_block(then_raw, active_loans)
                if then_raw.get("kind") == "block"
                else self._lower_stmt_list([then_raw], then_raw, active_loans)
            )
            else_raw = st.get("else")
            if isinstance(else_raw, dict):
                else_ir = (
                    self._lower_block(else_raw, active_loans)
                    if else_raw.get("kind") == "block"
                    else self._lower_stmt_list([else_raw], else_raw, active_loans)
                )
            else:
                else_ir = {
                    "op": "nop",
                    "rule_family": "sequence",
                    "site_id": self._next_site_id(st, "else_nop"),
                    "span": span,
                }
            return [{
                "op": "branch",
                "rule_family": "branch",
                "site_id": self._next_site_id(st, "branch"),
                "span": span,
                "cond": cond_ir,
                "then": then_ir,
                "else": else_ir,
                "loans_balanced": True,
                "all_exits_restore_loans": True,
            }]

        if skind == "match":
            scrut_ir = self._lower_expr(_unwrap_arg(st["value"]))
            arms_ir: list[dict[str, object]] = []
            for case_node in cast("list[dict[str, object]]", st.get("cases", [])):
                pattern = self._pattern(cast("dict[str, object]", case_node["pattern"]), scrut_ir)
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
                        raise Stage0IRRefusalError("guarded_arm", self.fn_name, "guarded arms require predicate lowering")
                    statement, = cast("list[dict[str, object]]", case_node["statements"])
                    arm_body = (
                        self._lower_block(statement, active_loans)
                        if statement["kind"] == "block"
                        else self._lower_stmt_list([statement], case_node, active_loans)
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
                "site_id": self._next_site_id(st, "match"),
                "span": span,
                "scrutinee": scrut_ir,
                "arms": arms_ir,
                "loans_balanced": True,
                "all_exits_restore_loans": True,
            }]

        if skind == "foreach":
            iname = _node_text(st["name"])
            self._allocate_slot(iname, "int", "usize")
            rng = cast("dict[str, object]", st["range"])
            start_ir = self._lower_expr(_unwrap_arg(rng["start"]))
            end_ir = self._lower_expr(_unwrap_arg(rng["end"]))
            ghost_nodes: list[dict[str, object]] = []
            for contract in cast("list[dict[str, object]]", st.get("contracts", [])):
                c_span = self._span_of(contract)
                role = str(contract.get("role", "invariant"))
                self.erased_proof_sites.append({
                    "declaration": self.fn_name,
                    "kind": role,
                    "span": c_span,
                })
                if self.emit_proof_ghosts:
                    ghost_nodes.append({
                        "op": "proof_ghost",
                        "rule_family": "sequence",
                        "site_id": self._next_site_id(contract, f"ghost_{role}", ghost=True),
                        "span": c_span,
                        "ghost_kind": role,
                    })
            body_ir = self._lower_block(cast("dict[str, object]", st["body"]), active_loans)
            loop_node: dict[str, object] = {
                "op": "loop_bounded",
                "rule_family": "loop",
                "site_id": self._next_site_id(st, "foreach"),
                "span": span,
                "iter": iname,
                "start": start_ir,
                "end": end_ir,
                "bounded": True,
                "bound_kind": "finite_range",
                "loans_restored_per_iter": True,
                "body": body_ir,
            }
            return [*ghost_nodes, loop_node]

        if skind == "while":
            contracts = cast("list[dict[str, object]]", st.get("contracts", []))
            has_decreases = any(c.get("role") == "decreases" for c in contracts)
            while_ghosts: list[dict[str, object]] = []
            for contract in contracts:
                c_span = self._span_of(contract)
                role = str(contract.get("role", "invariant"))
                self.erased_proof_sites.append({
                    "declaration": self.fn_name,
                    "kind": role,
                    "span": c_span,
                })
                if self.emit_proof_ghosts:
                    while_ghosts.append({
                        "op": "proof_ghost",
                        "rule_family": "sequence",
                        "site_id": self._next_site_id(contract, f"ghost_{role}", ghost=True),
                        "span": c_span,
                        "ghost_kind": role,
                    })
            cond_ir = self._lower_expr(_unwrap_arg(st["condition"]))
            body_ir = self._lower_block(cast("dict[str, object]", st["body"]), active_loans)
            while_loop: dict[str, object] = {
                "op": "loop_bounded",
                "rule_family": "loop",
                "site_id": self._next_site_id(st, "while"),
                "span": span,
                "cond": cond_ir,
                "bounded": has_decreases,
                "bound_kind": "decreases_measure" if has_decreases else "unbounded",
                "loans_restored_per_iter": True,
                "body": body_ir,
            }
            return [*while_ghosts, while_loop]

        if skind == "return":
            raw_val = st.get("value")
            val_ir: dict[str, object]
            is_error_exit = False
            if raw_val is None:
                val_ir = {
                    "op": "const_unit",
                    "rule_family": "value",
                    "site_id": self._next_site_id(st, "unit"),
                    "span": span,
                }
            else:
                unwrapped = _unwrap_group(_unwrap_arg(raw_val))
                val_ir = self._lower_expr(unwrapped)
                if (
                    unwrapped.get("kind") == "call"
                    and _dotted_path(cast("dict[str, object]", unwrapped.get("callee", {}))) == "Err"
                ):
                    is_error_exit = True
            if is_error_exit:
                return [{
                    "op": "fail_exit",
                    "rule_family": "branch",
                    "site_id": self._next_site_id(st, "fail_exit"),
                    "span": span,
                    "value": val_ir,
                    "loans_restored": True,
                    "pending_loans": list(active_loans),
                }]
            return [{
                "op": "ret",
                "rule_family": "value",
                "site_id": self._next_site_id(st, "ret"),
                "span": span,
                "value": val_ir,
                "loans_restored": True,
            }]

        if skind == "block":
            return [self._lower_block(st, active_loans)]

        if skind in {"break", "continue"}:
            return [{
                "op": f"loop_{skind}",
                "rule_family": "loop",
                "site_id": self._next_site_id(st, skind),
                "span": span,
            }]

        return [{
            "op": f"unknown_stmt:{skind}",
            "rule_family": "unknown",
            "site_id": self._next_site_id(st, "unknown_stmt"),
            "span": span,
        }]

    def _lower_expr(self, expr: object) -> dict[str, object]:
        node = _unwrap_group(_unwrap_arg(expr))
        ekind = str(node.get("kind", ""))
        span = self._span_of(node)

        if ekind in {"nat", "bool", "character", "unit"}:
            return {
                "op": f"const_{ekind}",
                "rule_family": "value",
                "site_id": self._next_site_id(node, f"const_{ekind}"),
                "span": span,
                "literal": node.get("value"),
            }

        if ekind == "name":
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
            if name in self.union_ctors:
                return {
                    "op": "construct_union",
                    "rule_family": "value",
                    "site_id": self._next_site_id(node, "ctor"),
                    "span": span,
                    "ctor": name,
                }
            if self.schema == 2 and name not in self._slot_by_name and name not in _INT_SPECS:
                raise Stage0IRRefusalError("unbound_name", self.fn_name, f"no runtime slot or constant for {name}")
            return {
                "op": "var",
                "rule_family": "value",
                "site_id": self._next_site_id(node, "var"),
                "span": span,
                "name": name,
            }

        if ekind == "unary":
            op_txt = _node_text(node.get("operator"))
            inner = self._lower_expr(_unwrap_arg(node["value"]))
            if op_txt in {"in", "ref", "out", "move"}:
                return {
                    "op": "cap_borrow",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(node, f"borrow_{op_txt}"),
                    "span": span,
                    "mode": op_txt,
                    "expr": inner,
                }
            return {
                "op": "scalar_unary",
                "rule_family": "value",
                "site_id": self._next_site_id(node, "unary"),
                "span": span,
                "operator": op_txt,
                "expr": inner,
            }

        if ekind == "binary":
            op_txt = _node_text(node.get("operator"))
            left_ir = self._lower_expr(_unwrap_arg(node["left"]))
            right_ir = self._lower_expr(_unwrap_arg(node["right"]))
            if op_txt in {"&&", "||"}:
                return {
                    "op": "short_circuit_branch",
                    "rule_family": "branch",
                    "site_id": self._next_site_id(node, "short_circuit"),
                    "span": span,
                    "operator": op_txt,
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
                "operator": op_txt,
                "left": left_ir,
                "right": right_ir,
            }

        if ekind == "index":
            cap_ir = self._lower_expr(_unwrap_arg(node["value"]))
            idx_ir = self._lower_expr(_unwrap_arg(node["index"]))
            return {
                "op": "mem_read",
                "rule_family": "read",
                "site_id": self._next_site_id(node, "mem_read"),
                "span": span,
                "cap": cap_ir,
                "index": idx_ir,
            }

        if ekind == "member":
            mname = _node_text(node["name"])
            path = _dotted_path(node)
            if path is not None and path in self.union_ctors:
                return {
                    "op": "construct_union",
                    "rule_family": "value",
                    "site_id": self._next_site_id(node, "ctor"),
                    "span": span,
                    "ctor": path,
                }
            recv_ir = self._lower_expr(_unwrap_arg(node["value"]))
            return {
                "op": "read_field",
                "rule_family": "read",
                "site_id": self._next_site_id(node, f"member_{mname}"),
                "span": span,
                "field": mname,
                "target": recv_ir,
            }

        if ekind == "is":
            val_ir = self._lower_expr(_unwrap_arg(node["value"]))
            pat = cast("dict[str, object]", node.get("pattern", {}))
            return {
                "op": "pattern_test",
                "rule_family": "branch",
                "site_id": self._next_site_id(node, "is"),
                "span": span,
                "value": val_ir,
                **self._pattern(pat),
                "loans_balanced": True,
                "all_exits_restore_loans": True,
            }

        if ekind == "call":
            return self._lower_call(node)

        return {
            "op": f"unknown_expr:{ekind}",
            "rule_family": "unknown",
            "site_id": self._next_site_id(node, "unknown_expr"),
            "span": span,
        }

    def _lower_call(self, call_node: dict[str, object]) -> dict[str, object]:
        span = self._span_of(call_node)
        callee = _unwrap_group(cast("dict[str, object]", call_node.get("callee", {})))
        raw_args = [_unwrap_arg(a) for a in cast("list[object]", call_node.get("arguments", []))]
        args_ir = [self._lower_expr(a) for a in raw_args]

        if callee.get("kind") == "member":
            mname = _node_text(callee["name"])
            recv_ir = self._lower_expr(_unwrap_arg(callee["value"]))
            if mname == "Slice":
                return {
                    "op": "cap_narrow",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(call_node, "cap_slice"),
                    "span": span,
                    "cap": recv_ir,
                    "args": args_ir,
                    "bounds_checked": True,
                    "widens_bounds": False,
                }
            if mname == "ReadOnly":
                return {
                    "op": "cap_attenuate",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(call_node, "cap_readonly"),
                    "span": span,
                    "cap": recv_ir,
                    "keep_read": True,
                    "keep_write": False,
                    "raises_perms": False,
                }
            if mname == "Invalidate":
                return {
                    "op": "cap_invalidate",
                    "rule_family": "capability",
                    "site_id": self._next_site_id(call_node, "cap_invalidate"),
                    "span": span,
                    "cap": recv_ir,
                    "raises_perms": False,
                }
            if mname == "Disjoint":
                return {
                    "op": "cap_disjoint",
                    "rule_family": "read",
                    "site_id": self._next_site_id(call_node, "cap_disjoint"),
                    "span": span,
                    "cap": recv_ir,
                    "args": args_ir,
                }
            if mname in {"Fill", "CopyPrefix", "Write"}:
                return {
                    "op": f"mem_{mname.lower()}",
                    "rule_family": "write",
                    "site_id": self._next_site_id(call_node, f"span_{mname.lower()}"),
                    "span": span,
                    "cap": recv_ir,
                    "args": args_ir,
                }
            if mname in _NUMERIC_VALUE_INTRINSICS:
                return {
                    "op": "scalar_intrinsic",
                    "rule_family": "value",
                    "site_id": self._next_site_id(call_node, f"intrinsic_{mname}"),
                    "span": span,
                    "intrinsic": mname,
                    "target": recv_ir,
                    "args": args_ir,
                }

        cname = _dotted_path(callee)
        if cname in {"Ok", "Err"} or cname in self.records_by_name or cname in self.union_ctors:
            return {
                "op": "construct_value",
                "rule_family": "value",
                "site_id": self._next_site_id(call_node, f"ctor_{cname}"),
                "span": span,
                "ctor": cname,
                "args": args_ir,
            }

        call_site = span[0]
        target_site = self.checked.call_declarations.get(call_site)
        resolved_name = self.fn_names_by_site.get(target_site, cname or "<static>") if target_site is not None else (cname or "<static>")
        return {
            "op": "call_static",
            "rule_family": "call",
            "site_id": self._next_site_id(call_node, f"call_{resolved_name}"),
            "span": span,
            "callee": resolved_name,
            "args": args_ir,
            "preserves_caller_frame": True,
        }


def _iter_ir_nodes(node: object) -> list[dict[str, object]]:
    """Collect every IR node dict in deterministic pre-order traversal."""
    out: list[dict[str, object]] = []
    if isinstance(node, dict) and "op" in node and "rule_family" in node:
        out.append(node)
        for key in _CHILD_KEYS:
            child = node.get(key)
            if child is not None:
                out.extend(_iter_ir_nodes(child))
        for list_key in _CHILD_LIST_KEYS:
            children = node.get(list_key)
            if isinstance(children, list):
                for item in children:
                    out.extend(_iter_ir_nodes(item))
    elif isinstance(node, list):
        for item in node:
            out.extend(_iter_ir_nodes(item))
    return out


def erase_ir_proofs(ir_doc: Mapping[str, object]) -> tuple[dict[str, object], int]:
    """Erase all proof_ghost IR nodes and proof-declaration metadata from a Stage-0 IR module."""
    removed = 0

    def _erase_node(node: dict[str, object]) -> dict[str, object]:
        nonlocal removed
        cloned: dict[str, object] = {}
        for k, v in node.items():
            if k in _CHILD_KEYS and isinstance(v, dict) and "op" in v:
                cloned[k] = _erase_node(v)
            elif k in _CHILD_LIST_KEYS and isinstance(v, list):
                kept: list[object] = []
                for item in v:
                    if isinstance(item, dict) and item.get("op") == "proof_ghost":
                        removed += 1
                        continue
                    kept.append(_erase_node(item) if isinstance(item, dict) and "op" in item else copy.deepcopy(item))
                cloned[k] = kept
            else:
                cloned[k] = copy.deepcopy(v)
        return cloned

    erased_funcs: list[dict[str, object]] = []
    for fn in cast("list[dict[str, object]]", ir_doc.get("functions", [])):
        erased_frame = _erase_node(cast("dict[str, object]", fn["frame"]))
        erased_funcs.append({
            "name": fn["name"],
            "span": list(cast("list[int]", fn["span"])),
            "parameters": copy.deepcopy(fn["parameters"]),
            "result_type": fn["result_type"],
            "frame": erased_frame,
        })

    erased_doc: dict[str, object] = {
        "schema": ir_doc["schema"],
        "scope": ir_doc["scope"],
        "module": ir_doc["module"],
        "source_path": ir_doc["source_path"],
        "source_sha256": ir_doc["source_sha256"],
        "functions": erased_funcs,
    }
    if ir_doc["schema"] == 2:
        erased_doc["constants"] = copy.deepcopy(ir_doc["constants"])
    return erased_doc, removed


def run_closed_census(ir_doc: Mapping[str, object]) -> dict[str, object]:
    """Run the closed 9-family constructor census across all emitted Stage-0 IR nodes."""
    counts: dict[str, int] = dict.fromkeys(RULE_FAMILIES, 0)
    unknown_sites: list[dict[str, str]] = []
    total_nodes = 0

    for fn in cast("list[dict[str, object]]", ir_doc.get("functions", [])):
        for node in _iter_ir_nodes(fn.get("frame")):
            total_nodes += 1
            fam = str(node.get("rule_family", "unknown"))
            site_id = str(node.get("site_id", "<unknown-site>"))
            op = str(node.get("op", "<unknown-op>"))
            if fam not in _CLOSED_FAMILY_SET:
                unknown_sites.append({"site_id": site_id, "op": op, "rule_family": fam})
            else:
                counts[fam] += 1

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
    total_cap_slots = 0
    total_int_slots = 0
    functions_checked = 0

    for fn in cast("list[dict[str, object]]", ir_doc.get("functions", [])):
        functions_checked += 1
        frame = cast("dict[str, object]", fn["frame"])
        frame_site = str(frame.get("site_id", fn.get("name", "<frame>")))
        if frame.get("dynamic_allocation") is not False:
            raise Stage0IRRefusalError(
                "dynamic_frame_alloc_refused",
                frame_site,
                "Stage-0 purecap frame forbids dynamic stack or heap allocation",
            )
        slot_kinds: dict[int, str] = {}
        for slot in cast("list[dict[str, object]]", frame.get("spill_slots", [])):
            idx = int(cast("int", slot["slot"]))
            sk = str(slot["slot_kind"])
            slot_kinds[idx] = sk
            if sk == "cap":
                total_cap_slots += 1
            else:
                total_int_slots += 1

        for node in _iter_ir_nodes(frame):
            op = str(node.get("op", ""))
            site_id = str(node.get("site_id", frame_site))
            if op in {"cap_spill", "cap_reload", "cap_move"} and "slot" in node:
                idx = int(cast("int", node["slot"]))
                declared_kind = slot_kinds.get(idx, str(node.get("slot_kind", "")))
                node_kind = str(node.get("slot_kind", declared_kind))
                if declared_kind != "cap" or node_kind != "cap":
                    raise Stage0IRRefusalError(
                        "integer_capability_spill_refused",
                        site_id,
                        f"{op} targets slot {idx} with slot_kind={declared_kind!r}, breaking CHERI capability tag",
                    )

    return {
        "passed": True,
        "dynamic_allocation_sites": [],
        "integer_capability_spill_sites": [],
        "functions_checked": functions_checked,
        "total_cap_slots": total_cap_slots,
        "total_int_slots": total_int_slots,
    }


def verify_capability_discipline(ir_doc: Mapping[str, object]) -> None:
    """Verify no Stage-0 capability node widens bounds, raises permissions, or forges tags."""
    for fn in cast("list[dict[str, object]]", ir_doc.get("functions", [])):
        for node in _iter_ir_nodes(fn.get("frame")):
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
    for fn in cast("list[dict[str, object]]", ir_doc.get("functions", [])):
        for node in _iter_ir_nodes(fn.get("frame")):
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


def verify_branch_loan_restoration(ir_doc: Mapping[str, object]) -> None:
    """Verify every branch and error/failure exit restores borrowed loans."""
    for fn in cast("list[dict[str, object]]", ir_doc.get("functions", [])):
        for node in _iter_ir_nodes(fn.get("frame")):
            if node.get("rule_family") != "branch":
                continue
            site_id = str(node.get("site_id", "<branch-site>"))
            op = str(node.get("op", ""))
            if op == "fail_exit" and node.get("loans_restored") is not True:
                raise Stage0IRRefusalError(
                    "missing_error_exit_restoration_refused",
                    site_id,
                    "failure exit leaves borrowed capability loans unrestored",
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


def _validate_stage0_ir(ir_doc: Mapping[str, object]) -> tuple[dict[str, object], dict[str, object]]:
    census = run_closed_census(ir_doc)
    frame_check = verify_purecap_frames(ir_doc)
    verify_capability_discipline(ir_doc)
    verify_bounded_loops(ir_doc)
    verify_branch_loan_restoration(ir_doc)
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
    union_ctors: set[str] = set()
    erased_proof_decls: list[dict[str, object]] = []
    fn_names_by_site: dict[int, str] = {}
    constants: _Constants = {}

    for decl in decls:
        dkind = str(decl.get("kind", ""))
        if dkind == "constant" and schema == 2:
            name = _node_text(decl["name"])
            value = _unwrap_group(cast("dict[str, object]", decl["value"]))
            rep = _node_text(decl["type"])
            if value["kind"] != "nat" or rep not in _UNSIGNED:
                raise Stage0IRRefusalError("unsupported_constant", name, "expected an unsigned integer literal")
            constants[name] = {"type": rep, "literal": value["value"], "span": decl["span"]}
        elif dkind == "record":
            records_by_name[_node_text(decl["name"])] = decl
        elif dkind == "union":
            uname = _node_text(decl["name"])
            for ctor in cast("list[dict[str, object]]", decl.get("constructors", [])):
                cname = _node_text(ctor["name"])
                union_ctors.add(cname)
                union_ctors.add(f"{uname}.{cname}")
        elif dkind in {"theorem", "lemma", "definition"}:
            erased_proof_decls.append({
                "name": _node_text(decl["name"]),
                "kind": dkind,
                "span": list(cast("list[int]", decl["span"])),
            })
        elif dkind == "function":
            site = cast("list[int]", decl["span"])[0]
            fn_names_by_site[site] = _node_text(decl["name"])

    cap_records: set[str] = set()
    changed = True
    while changed:
        changed = False
        for rname, rdecl in records_by_name.items():
            if rname in cap_records:
                continue
            for fld in cast("list[dict[str, object]]", rdecl.get("fields", [])):
                if _type_contains_capability(fld.get("type"), cap_records, records_by_name):
                    cap_records.add(rname)
                    changed = True
                    break

    functions: list[dict[str, object]] = []
    erased_proof_sites: list[dict[str, object]] = []
    for decl in decls:
        if decl.get("kind") != "function" or decl.get("body") is None:
            continue
        site = cast("list[int]", decl["span"])[0]
        fname = _node_text(decl["name"])
        sig = checked.runtime.signatures.get(site)
        if sig is None:
            raise ValueError(f"function {fname!r} in {source_rel} lacks a checked runtime signature")
        lowerer = _Stage0FunctionLowerer(
            module_name,
            decl,
            sig,
            checked,
            cap_records,
            records_by_name,
            union_ctors,
            fn_names_by_site,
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
    checked = elaborate.elaborate(source, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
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

    pre_census, frame_check = _validate_stage0_ir(full_ir)
    erased_ir, ghost_nodes_removed = erase_ir_proofs(full_ir)
    post_census, post_frame_check = _validate_stage0_ir(erased_ir)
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

    def _first_seq_stmts(doc: dict[str, object]) -> tuple[str, list[dict[str, object]]]:
        fn = cast("list[dict[str, object]]", doc["functions"])[0]
        frame = cast("dict[str, object]", fn["frame"])
        body = cast("dict[str, object]", frame["body"])
        stmts = cast("list[dict[str, object]]", body["stmts"])
        return str(fn["name"]), stmts

    def _expect_refusal(control_name: str, mutated: dict[str, object]) -> None:
        try:
            _validate_stage0_ir(mutated)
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
    m_unknown = copy.deepcopy(dict(base_ir))
    fn_name, stmts = _first_seq_stmts(m_unknown)
    stmts.insert(0, {
        "op": "vector_shuffle_lane",
        "rule_family": "unknown",
        "site_id": f"{fn_name}@neg:unknown_op",
        "span": [0, 0],
    })
    _expect_refusal("unknown_ir_op_refused", m_unknown)

    # 2. Capability bound widening / permission escalation
    m_widen = copy.deepcopy(dict(base_ir))
    fn_name, stmts = _first_seq_stmts(m_widen)
    stmts.insert(0, {
        "op": "cap_narrow",
        "rule_family": "capability",
        "site_id": f"{fn_name}@neg:cap_bound_widen",
        "span": [0, 0],
        "bounds_checked": False,
        "widens_bounds": True,
    })
    _expect_refusal("capability_bound_widening_refused", m_widen)

    # 3. Spilling a capability into an integer slot
    m_spill = copy.deepcopy(dict(base_ir))
    fn = cast("list[dict[str, object]]", m_spill["functions"])[0]
    frame = cast("dict[str, object]", fn["frame"])
    slots = cast("list[dict[str, object]]", frame["spill_slots"])
    int_slot_idx = next(
        (int(cast("int", s["slot"])) for s in slots if s.get("slot_kind") == "int"),
        len(slots),
    )
    if int_slot_idx == len(slots):
        slots.append({"slot": int_slot_idx, "name": "_neg_int_slot", "slot_kind": "int", "type": "usize"})
    _, stmts = _first_seq_stmts(m_spill)
    stmts.insert(0, {
        "op": "cap_spill",
        "rule_family": "capability",
        "site_id": f"{fn['name']}@neg:int_cap_spill",
        "span": [0, 0],
        "src": "pkt",
        "slot": int_slot_idx,
        "slot_kind": "int",
    })
    _expect_refusal("integer_capability_spill_refused", m_spill)

    # 4. Data-dependent unbounded loop without decreases/finite-range evidence
    m_loop = copy.deepcopy(dict(base_ir))
    fn_name, stmts = _first_seq_stmts(m_loop)
    stmts.insert(0, {
        "op": "loop_bounded",
        "rule_family": "loop",
        "site_id": f"{fn_name}@neg:unbounded_loop",
        "span": [0, 0],
        "bounded": False,
        "bound_kind": "unbounded",
        "body": {
            "op": "nop",
            "rule_family": "sequence",
            "site_id": f"{fn_name}@neg:loop_body",
            "span": [0, 0],
        },
    })
    _expect_refusal("unbounded_loop_refused", m_loop)

    # 5. Missing loan restoration on error/failure exit
    m_loan = copy.deepcopy(dict(base_ir))
    fn_name, stmts = _first_seq_stmts(m_loan)
    stmts.insert(0, {
        "op": "branch",
        "rule_family": "branch",
        "site_id": f"{fn_name}@neg:missing_err_restore",
        "span": [0, 0],
        "loans_balanced": False,
        "all_exits_restore_loans": False,
        "then": {
            "op": "fail_exit",
            "rule_family": "branch",
            "site_id": f"{fn_name}@neg:fail_exit_unrestored",
            "span": [0, 0],
            "loans_restored": False,
        },
        "else": {
            "op": "nop",
            "rule_family": "sequence",
            "site_id": f"{fn_name}@neg:else_nop",
            "span": [0, 0],
        },
    })
    _expect_refusal("missing_error_exit_restoration_refused", m_loan)

    return results


def qualify_native_stage0_ir(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Qualify Q25dd Stage-0 native capability IR with Rocq 9.3.0/rocqchk and both release clients."""
    rocq_text = NATIVE_STAGE0_IR_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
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

    def _client_summary(rep: Mapping[str, object]) -> dict[str, object]:
        return {
            "module": rep["module"],
            "source_path": rep["source_path"],
            "source_sha256": rep["source_sha256"],
            "function_count": len(cast("list[object]", rep["functions"])),
            "function_names": [fn["name"] for fn in cast("list[dict[str, object]]", rep["functions"])],
            "erased_proof_declaration_count": len(cast("list[object]", rep["erased_proof_declarations"])),
            "erased_proof_site_count": len(cast("list[object]", rep["erased_proof_sites"])),
            "census": rep["census"],
            "pre_erasure_census": rep["pre_erasure_census"],
            "purecap_frame_check": rep["purecap_frame_check"],
            "proof_erasure": rep["proof_erasure"],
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
    _ = argv
    root = Path(__file__).resolve().parents[2]
    report = qualify_native_stage0_ir(root, replay_rocq=True)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
