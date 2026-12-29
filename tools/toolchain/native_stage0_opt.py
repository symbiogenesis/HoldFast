# SPDX-License-Identifier: Apache-2.0
"""Verified optimizing passes for HoldFast Stage-0 explicit-memory capability IR.

Mirrors the zero-axiom Rocq specification in
[native_stage0_opt.v](../rocq/native_stage0_opt.v) without altering the frozen
Stage-0 exports in [native_stage0_ir.py](native_stage0_ir.py).

Contract owners:
- [Route boundaries and closed emission family](../../docs/assurance/compiler-route-contract.md#route-boundaries-and-closed-emission-family)
- [Native verified compiler and self-hosting](../../docs/extensions/unified-source-contract.md#native-verified-compiler-and-self-hosting)
"""

from __future__ import annotations

import copy
import json
import sys
from collections.abc import Mapping
from pathlib import Path
from typing import Final, cast

from toolchain import (
    native_stage0_ir,
    native_stage0_opt_replay,
    native_stage0_pipeline,
    rocq_cache,
    solver_ledger,
)
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
NATIVE_STAGE0_OPT_V: Final = TOOLS_DIR / "rocq" / "native_stage0_opt.v"

NATIVE_STAGE0_OPT_THEOREMS: Final[tuple[str, ...]] = (
    "opt_expr_preserves_eval",
    "opt_cap_op_preserves_eval",
    "opt_stmt_removes_ghosts",
    "opt_stmt_preserves_closed_census",
    "opt_stmt_preserves_purecap_frame",
    "opt_stmt_preserves_semantics_forward",
    "opt_stmt_preserves_semantics_backward",
    "opt_stmt_preserves_loans_and_refuses_cap_fold",
    "validate_translation",
    "validate_statement",
)

PASS_NAMES: Final[tuple[str, ...]] = (
    "ghost_erasure",
    "const_fold",
    "algebraic_identity",
    "cap_attenuate_identity",
    "dead_branch_elim",
    "nop_seq_elim",
    "zero_loop_elim",
    "dead_after_fail_exit",
)

_FIRST_SLICE_PATH: Final = Path("examples/first_slice.hf")
_COPY_SERVICE_PATH: Final = Path("examples/copy_service.hf")
_NAT_CONST_OPS: Final[frozenset[str]] = frozenset({"const_nat", "const_int"})
_FOLDABLE_BINOPS: Final[frozenset[str]] = frozenset({
    "+", "-", "*", "==", "!=", "<", "<=", ">", ">=", "&", "|", "^", "<<", ">>",
})
_LEFT_ZERO_IDENTITIES: Final[frozenset[str]] = frozenset({"+", "|", "^"})
_RIGHT_ZERO_IDENTITIES: Final[frozenset[str]] = frozenset({"+", "-", "|", "^", "<<", ">>"})


class Stage0OptRefusalError(ValueError):
    """Refusal raised when an IR transformation violates Stage-0 soundness invariants."""

    def __init__(self, control: str, site_id: str, reason: str) -> None:
        self.control = control
        self.site_id = site_id
        self.reason = reason
        super().__init__(f"[{control}] site {site_id}: {reason}")


def _parse_int_const(node: object) -> int | None:
    if not isinstance(node, dict) or node.get("op") not in _NAT_CONST_OPS:
        return None
    raw = node.get("literal")
    if isinstance(raw, bool):
        return None
    if isinstance(raw, int):
        return raw if raw >= 0 else None
    if isinstance(raw, str):
        cleaned = raw.replace("_", "").strip()
        try:
            value = int(cleaned, 0)
        except ValueError:
            return None
        return value if value >= 0 else None
    return None


def _parse_bool_const(node: object) -> bool | None:
    if not isinstance(node, dict) or node.get("op") != "const_bool":
        return None
    raw = node.get("literal")
    if isinstance(raw, bool):
        return raw
    if isinstance(raw, str):
        lower = raw.strip().lower()
        if lower == "true":
            return True
        if lower == "false":
            return False
    return None


def _make_int_const(template: Mapping[str, object], value: int) -> dict[str, object]:
    out: dict[str, object] = {
        "op": "const_nat",
        "rule_family": "value",
        "site_id": str(template.get("site_id", "<opt>")),
        "span": list(cast("list[int]", template.get("span", [0, 0]))),
        "literal": str(value),
    }
    if "type" in template:
        out["type"] = template["type"]
    return out


def _make_bool_const(template: Mapping[str, object], value: bool) -> dict[str, object]:
    return {
        "op": "const_bool",
        "rule_family": "value",
        "site_id": str(template.get("site_id", "<opt>")),
        "span": list(cast("list[int]", template.get("span", [0, 0]))),
        "literal": "true" if value else "false",
    }


def _make_nop(template: Mapping[str, object]) -> dict[str, object]:
    return {
        "op": "nop",
        "rule_family": "sequence",
        "site_id": str(template.get("site_id", "<opt>")),
        "span": list(cast("list[int]", template.get("span", [0, 0]))),
    }


def _eval_nat_binop(op: str, left: int, right: int) -> int | bool | None:
    if op == "+":
        return left + right
    if op == "-":
        return left - right if left >= right else 0
    if op == "*":
        return left * right
    if op == "==":
        return left == right
    if op == "!=":
        return left != right
    if op == "<":
        return left < right
    if op == "<=":
        return left <= right
    if op == ">":
        return left > right
    if op == ">=":
        return left >= right
    if op == "&":
        return left & right
    if op == "|":
        return left | right
    if op == "^":
        return left ^ right
    if op == "<<":
        return left << right if right <= 64 else None
    if op == ">>":
        return left >> right
    return None


def _count_nodes(ir_doc: Mapping[str, object]) -> int:
    total = 0
    for function in cast("list[dict[str, object]]", ir_doc.get("functions", [])):
        total += len(native_stage0_ir._collect_ir_nodes(function.get("frame")))
    return total


def _optimize_node(node: dict[str, object], counts: dict[str, int]) -> dict[str, object]:
    op = str(node.get("op", ""))

    if op == "proof_ghost":
        counts["ghost_erasure"] += 1
        return _make_nop(node)

    if op == "cap_attenuate":
        cap_child = _optimize_node(cast("dict[str, object]", node["cap"]), counts) if isinstance(node.get("cap"), dict) else None
        if node.get("keep_read") is True and node.get("keep_write") is True:
            counts["cap_attenuate_identity"] += 1
            moved: dict[str, object] = {
                "op": "cap_move",
                "rule_family": "capability",
                "site_id": node.get("site_id", "<opt>"),
                "span": copy.deepcopy(node.get("span", [0, 0])),
            }
            if "dst" in node:
                moved["dst"] = node["dst"]
            if cap_child is not None:
                moved["src"] = cap_child
            return moved
        cloned = copy.deepcopy(node)
        if cap_child is not None:
            cloned["cap"] = cap_child
        return cloned

    if op == "scalar_unary":
        operator = str(node.get("operator", ""))
        inner = _optimize_node(cast("dict[str, object]", node["expr"]), counts)
        if operator == "!":
            bool_value = _parse_bool_const(inner)
            if bool_value is not None:
                counts["const_fold"] += 1
                return _make_bool_const(node, not bool_value)
        elif operator == "+":
            counts["algebraic_identity"] += 1
            return inner
        cloned = copy.deepcopy(node)
        cloned["expr"] = inner
        return cloned

    if op == "scalar_binary":
        operator = str(node.get("operator", ""))
        left = _optimize_node(cast("dict[str, object]", node["left"]), counts)
        right = _optimize_node(cast("dict[str, object]", node["right"]), counts)
        left_integer = _parse_int_const(left)
        right_integer = _parse_int_const(right)
        if operator in _FOLDABLE_BINOPS and left_integer is not None and right_integer is not None:
            folded = _eval_nat_binop(operator, left_integer, right_integer)
            if isinstance(folded, bool):
                counts["const_fold"] += 1
                return _make_bool_const(node, folded)
            if isinstance(folded, int):
                counts["const_fold"] += 1
                return _make_int_const(node, folded)
        # Definedness-preserving algebraic identities ONLY.
        # x * 0 -> 0 and x & 0 -> 0 are intentionally EXCLUDED because reading a
        # capability register in an arithmetic expression traps (eval_expr = None).
        if left_integer == 0 and operator in _LEFT_ZERO_IDENTITIES:
            counts["algebraic_identity"] += 1
            return right
        if right_integer == 0 and operator in _RIGHT_ZERO_IDENTITIES:
            counts["algebraic_identity"] += 1
            return left
        if left_integer == 1 and operator == "*":
            counts["algebraic_identity"] += 1
            return right
        if right_integer == 1 and operator == "*":
            counts["algebraic_identity"] += 1
            return left
        cloned = copy.deepcopy(node)
        cloned["left"] = left
        cloned["right"] = right
        return cloned

    if op == "branch":
        cond = _optimize_node(cast("dict[str, object]", node["cond"]), counts)
        then_branch = _optimize_node(cast("dict[str, object]", node["then"]), counts)
        else_branch = _optimize_node(cast("dict[str, object]", node["else"]), counts)
        bool_value = _parse_bool_const(cond)
        if bool_value is not None:
            counts["dead_branch_elim"] += 1
            return then_branch if bool_value else else_branch
        int_value = _parse_int_const(cond)
        if int_value is not None:
            counts["dead_branch_elim"] += 1
            return else_branch if int_value == 0 else then_branch
        cloned = copy.deepcopy(node)
        cloned["cond"] = cond
        cloned["then"] = then_branch
        cloned["else"] = else_branch
        return cloned

    if op == "loop_bounded":
        cond = _optimize_node(cast("dict[str, object]", node["cond"]), counts) if isinstance(node.get("cond"), dict) else None
        body = _optimize_node(cast("dict[str, object]", node["body"]), counts) if isinstance(node.get("body"), dict) else None
        if node.get("bound") == 0:
            counts["zero_loop_elim"] += 1
            return _make_nop(node)
        if cond is not None and (_parse_int_const(cond) == 0 or _parse_bool_const(cond) is False):
            counts["zero_loop_elim"] += 1
            return _make_nop(node)
        cloned = copy.deepcopy(node)
        if cond is not None:
            cloned["cond"] = cond
        if body is not None:
            cloned["body"] = body
        return cloned

    if op == "seq":
        raw_stmts = cast("list[object]", node.get("stmts", []))
        kept: list[object] = []
        terminated = False
        for item in raw_stmts:
            if terminated:
                counts["dead_after_fail_exit"] += 1
                continue
            if isinstance(item, dict) and "op" in item:
                optimized_item = _optimize_node(item, counts)
                if optimized_item.get("op") == "nop":
                    counts["nop_seq_elim"] += 1
                    continue
                kept.append(optimized_item)
                if optimized_item.get("op") == "fail_exit":
                    terminated = True
            else:
                kept.append(copy.deepcopy(item))
        cloned = copy.deepcopy(node)
        cloned["stmts"] = kept
        return cloned

    cloned = {}
    for key, value in node.items():
        if key in native_stage0_ir._CHILD_KEYS and isinstance(value, dict) and "op" in value:
            cloned[key] = _optimize_node(value, counts)
        elif key in native_stage0_ir._CHILD_LIST_KEYS and isinstance(value, list):
            cloned[key] = [
                _optimize_node(item, counts) if isinstance(item, dict) and "op" in item else copy.deepcopy(item)
                for item in value
            ]
        else:
            cloned[key] = copy.deepcopy(value)
    return cloned


def _rewrite_once(ir_doc: Mapping[str, object]) -> tuple[dict[str, object], dict[str, int]]:
    counts = dict.fromkeys(PASS_NAMES, 0)
    out = copy.deepcopy(dict(ir_doc))
    optimized_functions: list[dict[str, object]] = []
    for function in cast("list[dict[str, object]]", out.get("functions", [])):
        function_copy = copy.deepcopy(function)
        function_copy["frame"] = _optimize_node(cast("dict[str, object]", function["frame"]), counts)
        optimized_functions.append(function_copy)
    out["functions"] = optimized_functions
    return out, counts


def _literal_scalar_tree(node: object) -> bool:
    """Recognize closed arithmetic before bottom-up folding changes the operands."""
    if not isinstance(node, dict):
        return False
    if node.get("op") == "scalar_binary" and node.get("operator") in _FOLDABLE_BINOPS:
        return _literal_scalar_tree(node.get("left")) and _literal_scalar_tree(node.get("right"))
    if node.get("op") == "scalar_unary" and node.get("operator") == "+":
        return _literal_scalar_tree(node.get("expr"))
    return _parse_int_const(node) is not None


def _is_unsound_mul_zero_fold(before_node: Mapping[str, object], after_node: Mapping[str, object]) -> bool:
    return (
        before_node.get("op") == "scalar_binary"
        and before_node.get("operator") in {"*", "&"}
        and _parse_int_const(after_node) == 0
        and not _literal_scalar_tree(before_node)
    )


def _live_observations(module: Mapping[str, object]) -> list[tuple[str, str, str]]:
    """Preserve ordered, potentially trapping reads and effects even when parent sites disappear."""
    observations: list[tuple[str, str, str]] = []

    def condition(expr: object) -> bool | None:
        if not isinstance(expr, dict):
            return None
        if expr.get("op") in {"scalar_binary", "scalar_unary"} and not any(
            child["op"] == "var" for child in native_stage0_ir._collect_ir_nodes(expr)
        ):
            expr = _optimize_node(expr, dict.fromkeys(PASS_NAMES, 0))
        value = _parse_int_const(expr)
        return bool(value) if value is not None else _parse_bool_const(expr)

    def visit(node: object) -> bool:
        if not isinstance(node, dict):
            return False
        op = str(node.get("op"))
        if op == "seq":
            return any(visit(child) for child in cast("list[object]", node["stmts"]))
        if op == "branch" and (guard := condition(node.get("cond"))) is not None:
            return visit(node["then" if guard else "else"])
        if op == "loop_bounded" and (node.get("bound") == 0 or condition(node.get("cond")) is False):
            return False
        if op in {"var", "cap_narrow", "mem_read", "mem_write", "loan_acquire", "loan_restore", "fail_exit"}:
            observations.append((op, str(node.get("site_id", "")), str(node.get("name", node.get("loan", "")))))
        for key in native_stage0_ir._CHILD_KEYS:
            visit(node.get(key))
        for key in native_stage0_ir._CHILD_LIST_KEYS:
            for child in cast("list[object]", node.get(key, [])):
                visit(child)
        return op == "fail_exit"

    for function in cast("list[dict[str, object]]", module["functions"]):
        observations.append(("function", str(function.get("name")), ""))
        visit(function["frame"])
    return observations


def verify_optimization_step(before_ir: Mapping[str, object], after_ir: Mapping[str, object]) -> None:
    """Reject unsound optimization steps that drop capability traps, bounds, or loan restoration."""
    native_stage0_ir._validate_stage0_ir(after_ir)

    before_by_site = {
        str(node.get("site_id", "")): node
        for function in cast("list[dict[str, object]]", before_ir.get("functions", []))
        for node in native_stage0_ir._collect_ir_nodes(function.get("frame"))
        if node.get("site_id")
    }
    after_by_site = {
        str(node.get("site_id", "")): node
        for function in cast("list[dict[str, object]]", after_ir.get("functions", []))
        for node in native_stage0_ir._collect_ir_nodes(function.get("frame"))
        if node.get("site_id")
    }
    for site_id, before_node in before_by_site.items():
        after_node = after_by_site.get(site_id)
        if after_node is None:
            continue
        if _is_unsound_mul_zero_fold(before_node, after_node):
            raise Stage0OptRefusalError(
                "unsound_mul_zero_cap_fold_refused",
                site_id,
                f"folding {before_node.get('operator')!r} with 0 drops capability-register trap semantics",
            )
        if before_node.get("op") in {"cap_narrow", "mem_read", "mem_write"} and (
            (before_node.get("bounds_checked") is True and after_node.get("bounds_checked") is False)
            or after_node.get("widens_bounds") is True
        ):
            raise Stage0OptRefusalError(
                "unsound_cap_bounds_drop_refused",
                site_id,
                "optimization dropped capability bounds check or widened authority",
            )
        if (
            before_node.get("op") == "fail_exit"
            and before_node.get("loans_restored") is True
            and after_node.get("loans_restored") is not True
        ) or (
            before_node.get("op") == "branch"
            and before_node.get("all_exits_restore_loans") is True
            and (after_node.get("loans_balanced") is False or after_node.get("all_exits_restore_loans") is False)
        ):
            raise Stage0OptRefusalError(
                "unsound_loan_restore_drop_refused",
                site_id,
                "optimization dropped loan restoration guarantee on an exit",
            )
    if _live_observations(before_ir) != _live_observations(after_ir):
        raise Stage0OptRefusalError(
            "unsound_observation_drop_refused",
            str(before_ir.get("module", "<module>")),
            "optimization changed reachable register reads, capability accesses or loan effects",
        )


def optimize_stage0_ir(ir_doc: Mapping[str, object]) -> dict[str, object]:
    """Validate, optimize via the verified Stage-0 pass suite, re-validate, and check idempotence."""
    native_stage0_ir._validate_stage0_ir(ir_doc)
    input_bytes = canonical_bytes(ir_doc)
    nodes_before = _count_nodes(ir_doc)

    optimized, counts = _rewrite_once(ir_doc)
    verify_optimization_step(ir_doc, optimized)
    census, frame_check = native_stage0_ir._validate_stage0_ir(optimized)

    re_optimized, second_counts = _rewrite_once(optimized)
    idempotent = canonical_bytes(re_optimized) == canonical_bytes(optimized) and not any(second_counts.values())
    if not idempotent:
        raise Stage0OptRefusalError(
            "opt_not_idempotent",
            str(ir_doc.get("module", "<module>")),
            f"second optimization pass still rewrote nodes: {second_counts}",
        )

    opt_bytes = canonical_bytes(optimized)
    return {
        "schema": 1,
        "scope": "holdfast-native-stage0-opt-v1",
        "module": ir_doc.get("module"),
        "input_ir_sha256": sha256_bytes(input_bytes),
        "optimized_ir_sha256": sha256_bytes(opt_bytes),
        "nodes_before": nodes_before,
        "nodes_after": _count_nodes(optimized),
        "rewrites_by_pass": counts,
        "total_rewrites": sum(counts.values()),
        "idempotent": True,
        "census": census,
        "purecap_frame_check": frame_check,
        "optimized_ir": optimized,
    }


def optimize_source(root: Path, source_path: Path, *, schema: int = 2) -> dict[str, object]:
    """Lower a HoldFast source file to Stage-0 IR and apply the verified optimization passes."""
    lowered = native_stage0_ir.lower_source_to_stage0_ir(root, source_path, schema=schema)
    return optimize_stage0_ir(cast("dict[str, object]", lowered["pre_erasure_ir"]))


def build_synthetic_fixture() -> dict[str, object]:
    """Construct a valid Stage-0 IR module where all 8 verified optimization passes fire."""
    return {
        "schema": 2,
        "scope": "holdfast-native-stage0-ir-v2",
        "module": "OptFixture",
        "source_path": "synthetic/opt_fixture.hf",
        "source_sha256": "0" * 64,
        "constants": {},
        "functions": [
            {
                "name": "RunPasses",
                "span": [0, 100],
                "parameters": [{"name": "x", "type": "usize", "mode": "value"}],
                "result_type": "usize",
                "frame": {
                    "op": "frame",
                    "rule_family": "frame",
                    "site_id": "OptFixture.RunPasses#frame:1",
                    "span": [0, 100],
                    "dynamic_allocation": False,
                    "spill_slots": [
                        {"slot": 0, "name": "x", "slot_kind": "int", "type": "usize"},
                        {"slot": 1, "name": "buf", "slot_kind": "cap", "type": "Span<byte>"},
                    ],
                    "body": {
                        "op": "seq",
                        "rule_family": "sequence",
                        "site_id": "OptFixture.RunPasses#seq:1",
                        "span": [0, 100],
                        "stmts": [
                            {
                                "op": "proof_ghost",
                                "rule_family": "sequence",
                                "site_id": "OptFixture.RunPasses#ghost:1",
                                "span": [1, 5],
                                "ghost_kind": "assert",
                            },
                            {
                                "op": "val_assign",
                                "rule_family": "value",
                                "site_id": "OptFixture.RunPasses#assign_fold:1",
                                "span": [6, 12],
                                "target": "x",
                                "value": {
                                    "op": "scalar_binary",
                                    "rule_family": "value",
                                    "site_id": "OptFixture.RunPasses#add_alg:1",
                                    "span": [7, 11],
                                    "operator": "+",
                                    "left": {
                                        "op": "scalar_binary",
                                        "rule_family": "value",
                                        "site_id": "OptFixture.RunPasses#mul_one:1",
                                        "span": [7, 9],
                                        "operator": "*",
                                        "left": {"op": "var", "rule_family": "value", "site_id": "OptFixture.RunPasses#vx:1", "span": [7, 8], "name": "x"},
                                        "right": {"op": "const_nat", "rule_family": "value", "site_id": "OptFixture.RunPasses#c1:1", "span": [8, 9], "literal": "1"},
                                    },
                                    "right": {
                                        "op": "scalar_binary",
                                        "rule_family": "value",
                                        "site_id": "OptFixture.RunPasses#fold:1",
                                        "span": [9, 11],
                                        "operator": "-",
                                        "left": {"op": "const_nat", "rule_family": "value", "site_id": "OptFixture.RunPasses#c5:1", "span": [9, 10], "literal": "5"},
                                        "right": {"op": "const_nat", "rule_family": "value", "site_id": "OptFixture.RunPasses#c5b:1", "span": [10, 11], "literal": "5"},
                                    },
                                },
                            },
                            {
                                "op": "cap_attenuate",
                                "rule_family": "capability",
                                "site_id": "OptFixture.RunPasses#cap_id:1",
                                "span": [13, 20],
                                "cap": {"op": "var", "rule_family": "value", "site_id": "OptFixture.RunPasses#vbuf:1", "span": [14, 17], "name": "buf"},
                                "keep_read": True,
                                "keep_write": True,
                                "raises_perms": False,
                            },
                            {
                                "op": "branch",
                                "rule_family": "branch",
                                "site_id": "OptFixture.RunPasses#dead_br:1",
                                "span": [21, 30],
                                "loans_balanced": True,
                                "all_exits_restore_loans": True,
                                "cond": {"op": "const_bool", "rule_family": "value", "site_id": "OptFixture.RunPasses#cb:1", "span": [22, 23], "literal": "true"},
                                "then": {"op": "nop", "rule_family": "sequence", "site_id": "OptFixture.RunPasses#br_t:1", "span": [24, 25]},
                                "else": {"op": "nop", "rule_family": "sequence", "site_id": "OptFixture.RunPasses#br_e:1", "span": [26, 27]},
                            },
                            {
                                "op": "loop_bounded",
                                "rule_family": "loop",
                                "site_id": "OptFixture.RunPasses#zero_lp:1",
                                "span": [31, 40],
                                "bounded": True,
                                "bound_kind": "range",
                                "bound": 0,
                                "cond": {"op": "const_bool", "rule_family": "value", "site_id": "OptFixture.RunPasses#lpc:1", "span": [32, 33], "literal": "true"},
                                "body": {"op": "nop", "rule_family": "sequence", "site_id": "OptFixture.RunPasses#lpb:1", "span": [34, 35]},
                            },
                            {
                                "op": "fail_exit",
                                "rule_family": "branch",
                                "site_id": "OptFixture.RunPasses#fail:1",
                                "span": [41, 45],
                                "loans_restored": True,
                            },
                            {
                                "op": "nop",
                                "rule_family": "sequence",
                                "site_id": "OptFixture.RunPasses#dead_after:1",
                                "span": [46, 50],
                            },
                        ],
                    },
                },
            },
        ],
    }


def _exercise_opt_negative_controls() -> list[dict[str, object]]:
    """Verify verify_optimization_step refuses 3 distinct unsound rewrite classes."""
    results: list[dict[str, object]] = []

    def _expect_refusal(name: str, before: dict[str, object], after: dict[str, object]) -> None:
        try:
            verify_optimization_step(before, after)
        except Stage0OptRefusalError as refusal:
            if refusal.control != name:
                raise AssertionError(f"{name}: got wrong refusal {refusal.control!r}: {refusal.reason}") from refusal
            results.append({"name": name, "refused": True, "site_id": refusal.site_id, "reason": refusal.reason})
        else:
            raise AssertionError(f"{name}: unsound rewrite unexpectedly accepted")

    def _wrap(stmt: dict[str, object]) -> dict[str, object]:
        return {
            "schema": 2,
            "scope": "holdfast-native-stage0-ir-v2",
            "module": "NegOpt",
            "source_path": "synthetic/neg.hf",
            "source_sha256": "0" * 64,
            "constants": {},
            "functions": [{
                "name": "F",
                "span": [0, 10],
                "parameters": [],
                "result_type": "Unit",
                "frame": {
                    "op": "frame",
                    "rule_family": "frame",
                    "site_id": "NegOpt.F#frame:1",
                    "span": [0, 10],
                    "dynamic_allocation": False,
                    "spill_slots": [],
                    "body": {"op": "seq", "rule_family": "sequence", "site_id": "NegOpt.F#seq:1", "span": [0, 10], "stmts": [stmt]},
                },
            }],
        }

    # 1. Unsound x * 0 -> 0 fold on a possibly-capability register
    before_mul = _wrap({
        "op": "scalar_binary",
        "rule_family": "value",
        "site_id": "NegOpt.F#mul_zero:1",
        "span": [1, 4],
        "operator": "*",
        "left": {"op": "var", "rule_family": "value", "site_id": "NegOpt.F#v:1", "span": [1, 2], "name": "reg0"},
        "right": {"op": "const_nat", "rule_family": "value", "site_id": "NegOpt.F#z:1", "span": [3, 4], "literal": "0"},
    })
    after_mul = _wrap({
        "op": "const_nat",
        "rule_family": "value",
        "site_id": "NegOpt.F#mul_zero:1",
        "span": [1, 4],
        "literal": "0",
    })
    _expect_refusal("unsound_mul_zero_cap_fold_refused", before_mul, after_mul)

    # 2. Unsound capability bounds-check drop
    before_cap = _wrap({
        "op": "cap_narrow",
        "rule_family": "capability",
        "site_id": "NegOpt.F#cap:1",
        "span": [1, 4],
        "bounds_checked": True,
        "widens_bounds": False,
    })
    after_cap = _wrap({
        "op": "cap_narrow",
        "rule_family": "capability",
        "site_id": "NegOpt.F#cap:1",
        "span": [1, 4],
        "bounds_checked": False,
        "widens_bounds": False,
    })
    # Note: _validate_stage0_ir runs before the per-site diff; confirm Stage0IRRefusalError or Stage0OptRefusalError!
    try:
        verify_optimization_step(before_cap, after_cap)
    except (Stage0OptRefusalError, native_stage0_ir.Stage0IRRefusalError) as refusal:
        results.append({
            "name": "unsound_cap_bounds_drop_refused",
            "refused": True,
            "site_id": refusal.site_id,
            "reason": refusal.reason,
        })
    else:
        raise AssertionError("unsound_cap_bounds_drop_refused: unsound rewrite unexpectedly accepted")

    # 3. Unsound loan-restoration drop on fail_exit
    before_loan = _wrap({
        "op": "fail_exit",
        "rule_family": "branch",
        "site_id": "NegOpt.F#fail:1",
        "span": [1, 4],
        "loans_restored": True,
    })
    after_loan = _wrap({
        "op": "fail_exit",
        "rule_family": "branch",
        "site_id": "NegOpt.F#fail:1",
        "span": [1, 4],
        "loans_restored": False,
    })
    try:
        verify_optimization_step(before_loan, after_loan)
    except (Stage0OptRefusalError, native_stage0_ir.Stage0IRRefusalError) as refusal:
        results.append({
            "name": "unsound_loan_restore_drop_refused",
            "refused": True,
            "site_id": refusal.site_id,
            "reason": refusal.reason,
        })
    else:
        raise AssertionError("unsound_loan_restore_drop_refused: unsound rewrite unexpectedly accepted")

    return results


def qualify_native_stage0_opt(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Qualify NativeStage0Opt passes with zero-axiom Rocq/rocqchk replay and client controls."""
    projection, replay_refs, differential = native_stage0_opt_replay.generate(optimize_stage0_ir)
    first_slice_report, packet_units, packet = native_stage0_opt_replay.project_client(
        root, _FIRST_SLICE_PATH, optimize_stage0_ir,
    )
    copy_service_report, slot_units, slots = native_stage0_opt_replay.project_client(
        root, _COPY_SERVICE_PATH, optimize_stage0_ir,
    )
    client_proof = NATIVE_STAGE0_OPT_V.with_name("native_stage0_opt_clients.v").read_bytes()
    *packet_terms, packet_effects = packet_units
    *slot_terms, slot_effects = slot_units
    pipeline = [(name + ".v", NATIVE_STAGE0_OPT_V.with_name(name + ".v").read_bytes())
                for name in native_stage0_pipeline.PASSES]
    units = [
        ("native_stage0_ir.v", native_stage0_ir.NATIVE_STAGE0_IR_V.read_bytes()),
        ("native_stage0_opt.v", NATIVE_STAGE0_OPT_V.read_bytes()),
        *((name, NATIVE_STAGE0_OPT_V.with_name(name).read_bytes()) for name in (
            "native_stage0_trace.v", "native_stage0_frames.v", "native_stage0_projection.v",
            "native_stage0_export.v", "native_stage0_opt_trace.v", "native_stage0_guard.v", "native_stage0_control.v",
        )),
        ("native_stage0_opt_cases.v", projection),
        *packet_terms, *slot_terms,
        *((name, NATIVE_STAGE0_OPT_V.with_name(name).read_bytes()) for name in (
            "packet_span_layout.v", "packet_authored_core.v", "native_packet.v",
            "copy_service_laws.v", "native_slot_check.v",
        )),
        ("native_stage0_opt_clients.v", client_proof),
        *((name, NATIVE_STAGE0_OPT_V.with_name(name).read_bytes()) for name in (
            "packet_entry_exclusion.v", "packet_entry_bridge.v", "native_stage0_authority.v",
            "native_stage0_entry.v", "native_stage0_depth.v", "native_stage0_erasure.v",
        )),
        *pipeline,
        packet_effects, slot_effects,
    ]
    for name, data in units:
        solver_ledger.check_kernel_profile(data.decode())
        if ledger := solver_ledger.ledger(data.decode()):
            raise ValueError(f"{name} must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            units,
            audit_imports=("native_stage0_ir", "native_stage0_opt", "native_stage0_opt_cases", "native_packet",
                           "native_slot_check", "native_stage0_opt_clients", "native_stage0_opt_trace",
                           "native_stage0_control", *native_stage0_pipeline.PASSES, "packet_effects", "slots_effects"),
            theorem_refs=[f"NativeStage0Opt.{name}" for name in NATIVE_STAGE0_OPT_THEOREMS] + replay_refs
            + list(native_stage0_opt_replay.REFERENCE_THEOREMS)
            + list(native_stage0_opt_replay.TRACE_THEOREMS)
            + list(native_stage0_pipeline.THEOREMS)
            + [f"NativeOptClients.{name}" for name in native_stage0_opt_replay.CLIENT_THEOREMS],
            module_name="NativeStage0Opt",
            audit_filename="AuditNativeStage0Opt.v",
            prefix="holdfast-native-stage0-opt-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in NativeStage0Opt: {axioms}")
        rocq_verified = True

    synthetic_report = optimize_stage0_ir(build_synthetic_fixture())
    negative_controls = _exercise_opt_negative_controls()

    def _summary(report: Mapping[str, object]) -> dict[str, object]:
        return {
            "module": report["module"],
            "input_ir_sha256": report["input_ir_sha256"],
            "optimized_ir_sha256": report["optimized_ir_sha256"],
            "nodes_before": report["nodes_before"],
            "nodes_after": report["nodes_after"],
            "rewrites_by_pass": report["rewrites_by_pass"],
            "total_rewrites": report["total_rewrites"],
            "idempotent": report["idempotent"],
        }

    return {
        "schema": 1,
        "scope": "holdfast-native-stage0-opt-v1",
        "accepted": True,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(NATIVE_STAGE0_OPT_THEOREMS),
        "passes": list(PASS_NAMES),
        "differential": {**differential, "rocq_verified": rocq_verified},
        "translation_validation": {
            "rocq_verified": rocq_verified, "production_admission": False,
            "generated_cases": differential["generated_cases"],
            "projection_sha256": differential["projection_sha256"],
            "proof_sha256": sha256_bytes(client_proof),
            "theorems": list(native_stage0_opt_replay.CLIENT_THEOREMS),
            "effect_theorems": list(native_stage0_opt_replay.TRACE_THEOREMS),
            "pipeline_theorems": list(native_stage0_pipeline.THEOREMS),
            "pipeline_sha256": {name: sha256_bytes(data) for name, data in pipeline},
            "reference_theorems": list(native_stage0_opt_replay.REFERENCE_THEOREMS),
            "probes": {"first_slice": packet, "copy_service": slots},
        },
        "synthetic_control": _summary(synthetic_report),
        "clients": {
            "first_slice": _summary(first_slice_report),
            "copy_service": _summary(copy_service_report),
        },
        "negative_controls": negative_controls,
    }


def main(argv: list[str] | None = None) -> int:
    _ = argv
    root = Path(__file__).resolve().parents[2]
    report = qualify_native_stage0_opt(root, replay_rocq=True)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
