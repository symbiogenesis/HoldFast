# SPDX-License-Identifier: Apache-2.0
"""Tests for verified NativeStage0Opt Stage-0 IR optimization passes and Rocq proofs."""

from __future__ import annotations

import io
import json
from contextlib import redirect_stdout
from typing import Any, Final, cast
from unittest import TestCase
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import (
    native_stage0_ir,
    native_stage0_opt,
    native_stage0_opt_replay,
    rocq_cache,
    solver_ledger,
)
from toolchain.cli import holdfast_parser

INDEPENDENT_CASES = True
ROOT = TOOLS.parent

EXPECTED_THEOREMS: Final[tuple[str, ...]] = (
    "opt_expr_preserves_eval",
    "opt_cap_op_preserves_eval",
    "opt_stmt_removes_ghosts",
    "opt_stmt_preserves_closed_census",
    "opt_stmt_preserves_purecap_frame",
    "opt_stmt_preserves_semantics_forward",
    "opt_stmt_preserves_semantics_backward",
    "opt_stmt_preserves_loans_and_refuses_cap_fold",
)

EXPECTED_PASSES: Final[tuple[str, ...]] = (
    "ghost_erasure",
    "const_fold",
    "algebraic_identity",
    "cap_attenuate_identity",
    "dead_branch_elim",
    "nop_seq_elim",
    "zero_loop_elim",
    "dead_after_fail_exit",
)


def _rocq_proofs_case() -> None:
    ir_text = native_stage0_ir.NATIVE_STAGE0_IR_V.read_text(encoding="utf-8")
    opt_text = native_stage0_opt.NATIVE_STAGE0_OPT_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(opt_text)
    ensure(not solver_ledger.ledger(opt_text), "native_stage0_opt.v must declare zero axioms")
    ensure(
        native_stage0_opt.NATIVE_STAGE0_OPT_THEOREMS == EXPECTED_THEOREMS,
        f"unexpected theorems tuple: {native_stage0_opt.NATIVE_STAGE0_OPT_THEOREMS!r}",
    )
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("native_stage0_ir.v", ir_text.encode("utf-8")),
            ("native_stage0_opt.v", opt_text.encode("utf-8")),
        ],
        audit_imports=("native_stage0_ir", "native_stage0_opt"),
        theorem_refs=[f"NativeStage0Opt.{name}" for name in EXPECTED_THEOREMS],
        module_name="NativeStage0Opt",
        audit_filename="AuditNativeStage0OptTest.v",
        prefix="holdfast-stage0-opt-test-rocq-",
    )
    ensure(axioms == [], f"expected 0 axioms under rocqchk, got {axioms!r}")


def _synthetic_passes_and_idempotence_case() -> None:
    ensure(
        native_stage0_opt.PASS_NAMES == EXPECTED_PASSES,
        f"unexpected PASS_NAMES: {native_stage0_opt.PASS_NAMES!r}",
    )
    fixture = native_stage0_opt.build_synthetic_fixture()
    report = native_stage0_opt.optimize_stage0_ir(fixture)
    ensure(report["idempotent"] is True, "optimization must be idempotent")
    counts = cast("dict[str, int]", report["rewrites_by_pass"])
    for pass_name in EXPECTED_PASSES:
        ensure(counts.get(pass_name, 0) > 0, f"expected pass {pass_name!r} to fire in synthetic fixture: {counts!r}")
    ensure(
        cast("int", report["nodes_after"]) < cast("int", report["nodes_before"]),
        f"expected strict node reduction: {report['nodes_before']} -> {report['nodes_after']}",
    )
    ensure(cast("int", report["total_rewrites"]) > 0, "expected positive total_rewrites")
    census = cast("dict[str, Any]", report["census"])
    ensure(census.get("unknown_sites") == [], f"optimizer introduced unknown IR ops: {census!r}")
    frame_check = cast("dict[str, Any]", report["purecap_frame_check"])
    ensure(frame_check.get("passed") is True, f"optimizer broke purecap frame check: {frame_check!r}")


def _zero_operands_case() -> None:
    def literal(value: int) -> dict[str, Any]:
        return {"op": "const_nat", "rule_family": "value", "literal": str(value)}

    for operator in ("*", "&"):
        for zero_on_left in (True, False):
            for other in (
                literal(7),
                {"op": "scalar_binary", "rule_family": "value", "operator": "+",
                 "left": literal(2), "right": literal(5)},
                {"op": "var", "rule_family": "value", "name": "buf"},
            ):
                program = cast("dict[str, Any]", native_stage0_opt.build_synthetic_fixture())
                body = program["functions"][0]["frame"]["body"]
                assignment = next(stmt for stmt in body["stmts"] if stmt["op"] == "val_assign")
                body["stmts"] = [assignment]
                expr = assignment["value"]
                expr.update(operator=operator, left=literal(0) if zero_on_left else other,
                            right=other if zero_on_left else literal(0))
                result = cast("dict[str, Any]", native_stage0_opt.optimize_stage0_ir(program)["optimized_ir"])
                out_assignment, = result["functions"][0]["frame"]["body"]["stmts"]
                folded = out_assignment["value"]
                if other["op"] == "var":
                    ensure(folded == expr, "dropping a capability operand would erase a trap")
                    out_assignment["value"] = {**literal(0), "site_id": expr["site_id"]}
                    with TestCase().assertRaises(native_stage0_opt.Stage0OptRefusalError) as refused:
                        native_stage0_opt.verify_optimization_step(program, result)
                    ensure(refused.exception.control == "unsound_mul_zero_cap_fold_refused", "wrong refusal")
                else:
                    ensure(folded["op"] == "const_nat" and folded["literal"] == "0",
                           f"expected a zero constant for {expr}")


def _ir_validation_and_site_changes() -> None:
    replay = native_stage0_opt_replay
    program = replay._program([replay._node(
        "cap_attenuate", "capability", dst="x", cap=replay._value("buf"), keep_read=True, keep_write=True,
    )])
    output = cast("dict[str, Any]", native_stage0_opt.optimize_stage0_ir(program)["optimized_ir"])
    ensure("IRCap 0 1 CapMove" in replay._stmt(output["functions"][0]["frame"]), "lost destination")

    program = replay._program([replay._node("val_assign", dst="x", expr=replay._binary("*", "buf", 0))])
    output = cast("dict[str, Any]", native_stage0_opt.optimize_stage0_ir(program)["optimized_ir"])
    assignment = output["functions"][0]["frame"]["body"]["stmts"][0]
    assignment["expr"] = assignment["expr"]["right"]
    with TestCase().assertRaises(native_stage0_opt.Stage0OptRefusalError):
        native_stage0_opt.verify_optimization_step(program, output)

    acquire = replay._node("loan_acquire", "capability", loan=7)
    for stmt in (
        {"op": "unknown", "rule_family": "sequence"},
        {"op": "seq", "stmts": [acquire]},
        replay._node("cap_spill", "capability", slot=999, slot_kind="cap"),
        replay._node("fail_exit", "branch", pending_loans=[7], loans_restored=True),
        replay._node("seq", "sequence", stmts=[acquire, replay._node("fail_exit", "branch", loans_restored=True)]),
        replay._node("branch", "branch", cond=replay._value(1), then=acquire,
                     loans_balanced=True, all_exits_restore_loans=True, **{"else": acquire}),
    ):
        with TestCase().assertRaises(native_stage0_ir.Stage0IRRefusalError):
            native_stage0_ir._validate_stage0_ir(replay._program([stmt]))


def _negative_controls_case() -> None:
    controls = native_stage0_opt._exercise_opt_negative_controls()
    expected = [
        "unsound_mul_zero_cap_fold_refused",
        "unsound_cap_bounds_drop_refused",
        "unsound_loan_restore_drop_refused",
    ]
    ensure(
        [c["name"] for c in controls] == expected
        and all(c.get("refused") is True and bool(c.get("site_id")) and bool(c.get("reason")) for c in controls),
        f"unexpected negative controls: {controls!r}",
    )


def _differential_projection_case() -> None:
    projection, refs, summary = native_stage0_opt_replay.generate(native_stage0_opt.optimize_stage0_ir)
    ensure(summary["generated_cases"] == 110 and len(refs) == len(set(refs)) == 114,
           f"incomplete optimizer replay: {summary!r}")
    ensure(summary["controls"] == ["wrong_value", "lost_trap", "moved_store", "lost_restore"],
           "lost a differential control")
    ensure(0 < cast("int", summary["changed_cases"]) < 110, "need rewrites and retained expressions")
    ensure(projection.count(b"Example ") == len(refs), "missing differential proof")
    ensure(all(f"Example {name} :".encode() in projection for name in refs), "unaudited differential proof")
    buf = {"op": "var", "name": "buf"}
    for node in ({"op": "cap_attenuate", "cap": buf, "keep_read": True, "keep_write": False},
                 {"op": "cap_move", "src": buf}):
        ensure(native_stage0_opt_replay._stmt(node).startswith("(IRCap 1 1 "), "wrong implicit destination")
        ensure(native_stage0_opt_replay._stmt({**node, "dst": "x"}).startswith("(IRCap 0 1 "),
               "projection ignored the capability destination")


def _wrong_fold_case() -> None:
    original = native_stage0_opt._eval_nat_binop

    def wrong_sum(op: str, left: int, right: int) -> int | bool | None:
        if (op, left, right) == ("+", 7, 0):
            return 8
        return original(op, left, right)

    with patch.object(native_stage0_opt, "_eval_nat_binop", wrong_sum), TestCase().assertRaises(RuntimeError) as refused:
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    detail = str(refused.exception)
    ensure("native_stage0_opt_cases.v" in detail and "Unable to unify" in detail,
           f"wrong fold missed the evaluator comparison: {detail[:700]}")


def _wrong_destination_case() -> None:
    original = native_stage0_opt._optimize_node

    def redirect_move(node: dict[str, object], counts: dict[str, int]) -> dict[str, object]:
        optimized = original(node, counts)
        if optimized.get("op") == "cap_move":
            optimized["dst"] = "x"
        return optimized

    with patch.object(native_stage0_opt, "_optimize_node", redirect_move), TestCase().assertRaises(RuntimeError) as refused:
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    detail = str(refused.exception)
    ensure("native_stage0_opt_cases.v" in detail and "Unable to unify" in detail,
           f"misdirected capability move missed the evaluator comparison: {detail[:700]}")


def _clients_and_cli_case() -> None:
    buf_opt = io.StringIO()
    with redirect_stdout(buf_opt):
        status = holdfast_parser.main(["optimize-native-ir", str(ROOT / "examples/first_slice.hf")])
    ensure(status == 0, "optimize-native-ir failed on first_slice.hf")
    opt_report = json.loads(buf_opt.getvalue())
    ensure(
        opt_report["scope"] == "holdfast-native-stage0-opt-v1"
        and opt_report["idempotent"] is True
        and opt_report["nodes_after"] <= opt_report["nodes_before"],
        f"unexpected optimize-native-ir output: {opt_report!r}",
    )

    buf_check = io.StringIO()
    with redirect_stdout(buf_check):
        check_status = holdfast_parser.main(["check-native-opt"])
    ensure(check_status == 0, "check-native-opt failed")
    check_report = json.loads(buf_check.getvalue())
    ensure(
        check_report["accepted"] is True
        and check_report["rocq_verified"] is True
        and check_report["differential"]["rocq_verified"] is True
        and check_report["differential"]["generated_cases"] == 110
        and check_report["axioms"] == []
        and check_report["theorems"] == list(EXPECTED_THEOREMS)
        and set(check_report["clients"]) == {"first_slice", "copy_service"},
        f"unexpected check-native-opt report: {check_report!r}",
    )
    unchecked = native_stage0_opt.qualify_native_stage0_opt(ROOT, replay_rocq=False)
    ensure(unchecked["differential"] == {**check_report["differential"], "rocq_verified": False},
           "skipped replay must retain the same projection without a kernel verdict")


def cases() -> list[Case]:
    return [
        Case("NativeStage0Opt Rocq proofs (8 theorems, 0 axioms under rocqchk)", _rocq_proofs_case, lane="toolchain"),
        Case("NativeStage0Opt synthetic fixture fires all 8 passes idempotently", _synthetic_passes_and_idempotence_case),
        Case("NativeStage0Opt distinguishes literal zero folds from lost traps", _zero_operands_case),
        Case("Stage-0 checks live sites, frame declarations and loan paths", _ir_validation_and_site_changes),
        Case("NativeStage0Opt unsound-rewrite negative controls", _negative_controls_case),
        Case("NativeStage0Opt projects the generated differential corpus", _differential_projection_case),
        Case("NativeStage0Opt rejects a wrong Python fold through Rocq", _wrong_fold_case, lane="toolchain"),
        Case("NativeStage0Opt rejects a changed capability destination through Rocq",
             _wrong_destination_case, lane="toolchain"),
        Case("NativeStage0Opt real clients and CLI subcommands", _clients_and_cli_case, lane="toolchain"),
    ]
