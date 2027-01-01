# SPDX-License-Identifier: Apache-2.0
"""Tests for verified NativeStage0Opt Stage-0 IR optimization passes and Rocq proofs."""

from __future__ import annotations

import io
import json
from collections.abc import Callable
from contextlib import redirect_stdout
from typing import Any, Final, cast
from unittest import TestCase
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import (
    dialect,
    native_service_replay,
    native_slot_replay,
    native_stage0_ir,
    native_stage0_opt,
    native_stage0_opt_replay,
    native_stage0_pipeline,
    rocq_cache,
    solver_ledger,
)
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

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
    "validate_translation",
    "validate_statement",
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
    with (
        patch.object(native_stage0_ir, "_validate_stage0_ir", wraps=native_stage0_ir._validate_stage0_ir) as validate,
        patch.object(native_stage0_ir, "_frame_rows", wraps=native_stage0_ir._frame_rows) as index,
    ):
        report = native_stage0_opt.optimize_synthetic(fixture)
    ensure(index.call_count == 2, "each validation must share a single preorder across the five checks")
    ensure(validate.call_count == 2 and validate.call_args_list[0].args[0] is fixture
           and validate.call_args_list[1].args[0] is report["optimized_ir"],
           "validate the original and optimized modules once each")
    ensure(fixture == native_stage0_opt.build_synthetic_fixture(), "rewriting mutated the original module")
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
    ensure(report["nodes_before"] == native_stage0_ir.run_closed_census(fixture)["total_nodes"]
           and report["nodes_after"] == census["total_nodes"], "node counts differ from validated censuses")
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
                result = cast("dict[str, Any]", native_stage0_opt.optimize_synthetic(program)["optimized_ir"])
                out_assignment, = result["functions"][0]["frame"]["body"]["stmts"]
                folded = out_assignment["value"]
                if other["op"] == "var":
                    ensure(folded == expr, "dropping a capability operand would erase a trap")
                    out_assignment["value"] = {**literal(0), "site_id": expr["site_id"]}
                    with TestCase().assertRaises(native_stage0_opt.Stage0OptRefusalError) as refused:
                        native_stage0_opt.verify_optimization_step(program, result, exported=False)
                    ensure(refused.exception.control == "unsound_mul_zero_cap_fold_refused", "wrong refusal")
                else:
                    ensure(folded["op"] == "const_nat" and folded["literal"] == "0",
                           f"expected a zero constant for {expr}")


def _ir_validation_and_site_changes() -> None:
    replay = native_stage0_opt_replay
    program = replay._program([replay._node(
        "cap_attenuate", "capability", dst="x", cap=replay._value("buf"), keep_read=True, keep_write=True,
    )])
    output = cast("dict[str, Any]", native_stage0_opt.optimize_synthetic(program)["optimized_ir"])
    ensure("IRCap 0 1 CapMove" in replay._stmt(output["functions"][0]["frame"]), "lost destination")

    program = replay._program([replay._node("val_assign", dst="x", expr=replay._binary("*", "buf", 0))])
    output = cast("dict[str, Any]", native_stage0_opt.optimize_synthetic(program)["optimized_ir"])
    assignment = output["functions"][0]["frame"]["body"]["stmts"][0]
    assignment["expr"] = assignment["expr"]["right"]
    with TestCase().assertRaises(native_stage0_opt.Stage0OptRefusalError):
        native_stage0_opt.verify_optimization_step(program, output, exported=False)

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
            native_stage0_ir._validate_stage0_ir(replay._program([stmt]), exported=False)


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
    projection, refs, summary = native_stage0_opt_replay.generate(native_stage0_opt.optimize_synthetic)
    ensure(summary["generated_cases"] == 110 and len(refs) == len(set(refs)) == 114,
           f"incomplete optimizer replay: {summary!r}")
    ensure(summary["controls"] == ["wrong_value", "lost_trap", "moved_store", "lost_restore"],
           "lost a differential control")
    ensure(0 < cast("int", summary["changed_cases"]) < 110, "need rewrites and retained expressions")
    ensure(projection.count(b"Example ") == len(refs), "missing differential proof")
    ensure(projection.count(b"apply validate_statement") == 110, "each pair needs all-state replay")
    ensure(projection.count(b"apply StageControl.validate") == 110, "each pair needs guarded trace replay")
    ensure(all(f"Example {name} :".encode() in projection for name in refs), "unaudited differential proof")
    buf = {"op": "var", "name": "buf"}
    for node in ({"op": "cap_attenuate", "cap": buf, "keep_read": True, "keep_write": False},
                 {"op": "cap_move", "src": buf}):
        ensure(native_stage0_opt_replay._stmt(node).startswith("(IRCap 1 1 "), "wrong implicit destination")
        ensure(native_stage0_opt_replay._stmt({**node, "dst": "x"}).startswith("(IRCap 0 1 "),
               "projection ignored the capability destination")


def _rejected_pair(optimize: Callable[[dict[str, Any]], dict[str, Any]]) -> str:
    projection, refs, _ = native_stage0_opt_replay.generate(optimize)
    with TestCase().assertRaises(RuntimeError) as refused:
        rocq_cache.verify_gallina_units(
            [
                ("native_stage0_ir.v", native_stage0_ir.NATIVE_STAGE0_IR_V.read_bytes()),
                ("native_stage0_opt.v", native_stage0_opt.NATIVE_STAGE0_OPT_V.read_bytes()),
                *((name, native_stage0_opt.NATIVE_STAGE0_OPT_V.with_name(name).read_bytes()) for name in (
                    "native_stage0_trace.v", "native_stage0_frames.v", "native_stage0_guard.v", "native_stage0_control.v",
                )),
                ("native_stage0_opt_cases.v", projection),
            ],
            audit_imports=("native_stage0_opt_cases",), theorem_refs=refs, module_name="NativeStage0Opt",
        )
    detail = str(refused.exception)
    ensure("native_stage0_opt_cases.v" in detail and "Unable to unify" in detail,
           f"wrong optimizer failure: {detail[:700]}")
    return detail


def _wrong_fold_case() -> None:
    original = native_stage0_opt._eval_nat_binop

    def wrong_sum(op: str, left: int, right: int) -> int | bool | None:
        if (op, left, right) == ("+", 7, 0):
            return 8
        return original(op, left, right)

    with patch.object(native_stage0_opt, "_eval_nat_binop", wrong_sum):
        _rejected_pair(native_stage0_opt.optimize_synthetic)


def _wrong_destination_case() -> None:
    original = native_stage0_opt._optimize_node

    def redirect_move(node: dict[str, object], counts: dict[str, int]) -> dict[str, object]:
        optimized = original(node, counts)
        if optimized.get("op") == "cap_move":
            optimized["dst"] = "x"
        return optimized

    with patch.object(native_stage0_opt, "_optimize_node", redirect_move):
        _rejected_pair(native_stage0_opt.optimize_synthetic)


def _masked_arithmetic_case() -> None:
    """Both expressions give eight in the differential run with x = 7."""
    replay = native_stage0_opt_replay
    stmt = replay._node("val_assign", dst="x", expr=replay._binary("+", "x", 1))

    def wrong_operator(program: dict[str, Any]) -> dict[str, Any]:
        result: dict[str, Any] = native_stage0_opt.optimize_synthetic(program)
        assignment, = result["optimized_ir"]["functions"][0]["frame"]["body"]["stmts"]
        assignment["expr"]["operator"] = "^"
        assignment["expr"]["right"]["literal"] = "15"
        native_stage0_opt.verify_optimization_step(program, result["optimized_ir"], exported=False)
        return result

    with patch.object(replay, "_cases", return_value=iter([[stmt]])):
        detail = _rejected_pair(wrong_operator)
    ensure("opt_stmt" in detail,
           f"expected the common-term check to reject the masked fault: {detail[:700]}")


def _dead_reservation_case() -> None:
    """The new reservation is unreachable and normalizes away, but increases the static peak."""
    replay = native_stage0_opt_replay

    def inflate(program: dict[str, Any]) -> dict[str, Any]:
        result: dict[str, Any] = native_stage0_opt.optimize_synthetic(program)
        body = result["optimized_ir"]["functions"][0]["frame"]["body"]
        unused = replay._node("frame", "frame", spill_slots=[], body=replay._node("nop"))
        body["stmts"].append(replay._node("branch", "branch", cond=replay._value(0), then=unused,
                                          **{"else": replay._node("nop")}))
        return result

    with patch.object(replay, "_cases", return_value=iter([[replay._write(0)]])):
        detail = _rejected_pair(inflate)
    ensure("peak" in detail, f"expected a frame peak refusal: {detail[:700]}")


def _probe_sites_case() -> None:
    replay = native_stage0_opt_replay
    program = replay._program([
        replay._node("val_assign", dst="x", expr=replay._binary("+", "x", 0)),
        replay._node("val_assign", dst="x", expr=replay._binary("|", 31, 32)),
    ])
    result = cast("dict[str, Any]", native_stage0_opt.optimize_synthetic(program)["optimized_ir"])
    edits = {"Run": ("old", "new")}
    identity, fold = replay._sites(program, result, edits)
    ensure(identity["output_site_id"] != identity["site_id"] and fold["output_site_id"] == fold["site_id"],
           "the identity must forward its operand and the fold must retain its own site")
    assignment, folded = result["functions"][0]["frame"]["body"]["stmts"]
    for changed, key, value in ((assignment, "dst", "buf"), (folded["expr"], "span", [20, 30]),
                                (result, "module", "Other")):
        with patch.dict(changed, {key: value}), TestCase().assertRaisesRegex(ValueError, "outside the recorded"):
            replay._sites(program, result, edits)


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
    with patch.object(native_slot_replay, "project", wraps=native_slot_replay.project) as project_slots:
        unchecked = native_stage0_opt.qualify_native_stage0_opt(ROOT, replay_rocq=False)
    ensure(project_slots.call_count == 3 and all(call.args[0]["module"] == "Examples.CopyService"
                                                 for call in project_slots.call_args_list),
           "emit the slots once for each of the probe input, output and frozen service")
    ensure(unchecked["differential"] == {**check_report["differential"], "rocq_verified": False},
           "skipped replay must retain the same projection without a kernel verdict")
    checked = check_report["translation_validation"]
    ensure(checked["rocq_verified"] and not checked["production_admission"]
           and checked["generated_cases"] == 110
           and checked["projection_sha256"] == check_report["differential"]["projection_sha256"],
           "all-states proof must cover the differential inputs at the IR endpoint")
    ensure(unchecked["translation_validation"] == {**checked, "rocq_verified": False},
           "replay mode changed the client projections or overclaimed proof")
    ensure(set(checked["theorems"]) == {
        "packet_translation", "view_translation", "slot_translation", "occupancy_translation",
        "checksum_translation", "validator_translation", "packet_execution", "view_execution", "slot_execution",
    }, "missing local or static-call preservation proof")
    ensure(set(checked["effect_theorems"]) == {
        "StageOptTrace.validate", "StageOptTrace.swapped_loads", "StageOptTrace.extra_frame",
        "StageControl.traces", "StageControl.validate", "StageControl.budget",
        "StageControl.fits_after", "StageControl.eliminated",
        "packet_bindings", "packet_effects", "slots_bindings", "slots_effects",
    }, "missing trace or frame preservation proof")
    _pipeline_results(checked)
    ensure(len(checked["reference_theorems"]) == 40
           and {"NativePacket.authored_execution", "NativeSlots.view_valid_total", "NativeSlots.slot_index_total"}
           <= set(checked["reference_theorems"]), "missing independent observations")
    for key, functions in (("first_slice", {"ComputePacketChecksum", "PrepareAndValidatePacket"}),
                           ("copy_service", {"RingOccupancy", "SlotIndex"})):
        probe = checked["probes"][key]
        expected = ({"WritePacket8", "PrepareSliceHeader", "ComputePacketChecksum", "CopyPacketToDst",
                     "PrepareAndValidatePacket"} if key == "first_slice" else {
            "RingOccupancy", "SlotIndex", "ViewValid", "PayloadLimit", "CanTransitionSlot", "StepSlotTransition",
            "SlotStateCode", "DecodeSlotState", "LowByte", "ReadU32", "WriteU32", "UsizeToU32", "WriteSlotStateBytes",
            "CopyStagedPrefix", "InitGeneration", "HasLiveRequestId", "CanSubmit", "CanTake", "Submit", "Take",
        })
        ensure(set(probe["projected_functions"]) == expected and len(probe["effect_proof_sha256"]) == 64,
               f"incomplete {key} proof subject")
        ensure(probe["input_ir_sha256"] != probe["optimized_ir_sha256"]
               and probe["before_projection_sha256"] != probe["after_projection_sha256"],
               f"expected executed rewrites in {key}")
        rows = probe["sites"]
        ensure({row["function"] for row in rows} == functions, f"wrong {key} probe")
        ensure({row["decision"] for row in rows} == {"algebraic_identity", "const_fold", "retained"},
               f"lost applied or retained operations in {key}")
        for decision in ("const_fold", "algebraic_identity"):
            ensure(sum(row["decision"] == decision for row in rows) == probe["rewrites_by_pass"][decision],
                   f"unaccounted {decision} site in {key}")


def _callee_transfers(pipeline: dict[str, Any]) -> None:
    """Decode the selector tables independently of the assembler."""
    report = pipeline["callee_transfers"]
    for i, row in zip(range(82), report["slots"], strict=True):
        offset = 16 * i
        ensure(row["offset"] == offset, "misplaced overflow row")
        for op, form in (("clear", 0x3023), ("sd", 0x3023), ("sc", 0x4023), ("ld", 0x3003), ("lc", 0x200F)):
            word = row[op]
            store = op in {"clear", "sc", "sd"}
            displacement = ((word >> 25) << 5) + ((word >> 7) & 31) if store else word >> 20
            scratch = (word >> (20 if store else 7)) & 31
            ensure((word & 0x707F) == form and ((word >> 15) & 31) == 2 and displacement == offset
                   and scratch == (0 if op == "clear" else 5), f"bad callee {op} at c2+{offset}")
    for r, row in zip(range(8, 32), report["moves"], strict=True):
        fields = (r << 15) | (5 << 7)
        ensure(row == {"register": r, "addi": fields | 0x13, "cmove": fields | 0xFEA0005B},
               f"wrong return move from register {r}")
    ensure(report["errors"] == [0x293 | (code << 20) for code in range(32)], "wrong error materialization")
    ensure(report["overflow_counts"] == {
        name: [max(span - 24, 0) for span in row["register_span"]]
        for name, row in pipeline["registers"].items()
    }, "wrong overflow count")


def _call_registers(report: dict[str, Any]) -> None:
    """Decode both directions without using the assembler or its operand builders."""
    for r, row in zip(range(8, 32), report["arguments"], strict=True):
        ensure(row["register"] == r and row["zero"] == (r << 7) | 0x13, f"bad initialization of x{r}")
        for i, pair in zip(range(82), row["loads"], strict=True):
            base, displacement = (2, i * 16) if i < 24 else (6, (i - 24) * 16)
            fields = (displacement << 20) | (base << 15) | (r << 7)
            ensure(pair == [fields | 0x3003, fields | 0x200F], f"bad argument {i} to register {r}")
    for i, pair in zip(range(82), report["destinations"], strict=True):
        if i < 24:
            fields = (5 << 15) | ((8 + i) << 7)
            ensure(pair == [fields | 0x13, fields | 0xFEA0005B], f"bad register result at {i}")
        else:
            for word, mode in zip(pair, (0x3023, 0x4023), strict=True):
                delta = ((word >> 25) << 5) | ((word >> 7) & 31)
                ensure(word & 0x1FFF07F == (5 << 20) | (6 << 15) | mode and delta == 16 * (i - 24),
                       f"bad overflow result at {i}")


def _call_target(pc: int, word: int, *, link: bool = True) -> int:
    """Decode the signed J immediate independently of assembly and Rocq."""
    ensure(0 <= word < 2**32 and word & 0xFFF == (0xEF if link else 0x6F), "unexpected direct jump")
    low = ((word >> 21) & 1023) << 1
    middle = ((word >> 20) & 1) << 11
    return pc + low + middle + (word & 0xFF000) - ((word >> 31) << 20)


def _relocations(pipeline: dict[str, Any], packet: bool) -> None:
    report = pipeline["relocations"]
    names = set(pipeline["registers"])
    entries = report["entries"]
    ensure(set(entries) == names and len(entries) == len(set(entries.values())), "invalid entry directory")
    ensure(report["return_word"] == 0x8067, "a return must consume the link in c1")
    calls = report["calls"]
    ensure(len(calls) == (2 if packet else 38), "incomplete static call list")
    seen: set[int] = set()
    order: dict[str, list[str]] = {}
    for row in calls:
        pc = row["address"]
        caller, callee = row["caller"], row["callee"]
        prior = order.setdefault(caller, [])
        ensure(row["ordinal"] == len(prior) < 32 and pc == entries[caller] + 512 + 1024 * len(prior)
               and pc not in seen, "wrong position for the call")
        seen.add(pc)
        prior.append(callee)
        ensure(_call_target(pc, row["word"]) == row["target"] == entries[callee], "stale call target")
    if packet:
        ensure(order["PrepareAndValidatePacket"] == ["ComputePacketChecksum", "CopyPacketToDst"],
               "unexpected validator call order")
        text = report["nested_text"]
        ensure(len(text) == 28 and _call_target(16, text[4]) == 48 and _call_target(64, text[16]) == 92
               and text[22] == text[27] == 0x8067, "wrong nested link or return word")
    else:
        ensure(order["Submit"][1:5] == ["DecodeSlotState", "StepSlotTransition", "SlotStateCode",
                                        "WriteSlotStateBytes"], "inner argument calls must precede their consumer")
        ensure("InitGeneration" not in order and all("SlotIndex" not in sites for sites in order.values()),
               "a copied provider should have no remaining branch")
        _low_parts(report)
        limits = pipeline["registers"]
        ensure(limits["HasLiveRequestId"]["call_count_bound"] == 128 and limits["Submit"]["call_count_bound"] == 159
               and limits["Take"]["call_count_bound"] == 30, "wrong dynamic branch bound")


def _low_parts(report: dict[str, Any]) -> None:
    leaf, *blocks = report["low_byte"]
    ensure(leaf["address"] == report["entries"]["LowByte"]
           and leaf["words"] == [0x0FF47693, 0x68493, 0x48713, 0x8067], "unexpected mask, moves or return")
    sites = [row for row in report["calls"] if row["caller"] == "WriteU32"]
    ensure(len(blocks) == 4, "missing WriteU32 branch")
    for block, site in zip(blocks, sites, strict=True):
        ensure(len(block["words"]) == 91 and block["address"] + 140 == site["address"]
               and _call_target(site["address"], block["words"][35]) == leaf["address"],
               "moved or mislinked LowByte call")
    image: dict[int, int] = {}
    for part in report["write_u32"]:
        for i, word in enumerate(part["words"]):
            pc = part["address"] + 4 * i
            ensure(pc not in image, "overlapping writer code")
            image[pc] = word
    pc = report["entries"]["WriteU32"]
    ensure(image[pc] == 0x229183DB, "loan cursor must use c3 and the supplied byte offset")
    denied = pc + 40
    pc += 4
    for j in range(4):
        ensure(image[pc] == 0x3C283 + (j << 20), "loan probe must load the next byte from c7")
        branch = image[pc + 4]
        ensure(branch & 0x1FFF07F == 0x29063, "loan check must branch on a nonzero status in x5")
        offset = (branch >> 31 << 12 | (branch >> 7 & 1) << 11 |
                  (branch >> 25 & 63) << 5 | (branch >> 8 & 15) << 1)
        ensure(pc + 4 + ((offset ^ 4096) - 4096) == denied, "loan refusal skipped the cleanup")
        pc += 8
    ensure([image[denied + i * 4] for i in range(3)] == [0x393, 0x100F13, 0x8067],
           "loan refusal lost its scrub, status or return")
    for j, block in enumerate(blocks):
        pc = _call_target(pc, image[pc], link=False)
        ensure(pc == block["address"] - (8 if j else 0), "jump missed the selected shift or first call")
        if j:
            ensure(image[pc] == 0x55293 + ((8 * j) << 20) and image[pc + 4] == 0x533023 + (j << 25),
                   "wrong shift distance or shifted argument slot")
            pc += 8
        ensure(pc == block["address"] and [image[pc + i * 4] for i in range(91)] == block["words"],
               "writer skips or replaces a relocated call")
        pc += 364
        offset = (0, 16, 48, 80)[j]
        ensure([image[pc + i * 4] for i in range(3)] == [0x33283 + (offset << 20), 0x229403DB, 0x538023 + (j << 7)],
               "wrong byte source, buffer pointer or destination")
        pc += 12
    ensure([image[pc + i * 4] for i in range(3)] == [0x393, 0xF13, 0x8067], "lost scrub, result or return")
    ensure(len(image) == 405 and report["writer_cost"] == {
        "selected_words": 405, "admitted_instructions": 414, "first_conflict_instructions": [6, 8, 10, 12],
    }, "writer costs must include the shared leaf, guard and both exits")


def _low_byte_case() -> None:
    target = 0x80050000
    calls = [{"ordinal": j, "caller": "WriteU32", "address": pc, "word": dialect.encode("cjal", [1, target], pc)}
             for j, pc in enumerate(range(target + 33280, target + 37376, 1024))]
    report: dict[str, Any] = {"entries": {"LowByte": target, "WriteU32": target + 32768},
                              "calls": calls, "return_word": 0x8067}
    saves = native_stage0_pipeline._windows({})[2]
    exchange = native_stage0_pipeline._exchange()[1]
    controls = native_stage0_pipeline._controls()[1]
    native_stage0_pipeline._low_byte(report, saves, exchange, controls)
    _low_parts(report)
    for index in (1, 2, 3, 8, 9, 10, 11, 18, 22, 35):
        words = report["write_u32"][index]["words"]
        words[0] ^= 1 << 20
        with TestCase().assertRaises(AssertionError):
            _low_parts(report)
        words[0] ^= 1 << 20
    # Keep the register comparison intact while moving only the last branch target.
    report["write_u32"][9]["words"][0] ^= 1 << 9
    with TestCase().assertRaisesRegex(AssertionError, "refusal skipped"):
        _low_parts(report)
    report["write_u32"][9]["words"][0] ^= 1 << 9
    with patch.dict(report["writer_cost"], admitted_instructions=405), TestCase().assertRaisesRegex(
        AssertionError, "writer costs",
    ):
        _low_parts(report)
    calls.pop()
    with TestCase().assertRaises(ValueError):
        native_stage0_pipeline._low_byte(report, saves, exchange, controls)


def _control_frame_case() -> None:
    """Decode the signed adjustments and control words without reusing the assembler."""
    _, frame = native_stage0_pipeline._controls()
    ensure(frame["pushes"] == [0xFE114823, 0xFE614C23], "wrong link or frame cursor store")
    ensure(frame["pops"] == [0xFF01208F, 0xFF81230F, 0xFE013823, 0xFE013C23],
           "wrong control reload or scrub")
    for size, words in zip(range(16, 1329, 16), frame["adjustments"], strict=True):
        for word, (rd, delta) in zip(words, ((2, size), (6, -size), (2, -size)), strict=True):
            ensure(word & 0xFFFFF == 0x1105B + 128 * rd and ((word >> 20) ^ 2048) - 2048 == delta,
                   "wrong signed cursor adjustment")
    ir = {"functions": [{"name": name} for name in native_stage0_pipeline._SERVICE]}
    _, table = native_stage0_pipeline._registers(ir)
    native_stage0_pipeline._branches(table)
    proof = native_stage0_pipeline._envelope(table)
    cases = {
        "HasLiveRequestId": (1, [688, 688], [13376, 13376]),
        "Submit": (3, [2800, 2224], [16246, 16246]),
        "Take": (2, [1904, 1584], [2951, 2879]),
        "InitGeneration": (0, [32, 32], [0, 0]),
    }
    for name, (depth, private, transfers) in cases.items():
        ensure(table[name]["linked_calls"] == {
            "depth_bound": depth, "private_byte_bound": private, "word_bound": transfers,
        }, f"wrong control frame envelope for {name}")
    ensure('("Submit", 3%N, Some (2800%N,16246%N), Some (2224%N,16246%N))' in proof,
           "the report must supply the replayed bounds")


def _relocation_case() -> None:
    def call(name: str, end: int) -> dict[str, Any]:
        return {"op": "call_static", "callee": name, "span": [0, end]}

    nested = {**call("CopyPacketToDst", 88), "args": [call("ComputePacketChecksum", 83)]}
    functions = [{"name": "Client", "frame": nested},
                 {"name": "CopyPacketToDst", "frame": {"op": "nop"}},
                 {"name": "ComputePacketChecksum", "frame": {"op": "nop"}}]
    _, report = native_stage0_pipeline._relocations({"functions": functions}, True)
    first, second = report["calls"]
    ensure([first["dispatch_id"], second["dispatch_id"]] == [0, 1], "caller inventory lost inner call")
    for row in report["calls"]:
        ensure(_call_target(row["address"], row["word"]) == row["target"], "forward relocation failure")
    ensure(_call_target(33280, 0xE01F70EF) == 0, "backward relocation failure")
    with TestCase().assertRaisesRegex(ValueError, "unresolved"):
        native_stage0_pipeline._relocations({"functions": functions[:2]}, True)
    with TestCase().assertRaisesRegex(ValueError, "inventory"):
        native_stage0_pipeline._relocations({"functions": functions + functions[:1]}, True)
    overfull = {"op": "seq", "stmts": [call("CopyPacketToDst", i) for i in range(33)]}
    with patch.dict(functions[0], frame=overfull), TestCase().assertRaisesRegex(ValueError, "unresolved"):
        native_stage0_pipeline._relocations({"functions": functions}, True)


def _pipeline_results(checked: dict[str, Any]) -> None:
    ensure({"StageWordRoute.step", "StageWordRoute.follows", "StageWordRoute.complete", "StageWordRoute.placement",
            "StageWordGuard.cost",
            "StageWordGuard.disclosure", "StageWordGuard.count_controls", "slots_effects.writer_cost"}
           <= set(checked["pipeline_theorems"]), "missing writer cost and control observations")
    ensure({"StageWordGuard.installed", "StageWordGuard.load", "StageWordGuard.decide", "StageWordGuard.earliest",
            "StageWordGuard.policy", "StageWordGuard.inspect", "StageWordGuard.reject", "StageWordGuard.count",
            "StageWordGuard.preserved", "StageWordGuard.correspondence", "StageWordGuard.projection",
            "StageWordGuard.conflicts", "StageWordGuard.controls"}
           <= set(checked["pipeline_theorems"]), "missing instruction-level loan enforcement")
    ensure({"StageWord.guarded", "StageWordCall.linked", "StageWordCall.publish_byte", "StageWordImage.installed",
            "StageWordImage.execute", "StageWordImage.correspondence", "StageWordImage.controls",
            "slots_effects.writer"} <= set(checked["pipeline_theorems"]), "missing whole writer replay")
    ensure({"StageLowByte.source", "StageLowByte.registers", "StageLowByte.moves", "StageLowByte.represents",
            "StageLowByte.loaded", "StageLowCall.dispatch", "StageLowCall.placed", "StageLowCall.select",
            "StageLowCall.installed", "StageLowCall.execute", "StageLowCall.controls", "slots_effects.low_byte"}
           <= set(checked["pipeline_theorems"]), "missing LowByte execution or placement proof")
    ensure({"StageRepresentation.installation", "StageRepresentation.resident_controls",
            "StageRepresentation.exact", "StageRepresentation.flattened", "StageRepresentation.guarantees",
            "StageRepresentation.physical", "StageRepresentation.admission", "StageRepresentation.refusal",
            "StageRepresentation.coverage", "StageRepresentation.controls",
            "packet_effects.represented_3", "packet_effects.represented_9", "slots_effects.represented_0"}
           <= set(checked["pipeline_theorems"]), "missing typed entry or client coverage proof")
    ensure({"StageCursors.steps", "StageCursors.advance", "StageCursors.decode", "StageCursors.pair",
            "StageCursors.save", "StageCursors.restore", "StageCursors.controls", "StageCursors.nested",
            "StageInvoke.linked", "StageInvoke.nested", "StageInvoke.compose",
            "StageEnvelope.exact", "StageEnvelope.cost", "StageEnvelope.fits", "StageEnvelope.bound",
            "StageEnvelope.layout", "StageEnvelope.controls", "StageEnvelope.coverage",
            "packet_effects.control_words", "slots_effects.control_words",
            "packet_effects.envelope_3", "packet_effects.envelope_9", "slots_effects.envelope_0"}
           <= set(checked["pipeline_theorems"]), "missing control frame or linked call bound")
    ensure({"StageLink.relocate", "StageLink.preserve", "StageLink.invoke", "StageLink.resume",
            "StageLinkWords.prefix", "StageLinkWords.suffix", "StageDispatch.linked", "StageDispatch.executed",
            "StageRelocations.resolved", "StageRelocations.coverage", "StageRelocations.distinct", "StageRelocations.fits",
            "StageRelocations.controls", "StageBranches.bound", "StageBranches.cost", "StageBranches.returns",
            "StageBranches.controls", "packet_effects.links_3", "packet_effects.links_9", "slots_effects.links_0",
            "packet_effects.branches_3", "packet_effects.branches_9", "slots_effects.branches_0",
            "packet_effects.nested"} <= set(checked["pipeline_theorems"]), "missing branch and link proof")
    ensure({"StageLoops.verified", "StageSpecialize.verified", "StageInline.verified", "StagePipeline.linked",
            "StagePipeline.publication", "StagePipeline.exports", "packet_effects.pipeline_execution_3",
            "packet_effects.pipeline_execution_9", "slots_effects.pipeline_execution_0"}
           <= set(checked["pipeline_theorems"]), "missing pass or client proof")
    ensure({"StageLayout.geometry", "StageLayout.separate", "StageLayout.suspended",
            "StageStack.simulation", "StageStack.guarded", "StageWork.exact", "StageWork.bound",
            "StageDelivery.resources", "StageDelivery.publication", "StageDelivery.exports",
            "StageFault.earliest", "StageFault.no_publication", "StagePlacement.no_padding",
            "packet_effects.allocated_3", "packet_effects.allocated_9", "slots_effects.allocated_0"}
           <= set(checked["pipeline_theorems"]), "missing allocated call or resource proof")
    ensure({"StageBank.clear_tag", "StageBank.save_cap", "StageBank.distinct", "StageBank.recovered",
            "StageMachine.inverse", "StageRealization.simulation", "StageRealization.returned",
            "StageCertificate.execution", "StageCertificate.publication", "StageCertificate.refusal",
            "StageCertificate.coverage", "StageCertificate.controls", "packet_effects.machine_3",
            "packet_effects.machine_9", "slots_effects.machine_0", "slots_effects.registers_0"}
           <= set(checked["pipeline_theorems"]), "missing register allocation or machine execution proof")
    ensure({"StageWindow.footprint", "StageWindow.selection", "StageWindow.across_call", "StageWindow.cleanup",
            "StageWindow.wipe_words", "StageWindow.controls", "StageReturn.reloaded", "StageReturn.returns",
            "StageReturn.charge", "StageReturn.nested", "StageReturn.controls",
            "packet_effects.words_checked", "slots_effects.words_checked",
            "packet_effects.windows_3", "packet_effects.windows_9", "slots_effects.windows_0"}
           <= set(checked["pipeline_theorems"]), "missing caller transfer or cleanup proof")
    ensure({"StageOverflow.footprint", "StageOverflow.spill", "StageOverflow.reload", "StageOverflow.charge",
            "StageOverflow.prologue", "StageOverflow.result", "StageOverflow.epilogue", "StageOverflow.call",
            "StageOverflow.controls", "packet_effects.transfer_words", "slots_effects.transfer_words",
            "packet_effects.calls_3", "packet_effects.calls_9", "slots_effects.calls_0"}
           <= set(checked["pipeline_theorems"]), "missing callee transfer proof")
    ensure({"StageActivation.covered", "StageActivation.stack", "StageActivation.measured", "StageActivation.exact",
            "StageActivation.bound", "StageActivation.suspended", "StageActivation.execution", "StageActivation.coverage",
            "StageActivation.controls", "packet_effects.charged_3", "packet_effects.charged_9", "slots_effects.charged_0"}
           <= set(checked["pipeline_theorems"]), "missing stack or call transfer bound")
    ensure({"StageArguments.checked", "StageArguments.decode", "StageArguments.selected",
            "StageArguments.permutation", "StageArguments.prologue", "StageDestination.writeback",
            "StageDestination.commit", "StageDestination.epilogue", "StageDestination.controls",
            "StageActivation.relocated", "StageActivation.descend", "StageActivation.dispatch",
            "packet_effects.exchange_words", "slots_effects.exchange_words"} <= set(checked["pipeline_theorems"]),
           "missing hardware argument or result proof")
    ensure({"StagePath.work", "StagePath.transfers", "StagePath.exact", "StagePath.storage",
            "StagePath.layout", "StagePath.root", "StageRoute.allowance", "StageRoute.reduced",
            "StageUnwind.propagation", "StageUnwind.refund", "StageUnwind.bound", "StageRoute.discount",
            "StageRoute.realization", "StageRoute.paired", "StageRoute.coverage", "StageRoute.controls",
            "StageRoute.denied_after_return", "packet_effects.routes_3", "packet_effects.routes_9",
            "slots_effects.routes_0",
            "packet_effects.executed_3", "packet_effects.executed_9", "slots_effects.executed_0"}
           <= set(checked["pipeline_theorems"]), "incomplete register route or dynamic stack proof")
    ensure({"StageReuse.reproduce", "StageReuse.valid", "StageReuse.exact_rebuild", "StageReuse.replay",
            "StageReuse.controls", "slots_effects.incremental_service"} <= set(checked["pipeline_theorems"]),
           "missing copied-body check or mixed rebuild proof")
    for name in ("loops", "specialize", "inline", "pipeline", "reuse", "layout", "stack", "work", "delivery",
                 "fault", "placement", "bank", "machine", "realization", "certificate", "window", "return", "overflow",
                 "arguments", "destination", "activation", "path", "unwind", "route", "link", "link_words",
                 "dispatch", "relocations", "branches", "cursors", "invoke", "envelope", "representation",
                 "low_byte", "low_call"):
        filename = f"native_stage0_{name}.v"
        ensure(checked["pipeline_sha256"][filename] == sha256_bytes((TOOLS / "rocq" / filename).read_bytes()),
               f"wrong proof identity for {filename}")
    packet = checked["probes"]["first_slice"]["pipeline"]
    ensure(packet["depth"] == 48 and packet["checksum_offsets"] == list(range(4, 8))
           and packet["checksum_guards"] == 4, "lost a guarded checksum iteration")
    service = checked["probes"]["copy_service"]["pipeline"]
    ensure(service["depth"] == 4256 and service["view_valid_frame_peak"] == [2, 1],
           "unexpected service limit or frame peak")
    for client, capacities in (("first_slice", {"3", "9"}), ("copy_service", {"0"})):
        probe = checked["probes"][client]
        pipeline = probe["pipeline"]
        _relocations(pipeline, client == "first_slice")
        _callee_transfers(pipeline)
        _call_registers(pipeline["call_registers"])
        placements = pipeline["spill_layouts"]
        registers = pipeline["registers"]
        saves = pipeline["caller_saves"]
        ensure(saves["prefix_lengths"].keys() == registers.keys(), "incomplete caller transfer table")
        for i, row in zip(range(24), saves["transfers"], strict=True):
            r, offset = i + 8, 16 * i
            ensure(row["register"] == r and row["offset"] == offset, "caller register or offset mismatch")
            for op, form in (("ld", 0x3003), ("lc", 0x200F), ("sd", 0x3023), ("sc", 0x4023), ("clear", 0x3023)):
                word = row[op]
                store = op in {"sd", "sc", "clear"}
                expected = 0 if op == "clear" else r
                actual = (word >> (20 if store else 7)) & 31
                delta = ((word >> 25) << 5) + ((word >> 7) & 31) if store else word >> 20
                ensure((word & 0x707F) == form and ((word >> 15) & 31) == 2
                       and actual == expected and delta == offset, f"wrong {op} at c2+{offset}")
        ensure(registers.keys() == placements.keys(), "incomplete private storage table")
        ensure(set(placements) == set(probe["projected_functions"]) and set(pipeline["ir_budgets"]) == capacities,
               f"incomplete allocation report for {client}")
        for function, layout in placements.items():
            before, after = registers[function]["peak_private_bytes"]
            n, m = registers[function]["register_span"]
            ensure(saves["prefix_lengths"][function] == [min(n, 24), min(m, 24)],
                   f"wrong transfer count for {function}")
            ensure(n >= m > 0 and before >= after and before % 16 == after % 16 == 0,
                   f"invalid register compaction for {function}")
            prior = registers[function]["before_optimization"]
            for key in ("peak_private_bytes", "call_word_bound"):
                x, y = prior[key]
                a, b = registers[function][key]
                ensure(x >= y >= b >= 0 and x >= a >= b, f"unexpected route increase for {function} {key}")
            occupied: set[int] = set()
            size = layout["local_spill_bytes"]
            for slot in layout["slots"]:
                width = 8 if slot["kind"] == "int" else 16
                offset = slot["byte_offset"]
                span = range(offset, offset + width)
                ensure(0 <= offset <= size - width and offset % width == 0 and occupied.isdisjoint(span),
                       f"overlapping or misaligned spill in {function}")
                occupied.update(span)
            ensure(size % 16 == 0 and size - len(occupied) in (0, 8), f"unexpected padding in {function}")
            for table in pipeline["ir_budgets"].values():
                a, b = table[function]["peak_spill_bytes"]
                i, j = table[function]["statement_visit_bound"]
                ensure(a >= b >= size and i >= j > 0, f"missing resource preservation for {function}")
                ensure(after >= b + max(0, m - 24) * 16, f"missing overflow charge for {function}")
    ensure(packet["registers"]["PrepareAndValidatePacket"]["peak_private_bytes"] == [320, 320],
           "validator must reserve the caller register window in addition to its spill frames")
    ensure(packet["registers"]["PrepareAndValidatePacket"]["call_word_bound"] == [77, 77]
           and service["registers"]["Submit"]["call_word_bound"] == [14497, 14497]
           and service["registers"]["Take"]["call_word_bound"] == [2621, 2549]
           and service["registers"]["CopyStagedPrefix"]["call_word_bound"] == [0, 0],
           "call blocks count both cleanups and no caller saves in a leaf")
    savings = {name: before - after for name, row in service["registers"].items()
               for before, after in [row["peak_private_bytes"]] if before != after}
    ensure(savings == {"CopyStagedPrefix": 576, "Submit": 576, "Take": 320}
           and service["registers"]["Take"]["register_span"] == [43, 43]
           and service["registers"]["Submit"]["register_span"] == [82, 46],
           "compaction must cover nested calls even when the caller's span is unchanged")
    ensure(packet["ir_budgets"]["3"]["PrepareSliceHeader"]["statement_visit_bound"] == [26, 26]
           and packet["ir_budgets"]["9"]["PrepareSliceHeader"]["statement_visit_bound"] == [50, 50],
           "header loop was not charged per iteration")
    nominal = service["ir_budgets"]["0"]
    ensure(nominal["Submit"] == {"peak_spill_bytes": [512, 512], "statement_visit_bound": [28624, 27888]}
           and nominal["ViewValid"]["peak_spill_bytes"] == [48, 16],
           "changed call chain or static cost")
    before, after = service["slot_index"]
    ensure(before["provider"]["signature_sha256"] == after["provider"]["signature_sha256"]
           and before["provider"]["frame_sha256"] != after["provider"]["frame_sha256"]
           and before["index_65"] == {"raw": 1, "guard": True, "result": 1}
           and after["index_65"] == {"raw": 65, "guard": False, "result": 0},
           "expected a stale inline result under the same SlotIndex signature")
    decisions = service["reuse_after_mask_change"]
    ensure(decisions.keys() == nominal.keys() and {name for name, reused in decisions.items() if not reused}
           == {"SlotIndex", "HasLiveRequestId", "CanSubmit", "Submit", "CanTake", "Take"},
           "must regenerate the changed provider and exactly the five callers that copied it")
    occupancy = service["ring_occupancy"]
    ensure({row["function"] for row in occupancy["calls"]} ==
           {"ViewValid", "InitGeneration", "HasLiveRequestId", "CanSubmit", "CanTake"},
           "must retain dependencies on unchanged inlined providers")
    path = ROOT / "examples/copy_service.hf"
    ir = cast("dict[str, Any]", native_stage0_ir.lower_source_to_stage0_ir(ROOT, path, schema=2)["erased_ir"])
    for probe, name, dispatch in ((before, "SlotIndex", 5), (occupancy, "RingOccupancy", 3)):
        row, = [entry for entry in ir["functions"] if entry["name"] == name]
        ensure(probe["provider"] == {
            "declaration": f"Examples.CopyService.{name}", "dispatch_id": dispatch,
            "signature_sha256": json_digest([row["parameters"], row["result_type"]]),
            "frame_sha256": json_digest(row["frame"]),
        }, "provider identity must refer to the original frame before specialization")
    ensure((before["decision"], before["call_decision"]) == ("eliminated", "inlined")
           and (after["decision"], after["call_decision"]) == ("retained", "retained"),
           "eliminated and retained service guards must be distinct")
    for probe in (before, after):
        mask = probe["mask"]
        source = (ROOT / "examples/copy_service.hf").read_bytes().replace(b"index & 63u32", f"index & {mask}u32".encode())
        ensure(probe["source_sha256"] == sha256_bytes(source)
               and source[slice(*probe["guard"]["span"])] == b"raw < CAPACITY"
               and probe["index_64"] == {"raw": 64 & mask, "guard": mask == 63, "result": 0},
               "incorrect mask observation or guard span")
        calls = [source[slice(*site["span"])] for site in probe["calls"]]
        ensure(sorted(calls) == [b"SlotIndex(ring.Consumed)"] * 2 + [b"SlotIndex(ring.Produced)"] * 2
               + [b"SlotIndex(wireIdx)"], "missing or stale specialized call")


def _stale_caller_case() -> None:
    path = ROOT / "examples/copy_service.hf"
    ir = cast("dict[str, Any]", native_stage0_ir.lower_source_to_stage0_ir(ROOT, path, schema=2)["erased_ir"])
    source = path.read_bytes()
    native_stage0_pipeline._index(ir, 63, source)
    caller = next(row for row in ir["functions"] if row["name"] == "Take")
    call, = [node for node in native_stage0_ir._collect_ir_nodes(caller["frame"]) if node.get("callee") == "SlotIndex"]
    with patch.dict(call, {"span": [1, 2]}), TestCase().assertRaisesRegex(ValueError, "stale SlotIndex operation"):
        native_stage0_pipeline._index(ir, 63, source)
    with patch.dict(call, {"callee": "Other"}), TestCase().assertRaisesRegex(ValueError, "caller inventory"):
        native_stage0_pipeline._index(ir, 63, source)
    with patch.dict(call, {"site_id": str(call["site_id"]).replace("call_SlotIndex", "call_Other")}), \
            TestCase().assertRaisesRegex(ValueError, "stale SlotIndex operation"):
        native_stage0_pipeline._index(ir, 63, source)


def _allocation_refusals_case() -> None:
    with TestCase().assertRaisesRegex(ValueError, "unsupported Stage 0 register span"):
        native_stage0_pipeline._overflow({"TooWide": {"register_span": [83, 46]}})
    slot = {"slot": 0, "slot_kind": "cap"}
    ir = {"functions": [{"name": "Test", "frame": {"spill_slots": [slot]}}]}
    for change in ({"slot": 1}, {"slot_kind": "tag"}):
        with patch.dict(slot, change), TestCase().assertRaisesRegex(ValueError, "invalid spill layout"):
            native_stage0_pipeline._placements(ir)
    with TestCase().assertRaisesRegex(ValueError, "budget inventory"):
        native_stage0_pipeline._budgets(ir, 0)


def _route_table_case() -> None:
    """Check the four orderings and retain the cost of calls removed by inlining."""
    ir = {"functions": [{"name": name} for name in native_stage0_pipeline._SERVICE]}
    _, table = native_stage0_pipeline._registers(ir)
    _, budgets = native_stage0_pipeline._budgets(ir, 0)
    routes = native_stage0_pipeline._routes(table, budgets)
    expected = [
        "StageRoute.Limits 43 1872 24991%N 2864%N", "StageRoute.Limits 43 1552 24991%N 2792%N",
        "StageRoute.Limits 43 1872 24964%N 2621%N", "StageRoute.Limits 43 1552 24964%N 2549%N",
    ]
    ensure(f'("Take", Some ({", ".join(expected)}))' in routes, "mixed up optimization and register assignment")
    ensure(table["InitGeneration"]["before_optimization"] == {
        "peak_private_bytes": [448, 448], "call_word_bound": [81, 81],
    } and table["InitGeneration"]["call_word_bound"] == [0, 0], "lost the removed call's stack or charge")
    ensure(table["Submit"]["before_optimization"]["call_word_bound"] == [20005, 20005],
           "missing nested costs in original Submit")
    with patch.dict(table["Take"]["before_optimization"], {"call_word_bound": [2864]}), \
            TestCase().assertRaises(ValueError):
        native_stage0_pipeline._routes(table, budgets)


def _undercharged_stack_case() -> None:
    """Preserve all offsets and final values but understate the peak by one aligned cell pair."""
    name = "PrepareAndValidatePacket"
    with patch.dict(native_stage0_pipeline._PACKET, {name: (160, 144, 143, 139)}), \
            TestCase().assertRaises(RuntimeError) as refused:
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    detail = str(refused.exception)
    ensure("packet_effects.v" in detail and "Unable to unify" in detail,
           f"wrong understated reservation refusal: {detail[:700]}")


def _undercharged_save_case() -> None:
    """Retain the full local spill budget but omit one caller save."""
    name = "PrepareAndValidatePacket"
    with patch.dict(native_stage0_pipeline._REGISTERS, {name: (10, 320, 10, 304)}), \
            TestCase().assertRaises(RuntimeError) as refused:
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    detail = str(refused.exception)
    ensure("packet_effects.v" in detail and "Unable to unify" in detail and "304" in detail,
           f"wrong missing caller save refusal: {detail[:700]}")


def _undercharged_transfer_case() -> None:
    """Keep the stack intact but omit a result move in the compact call charge."""
    with patch.dict(native_stage0_pipeline._CALL_WORDS, {"PrepareAndValidatePacket": (77, 76)}), \
            TestCase().assertRaises(RuntimeError) as refused:
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    detail = str(refused.exception)
    ensure("packet_effects.v" in detail and "Unable to unify" in detail,
           f"wrong missing transfer charge refusal: {detail[:700]}")


def _wrong_cleanup_case() -> None:
    """Leave every restore intact but erase the penultimate slot twice."""
    encode = dialect.encode

    def change(op: str, args: list[int], pc: int) -> int:
        if op == "sd" and args == [0, 368, 2]:
            return encode("sd", [0, 352, 2], pc)
        return encode(op, args, pc)

    with patch.object(dialect, "encode", change), TestCase().assertRaises(RuntimeError) as refused:
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    detail = str(refused.exception)
    ensure("packet_effects.v" in detail and "Unable to unify" in detail,
           f"wrong misplaced cleanup refusal: {detail[:700]}")


def _wrong_overflow_case() -> None:
    """Keep the offset and scratch register but lose the capability tag on the last slot."""
    encode = dialect.encode

    def change(op: str, args: list[int], pc: int) -> int:
        return encode("ld" if op == "lc" and args == [5, 1296, 2] else op, args, pc)

    with patch.object(dialect, "encode", change), TestCase().assertRaises(RuntimeError) as refused:
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    detail = str(refused.exception)
    ensure("packet_effects.v" in detail and "Unable to unify" in detail,
           f"wrong overflow reload refusal: {detail[:700]}")


def _wrong_caller_cursor_case() -> None:
    """Point a capability argument at the save area instead of the caller's overflow."""
    encode = dialect.encode

    def change(op: str, args: list[int], pc: int) -> int:
        if op == "lc" and args == [8, 0, 6]:
            return encode(op, [8, 0, 2], pc)
        return encode(op, args, pc)

    with patch.object(dialect, "encode", change), TestCase().assertRaises(RuntimeError) as refused:
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    detail = str(refused.exception)
    ensure("packet_effects.v" in detail and "Unable to unify" in detail,
           f"wrong argument cursor refusal: {detail[:700]}")


def _stale_projection_case() -> None:
    """Both Python projections omit one iteration of the payload copy."""
    project = native_service_replay.project_with_slots

    def missing_tail(ir: dict[str, Any]) -> tuple[bytes, bytes]:
        unit, slots = project(ir)
        ensure(unit.count(b"IRLoop 4096") == 1, "missing service copy loop")
        return unit.replace(b"IRLoop 4096", b"IRLoop 4095"), slots

    with (
        patch.object(native_service_replay, "project_with_slots", missing_tail),
        TestCase().assertRaises(RuntimeError) as refused,
    ):
        native_stage0_opt.qualify_native_stage0_opt(ROOT)
    ensure("slots_effects.v" in str(refused.exception), f"wrong service projection refusal: {refused.exception}")


def cases() -> list[Case]:
    return [
        Case("NativeStage0Opt Rocq proofs (10 theorems, 0 axioms under rocqchk)", _rocq_proofs_case, lane="toolchain"),
        Case("NativeStage0Opt synthetic fixture fires all 8 passes idempotently", _synthetic_passes_and_idempotence_case),
        Case("NativeStage0Opt distinguishes literal zero folds from lost traps", _zero_operands_case),
        Case("Stage-0 checks live sites, frame declarations and loan paths", _ir_validation_and_site_changes),
        Case("NativeStage0Opt unsound-rewrite negative controls", _negative_controls_case),
        Case("NativeStage0Opt projects the generated differential corpus", _differential_projection_case),
        Case("NativeStage0Opt rejects changes beyond recorded probe sites", _probe_sites_case),
        Case("NativeStage0Opt rejects a wrong Python fold through Rocq", _wrong_fold_case, lane="toolchain"),
        Case("NativeStage0Opt rejects a changed capability destination through Rocq",
             _wrong_destination_case, lane="toolchain"),
        Case("NativeStage0Opt rejects a rewrite masked by the initial register", _masked_arithmetic_case,
             lane="toolchain"),
        Case("NativeStage0Opt rejects a hidden reservation in dead code", _dead_reservation_case, lane="toolchain"),
        Case("NativeStage0Opt real clients and CLI subcommands", _clients_and_cli_case, lane="toolchain"),
        Case("NativeStage0Opt binds every specialized call to source", _stale_caller_case, lane="toolchain"),
        Case("NativeStage0Opt rejects invalid spill indices and kinds", _allocation_refusals_case),
        Case("NativeStage0Opt binds all four nested call and register routes", _route_table_case),
        Case("Stage-0 preflights four loans before the relocated LowByte calls", _low_byte_case),
        Case("Stage-0 protects tagged link and cursor slots and charges only simultaneous depth", _control_frame_case),
        Case("Stage-0 relocations follow operands and reject missing or overfull targets", _relocation_case),
        Case("NativeStage0Opt refuses an understated stack peak", _undercharged_stack_case, lane="toolchain"),
        Case("NativeStage0Opt refuses a missing caller save", _undercharged_save_case, lane="toolchain"),
        Case("NativeStage0Opt refuses a missing return move charge", _undercharged_transfer_case, lane="toolchain"),
        Case("NativeStage0Opt refuses a cleanup word targeting the adjacent slot", _wrong_cleanup_case,
             lane="toolchain"),
        Case("NativeStage0Opt refuses a scalar reload in the last capability slot", _wrong_overflow_case,
             lane="toolchain"),
        Case("NativeStage0Opt refuses an overflow argument from the save cursor", _wrong_caller_cursor_case,
             lane="toolchain"),
        Case("NativeStage0Opt refuses matching projection errors on both sides", _stale_projection_case, lane="toolchain"),
    ]
