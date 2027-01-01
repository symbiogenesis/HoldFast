# SPDX-License-Identifier: Apache-2.0
"""Validate projected Python rewrites against the [Stage 0 optimizer](../rocq/native_stage0_opt.v)."""

from __future__ import annotations

import copy
import tempfile
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any, cast

from toolchain import (
    native_packet_replay,
    native_service_replay,
    native_slot_replay,
    native_stage0_ir,
    native_stage0_pipeline,
    native_stage0_projection,
)
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Node = dict[str, Any]

CLIENT_THEOREMS = (
    "packet_translation", "view_translation", "slot_translation", "occupancy_translation",
    "checksum_translation", "validator_translation", "packet_execution", "view_execution", "slot_execution",
)
REFERENCE_THEOREMS = (
    *(f"NativePacket.{name}" for name in native_packet_replay.THEOREMS),
    *(f"NativeSlots.{name}" for name in native_slot_replay.THEOREMS),
)
TRACE_THEOREMS = (
    "StageOptTrace.validate", "StageOptTrace.swapped_loads", "StageOptTrace.extra_frame",
    "StageControl.traces", "StageControl.validate", "StageControl.budget",
    "StageControl.fits_after", "StageControl.eliminated",
    "packet_bindings", "packet_effects", "slots_bindings", "slots_effects",
)
_PACKET_EDITS = {
    "ComputePacketChecksum": ("acc ^ pkt[4 + i]", "acc ^ pkt[(2usize + 2usize) + (i + 0usize)]"),
    "PrepareAndValidatePacket": ("let expectedChecksum = pkt[2];", "let expectedChecksum = pkt[1usize + 1usize];"),
}


def _occupancy_probe(expression: str) -> str:
    """Keep the variant's exact postcondition in sync with its unoptimized body."""
    return (f"    ensures result == (if (({expression}) <= 255u32)\n"
            f"        {expression} else 0u32)\n"
            f"{{\n    let raw = {expression};")


_SLOT_EDITS = {
    "RingOccupancy": (_occupancy_probe("(produced.WrappingSub(consumed)) & 0xFFu32"),
                      _occupancy_probe("(produced.WrappingSub(consumed) | 0u32) & (0xF0u32 | 0x0Fu32)")),
    "SlotIndex": ("index & 63u32", "(index | 0u32) & (31u32 | 32u32)"),
}

_BINOPS = {
    "+": "BAdd", "-": "BSub", "*": "BMul", "==": "BEq", "<": "BLt", "<=": "BLe",
    "&": "BAnd", "|": "BOr", "^": "BXor", "<<": "BShiftLeft", ">>": "BShiftRight",
}
_REGS = {"x": 0, "buf": 1}
_HEADER = """(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List NArith.NArith.
Require Import native_stage0_ir native_stage0_opt native_stage0_frames native_stage0_control.
Import NativeStage0IR NativeStage0Opt ListNotations.
Open Scope N_scope.

Definition initial := mkState (fun _ => 99)
  (fun r => if Nat.eqb r 1 then VCap (mkCapVal true 0 2 0 true true) else VInt 7)
  (init_frame_slots []) (fun _ => false).
Definition run (s : IRStmt) :=
  eval_stage0 32 (fun _ => ([], IRNop, 0%nat)) s initial.
Definition agrees (before after : IRStmt) : Prop :=
  match run before with
  | Some r => run after = Some r
  | None => False
  end.

Definition effects before after :=
  forall env, StageControl.equivalent env before env after /\\
    forall charge, StageFrames.peak env charge 32 before = StageFrames.peak env charge 32 after.

Definition observe (s : IRStmt) :=
  match run s with
  | None => None
  | Some r =>
      let t := res_state r in
      let exit := match r with
        | ResOk _ => (0, 0)
        | ResErrExit _ code => (1, code)
        | ResTrap _ code => (2, code)
        end in
      Some (exit, st_regs t 0, st_mem t 0, st_loans t 0)
  end.
"""


def _expr(node: Node) -> str:
    match node["op"]:
        case "var":
            return f"(EVar {_REGS[node['name']]})"
        case "const_nat":
            return f"(EConst {int(node['literal'])})"
        case "const_bool":
            bit = {False: 0, True: 1, "false": 0, "true": 1}[node["literal"]]
            return f"(EConst {bit})"
        case "scalar_binary":
            op = node["operator"]
            left, right = _expr(node["left"]), _expr(node["right"])
            if op == "!=":
                return f"(EUn UNot (EBin BEq {left} {right}))"
            if op in (">", ">="):
                op, left, right = {">": "<", ">=": "<="}[op], right, left
            return f"(EBin {_BINOPS[op]} {left} {right})"
        case _:
            raise ValueError(f"unsupported differential expression {node['op']}")


def _stmt(node: Node) -> str:
    match node["op"]:
        case "frame" if not node["spill_slots"]:
            return f"(IRFrame [] {_stmt(node['body'])})"
        case "seq":
            tail = "IRNop"
            for child in reversed(node["stmts"]):
                tail = f"(IRSeq {_stmt(child)} {tail})"
            return tail
        case "nop":
            return "IRNop"
        case "proof_ghost":
            return "(IRProofGhostStmt (GhostAssert 0))"
        case "val_assign":
            return f"(IRValAssign {_REGS[node['dst']]} {_expr(node['expr'])})"
        case "branch":
            return f"(IRBranch {_expr(node['cond'])} {_stmt(node['then'])} {_stmt(node['else'])})"
        case "loop_bounded":
            return f"(IRLoop {int(node['bound'])} {_expr(node['cond'])} {_stmt(node['body'])})"
        case "mem_write" if node["cap"]["op"] == "var":
            return f"(IRWrite {_REGS[node['cap']['name']]} {_expr(node['index'])} {_expr(node['value'])})"
        case "cap_attenuate" if node["cap"]["op"] == "var":
            read, write = str(node["keep_read"]).lower(), str(node["keep_write"]).lower()
            dst = _REGS[node.get("dst", "buf")]
            return f"(IRCap {dst} {_REGS[node['cap']['name']]} (CapAttenuate {read} {write}))"
        case "cap_move" if node["src"]["op"] == "var":
            dst = _REGS[node.get("dst", "buf")]
            return f"(IRCap {dst} {_REGS[node['src']['name']]} CapMove)"
        case "loan_acquire":
            return f"(IRLoanAcquire {int(node['loan'])})"
        case "loan_restore":
            return f"(IRLoanRestore {int(node['loan'])})"
        case "fail_exit" if node["value"]["op"] == "const_nat":
            return f"(IRFailExit {int(node['value']['literal'])})"
        case _:
            raise ValueError(f"unsupported differential statement {node['op']}")


def _node(op: str, family: str = "value", **fields: object) -> Node:
    return {"op": op, "rule_family": family, "span": [0, 1], **fields}


def _value(arg: int | str) -> Node:
    if isinstance(arg, int):
        return _node("const_nat", literal=str(arg))
    return _node("var", name=arg)


def _binary(op: str, left: int | str, right: int | str) -> Node:
    return _node("scalar_binary", operator=op, left=_value(left), right=_value(right))


def _write(index: int) -> Node:
    return _node("mem_write", "write", cap=_value("buf"), index=_binary("+", 0, index),
                 value=_binary("*", 2, 3))


def _cases() -> Iterator[list[Node]]:
    pairs = ((7, 0), (0, 7), (2, 3), (7, 7), ("x", 1), ("buf", 0), (0, "buf"))
    for op in (*_BINOPS, "!=", ">", ">="):
        for left, right in pairs:
            yield [_node("val_assign", dst="x", expr=_binary(op, left, right))]
    for op in ("*", "&"):
        for arg in (2, "buf"):
            expr = _node("scalar_binary", operator=op, left=_binary("+", arg, 5), right=_value(0))
            yield [_node("val_assign", dst="x", expr=expr)]
    for index in (0, 1, 2):
        for writable in (True, False):
            yield [
                _node("cap_attenuate", "capability", cap=_value("buf"), keep_read=True, keep_write=writable,
                      **({"dst": "x"} if writable and index == 1 else {})),
                _write(index),
            ]
    for flag in (0, 1):
        yield [
            _node("proof_ghost", "sequence", ghost_kind="assert"),
            _node("loan_acquire", "capability", loan=0),
            _node("loop_bounded", "loop", bound=0, bounded=True, cond=_value("buf"), body=_write(1)),
            _node("branch", "branch", cond=_binary("==", flag, 1), loans_balanced=True,
                  all_exits_restore_loans=True, then=_write(0), **{"else": _write(1)}),
            _node("loan_restore", "capability", loan=0),
            _node("fail_exit", "branch", value=_value(17), loans_restored=True),
            _write(2),
        ]


def _program(stmts: list[Node]) -> Node:
    body = _node("seq", "sequence", stmts=stmts)
    frame = _node("frame", "frame", spill_slots=[], dynamic_allocation=False, body=body)
    for i, site in enumerate(native_stage0_ir._collect_ir_nodes(frame)):
        site["site_id"] = f"Replay.Run#{i}"
    return {"schema": 2, "module": "Replay", "functions": [{"name": "Run", "frame": frame}]}


def _mutants() -> dict[str, tuple[Node, Node]]:
    acquire = _node("loan_acquire", "capability", loan=0)
    restore = _node("loan_restore", "capability", loan=0)
    return {
        "wrong_value": (_node("val_assign", dst="x", expr=_binary("+", 2, 3)),
                        _node("val_assign", dst="x", expr=_value(6))),
        "lost_trap": (_node("val_assign", dst="x", expr=_binary("*", "buf", 0)),
                      _node("val_assign", dst="x", expr=_value(0))),
        "moved_store": (_write(0), _write(1)),
        "lost_restore": (_node("seq", "sequence", stmts=[acquire, restore]), acquire),
    }


def generate(optimize: Callable[[Node], Node]) -> tuple[bytes, list[str], dict[str, object]]:
    """Project the optimizer's actual output and input independently into Rocq terms."""
    lines = [_HEADER]
    refs = []
    changed = 0
    for i, stmts in enumerate(_cases()):
        program = _program(stmts)
        before = _stmt(program["functions"][0]["frame"])
        function, = optimize(program)["optimized_ir"]["functions"]
        after = _stmt(function["frame"])
        name = f"rewrite_{i}"
        refs.append(name)
        lines.extend((
            f"Example {name} : agrees {before} {after} /\\ checked_translation {before} {after}",
            f"  /\\ effects {before} {after}.",
            "Proof. split. - vm_compute. reflexivity. - split.",
            "  + apply validate_statement; reflexivity.",
            "  + intro env. split; [apply StageControl.validate|intro charge]; reflexivity. Qed.",
        ))
        changed += before != after
    count = len(refs)
    controls = _mutants()
    for name, (original, mutant) in controls.items():
        refs.append(name)
        lines.extend((f"Example {name} : observe {_stmt(original)} <> observe {_stmt(mutant)}.",
                      "Proof. vm_compute. discriminate. Qed."))
    source = ("\n".join(lines) + "\n").encode()
    return source, refs, {
        "generated_cases": count, "changed_cases": changed, "controls": list(controls),
        "projection_sha256": sha256_bytes(source),
    }


def _probe(root: Path, path: Path, edits: dict[str, tuple[str, str]]) -> Node:
    """Lower a source variant using the ordinary parser, elaborator and proof-erasure check."""
    source = (root / path).read_bytes()
    for original, replacement in edits.values():
        if source.count(original.encode()) != 1:
            raise ValueError(f"stale Stage 0 optimizer probe in {path}: {original}")
        source = source.replace(original.encode(), replacement.encode())
    with tempfile.TemporaryDirectory() as tmp:
        variant = Path(tmp) / path.name
        variant.write_bytes(source)
        lowered = native_stage0_ir.lower_source_to_stage0_ir(root, variant, schema=2)
    # Keep the temporary directory out of the replay identity.
    return {**cast("Node", lowered["erased_ir"]), "source_path": f"optimizer-probe/{path.name}"}


def _sites(before: Node, after: Node, edits: dict[str, tuple[str, str]]) -> list[Node]:
    """Rebuild the module from just the reported rewrites, including every retained site."""
    rows: list[Node] = []
    changed = set()
    rebuilt = copy.deepcopy(before)
    for left, right in zip(rebuilt["functions"], after["functions"], strict=True):
        if canonical_bytes(left) == canonical_bytes(right):
            continue
        name = left["name"]
        if name != right["name"] or name not in edits or name in changed:
            raise ValueError(f"unexpected optimizer probe function change in {name}")
        changed.add(name)
        outputs = {n["site_id"]: n for n in native_stage0_ir._collect_ir_nodes(right["frame"])}
        for node in cast("list[Node]", native_stage0_ir._collect_ir_nodes(left["frame"])):
            if node["op"] != "scalar_binary":
                continue
            output = outputs.get(node["site_id"])
            if output is None:
                output = node["left"]
                if (node["operator"] not in ("+", "^", "|") or node["right"]["op"] != "const_nat"
                        or int(node["right"]["literal"], 0) != 0):
                    raise ValueError(f"unexpected dropped operator at {node['site_id']}")
                decision = "algebraic_identity"
            elif output["op"] == "const_nat":
                if node["left"]["op"] != "const_nat" or node["right"]["op"] != "const_nat":
                    raise ValueError(f"unexpected nonliteral fold at {node['site_id']}")
                output = {key: node[key] for key in ("site_id", "span", "rule_family")} | {
                    "op": "const_nat", "literal": output["literal"],
                }
                decision = "const_fold"
            else:
                decision = "retained"
            rows.append({
                "function": name, "site_id": node["site_id"], "span": node["span"],
                "operator": node["operator"], "decision": decision, "output_site_id": output["site_id"],
            })
            if decision != "retained":
                node.clear()
                node.update(output)
    if changed != edits.keys():
        raise ValueError(f"missing optimizer probe rewrites: {edits.keys() - changed}")
    if canonical_bytes(rebuilt) != canonical_bytes(after):
        raise ValueError("optimizer changed the probe outside the recorded scalar rewrites")
    return rows


def _trace_proof(
    label: str, before: Node, after: Node, source: Node, neighbor: Node | None, authored: bytes,
) -> tuple[bytes, list[str], Node]:
    """Bind both sides and the frozen export, then compare observations under the actual call maps."""
    packet = label == "packet"
    old, new = f"{label}_probe", "emitted_packet" if packet else "emitted_service"
    env = ("NativeOptClients.packet_calls", "NativePacket.calls") if packet else (
        f"{old}.service_calls", f"{new}.service_calls",
    )
    functions = list(native_packet_replay._SIGNATURES) if packet else [*native_service_replay._FUNCTIONS, "ViewValid"]
    dispatch = ("ComputePacketChecksum", "CopyPacketToDst") if packet else native_service_replay._FUNCTIONS
    names = "packet_names" if packet else "service_names"
    binder = " forall capacity : nat," if packet else ""
    lines = [
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        # REUSE-IgnoreEnd
        "From Stdlib Require Import Strings.String Lists.List NArith.NArith.",
        "Require Import native_stage0_ir native_stage0_projection native_stage0_export native_stage0_opt_trace.",
        "Require Import native_packet native_stage0_opt_clients.",
        f"Require {old} {new}." if packet else f"Require {old} {new} emitted_slots.",
        "Import ListNotations NativeStage0IR StageProjection.",
        "Local Open Scope string_scope.",
        "Local Open Scope nat_scope.",
    ]

    def projected(unit: str, name: str) -> str:
        prefix = "service" if name in native_service_replay._SERVICE else "emitted"
        term = f"{unit}.{prefix}_{name}"
        return f"({term} capacity)" if name == "PrepareSliceHeader" else term

    bindings = []
    for role, ir, unit in (("input", before, old), ("output", after, new), ("frozen", source["erased_ir"], new)):
        entries = {name: projected(unit, name) for name in functions}
        raw, loaded = native_stage0_projection.module(ir, role, entries, "capacity" if packet else "0")
        lines.append(raw)
        bindings.append(loaded)
        if not packet and role == "output":
            bindings.extend(
                f"  {projected(unit, name)} = {projected('emitted_slots', name)}"
                for name in functions if name not in native_service_replay._SERVICE
            )
    frozen_proof = f"{label}_bindings"
    for _ in bindings[:-1]:
        frozen_proof = f"(proj2 {frozen_proof})"
    frozen_proof = f"(proj1 {frozen_proof})"
    for index, name in enumerate(dispatch):
        bindings.append(f'  nth_error {names} {index} = Some "{name}"')
        for calls, unit in zip(env, (old, new), strict=True):
            bindings.append(f'  {calls} {index} = ([], {projected(unit, name)}, result_register "{name}")')
    effects = [
        f"  StageOptTrace.equivalent {env[0]} {env[1]} {projected(old, fn)} {projected(new, fn)}"
        for fn in functions
    ]
    linked = f"forall id, StageOptTrace.calls {env[0]} id = StageOptTrace.calls {env[1]} id"
    lines.extend((
        f"Theorem {label}_bindings :{binder}",
        " /\\\n".join(bindings) + ".",
        "Proof. vm_compute. repeat split. Qed.",
        f"Theorem {label}_effects :{binder}",
        " /\\\n".join(effects) + f" /\\\n  ({linked}).",
        "Proof.",
        "  intros.",
        f"  assert (dispatch : {linked}).",
        f"  {{ intro id. do {len(dispatch)} (destruct id as [|id]; [reflexivity|]). reflexivity. }}",
        "  repeat (split; [apply StageOptTrace.validate; [exact dispatch|reflexivity]|]). exact dispatch.",
        "Qed.",
    ))
    proof, pipeline = native_stage0_pipeline.proof(
        source, env[1], {name: projected(new, name) for name in functions}, neighbor, frozen_proof, authored,
    )
    lines.extend(proof)
    lines.append("Require Import native_stage0_representation.")
    for capacity in ((3, 9) if packet else (0,)):
        bound = frozen_proof.replace("packet_bindings", f"(packet_bindings {capacity})")
        lines.extend((
            f"Theorem represented_{capacity} name code :",
            f"  find (fun row => String.eqb (fst row) name) inputs_{capacity} = Some (name,code) ->",
            f"  StageRepresentation.represented annotated_json {native_stage0_projection.identity(source['erased_ir'])}",
            f"    {capacity} inputs_{capacity} {env[1]} {pipeline['depth']} name code.",
            "Proof.",
            "  intro found. eapply StageRepresentation.coverage; [exact client_erasure| | | | |exact found].",
            f"  - exact {bound}.",
            f"  - apply StageDelivery.accepted. rewrite budgets_{capacity}. repeat constructor; discriminate.",
            f"  - rewrite routes_{capacity}. repeat constructor; discriminate.",
            f"  - rewrite routes_{capacity}. vm_compute. reflexivity.",
            "Qed.",
        ))
    return ("\n".join(lines) + "\n").encode(), functions, pipeline


def project_client(
    root: Path,
    path: Path,
    optimize: Callable[[Node], Node],
) -> tuple[Node, list[tuple[str, bytes]], Node]:
    """Bind the two projected sides to the variant and the frozen client's actual optimized IR."""
    if path.name == "first_slice.hf":
        label, edits, project = "packet", _PACKET_EDITS, native_packet_replay.project
    elif path.name == "copy_service.hf":
        label, edits, project = "slots", _SLOT_EDITS, native_service_replay.project
    else:
        raise ValueError(f"unknown optimizer client: {path}")
    lowered = native_stage0_ir.lower_source_to_stage0_ir(root, path, schema=2)
    report = optimize(cast("Node", lowered["pre_erasure_ir"]))
    if canonical_bytes(report["optimized_ir"]) != canonical_bytes(lowered["erased_ir"]):
        raise ValueError(f"frozen {label} output differs from independent proof erasure")
    before = _probe(root, path, edits)
    source = project(before)
    probe = optimize(before)
    after = probe["optimized_ir"]
    if label == "slots":
        target, slot_unit = native_service_replay.project_with_slots(after)
        outputs = [("emitted_slots.v", slot_unit), ("emitted_service.v", target)]
    else:
        target = project(after)
        outputs = [("emitted_packet.v", target)]
    if source == target or target != project(report["optimized_ir"]):
        raise ValueError(f"{label} probe must reduce to the frozen client projection")
    sites = _sites(before, after, edits)
    counts = probe["rewrites_by_pass"]
    if any(sum(row["decision"] == key for row in sites) != count for key, count in counts.items()):
        raise ValueError(f"{label} probe rewrite counts disagree with sites")
    neighbor = _probe(root, path, {"SlotIndex": ("index & 63u32", "index & 127u32")}) if label == "slots" else None
    proof, functions, pipeline = _trace_proof(label, before, after, lowered, neighbor, (root / path).read_bytes())
    units = [(f"{label}_probe.v", source), *outputs, (f"{label}_effects.v", proof)]
    return report, units, {
        "effect_proof_sha256": sha256_bytes(proof), "projected_functions": functions, "pipeline": pipeline,
        "source_sha256": before["source_sha256"],
        "input_ir_sha256": probe["input_ir_sha256"], "optimized_ir_sha256": probe["optimized_ir_sha256"],
        "before_projection_sha256": sha256_bytes(source), "after_projection_sha256": sha256_bytes(target),
        "rewrites_by_pass": probe["rewrites_by_pass"], "sites": sites,
    }
