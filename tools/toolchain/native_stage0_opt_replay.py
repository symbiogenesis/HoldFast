# SPDX-License-Identifier: Apache-2.0
"""Generate paired [Stage 0 evaluator](../rocq/native_stage0_ir.v) runs for the Python optimizer."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from typing import Any

from toolchain import native_stage0_ir
from toolchain.hashing import sha256_bytes

type Node = dict[str, Any]

_BINOPS = {
    "+": "BAdd", "-": "BSub", "*": "BMul", "==": "BEq", "<": "BLt", "<=": "BLe",
    "&": "BAnd", "|": "BOr", "^": "BXor", "<<": "BShiftLeft", ">>": "BShiftRight",
}
_REGS = {"x": 0, "buf": 1}
_HEADER = """(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List NArith.NArith.
Require Import native_stage0_ir.
Import NativeStage0IR ListNotations.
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
            bit = {"false": 0, "true": 1}[node["literal"]]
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
        lines.extend((f"Example {name} : agrees {before} {after}.", "Proof. vm_compute. reflexivity. Qed."))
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
