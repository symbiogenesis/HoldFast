# SPDX-License-Identifier: Apache-2.0
"""Compare schema 2 call graphs with [projected frames](../rocq/native_stage0_frames.v)."""

from dataclasses import dataclass
from typing import Any

from toolchain import native_stage0_ir
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

# Canonical static_frame_bounds rows from the [independent review](../../docs/extensions/unified-source-contract.md#stage-0-frame-bounds).
_FROZEN = {
    "Examples.CopyService": "09571e13c60d1f7139b27b6688f493c776612cf4ba754b7b711020d90fee1755",
    "HoldFast.FirstSlice": "0de079aba9972f34dd2e382e21a028521be131c7cf7764b310d2ac854a4f722e",
}
_THEOREMS = ("StageFrames.upper", "StageFrames.attained", "StageFrames.sufficient", "projected_frames")


@dataclass(frozen=True)
class Certificate:
    table: dict[str, dict[str, int]]
    roots: tuple[str, ...]
    unit: bytes

    def report(self) -> dict[str, object]:
        return {"static_frame_bounds": self.table, "projected_functions": list(self.roots),
                "theorems": list(_THEOREMS), "proof_sha256": sha256_bytes(self.unit)}


def certificate(ir: dict[str, Any], entries: dict[str, str], env: str, module: str,
                dispatch: tuple[str, ...], *, capacity_parameter: str | None = None) -> Certificate:
    slots: dict[str, list[str]] = {}
    calls: dict[str, list[str]] = {}
    for function in ir["functions"]:
        name, frame = function["name"], function["frame"]
        if name in slots or frame["dynamic_allocation"] is not False:
            raise ValueError(f"Stage 0 duplicate or dynamic frame for {name}")
        slots[name] = [row["slot_kind"] for row in frame["spill_slots"]]
        calls[name] = [str(op["callee"]) for op in native_stage0_ir._collect_ir_nodes(frame)
                       if op["op"] == "call_static"]
    table: dict[str, dict[str, int]] = {}
    while len(table) != len(slots):
        previous = len(table)
        for name, kinds in slots.items():
            if name in table or any(child not in table for child in calls[name]):
                continue
            local = {"frames": 1, "slots": len(kinds), "cap_slots": kinds.count("cap"), "int_slots": kinds.count("int")}
            table[name] = {key: value + max((table[c][key] for c in calls[name]), default=0)
                           for key, value in local.items()}
        if len(table) == previous:
            raise ValueError("Stage 0 recursive or unresolved frame dependency")
    if json_digest(table) != _FROZEN[ir["module"]]:
        raise ValueError("Stage 0 frame bounds differ from the independent review")

    if entries.keys() != table.keys():
        raise ValueError("Stage 0 projection must cover every reviewed function")
    if capacity_parameter is not None and capacity_parameter not in entries:
        raise ValueError("Stage 0 capacity parameter has no projected function")

    # Keep each projection linked to the actual call destination and its frame.
    checks = []
    for index, name in enumerate(dispatch):
        checks.append(f"  fst (fst ({env} {index})) = []")
        checks.append(f"  snd (fst ({env} {index})) = {entries[name]}")
    for name, entry in entries.items():
        term = f"({entry} capacity)" if name == capacity_parameter else entry
        layout = "; ".join("SlotCap" if kind == "cap" else "SlotInt" for kind in slots[name])
        targets = "; ".join(map(str, sorted(dispatch.index(child) for child in calls[name])))
        peak = table[name]
        checks.append(f"  shape {term} [{layout}] [{targets}]")
        checks.append(f"  bounds {env} {term} {peak['frames']} {peak['slots']} {peak['cap_slots']} {peak['int_slots']}")
    binder = " forall capacity : nat," if capacity_parameter is not None else ""
    header = f"""(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List.
Require Import native_stage0_ir native_stage0_frames {module}.
Import ListNotations NativeStage0IR StageFrames.
Local Open Scope nat_scope.
Theorem projected_frames :{binder}
"""
    unit = header + " /\\\n".join(checks) + ".\nProof. vm_compute. repeat split. Qed.\n"
    return Certificate(table, tuple(entries), unit.encode())


def attach(units: list[tuple[str, bytes]], frames: Certificate | None) -> tuple[list[str], list[str]]:
    if frames is None:
        return [], []
    source = native_stage0_ir.NATIVE_STAGE0_IR_V.with_name("native_stage0_frames.v")
    units.extend([(source.name, source.read_bytes()), ("projected_frames.v", frames.unit)])
    return ["native_stage0_frames", "projected_frames"], list(_THEOREMS)
