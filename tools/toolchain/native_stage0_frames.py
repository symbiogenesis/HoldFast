# SPDX-License-Identifier: Apache-2.0
"""Compare schema 2 call graphs with [projected frames](../rocq/native_stage0_frames.v)."""

from dataclasses import dataclass
from typing import Any

from toolchain import native_stage0_ir, native_stage0_projection
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

# Canonical static_frame_bounds rows from the [independent review](../../docs/extensions/unified-source-contract.md#stage-0-frame-bounds).
_FROZEN = {
    "Examples.CopyService": "09571e13c60d1f7139b27b6688f493c776612cf4ba754b7b711020d90fee1755",
    "HoldFast.FirstSlice": "0de079aba9972f34dd2e382e21a028521be131c7cf7764b310d2ac854a4f722e",
}
_THEOREMS = ("StageFrames.upper", "StageFrames.attained", "StageFrames.sufficient",
             "StageProjection.observations", "StageJSON.malformed", "StageExport.observations",
             "StageAuthority.trace_authority", "StageAuthority.frame_trace", "StageAuthority.replay_history",
             "StageAuthority.checked_execution", "StageAuthority.represented_execution", "StageAuthority.history_controls",
             "StageGuard.exact_run", "StageGuard.controls", "StageEntry.initialized_roots",
             "StageEntry.correspondence", "StageEntry.publication", "StageEntry.entry_controls",
             "StageDepth.finite", "StageDepth.completes", "StageDepth.refusal", "StageDepth.controls",
             "client_histories", "projected_frames")

# Full windows at a nonzero origin, including the bytes beyond the copied prefix.
_PACKET_CASES = r"""
Definition packet_trial expected :=
  StageEntry.sample NativePacket.calls emitted_PrepareAndValidatePacket
    (repeat 170%N 9) [86; 2; expected; 1; 17; 34; 222; 173]%N 0 0.
Theorem client_histories :
  packet_trial 107 false =
    Some ((0, 0%N), 22, map (@Some N) [86; 2; 107; 1; 17; 34; 0; 0; 170; 86; 2; 107; 1; 17; 34; 222; 173]%N) /\
  packet_trial 106 false =
    Some ((1, 4%N), 14, map (@Some N) [0; 0; 0; 0; 0; 0; 0; 0; 170; 86; 2; 106; 1; 17; 34; 222; 173]%N) /\
  packet_trial 107 true = None.
Proof. vm_compute. repeat split. Qed.
"""
_SERVICE_CASES = r"""
Definition service_trial count :=
  StageEntry.sample service_calls service_CopyStagedPrefix [90; 91]%N [100; 21; 22; 23]%N 1 count.
Theorem client_histories :
  service_trial 2 false = Some ((0, 0%N), 4, map (@Some N) [21; 22; 100; 21; 22; 23]%N) /\
  service_trial 3 false = Some ((2, 3%N), 5, map (@Some N) [21; 22; 100; 21; 22; 23]%N) /\
  service_trial 2 true = None.
Proof. vm_compute. repeat split. Qed.
"""


@dataclass(frozen=True)
class Certificate:
    table: dict[str, dict[str, int]]
    roots: tuple[str, ...]
    unit: bytes
    annotated_sha256: str | None = None

    def theorems(self) -> list[str]:
        if self.annotated_sha256 is None:
            return list(_THEOREMS)
        return [*_THEOREMS, "StageErasure.ordered", "StageErasure.projection",
                "StageErasure.execution", "StageErasure.controls", "client_erasure"]

    def report(self) -> dict[str, object]:
        return {"static_frame_bounds": self.table, "projected_functions": list(self.roots),
                "theorems": self.theorems(), "proof_sha256": sha256_bytes(self.unit),
                "annotated_sha256": self.annotated_sha256}


def certificate(ir: dict[str, Any], entries: dict[str, str], env: str, module: str,
                dispatch: tuple[str, ...], *, capacity_parameter: str | None = None,
                source: dict[str, Any] | None = None) -> Certificate:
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
    terms = {name: f"({entry} capacity)" if name == capacity_parameter else entry for name, entry in entries.items()}
    capacity = "capacity" if capacity_parameter is not None else "0"
    raw, loaded = native_stage0_projection.module(ir, "client", terms, capacity)
    checks = [loaded]
    for index, name in enumerate(dispatch):
        names = "packet_names" if ir["module"] == "HoldFast.FirstSlice" else "service_names"
        checks.append(f'  nth_error {names} {index} = Some "{name}"')
        checks.append(f"  fst (fst ({env} {index})) = []")
        checks.append(f"  snd (fst ({env} {index})) = {entries[name]}")
        checks.append(f'  snd ({env} {index}) = result_register "{name}"')
    for name, term in terms.items():
        layout = "; ".join("SlotCap" if kind == "cap" else "SlotInt" for kind in slots[name])
        targets = "; ".join(map(str, sorted(dispatch.index(child) for child in calls[name])))
        peak = table[name]
        checks.append(f"  shape {term} [{layout}] [{targets}]")
        checks.append(f"  StageAuthority.framed {term} = true")
        if name == capacity_parameter:
            for extent in (3, 9):
                checks.append(f"  StageDepth.within {env} ({entries[name]} {extent}) 48 = true")
        else:
            fuel = 48 if ir["module"] == "HoldFast.FirstSlice" else 4256
            checks.append(f"  StageDepth.within {env} {term} {fuel} = true")
        checks.append(f"  bounds {env} {term} {peak['frames']} {peak['slots']} {peak['cap_slots']} {peak['int_slots']}")
    binder = " forall capacity : nat," if capacity_parameter is not None else ""
    header = f"""(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith.
Require Import native_stage0_ir native_stage0_frames native_stage0_projection native_stage0_export.
Require Import native_stage0_authority native_stage0_entry native_stage0_depth {module}.
Import ListNotations NativeStage0IR StageFrames StageProjection.
Local Open Scope string_scope.
Local Open Scope nat_scope.
{_PACKET_CASES if ir["module"] == "HoldFast.FirstSlice" else _SERVICE_CASES}
{raw}
Theorem projected_frames :{binder}
"""
    unit = header + " /\\\n".join(checks) + ".\nProof. vm_compute. repeat split. Qed.\n"
    if source is None:
        return Certificate(table, tuple(entries), unit.encode())
    unit += "Require Import native_stage0_erasure.\n" + native_stage0_projection.erasure(source)
    return Certificate(table, tuple(entries), unit.encode(), json_digest(source["pre_erasure_ir"]))


def attach(units: list[tuple[str, bytes]], frames: Certificate | None) -> tuple[list[str], list[str]]:
    if frames is None:
        return [], []
    existing = {name for name, _ in units}
    imports = ["native_stage0_frames", "native_stage0_projection", "native_stage0_export",
               "native_stage0_authority", "native_stage0_guard", "native_stage0_entry", "native_stage0_depth"]
    if frames.annotated_sha256 is not None:
        imports.append("native_stage0_erasure")
    for module in ("packet_span_layout", "packet_entry_exclusion", "packet_entry_bridge", *imports):
        path = native_stage0_ir.NATIVE_STAGE0_IR_V.with_name(f"{module}.v")
        if path.name not in existing:
            units.append((path.name, path.read_bytes()))
    units.append(("projected_frames.v", frames.unit))
    return [*imports, "projected_frames"], frames.theorems()
