# SPDX-License-Identifier: Apache-2.0
"""Replay the [interrupted register bank](../rocq/packet_registers.v)."""

import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case
from toolchain import dialect, packet_flow, packet_history, rocq_cache


def _blocks() -> bytes:
    statements = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_steps packet_registers packet_scrub packet_interruption.",
        "Require Import packet_caller_switch packet_caller_projection.",
        "Require Import packet_sentry_switch.",
        "Import ListNotations PacketSteps PacketRegisters.",
        "Local Open Scope N_scope.",
    ]
    registers = range(1, 31)
    clear = [dialect.encode("lui", [r, 0], 0) for r in (31, *registers)]
    for tagged, store, load in (("true", "sc", "lc"), ("false", "sd", "ld")):
        stores = [dialect.encode(store, [r, 8 * r, 31], 0) for r in registers]
        loads = [dialect.encode(load, [r, 8 * r, 31], 0) for r in registers]
        save = packet_flow._vector(tuple(stores + clear))
        statements.extend((
            f"Example words_{tagged} : save_code (fun _ => {tagged}) = {save} /\\",
            f"  load_code (fun _ => {tagged}) = {packet_flow._vector(tuple(loads))}.",
            "Proof. vm_compute. split; reflexivity. Qed.",
        ))
    scrub = [dialect.encode("sd", [0, 8 * r, 31], 0) for r in range(32)]
    statements.extend((
        f"Example erase_words : PacketScrub.code = {packet_flow._vector(tuple(scrub))}.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Definition prior := machine F.base (fun _ => C.Scalar 0)",
        "  [(C.stack+255, Some 42); (C.stack+256, Some 7)] (fun _ => window) [] false.",
        "Definition after sweep q := match run sweep (F.base + F.extent sweep) 32 (armed prior) with",
        "  | Some (_, t) => Some (B.last_write (memory t) q, tags t (q / 8)) | None => None end.",
        "Example endpoints : after PacketScrub.code C.stack = Some (Some 0, C.Unknown) /\\",
        "  after PacketScrub.code (C.stack+255) = Some (Some 0, C.Unknown) /\\",
        "  after PacketScrub.code (C.stack+256) = Some (Some 7, window) /\\",
        "  after (tl PacketScrub.code) C.stack = Some (None, window) /\\",
        "  after (firstn 31 PacketScrub.code) (C.stack+255) = Some (Some 42, window).",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition rejects window_base := let args := C.E.valid_entry_args window_base in",
        "  negb (PacketCallerSwitch.reserved_slots args (PacketCallerProjection.registers args)).",
        "Example window_limit : rejects (C.stack + 256) = false /\\ rejects (C.stack + 255) = true.",
        "Proof. vm_compute. split; reflexivity. Qed.",
        "Definition tested_slot base := let code := PacketScrub.code in",
        "  let stores := B.fixture_stores base 128 3 in",
        "  let source := machine F.base (bank prior) stores (tags prior) [] false in",
        "  match run code (F.base + F.extent code) 32 (armed source) with",
        "  | Some (_, t) => Some (PacketSentrySwitch.in_stack base, B.decode_descriptor stores base false,",
        "                        B.decode_descriptor (memory t) base false)",
        "  | None => None end.",
        "Example descriptor_location :",
        "  tested_slot (C.stack+256) = Some (true, Some B.control_short_pkt, Some B.control_short_pkt) /\\",
        "  tested_slot (C.stack+248) = Some (false, Some B.control_short_pkt, None) /\\",
        "  PacketSentrySwitch.in_stack (C.top-40) = true /\\",
        "  PacketSentrySwitch.in_stack (C.top-39) = false.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition paused := machine F.base (fun _ => C.Scalar 0) []",
        "  (fun r => if r =? slot_index 30 then window else C.Unknown) [] false.",
        "Definition hidden x := let open_cap := C.E.mkCapArg 1 0 x x 1 2 in",
        "  PacketInterruption.R.permit PacketCallerSwitch.stack (PacketInterruption.capture paused",
        "    (PacketInterruption.R.snapshot [] [[open_cap]] [])).",
        "Example dormant : hidden (C.stack - 1) = true /\\ hidden (C.stack + 247) = false.",
        "Proof. vm_compute. split; reflexivity. Qed.",
        f"Example lost : reload [spill 1 true; clear 1; {dialect.encode('sb', [0, 8, 31], 0)};",
        "  fill 1 true] = None.",
        "Proof. vm_compute. reflexivity. Qed.",
        f"Example granular : reload [spill 1 true; clear 1; {dialect.encode('sb', [0, 15, 31], 0)};",
        "  fill 1 true] = None /\\",
        f"  reload [spill 1 true; clear 1; {dialect.encode('sb', [0, 16, 31], 0)};",
        "  fill 1 true] = Some (C.Link F.base).",
        "Proof. vm_compute. split; reflexivity. Qed.",
    ))
    return ("\n".join(statements) + "\n").encode()


def _kernel() -> None:
    units = packet_history._proof_units(TOOLS.parent, b"", b"")[:-2]
    known = {name for name, _ in units}
    units.extend((name, data) for name, data in packet_flow._units(TOOLS.parent, b"")[:-1] if name not in known)
    units.extend((name, (TOOLS / "rocq" / name).read_bytes()) for name in (
        "packet_caller_words.v", "packet_caller_projection.v", "packet_caller_switch.v",
        "packet_steps.v", "packet_execution.v", "packet_residue.v", "packet_scratch.v",
        "packet_registers.v", "packet_scrub.v", "packet_interruption.v",
        "packet_guard_execution.v", "packet_sentry.v", "packet_sentry_switch.v",
    ))
    units.append(("RegisterControls.v", _blocks()))
    with tempfile.TemporaryDirectory(prefix="packet-registers-") as work:
        rocq_cache.materialize_units(Path(work), units)


def cases() -> list[Case]:
    return [
        Case("restore interrupted scalar and tagged registers across a callback", _kernel, lane="toolchain"),
    ]
