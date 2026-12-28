# SPDX-License-Identifier: Apache-2.0
"""Connect the [linked caller](../rocq/packet_caller_words.v) to the protected histories."""

from itertools import batched
from pathlib import Path

from toolchain import packet_entry, packet_flow, packet_history, packet_source_core, solver_ledger

GENERATED = "CallerPacket.v"
_UNITS = ("packet_caller_words.v", "packet_caller_projection.v", "packet_caller_switch.v", "packet_frame_entry.v")
_LAWS = (
    "PacketCallerWords.drive_reaches_site", "PacketCallerWords.caller_dispatch",
    "PacketCallerWords.caller_enters", "PacketCallerWords.caller_refused",
    "PacketCallerProjection.before_first_read", "PacketCallerProjection.join_history",
    "PacketCallerProjection.truncation", "PacketCallerProjection.retained_alias",
    "PacketCallerSwitch.suspend", "PacketCallerSwitch.return_from_switch", "PacketCallerSwitch.controls",
    "PacketCallerSwitch.resume_external", "PacketCallerSwitch.external_read",
    "PacketFrameEntry.from_caller",
)


def _words(case: dict[str, object]) -> str:
    census = case.get("guard_data_authority")
    if not isinstance(census, dict) or census.get("spills") != {}:
        raise ValueError("expected a packet guard census without tagged data spills")
    registers = census.get("registers")
    order = ("c2", "c4", "c10", "c11", "c12", "c13")
    if not isinstance(registers, dict) or set(registers) != set(order):
        raise ValueError("unexpected packet guard data register inventory")
    words = [int(registers[reg]["bits"], 16) for reg in order]
    if any(not 0 <= word < 2**64 for word in words):
        raise ValueError("packet guard capability word outside 64-bit range")
    return "[" + "; ".join(f"0x{w:016x}" for w in words) + "]"


def render(
    histories: dict[str, packet_history.Trace], cases: dict[str, dict[str, object]],
) -> tuple[bytes, list[str]]:
    names = [case.name for case in packet_entry.SCENARIOS]
    if set(histories) != {*names, "truncated"} or set(cases) != set(histories):
        raise ValueError("linked caller proof needs every protected history")
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_history packet_publication packet_reentry packet_caller_projection packet_caller_switch.",
        "Require Import packet_frame_entry PacketAuthoredBinding.",
        "Require LinkedPacket ReviewedPacket.",
        "Import ListNotations PacketCallerProjection PacketAuthoredBinding.PacketAuthoredBinding.",
        "Local Open Scope N_scope.",
    ]
    refs = list(_LAWS)

    def bind_registers(case: str, args: str, stores: str) -> None:
        name = case.replace("-", "_")
        words = _words(cases[case])
        lines.extend((
            f"Theorem roots_{name} : census LinkedPacket.image_{name} {args} {words}.",
            "Proof. apply retained_alias; vm_compute; reflexivity. Qed.",
            f"Theorem switch_{name} : PacketCallerSwitch.policy LinkedPacket.image_{name} {args} {stores} {words}.",
            "Proof.",
            f"  eapply PacketCallerSwitch.suspend; [exact roots_{name} |exact (proj1 (proj2 supplied_{name})) | |];",
            "    vm_compute; reflexivity.",
            "Qed.",
        ))
        refs.extend((f"CallerPacket.roots_{name}", f"CallerPacket.switch_{name}"))

    for case in names:
        name = case.replace("-", "_")
        image = f"LinkedPacket.image_{name}"
        args = f"ReviewedPacket.call_{name}"
        stores = f"ReviewedPacket.stores_{name}"
        lines.extend((
            f"Theorem supplied_{name} : ready {image} {args} {stores}.",
            "Proof.",
            f"  eapply before_first_read; [exact LinkedPacket.certified_{name} |vm_compute; reflexivity |].",
            "  vm_compute. reflexivity.",
            "Qed.",
            f"Theorem aliases_{name} : PacketFrameEntry.bound_call {image}",
            f"  LinkedPacket.frames_{name} {packet_flow.FRAME_LIMIT} {args}.",
            "Proof.",
            f"  eapply PacketFrameEntry.from_caller; [exact supplied_{name} |vm_compute; reflexivity",
            f"    |exact LinkedPacket.startup_{name} |exact LinkedPacket.paths_{name}].",
            "Qed.",
            f"Theorem delivered_{name} : delivered extracted_model erased_run {image} ReviewedPacket.trace_{name}.",
            "Proof.",
            f"  exact (join_history _ _ _ _ _ _ supplied_{name} ReviewedPacket.reviewed_{name}",
            f"    ReviewedPacket.reviewed_isolation_{name} ReviewedPacket.reviewed_callbacks_{name}",
            f"    ReviewedPacket.reviewed_footprint_{name}).",
            "Qed.",
        ))
        bind_registers(case, args, stores)
        lines.extend((
            f"Theorem return_{name} : PacketCallerSwitch.caller_delivery erased_run {image} ReviewedPacket.trace_{name}.",
            "Proof.",
            f"  eapply PacketCallerSwitch.return_from_switch; [exact binding_erasure_canonical |exact supplied_{name}",
            f"    |exact ReviewedPacket.reviewed_{name} |exact switch_{name}].",
            "Qed.",
        ))
        refs.extend((f"CallerPacket.supplied_{name}", f"CallerPacket.aliases_{name}",
                     f"CallerPacket.delivered_{name}", f"CallerPacket.return_{name}"))

    # Sail stops the guard before the last permission read. The linked caller
    # still derives the load-only mask, and the [review](packet_history.py#_review)
    # proves refusal for every value of that final projection.
    trace = histories["truncated"]
    if len(trace.arguments) != 23 or trace.events:
        raise ValueError("truncated caller needs exactly the pre-refusal fields and no validator access")
    caps = " ".join(f"(E.mkCapArg {' '.join(map(str, fields))})"
                    for fields in batched([*trace.arguments, 2], 6, strict=True))
    lines.extend((
        f"Definition truncated_args := E.mkEntryArgs {caps}.",
        f"Definition truncated_stores : B.Stores := {packet_history._stores(trace.caller)}.",
        "Theorem supplied_truncated : refused LinkedPacket.image_truncated truncated_args truncated_stores.",
        "Proof.",
        "  eapply truncation; [exact LinkedPacket.certified_truncated |vm_compute; reflexivity |",
        "    vm_compute; repeat split; discriminate |reflexivity |reflexivity |exact (ReviewedPacket.reviewed_truncated 2)].",
        "Qed.",
    ))
    refs.append("CallerPacket.supplied_truncated")
    bind_registers("truncated", "truncated_args", "truncated_stores")
    lines.extend((
        "Import PacketHistory PacketPublication PacketCallerSwitch.",
        "Theorem external_full :",
        "  let initial := example_memory ReviewedPacket.call_full ReviewedPacket.stores_full in",
        "  let raw := Read (C.stack + 256) 71 :: ReviewedPacket.trace_full in",
        "  let mixed := Read C.top 37 :: raw in",
        "  let bank := registers ReviewedPacket.call_full in",
        "  consistent initial mixed /\\ ~ consistent initial (Read C.top 38 :: raw) /\\",
        "  ~ consistent initial (Read (C.stack + 256) 72 :: ReviewedPacket.trace_full) /\\",
        "  recover (remaining bank mixed) = map Some bank /\\",
        "  PacketReentry.returns erased_run ReviewedPacket.call_full ReviewedPacket.stores_full (effects initial mixed).",
        "Proof.",
        "  eapply external_read; [exact binding_erasure_canonical |exact supplied_full",
        "    |exact ReviewedPacket.reviewed_full |exact switch_full |vm_compute; reflexivity |reflexivity |reflexivity].",
        "Qed.",
    ))
    refs.append("CallerPacket.external_full")
    return ("\n".join(lines) + "\n").encode(), refs


def replay_units(
    root: Path, directory: Path, flow_units: list[tuple[str, bytes]], histories: dict[str, packet_history.Trace],
    cases: dict[str, dict[str, object]],
) -> tuple[list[tuple[str, bytes]], list[str]]:
    """Share the exact flow declarations and reviewed inputs in the history audit."""
    generated, refs = render(histories, cases)
    units = [(name, source) for name, source in flow_units
             if name not in packet_source_core.PACKET_PROOF_UNITS]
    for name in (*_UNITS, GENERATED):
        data = generated if name == GENERATED else (root / "tools/rocq" / name).read_bytes()
        source = data.decode()
        solver_ledger.check_kernel_profile(source)
        if solver_ledger.ledger(source):
            raise ValueError(f"unexpected assumptions in caller proof {name}")
        units.append((name, data))
    (directory / GENERATED).write_bytes(generated)
    return units, refs
