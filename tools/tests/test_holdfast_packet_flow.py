# SPDX-License-Identifier: Apache-2.0
"""Controls for the [linked packet guard](../rocq/packet_guard_words.v)."""

import tempfile
from dataclasses import replace
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packet_history import _LABELS, _history
from tests.test_holdfast_packet_protected import FRAME, RAW, _retired
from toolchain import (
    asm,
    dialect,
    packet_entry_audit,
    packet_flow,
    packet_history,
    packet_protected,
    rocq_cache,
)


def _assembly() -> str:
    # Independent call tree including a loop and the most expensive nested call.
    procedures = (
        ("holdfast_span_read", 16, "lbu x10, 0(c10)"),
        ("holdfast_span_write", 16, ""),
        ("holdfast_span_fill", 16, "again:\n    bnez t0, again"),
        ("holdfast_span_slice", 16, ""),
        ("holdfast_span_invalidate", 16, ""),
        ("holdfast_span_disjoint", 16, ""),
        ("holdfast_span_copy_prefix", 16, """copy_loop:
    beqz x5, copy_done
    sb x10, 0(c12)
    cmove c12, c12
    addi x5, x5, -1
    j copy_loop
copy_done:"""),
        ("CopyPacketToDst", 128, """sc c11, 24(c2)
    cincoffsetimm c12, c2, 40
    addi x5, x0, 8
    cincoffset c12, c12, x5
    call holdfast_span_copy_prefix
    lc c11, 24(c2)
    cincoffset c13, c11, x7
    lbu x9, 0(c13)"""),
        ("ComputePacketChecksum", 64, "call holdfast_span_read\n    sc c11, 32(c2)"),
        ("PrepareAndValidatePacket", 80, "call ComputePacketChecksum\n    call CopyPacketToDst"),
        (packet_protected.RAW, 16, "call PrepareAndValidatePacket"),
    )
    return ".text\n" + "".join(f"""
{name}:
    cmove c30, c2
    cincoffsetimm c2, c2, -{size}
    sc c30, 0(c2)
    sc c1, 8(c2)
    {calls}
    lc c1, 8(c2)
    lc c2, 0(c2)
    ret
""" for name, size, calls in procedures)


def _images() -> dict[str, packet_flow.Projection]:
    return {
        case: packet_flow.project(packet_protected._history_image(case, _assembly())[1])
        for case in packet_protected.ALL_CASES
    }


def _inventory() -> None:
    images = _images()
    del images["truncated"]
    with raises(ValueError, msg="omitted descriptor refusal"):
        packet_flow.render(images)
    stream = f".globl {packet_protected.GUARD}\n" + packet_protected.assembly("full") + _assembly()
    alias = stream.replace("holdfast_span_read:", ".globl extra\nextra:\nholdfast_span_read:")
    linked, _ = packet_entry_audit.assemble_protected_bytes(alias, "alias")
    with raises(ValueError, msg="accepted exported helper alias") as failure:
        packet_flow.project(linked)
    ensure("export set" in str(failure.exception), str(failure.exception))
    repeated = alias.replace(".globl extra\nextra:", "other:")
    linked, _ = packet_entry_audit.assemble_protected_bytes(repeated, "duplicates")
    with raises(ValueError, msg="accepted duplicate symbol") as failure:
        packet_flow.project(linked.replace(b"\x00other\x00", b"\x00main\x00\x00"))
    ensure("duplicate" in str(failure.exception), str(failure.exception))


def _mutate(p: packet_flow.Projection, pc: int, mnemonic: str, operands: list[int]) -> packet_flow.Projection:
    index = (pc - asm.TEXT_BASE) // 4
    word = dialect.encode(mnemonic, operands, pc)
    ensure(word != p.words[index], "mutation missed its target")
    ensure(any(dialect.matches_encoding(row, word) for row in packet_entry_audit.SCALAR_COMPILER_ROWS),
           "the scalar profile must accept each changed word")
    return replace(p, words=(*p.words[:index], word, *p.words[index + 1:]))


def _peak() -> None:
    def measure(delta: int) -> object:
        records = _history("full")
        start = records.index(_retired(RAW)) + 1
        records[start:start] = [
            _retired(RAW + 8, dialect.encode("cincoffsetimm", [2, 2, -delta], RAW + 8)), f"X 2 1 {FRAME - delta:016X}",
            _retired(RAW + 12, dialect.encode("cincoffsetimm", [2, 2, delta], RAW + 12)), f"X 2 1 {FRAME:016X}",
        ]
        return packet_protected.observe("full", records, _LABELS, history=packet_history.Trace())[
            "observed_peak_frame_bytes"
        ]

    ensure(measure(240) == 560, "lost the deepest stack cursor after restoration")
    with raises(ValueError, msg="oversized transient frame") as failure:
        measure(256)
    ensure("frame bound" in str(failure.exception), str(failure.exception))


def _kernel() -> None:
    images = _images()
    images["full"] = _sample(images["full"])
    with tempfile.TemporaryDirectory(prefix="holdfast-flow-") as work:
        directory = Path(work)
        proof = packet_flow.replay(TOOLS.parent, directory, images)
        ensure(proof["axioms"] == [] and proof["frame_bound_bytes"] == 560, "guard or frame audit drift")
        text, refs = packet_flow.render(images)
        ensure(len(refs) == 78 and {"LinkedPacket.grants_full", "LinkedPacket.origins_full"} <= set(refs)
               and all(f"LinkedPacket.paths_{name.replace('-', '_')}" in refs for name in images)
               and (directory / packet_flow.GENERATED).read_bytes() == text,
               "missing or stale linked statements")


def _sample(p: packet_flow.Projection, depth: int = 192) -> packet_flow.Projection:
    # Project one indirect read nested under the validator and checksum.
    # Other register effects are checked by the independent instruction replay.
    start = asm.TEXT_BASE
    top = start + 0xC100
    checksum, validator = p.procedures[8][0], p.procedures[9][0]
    to_main = next(start + index * 4 for index, word in enumerate(p.words) if word & 0xFFF == 0xEF)

    def retirement(pc: int) -> str:
        return _retired(pc, p.words[(pc - start) // 4])

    cursor = top - (320 + 16 + 80 + 64 + 16)
    records = [
        retirement(to_main), retirement(p.resume - 4), retirement(p.raw), retirement(p.raw + 16),
        retirement(validator + 16), retirement(checksum + 16), retirement(p.body + 4), f"X 2 1 {cursor:016X}",
        retirement(p.body + 16), f"R {top - depth:016X} 1 0 00",
        retirement(p.procedures[1][0] - 4), retirement(validator - 4), retirement(p.raw - 4),
        retirement(p.raw + 28), retirement(p.guard - 4),
    ]
    return packet_flow.with_grants(p, records, top)


def _indirect() -> None:
    p = _images()["full"]
    event, = _sample(p).grants
    ensure((event.cursor_depth, event.access_depth, event.width) == (496, 192, 1)
           and len(event.callers) == 5, "lost the call stack or the effective address")
    with raises(ValueError, msg="below the live stack"):
        _sample(p, 497)
    with raises(ValueError, msg="unmatched return"):
        packet_flow.with_grants(p, [_retired(p.guard - 4, 0x8067)], 0)
    with raises(ValueError, msg="missing all component accesses"):
        packet_flow.with_grants(p, [_retired(p.raw, 0xFEA10F5B)], 0)


def _controls() -> None:
    p = _images()["full"]
    marker = p.resume + 4
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_image_flow packet_frame_bound packet_frame_integrity.",
        "Require Import packet_frame_paths.",
        "Import ListNotations PacketImageFlow PacketFrameBound.",
        "Local Open Scope N_scope.",
        f"Definition regions := {packet_flow._frames(p)}.",
        f"Definition original := {packet_flow._layout(p)}.",
        "Example exact_budget : planned original regions 559 = false.",
        "Proof. vm_compute. reflexivity. Qed.",
    ]
    for name, changed in (
        ("direct", _mutate(p, marker, "bne", [5, 0, p.raw])),
        ("middle", _mutate(p, marker, "bne", [5, 0, p.resume - 8])),
        ("unaligned", _mutate(p, marker, "bne", [5, 0, p.resume + 2])),
        ("escape", _mutate(p, p.raw + 16, "cjal", [1, p.main])),
        ("indirect", _mutate(p, p.raw + 16, "cjalr", [1, 10, 0])),
        ("fallthrough", _mutate(p, p.guard - 4, "addi", [5, 0, 0])),
    ):
        lines.append(f"Example {name}_refused : accepts ({packet_flow._layout(changed)}) = false.")
        lines.append("Proof. vm_compute. reflexivity. Qed.")
    for name, changed in (
        ("recursive", _mutate(p, p.raw + 16, "cjal", [1, p.raw])),
        ("interior", _mutate(p, p.raw + 16, "cjal", [1, p.body + 4])),
        ("larger", _mutate(p, p.raw + 4, "cincoffsetimm", [2, 2, -32])),
        ("lost_link", _mutate(p, p.raw + 20, "lc", [1, 0, 2])),
        ("replaced_stack", _mutate(p, p.raw + 16, "cmove", [2, 10])),
    ):
        lines.extend((
            f"Definition altered_{name} := {packet_flow._layout(changed)}.",
            f"Example {name}_refused : accepts altered_{name} = true /\\ planned altered_{name} regions 560 = false.",
            "Proof. vm_compute. split; reflexivity. Qed.",
        ))
    for name, changed in (
        ("sp_byte", _mutate(p, p.raw + 16, "sb", [10, 7, 2])),
        ("link_byte", _mutate(p, p.raw + 16, "sb", [10, 8, 2])),
        ("link_read", _mutate(p, p.raw + 16, "lc", [10, 8, 2])),
        ("caller_link", _mutate(p, marker, "sw", [5, 308, 2])),
        ("past_frame", _mutate(p, p.raw + 16, "sc", [10, 16, 2])),
        ("below_frame", _mutate(p, p.raw + 16, "sd", [10, -8, 2])),
        ("address_of_link", _mutate(p, p.raw + 16, "cincoffsetimm", [10, 2, 8])),
    ):
        lines.extend((
            f"Definition altered_{name} := {packet_flow._layout(changed)}.",
            f"Example {name}_refused : planned altered_{name} regions 560 = true /\\",
            f"  PacketFrameIntegrity.checked altered_{name} regions 560 = false.",
            "Proof. vm_compute. split; reflexivity. Qed.",
        ))
    # Mutations leave control flow and the older direct-access checks
    # intact. Exercise a conditional loop body, the adjacent suspended
    # frame and the final byte of a tag loaded after the callee returns.
    callee, caller = (p.procedures[index][0] for index in (6, 7))
    for name, changed in (
        ("live_link", _mutate(p, caller + 24, "addi", [5, 0, -32])),
        ("parent_sp", _mutate(p, caller + 24, "addi", [5, 0, 88])),
        ("parent_link", _mutate(p, caller + 24, "addi", [5, 0, 96])),
        ("cleared_tag", _mutate(p, caller + 24, "addi", [5, 0, -9])),
        ("lost_offset", _mutate(p, caller + 28, "cincoffset", [12, 12, 7])),
        ("untracked_root", _mutate(p, callee + 20, "sb", [10, 0, 4])),
        ("second_iteration", _mutate(p, callee + 24, "cmove", [12, 4])),
        ("unexpected_offset", _mutate(p, callee + 20, "sb", [10, 1, 12])),
        ("missing_spill", _mutate(p, caller + 16, "sd", [11, 24, 2])),
        ("missing_tag", _mutate(p, caller + 36, "lc", [11, 32, 2])),
        # A checksum spill remains at this address from the previous invocation.
        ("retired_spill", _mutate(p, caller + 36, "lc", [11, 96, 2])),
    ):
        lines.extend((
            f"Definition altered_{name} := {packet_flow._layout(changed)}.",
            f"Example {name}_refused : PacketFrameIntegrity.checked altered_{name} regions 560 = true /\\",
            f"  PacketFramePaths.check altered_{name} regions = false.",
            "Proof. vm_compute. split; reflexivity. Qed.",
        ))
    lines.extend((
        "Example incomplete_table : PacketFramePaths.closed_table original regions",
        "  (PacketFramePaths.collect original regions 4",
        "    [(PacketFramePaths.entry original, PacketFramePaths.inputs)] []) = false.",
        "Proof. vm_compute. reflexivity. Qed.",
    ))
    event, = _sample(p).grants
    # Equal-depth alternatives pass the older live-data check. The
    # inferred row must also cover that exact call stack and object.
    for name, shifted in (
        ("wrong_live_frame", replace(event, access_depth=384)),
        ("wrong_argument", replace(event, access_depth=160)),
        ("wrong_resume", replace(event, callers=(event.callers[0] + 4, *event.callers[1:]))),
    ):
        lines.extend((
            f"Definition shifted_{name} := {packet_flow._grant_rows(replace(p, grants=(shifted,)))}.",
            f"Example {name}_refused : forallb (PacketFrameIntegrity.recorded original regions) shifted_{name} = true /\\",
            f"  PacketFramePaths.joined original regions shifted_{name} = false.",
            "Proof. vm_compute. split; reflexivity. Qed.",
        ))
    for name, changed_event in (
        ("indirect_saved_sp", replace(event, access_depth=496)),
        ("indirect_saved_parent_link", replace(event, access_depth=472)),
        ("indirect_caller_link", replace(event, access_depth=16)),
        ("indirect_wrong_width", replace(event, width=8)),
        ("indirect_wrong_cursor", replace(event, cursor_depth=480)),
        ("indirect_missing_parent", replace(event, callers=event.callers[1:])),
        ("indirect_wrong_pc", replace(event, pc=event.pc + 4)),
    ):
        lines.extend((
            f"Example {name}_refused : forallb (PacketFrameIntegrity.recorded original regions)",
            f"  {packet_flow._grant_rows(replace(p, grants=(changed_event,)))} = false.",
            "Proof. vm_compute. reflexivity. Qed.",
        ))
    for name, changed in (
        ("seal", _mutate(p, p.resume - 8, "cmove", [14, 14])),
        ("guard", _mutate(p, p.guard, "cgettag", [5, 11])),
        ("refusal", _mutate(p, p.body - 8, "addiw", [10, 0, 0])),
    ):
        lines.extend((
            f"Example {name}_refused : linked ({packet_flow._layout(changed)}) <> {packet_flow._vector(changed.words)}.",
            "Proof. vm_compute. discriminate. Qed.",
        ))
    with tempfile.TemporaryDirectory(prefix="holdfast-flow-controls-") as work:
        rocq_cache.materialize_units(Path(work), packet_flow._units(TOOLS.parent, "\n".join(lines).encode()))


def cases() -> list[Case]:
    return [
        Case("linked packet inventory requires distinct symbols, private helpers and all exits", _inventory),
        Case("protected histories retain the deepest stack cursor before restoration", _peak),
        Case("indirect packet accesses retain every suspended frame and depth", _indirect),
        Case("kernel validates linked packet control flow and frame reservations", _kernel, lane="toolchain"),
        Case("kernel refuses scalar-preserving control-flow and stack changes", _controls, lane="toolchain"),
    ]
