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
        ("holdfast_span_read", 16, ""),
        ("holdfast_span_write", 16, ""),
        ("holdfast_span_fill", 16, "again:\n    bnez t0, again"),
        ("holdfast_span_slice", 16, ""),
        ("holdfast_span_invalidate", 16, ""),
        ("holdfast_span_disjoint", 16, ""),
        ("holdfast_span_copy_prefix", 16, ""),
        ("CopyPacketToDst", 128, "call holdfast_span_copy_prefix"),
        ("ComputePacketChecksum", 64, "call holdfast_span_read"),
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
    with tempfile.TemporaryDirectory(prefix="holdfast-flow-") as work:
        directory = Path(work)
        proof = packet_flow.replay(TOOLS.parent, directory, images)
        ensure(proof["axioms"] == [] and proof["frame_bound_bytes"] == 560, "guard or frame audit drift")
        text, refs = packet_flow.render(images)
        ensure(len(refs) == 30 and (directory / packet_flow.GENERATED).read_bytes() == text,
               "missing or stale linked statements")


def _controls() -> None:
    p = _images()["full"]
    marker = p.resume + 4
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_image_flow packet_frame_bound.",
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
        Case("kernel validates linked packet control flow and frame reservations", _kernel, lane="toolchain"),
        Case("kernel refuses scalar-preserving control-flow and stack changes", _controls, lane="toolchain"),
    ]
