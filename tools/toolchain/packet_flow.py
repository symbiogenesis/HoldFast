# SPDX-License-Identifier: Apache-2.0
"""Bind the [control-flow proof](../rocq/packet_image_flow.v) to every executable word."""

import struct
from dataclasses import dataclass
from itertools import batched, pairwise
from pathlib import Path

from toolchain import asm, first_slice, image, packet_entry, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes

GENERATED = "LinkedPacket.v"
_UNITS = (
    "packet_span_layout.v", "packet_entry_exclusion.v", "packet_entry_bridge.v",
    "packet_guard_words.v", "packet_image_flow.v", "packet_frame_bound.v",
)
_LAWS = (
    "PacketGuardWords.guard_decision", "PacketGuardWords.metadata_before_entry",
    "PacketImageFlow.targets_closed", "PacketImageFlow.frame_preservation",
    "PacketImageFlow.stack_safety", "PacketImageFlow.no_bypass", "PacketImageFlow.refused_call",
    "PacketImageFlow.certify", "PacketFrameBound.funding_preserved", "PacketFrameBound.frame_bound",
)
FRAME_LIMIT = 560
# Size and maximum simultaneous reservation including all nested calls.
_FRAMES = {
    **{f"holdfast_span_{name}": (16, 16) for name in (
        "read", "write", "fill", "slice", "invalidate", "disjoint", "copy_prefix",
    )},
    "CopyPacketToDst": (128, 144),
    "ComputePacketChecksum": (64, 80),
    "PrepareAndValidatePacket": (80, 224),
}


@dataclass(frozen=True)
class Projection:
    words: tuple[int, ...]
    resume: int
    guard: int
    body: int
    raw: int
    main: int
    procedures: tuple[tuple[int, int, int], ...]


def project(elf: bytes) -> Projection:
    """Read the load segment and the symbol addresses directly from the linked ELF."""
    from toolchain import packet_entry_audit, packet_protected

    text = first_slice._linked_text(elf)
    symbols = packet_entry_audit.parse_elf_symtab(elf)
    exports = {name for name, (binding, _, _) in symbols.items() if binding != packet_entry_audit.STB_LOCAL}
    if exports != {"_start", "main", packet_protected.GUARD}:
        raise ValueError(f"unexpected protected packet export set: {sorted(exports)}")

    def address(name: str) -> int:
        _, section, pc = symbols[name]
        if section != 1 or pc % 4 or not asm.TEXT_BASE <= pc < asm.TEXT_BASE + len(text):
            raise ValueError(f"invalid protected text symbol {name}")
        return pc

    start = address("_start")
    resume = address(packet_protected.RESUME)
    guard = address(packet_protected.GUARD)
    raw = address(packet_protected.RAW)
    body = address(packet_protected.REFUSE) + 8
    main = address("main")
    if (len(text) % 4 or start != asm.TEXT_BASE or any(symbols[x][0] != image.STB_GLOBAL for x in exports)
            or not start < main < resume - 16 < resume < guard < body <= raw):
        raise ValueError("inconsistent protected packet text layout")
    procedures = [(address(name), *sizes) for name, sizes in _FRAMES.items()]
    procedures.append((raw, 16, 240))
    if min(procedures)[0] != body or len({pc for pc, _, _ in procedures}) != len(procedures):
        raise ValueError("protected packet procedure layout differs from the compiler inventory")
    return Projection(tuple(w for w, in struct.iter_unpack("<I", text)), resume, guard, body, raw,
                      main, tuple(sorted(procedures)))


def _vector(words: tuple[int, ...]) -> str:
    rows = ["; ".join(f"0x{w:08x}" for w in row) for row in batched(words, 8, strict=False)]
    return "[" + ";\n    ".join(rows) + "]"


def _layout(p: Projection) -> str:
    resume, guard, body = ((pc - asm.TEXT_BASE) // 4 for pc in (p.resume, p.guard, p.body))
    return (f"layout {_vector(p.words[:resume - 4])}\n"
            f"  {_vector(p.words[resume:guard])}\n  {_vector(p.words[body:])} {p.raw}")


def _frames(p: Projection) -> str:
    regions = [f"region Harness {asm.TEXT_BASE} {p.main} 0 {FRAME_LIMIT}",
               f"region Caller {p.main} {p.guard} 320 {FRAME_LIMIT}"]
    end = (asm.TEXT_BASE + 4 * len(p.words), 0, 0)
    for (start, size, peak), (stop, _, _) in pairwise((*p.procedures, end)):
        regions.append(f"region Compiled {start} {stop} {size} {peak}")
    return "[" + ";\n    ".join(regions) + "]"


def render(images: dict[str, Projection]) -> tuple[bytes, list[str]]:
    cases = [case.name for case in packet_entry.SCENARIOS] + ["truncated"]
    if set(images) != set(cases):
        raise ValueError("incomplete linked packet image inventory")
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_image_flow packet_frame_bound.",
        "Import ListNotations PacketImageFlow PacketFrameBound.",
        "Local Open Scope N_scope.",
    ]
    refs = list(_LAWS)
    for case in cases:
        p = images[case]
        key = case.replace("-", "_")
        refs.extend((f"LinkedPacket.certified_{key}", f"LinkedPacket.bounded_{key}"))
        lines.extend((
            f"Definition image_{key} := {_layout(p)}.",
            f"Theorem certified_{key} : certified image_{key}",
            f"  {_vector(p.words)} {p.guard} {p.resume} {p.raw}.",
            "Proof. apply certify; vm_compute; reflexivity. Qed.",
            f"Definition frames_{key} := {_frames(p)}.",
            f"Theorem bounded_{key} : forall stack, reachable image_{key} stack ->",
            f"  reserved frames_{key} stack <= {FRAME_LIMIT}.",
            "Proof. intro stack. apply frame_bound. vm_compute. reflexivity. Qed.",
        ))
    return ("\n".join(lines) + "\n").encode(), refs


def _units(root: Path, generated: bytes) -> list[tuple[str, bytes]]:
    units = [(name, (root / "tools/rocq" / name).read_bytes()) for name in _UNITS]
    units.append((GENERATED, generated))
    for name, data in units:
        source = data.decode()
        solver_ledger.check_kernel_profile(source)
        if solver_ledger.ledger(source):
            raise ValueError(f"unexpected assumptions in packet flow input {name}")
    return units


def replay(root: Path, directory: Path, images: dict[str, Projection]) -> dict[str, object]:
    generated, refs = render(images)
    units = _units(root, generated)
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("packet_guard_words", "packet_image_flow", "packet_frame_bound", "LinkedPacket"),
        theorem_refs=refs, module_name="LinkedPacket", prefix="holdfast-packet-flow-",
    )
    if axioms:
        raise ValueError(f"unexpected linked packet assumptions: {axioms}")
    (directory / GENERATED).write_bytes(generated)
    return {
        "unit_sha256": {name: sha256_bytes(data) for name, data in units},
        "theorems": refs, "axioms": [], "rocq_verified": True,
        "executable_words": {case: len(p.words) for case, p in images.items()},
        "frame_bound_bytes": FRAME_LIMIT,
    }
