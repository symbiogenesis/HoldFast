# SPDX-License-Identifier: Apache-2.0
"""Bind the [control-flow proof](../rocq/packet_image_flow.v) to every executable word."""

import struct
from dataclasses import dataclass, replace
from itertools import batched, pairwise
from pathlib import Path

from cheriasm import image
from toolchain import asm, first_slice, packet_entry, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes

GENERATED = "LinkedPacket.v"
_UNITS = (
    "packet_span_layout.v", "packet_entry_exclusion.v", "packet_entry_bridge.v",
    "packet_guard_words.v", "packet_image_flow.v", "packet_frame_bound.v", "packet_frame_integrity.v",
    "packet_frame_alias.v", "packet_frame_paths.v",
)
_LAWS = (
    "PacketGuardWords.guard_decision", "PacketGuardWords.metadata_before_entry",
    "PacketImageFlow.targets_closed", "PacketImageFlow.frame_preservation",
    "PacketImageFlow.stack_safety", "PacketImageFlow.no_bypass", "PacketImageFlow.refused_call",
    "PacketImageFlow.certify", "PacketFrameBound.funding_preserved", "PacketFrameBound.frame_bound",
    "PacketFrameIntegrity.data_preserved", "PacketFrameIntegrity.simulation",
    "PacketFrameIntegrity.restored", "PacketFrameIntegrity.integrity",
    "PacketFrameIntegrity.direct_range", "PacketFrameIntegrity.reload_available",
    "PacketFrameIntegrity.indirect_grants", "PacketFrameIntegrity.recorded_transfer",
    "PacketFrameAlias.tag_available", "PacketFrameAlias.indirect_ok", "PacketFrameAlias.step_ok",
    "PacketFramePaths.transfer_induction", "PacketFramePaths.operands", "PacketFramePaths.all_paths",
    "PacketFramePaths.entered", "PacketFramePaths.linked_transfers",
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
class Grant:
    pc: int
    callers: tuple[int, ...]
    word: int
    cursor_depth: int
    access_depth: int
    width: int


@dataclass(frozen=True)
class Projection:
    words: tuple[int, ...]
    resume: int
    guard: int
    body: int
    raw: int
    main: int
    procedures: tuple[tuple[int, int, int], ...]
    grants: tuple[Grant, ...] = ()


def with_grants(p: Projection, records: list[str], stack_top: int) -> Projection:
    """Project indirect accesses after [instruction replay](packet_machine.py#cross_check)."""
    returns: list[int] = []
    grants: list[Grant] = []
    cursor = None
    entered = False
    for row, effects in packet_entry._instructions(records):
        _, location, encoding = row.split()
        pc, word = int(location, 16), int(encoding, 16)
        entered |= pc == p.raw
        if word & 0xFFF in (0xEF, 0xE7):
            returns.append(pc + 4)
        elif word == 0x8067:
            if not returns:
                raise ValueError("packet return without an active frame")
            returns.pop()
        for effect in effects:
            kind, *parts = effect.split()
            if kind == "X" and parts[0] == "2":
                cursor = int(parts[2], 16) & packet_entry.CURSOR_MASK if parts[1] == "1" else None
            if kind not in {"R", "W"} or pc < p.main or (word >> 15) & 31 == 2:
                continue
            address, width = int(parts[0], 16), int(parts[1])
            if (cursor is None or not stack_top - FRAME_LIMIT <= cursor <= address
                    or not 0 < width <= 8 or address + width > stack_top):
                raise ValueError(f"indirect access outside the active packet stack at {pc:#x}")
            grants.append(Grant(pc, tuple(reversed(returns)), word, stack_top - cursor, stack_top - address, width))
    if returns or entered != bool(grants):
        raise ValueError("incomplete indirect packet access history")
    return replace(p, grants=tuple(grants))


def project(elf: bytes) -> Projection:
    """Read the load segment and the symbol addresses directly from the linked ELF."""
    from toolchain import packet_entry_audit, packet_protected

    text = first_slice._linked_text(elf)
    symbols = packet_entry_audit.parse_elf_symtab(elf)
    exports = {name for name, (binding, _, _) in symbols.items() if binding != image.STB_LOCAL}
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


def _grant_rows(p: Projection) -> str:
    return "[" + ";\n    ".join(
        f"PacketFrameIntegrity.observation {g.pc} {_vector(g.callers)} 0x{g.word:08x}"
        f" {g.cursor_depth} {g.access_depth} {g.width}" for g in p.grants
    ) + "]"


def render(images: dict[str, Projection]) -> tuple[bytes, list[str]]:
    cases = [case.name for case in packet_entry.SCENARIOS] + ["truncated"]
    if set(images) != set(cases):
        raise ValueError("incomplete linked packet image inventory")
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_image_flow packet_frame_bound packet_frame_integrity.",
        "Require Import packet_frame_paths.",
        "Import ListNotations PacketImageFlow PacketFrameBound.",
        "Local Open Scope N_scope.",
    ]
    refs = list(_LAWS)
    for case in cases:
        p = images[case]
        key = case.replace("-", "_")
        refs.extend((f"LinkedPacket.certified_{key}", f"LinkedPacket.bounded_{key}", f"LinkedPacket.stack_{key}"))
        refs.extend((f"LinkedPacket.startup_{key}", f"LinkedPacket.paths_{key}"))
        lines.extend((
            f"Definition image_{key} := {_layout(p)}.",
            f"Definition frames_{key} := {_frames(p)}.",
            f"Lemma checks_{key} : PacketFrameIntegrity.checked image_{key} frames_{key} {FRAME_LIMIT} = true.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Definition verified_{key} := PacketFrameIntegrity.checked_components _ _ _ checks_{key}.",
            f"Theorem certified_{key} : certified image_{key}",
            f"  {_vector(p.words)} {p.guard} {p.resume} {p.raw}.",
            f"Proof. apply certify; [ | | | | exact (proj1 verified_{key})]; vm_compute; reflexivity. Qed.",
            f"Theorem bounded_{key} : forall stack, reachable image_{key} stack ->",
            f"  reserved frames_{key} stack <= {FRAME_LIMIT}.",
            f"Proof. intro stack. apply frame_bound. exact (proj1 (proj2 verified_{key})). Qed.",
            f"Theorem stack_{key} : PacketFrameIntegrity.protected_stack image_{key} frames_{key} {FRAME_LIMIT}.",
            f"Proof. exact (proj2 (proj2 verified_{key})). Qed.",
            f"Theorem startup_{key} : PacketFramePaths.startup image_{key} frames_{key}",
            f"  (length (before image_{key})) [base] = true.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Definition transfers_{key} : list PacketFrameIntegrity.Observation := {_grant_rows(p)}.",
            f"Lemma consistent_{key} : PacketFramePaths.joined image_{key} frames_{key} transfers_{key} = true.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Definition audited_{key} := PacketFramePaths.linked_transfers _ _ _ _ checks_{key} consistent_{key}.",
            f"Theorem paths_{key} : PacketFramePaths.protected_paths image_{key} frames_{key} {FRAME_LIMIT}.",
            f"Proof. exact (proj1 audited_{key}). Qed.",
        ))
        if p.grants:
            refs.extend((f"LinkedPacket.grants_{key}", f"LinkedPacket.origins_{key}"))
            lines.extend((
                f"Theorem grants_{key} : Forall (PacketFrameIntegrity.granted image_{key} frames_{key})",
                f"  transfers_{key}.",
                f"Proof. exact (proj1 (proj2 audited_{key})). Qed.",
                f"Theorem origins_{key} : Forall (PacketFramePaths.origin image_{key} frames_{key}) transfers_{key}.",
                f"Proof. exact (proj2 (proj2 audited_{key})). Qed.",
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
        units, audit_imports=("packet_guard_words", "packet_image_flow", "packet_frame_bound",
                              "packet_frame_integrity", "packet_frame_alias", "packet_frame_paths", "LinkedPacket"),
        theorem_refs=refs, module_name="LinkedPacket", prefix="holdfast-packet-flow-",
    )
    if axioms:
        raise ValueError(f"unexpected linked packet assumptions: {axioms}")
    return evidence(directory, images, units, refs)


def evidence(
    directory: Path, images: dict[str, Projection], units: list[tuple[str, bytes]], refs: list[str],
) -> dict[str, object]:
    """Retain the linked proof after a standalone or combined kernel audit."""
    (directory / GENERATED).write_bytes(dict(units)[GENERATED])
    return {
        "unit_sha256": {name: sha256_bytes(data) for name, data in units},
        "theorems": refs, "axioms": [], "rocq_verified": True,
        "executable_words": {case: len(p.words) for case, p in images.items()},
        "indirect_accesses": {case: len(p.grants) for case, p in images.items()},
        "frame_bound_bytes": FRAME_LIMIT,
    }
