# SPDX-License-Identifier: Apache-2.0
"""Protected foreign-entry audit: sealed-sentry exclusion, 10-case guard matrix, and scalar profile.

Contract owners:
- [Foreign entry](../../docs/language/first-release.md#foreign-entry)
- [Q25ap](../../PLAN.md#q25ap)
- [Q25aq](../../PLAN.md#q25aq)
"""

from __future__ import annotations

import argparse
import json
import os
import re
import struct
import sys
import tempfile
from dataclasses import dataclass
from math import gcd
from pathlib import Path
from typing import Final

from toolchain import (
    commit_trace,
    dialect,
    env,
    first_slice,
    image,
    packet_entry,
    packet_protected,
    rocq_cache,
    solver_ledger,
)
from toolchain import compiler_diff as cd
from toolchain import parser as holdfast_parser
from toolchain.hashing import file_sha256, sha256_bytes

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
PACKET_ENTRY_EXCLUSION_V: Final = TOOLS_DIR / "rocq" / "packet_entry_exclusion.v"
PACKET_ENTRY_BRIDGE_V: Final = TOOLS_DIR / "rocq" / "packet_entry_bridge.v"
PACKET_SPAN_LAYOUT_V: Final = TOOLS_DIR / "rocq" / "packet_span_layout.v"
STB_LOCAL: Final = 0

PACKET_ENTRY_EXCLUSION_THEOREMS: Final[tuple[str, ...]] = (
    "sealed_sentry_excludes_raw_entry",
    "exported_raw_symbol_allows_bypass",
    "guard_refuses_untagged_or_sealed",
    "guard_refuses_shifted_or_misaligned",
    "guard_refuses_truncated_packet_or_result",
    "guard_refuses_writable_packet_descriptor",
    "guard_refuses_overlapping_arguments",
    "valid_short_or_overlap_reaches_raw",
    "cold_branch_out_of_profile_detected",
)

PACKET_ENTRY_BRIDGE_THEOREMS: Final[tuple[str, ...]] = (
    "guard_reach_raw_establishes_entry",
    "guard_reach_raw_metadata_and_backing",
    "missing_packet_initialization_not_established",
    "arena_address_bound_not_established",
    "valid_short_guard_enters_layout",
    "guard_without_metadata_does_not_establish_entry",
)

PACKET_STORE_HISTORY_THEOREMS: Final[tuple[str, ...]] = (
    "decoded_descriptor_valid",
    "caller_stores_establish_entry",
    "short_caller_stores_enter_layout",
    "invalid_caller_stores_refused",
)

PACKET_ENTRY_BRIDGE_PREMISES: Final[tuple[str, ...]] = (
    "decoded_tag_seal_and_permissions",
    "36_bit_address_bounds",
    "initialized_descriptor_fields",
    "represented_destination_and_packet_spans",
)

SCALAR_ENTRY_ROWS: Final[tuple[dialect.Row, ...]] = (
    *first_slice.PURECAP_CONTROL_ROWS,
    *(dialect.TABLE[name] for name in ("bltu", "cgetaddr", "cgetbase", "cgetsealed", "csealentry", "lw", "sw")),
)

_SCALAR_SITE_FOLDERS: Final = frozenset({"I", "M", "CHERI", "Zicsr"})
_PRIVILEGED_MNEMONICS: Final = frozenset({"ebreak", "ecall", "mret", "wfi"})
SCALAR_COMPILER_ROWS: Final[tuple[dialect.Row, ...]] = tuple(
    row for name, row in dialect.TABLE.items()
    if name not in _PRIVILEGED_MNEMONICS and any(f"/{ext}/" in row.site for ext in _SCALAR_SITE_FOLDERS)
)

_GLOBL_RE: Final = re.compile(r"^\s*\.(?:globl|global)\s+(.+)$")


@dataclass(frozen=True, slots=True)
class AdversarialCase:
    """One case in the 10-case protected-entry matrix."""

    name: str
    expect_raw: bool
    expected_return: int
    fault_kind: str
    theorem_ref: str
    description: str
    fault: packet_protected.GuardFault | None = None


ADVERSARIAL_CASES: Final[tuple[AdversarialCase, ...]] = (
    AdversarialCase(
        name="short",
        expect_raw=True,
        expected_return=0,
        fault_kind="none",
        theorem_ref="valid_short_or_overlap_reaches_raw",
        description="Valid capabilities with short packet framing; reaches RAW and writes FramingShort",
    ),
    AdversarialCase(
        name="overlap",
        expect_raw=True,
        expected_return=0,
        fault_kind="none",
        theorem_ref="valid_short_or_overlap_reaches_raw",
        description="Valid capabilities with overlapping backing spans; reaches RAW and writes FramingShort",
    ),
    AdversarialCase(
        name="untagged_arena",
        expect_raw=False,
        expected_return=1,
        fault_kind="tag = 0",
        theorem_ref="guard_refuses_untagged_or_sealed",
        description="Untagged arena capability c10 refused at tag guard before RAW",
        fault=packet_protected.GuardFault(10, tag=0),
    ),
    AdversarialCase(
        name="sealed_packet",
        expect_raw=False,
        expected_return=1,
        fault_kind="sealed <> 0",
        theorem_ref="guard_refuses_untagged_or_sealed",
        description="Sealed-sentry packet descriptor capability c13 refused at sealed guard before RAW",
        fault=packet_protected.GuardFault(13, sealed=1),
    ),
    AdversarialCase(
        name="shifted_cursor",
        expect_raw=False,
        expected_return=1,
        fault_kind="addr <> base",
        theorem_ref="guard_refuses_shifted_or_misaligned",
        description="Cursor-shifted packet descriptor c13 (addr = base + 1) refused before RAW",
        fault=packet_protected.GuardFault(13, cursor_delta=1),
    ),
    AdversarialCase(
        name="misaligned_base",
        expect_raw=False,
        expected_return=1,
        fault_kind="base mod 8 <> 0",
        theorem_ref="guard_refuses_shifted_or_misaligned",
        description="4-byte-aligned (non-8-byte-aligned) packet descriptor c13 refused before RAW",
        fault=packet_protected.GuardFault(13, base_delta=4),
    ),
    AdversarialCase(
        name="truncated_packet",
        expect_raw=False,
        expected_return=1,
        fault_kind="len <> 40",
        theorem_ref="guard_refuses_truncated_packet_or_result",
        description="Truncated 32-byte packet descriptor c13 refused before RAW",
        fault=packet_protected.TRUNCATED_PACKET,
    ),
    AdversarialCase(
        name="truncated_result",
        expect_raw=False,
        expected_return=1,
        fault_kind="len <> 56",
        theorem_ref="guard_refuses_truncated_packet_or_result",
        description="Truncated 48-byte result object c11 refused before RAW",
        fault=packet_protected.GuardFault(11, length=48),
    ),
    AdversarialCase(
        name="writable_packet_perm",
        expect_raw=False,
        expected_return=1,
        fault_kind="perm <> LOAD",
        theorem_ref="guard_refuses_writable_packet_descriptor",
        description="Writable packet descriptor c13 (LOAD|STORE) refused before RAW",
        fault=packet_protected.GuardFault(13, permission=packet_protected.LOAD | packet_protected.STORE),
    ),
    AdversarialCase(
        name="overlapping_arg_objects",
        expect_raw=False,
        expected_return=1,
        fault_kind="base_{i+1} < base_i + size_i",
        theorem_ref="guard_refuses_overlapping_arguments",
        description="Overlapping destination and packet descriptor bounds refused before RAW",
        fault=packet_protected.GuardFault(13, base_delta=-8),
    ),
)

_CASE_BY_NAME: Final[dict[str, AdversarialCase]] = {case.name: case for case in ADVERSARIAL_CASES}


def build_case_assembly(case_name: str, *, export_guard: bool = True) -> str:
    """Emit caller + protected entry guard assembly for one case of the 10-case matrix."""
    if case_name not in _CASE_BY_NAME:
        raise ValueError(f"unknown adversarial protected-entry case: {case_name}")
    case_spec = _CASE_BY_NAME[case_name]
    scenario = packet_protected.SCENARIOS[case_name if case_name in packet_protected.SCENARIOS else "short"]
    dst, pkt = bytes.fromhex(scenario.before), bytes.fromhex(scenario.packet)

    stores: list[str] = []
    for offset, data in ((64, dst), (scenario.packet_offset, pkt)):
        for at, value in enumerate(data, offset):
            stores.extend((f"li t0, {value}", f"sb t0, {at}(csp)"))
    for address, offset, size in (
        (packet_protected.DESTINATION_OFFSET, 64, len(dst)),
        (packet_protected.PACKET_OFFSET, scenario.packet_offset, len(pkt)),
    ):
        stores.extend((
            f"li t0, {offset}",
            f"sd t0, {address}(csp)",
            f"sd t0, {address + 8}(csp)",
            f"li t0, {size}",
            f"sd t0, {address + 16}(csp)",
            "li t0, 1",
            *(f"sw t0, {address + field}(csp)" for field in (24, 28, 32)),
        ))

    lines = [
        ".text",
        ".globl main",
        "main:",
        f"cincoffsetimm csp, csp, -{packet_protected.FRAME}",
        f"sc cra, {packet_protected.SAVED_LINK}(csp)",
        *stores,
    ]

    for name, reg, offset, size, permission in packet_protected.ARGUMENTS:
        if case_name == "untagged_arena" and name == "arena":
            lines.append(f"cmove c{reg}, cnull")
            continue
        arg_offset = offset
        arg_bound = size
        arg_perm = permission
        if case_name == "truncated_result" and name == "result":
            arg_bound = size - 8
        elif name == "packet_descriptor":
            if case_name == "misaligned_base":
                arg_offset = offset + 4
            elif case_name == "overlapping_arg_objects":
                arg_offset = offset - 8
            elif case_name == "truncated_packet":
                arg_bound = packet_protected.TRUNCATED
            elif case_name == "writable_packet_perm":
                arg_perm = packet_protected.LOAD | packet_protected.STORE
        lines.extend((
            f"cincoffsetimm c{reg}, csp, {arg_offset}",
            f"li t0, {arg_bound}",
            f"csetbounds c{reg}, c{reg}, t0",
            f"li t0, {arg_perm}",
            f"candperm c{reg}, c{reg}, t0",
        ))
        if name == "packet_descriptor":
            if case_name == "sealed_packet":
                lines.append(f"csealentry c{reg}, c{reg}")
            elif case_name == "shifted_cursor":
                lines.append(f"cincoffsetimm c{reg}, c{reg}, 1")

    lines.extend((
        f"la c14, {packet_protected.GUARD}",
        "csealentry c14, c14",
        "cjalr cra, c14, 0",
        f"{packet_protected.RESUME}:",
    ))

    if not case_spec.expect_raw:
        lines.extend((
            f"li t0, {packet_protected.REFUSAL}",
            "bne a0, t0, __holdfast_packet_test_fail",
        ))
    else:
        lines.extend((
            f"lw t0, {packet_protected.RESULT_OFFSET}(csp)",
            "bnez t0, __holdfast_packet_test_fail",
            f"li t1, {scenario.error}",
            f"lw t0, {packet_protected.RESULT_OFFSET + 4}(csp)",
            "bne t0, t1, __holdfast_packet_test_fail",
        ))

    lines.extend((
        "li a0, 0",
        "j __holdfast_packet_test_return",
        "__holdfast_packet_test_fail:",
        "li a0, 2",
        "__holdfast_packet_test_return:",
        f"lc cra, {packet_protected.SAVED_LINK}(csp)",
        f"cincoffsetimm csp, csp, {packet_protected.FRAME}",
        "ret",
    ))
    if export_guard:
        lines.append(f".globl {packet_protected.GUARD}")
    lines.append(f"{packet_protected.GUARD}:")

    for index, (name, reg, _, size, permission) in enumerate(packet_protected.ARGUMENTS):
        lines.extend((
            f"cgettag t0, c{reg}",
            f"beqz t0, {packet_protected.REFUSE}",
            f"cgetsealed t0, c{reg}",
            f"bnez t0, {packet_protected.REFUSE}",
            f"cgetbase t1, c{reg}",
            f"cgetaddr t0, c{reg}",
            f"bne t0, t1, {packet_protected.REFUSE}",
            "andi t0, t1, 7",
            f"bnez t0, {packet_protected.REFUSE}",
            f"cgetlen t0, c{reg}",
            f"li t2, {size}",
        ))
        if name == "packet_descriptor":
            lines.append(f"{packet_protected.PACKET_BOUND_CHECK}:")
        lines.extend((
            f"bne t0, t2, {packet_protected.REFUSE}",
            f"cgetperm t0, c{reg}",
            f"li t2, {permission}",
            f"bne t0, t2, {packet_protected.REFUSE}",
        ))
        if index:
            lines.append(f"bltu t1, t3, {packet_protected.REFUSE}")
        lines.append(f"addi t3, t1, {size}")

    lines.extend((
        f"j {packet_protected.RAW}",
        f"{packet_protected.REFUSE}:",
        f"li a0, {packet_protected.REFUSAL}",
        "ret",
    ))
    return "\n".join(lines) + "\n"


def raw_stub_assembly(*, export_raw_entry: bool = False) -> str:
    """Self-contained purecap FramingShort raw entry for when FreeHold ccomp is absent."""
    lines = [".text"]
    if export_raw_entry:
        lines.append(f".globl {packet_protected.RAW}")
    lines.extend((
        f"{packet_protected.RAW}:",
        "sw zero, 0(c11)",
        "li t0, 1",
        "sw t0, 4(c11)",
        "sd zero, 8(c11)",
    ))
    for offset in range(0, 24, 4):
        lines.extend((f"lw t0, {offset}(c12)", f"sw t0, {16 + offset}(c11)"))
    lines.extend((
        "sw zero, 40(c11)",
        "sw zero, 44(c11)",
        "sw zero, 48(c11)",
        "ret",
    ))
    return "\n".join(lines) + "\n"


def _extract_global_symbols(composite_stream: str) -> set[str]:
    globals_set: set[str] = set()
    for raw in composite_stream.splitlines():
        text = raw.split("#", 1)[0].split("//", 1)[0].strip()
        matched = _GLOBL_RE.match(text)
        if matched is None:
            continue
        for token in matched.group(1).split(","):
            sym = token.strip()
            if sym:
                globals_set.add(sym)
    return globals_set


def _align_up(value: int, alignment: int) -> int:
    return (value + alignment - 1) // alignment * alignment


def _visibility_elf(
    sections: list[image.Section],
    symbols: dict[str, tuple[str, int]],
    entry: int,
    global_symbols: set[str],
) -> bytes:
    """Emit an ELF64 executable preserving STB_LOCAL vs STB_GLOBAL symbol bindings."""
    named = {section for section, _ in symbols.values()}
    sections = [s for s in sections if s.data or s.name in named]
    index_of = {s.name: i + 1 for i, s in enumerate(sections)}

    shstrtab, strtab = image._Strtab(), image._Strtab()
    sh_names = [shstrtab.add("")] + [shstrtab.add(s.name) for s in sections]
    sh_names += [shstrtab.add(n) for n in (".symtab", ".strtab", ".shstrtab")]

    local_syms = sorted((name, loc) for name, loc in symbols.items() if name not in global_symbols)
    global_syms = sorted((name, loc) for name, loc in symbols.items() if name in global_symbols)

    symtab = bytearray(image.SYM_SIZE)  # null symbol at index 0
    for name, (section, value) in local_syms:
        symtab += struct.pack(
            "<IBBHQQ", strtab.add(name), (STB_LOCAL << 4) | image.STT_NOTYPE, 0, index_of[section], value, 0,
        )
    for name, (section, value) in global_syms:
        symtab += struct.pack(
            "<IBBHQQ", strtab.add(name), (image.STB_GLOBAL << 4) | image.STT_NOTYPE, 0, index_of[section], value, 0,
        )
    sh_info = 1 + len(local_syms)

    offset = image.EHDR_SIZE + image.PHDR_SIZE * len(sections)
    blobs: list[tuple[int, bytes]] = []
    sh_offsets: list[int] = []
    for section in sections:
        offset = _align_up(offset, 16)
        sh_offsets.append(offset)
        blobs.append((offset, bytes(section.data)))
        offset += len(section.data)

    tables: list[tuple[int, bytes]] = []
    for blob in (bytes(symtab), bytes(strtab.blob), bytes(shstrtab.blob)):
        offset = _align_up(offset, 8)
        tables.append((offset, blob))
        blobs.append((offset, blob))
        offset += len(blob)

    shoff = _align_up(offset, 8)
    out = bytearray()
    out += struct.pack(
        "<4sBBBBB7xHHIQQQIHHHHHH",
        b"\x7fELF", 2, 1, 1, 0, 0,
        image.ET_EXEC, image.EM_RISCV, 1,
        entry, image.EHDR_SIZE, shoff, 0,
        image.EHDR_SIZE, image.PHDR_SIZE, len(sections),
        image.SHDR_SIZE, len(sections) + 4, len(sections) + 3,
    )
    for section, file_offset in zip(sections, sh_offsets, strict=True):
        out += struct.pack(
            "<IIQQQQQQ", image.PT_LOAD, section.p_flags, file_offset,
            section.addr, section.addr, len(section.data), len(section.data), gcd(section.addr, 16),
        )
    for at, blob in blobs:
        out += b"\0" * (at - len(out))
        out += blob
    out += b"\0" * (shoff - len(out))

    out += bytes(image.SHDR_SIZE)
    for i, (section, file_offset) in enumerate(zip(sections, sh_offsets, strict=True)):
        out += struct.pack(
            "<IIQQQQIIQQ", sh_names[i + 1], image.SHT_PROGBITS,
            section.flags, section.addr, file_offset, len(section.data), 0, 0, gcd(section.addr, 16), 0,
        )
    symtab_off, symtab_blob = tables[0]
    strtab_off, strtab_blob = tables[1]
    shstrtab_off, shstrtab_blob = tables[2]
    out += struct.pack(
        "<IIQQQQIIQQ", sh_names[-3], image.SHT_SYMTAB, 0, 0, symtab_off,
        len(symtab_blob), len(sections) + 2, sh_info, 8, image.SYM_SIZE,
    )
    out += struct.pack(
        "<IIQQQQIIQQ", sh_names[-2], image.SHT_STRTAB, 0, 0, strtab_off,
        len(strtab_blob), 0, 0, 1, 0,
    )
    out += struct.pack(
        "<IIQQQQIIQQ", sh_names[-1], image.SHT_STRTAB, 0, 0, shstrtab_off,
        len(shstrtab_blob), 0, 0, 1, 0,
    )
    return bytes(out)


def assemble_protected_bytes(
    stream: str,
    name: str,
) -> tuple[bytes, dict[str, tuple[str, int]]]:
    """Assemble ``stream`` under the compiler_diff harness, preserving `.globl` symbol bindings."""
    found = cd.refusals(stream)
    if found:
        raise ValueError(f"assembly refused for {name}: {found}")
    composite = cd.compose(stream)
    assembler = cd.asm.Assembler(composite, name, section_limit=packet_protected.SUBJECT_BYTES)
    sections, symbols, entry = assembler.assemble()
    global_symbols = _extract_global_symbols(composite)
    return _visibility_elf(sections, symbols, entry, global_symbols), symbols


def assemble_protected_elf(
    stream: str,
    name: str,
    elf_path: Path,
    *,
    labels: dict[str, tuple[str, int]] | None = None,
) -> bytes:
    linked, symbols = assemble_protected_bytes(stream, name)
    elf_path.write_bytes(linked)
    if labels is not None:
        labels.update(symbols)
    return linked


def parse_elf_symtab(elf_bytes: bytes) -> dict[str, tuple[int, int, int]]:
    """Parse ELF64 `.symtab` and `.strtab` into `{symbol: (st_bind, st_shndx, st_value)}`."""
    if len(elf_bytes) < image.EHDR_SIZE or elf_bytes[:7] != b"\x7fELF\x02\x01\x01":
        raise ValueError("expected ELF64 little-endian binary for symtab audit")
    e_type, e_machine = struct.unpack_from("<HH", elf_bytes, 16)
    if (e_type, e_machine) != (image.ET_EXEC, image.EM_RISCV):
        raise ValueError("expected RISC-V ELF64 executable for symtab audit")
    e_shoff = struct.unpack_from("<Q", elf_bytes, 40)[0]
    e_shentsize, e_shnum = struct.unpack_from("<HH", elf_bytes, 58)
    if e_shentsize != image.SHDR_SIZE or e_shoff + e_shentsize * e_shnum > len(elf_bytes):
        raise ValueError("malformed ELF section header table")

    shdrs: list[tuple[int, int, int, int, int, int, int]] = []
    for index in range(e_shnum):
        off = e_shoff + index * e_shentsize
        _sh_name, sh_type, _sh_flags, _sh_addr, sh_offset, sh_size, sh_link, sh_info, _align, sh_entsize = (
            struct.unpack_from("<IIQQQQIIQQ", elf_bytes, off)
        )
        shdrs.append((sh_type, sh_offset, sh_size, sh_link, sh_info, sh_entsize, index))

    symtabs = [hdr for hdr in shdrs if hdr[0] == image.SHT_SYMTAB]
    if len(symtabs) != 1:
        raise ValueError(f"expected one SHT_SYMTAB section, found {len(symtabs)}")
    _, sym_off, sym_size, sym_link, sym_info, sym_entsize, _ = symtabs[0]
    if sym_entsize != image.SYM_SIZE or sym_size % image.SYM_SIZE != 0 or sym_off + sym_size > len(elf_bytes):
        raise ValueError("malformed ELF .symtab section")
    if sym_link >= len(shdrs) or shdrs[sym_link][0] != image.SHT_STRTAB:
        raise ValueError("ELF .symtab sh_link does not reference SHT_STRTAB")
    _, str_off, str_size, _, _, _, _ = shdrs[sym_link]
    if str_off + str_size > len(elf_bytes):
        raise ValueError("malformed ELF .strtab section")
    strtab = elf_bytes[str_off:str_off + str_size]

    parsed: dict[str, tuple[int, int, int]] = {}
    count = sym_size // image.SYM_SIZE
    for sym_index in range(count):
        st_name, st_info, _st_other, st_shndx, st_value, _st_size = struct.unpack_from(
            "<IBBHQQ", elf_bytes, sym_off + sym_index * image.SYM_SIZE,
        )
        if st_name >= len(strtab):
            raise ValueError("ELF symbol name offset exceeds .strtab")
        end = strtab.find(b"\0", st_name)
        if end < 0:
            raise ValueError("unterminated ELF symbol name in .strtab")
        name = strtab[st_name:end].decode("utf-8")
        st_bind = st_info >> 4
        if sym_index > 0:
            if sym_index < sym_info and st_bind != STB_LOCAL:
                raise ValueError(f"non-local ELF symbol {name} precedes sh_info={sym_info}")
            if sym_index >= sym_info and st_bind == STB_LOCAL:
                raise ValueError(f"local ELF symbol {name} appears at or after sh_info={sym_info}")
        if name:
            if name in parsed:
                raise ValueError(f"duplicate protected packet symbol {name}")
            parsed[name] = (st_bind, st_shndx, st_value)
    return parsed


def audit_raw_entry_exclusion(elf_bytes: bytes) -> dict[str, object]:
    """Verify GUARD is STB_GLOBAL and RAW is STB_LOCAL in the ELF symbol table."""
    symtab = parse_elf_symtab(elf_bytes)
    guard_entry = symtab.get(packet_protected.GUARD)
    if guard_entry is None:
        raise ValueError(f"protected-entry ELF omits {packet_protected.GUARD}")
    guard_bind, _, guard_pc = guard_entry
    if guard_bind != image.STB_GLOBAL:
        raise ValueError(
            f"checked_entry_not_exported: {packet_protected.GUARD} has binding {guard_bind}, expected STB_GLOBAL",
        )

    raw_entry = symtab.get(packet_protected.RAW)
    if raw_entry is None:
        raise ValueError(f"protected-entry ELF omits {packet_protected.RAW}")
    raw_bind, _, raw_pc = raw_entry
    if raw_bind != STB_LOCAL:
        raise ValueError(
            f"raw_entry_exported: {packet_protected.RAW} has binding {raw_bind} (STB_GLOBAL), expected STB_LOCAL",
        )
    if guard_pc >= raw_pc:
        raise ValueError(f"invalid layout: {packet_protected.GUARD} ({guard_pc:#x}) >= {packet_protected.RAW} ({raw_pc:#x})")
    return {
        "guard_symbol": packet_protected.GUARD,
        "guard_bind": "STB_GLOBAL",
        "guard_pc": guard_pc,
        "raw_symbol": packet_protected.RAW,
        "raw_bind": "STB_LOCAL",
        "raw_pc": raw_pc,
    }


def check_scalar_profile(
    elf_bytes: bytes,
    *,
    allowed_rows: tuple[dialect.Row, ...] = SCALAR_ENTRY_ROWS,
) -> int:
    """Verify every 32-bit executable word in `.text` (including untaken branches) matches `allowed_rows`."""
    text = first_slice._linked_text(elf_bytes)
    if len(text) % 4:
        raise ValueError("protected-entry executable text ends within an instruction")
    for at in range(0, len(text), 4):
        word, = struct.unpack_from("<I", text, at)
        if not any(dialect.matches_encoding(row, word) for row in allowed_rows):
            pc = cd.asm.TEXT_BASE + at
            raise ValueError(
                f"protected-entry instruction {word:#010x} at PC {pc:#x} is outside the scalar instruction profile",
            )
    return len(text) // 4


def patch_cold_branch_word(
    elf_bytes: bytes,
    labels: dict[str, tuple[str, int]],
    word: int = first_slice.SCALAR_COLD_BRANCH_WORD,
) -> tuple[bytes, int]:
    """Patch `word` into the untaken `REFUSE` branch instruction of a passing ELF."""
    refuse_pc = labels[packet_protected.REFUSE][1]
    phoff = struct.unpack_from("<Q", elf_bytes, 32)[0]
    text_file_offset = struct.unpack_from("<Q", elf_bytes, phoff + 8)[0]
    site = text_file_offset + (refuse_pc - cd.asm.TEXT_BASE)
    expected_refuse_word = dialect.encode("addiw", [10, 0, packet_protected.REFUSAL], refuse_pc)
    actual_word, = struct.unpack_from("<I", elf_bytes, site)
    if actual_word != expected_refuse_word:
        raise ValueError(
            f"cold-branch mutation expected {expected_refuse_word:#010x} at {refuse_pc:#x}, got {actual_word:#010x}",
        )
    mutated = elf_bytes[:site] + struct.pack("<I", word) + elf_bytes[site + 4:]
    return mutated, refuse_pc


def verify_refusal_trace(
    case_name: str,
    records: list[str],
    symbols: dict[str, tuple[str, int]],
) -> dict[str, object]:
    """Check scalar effects up to the specified failure, then the exact refusal and return."""
    case = _CASE_BY_NAME.get(case_name)
    if case is None or case.fault is None or case.expect_raw:
        raise ValueError(f"{case_name}: expected a malformed-capability case")
    guard = symbols[packet_protected.GUARD][1]
    refused = symbols[packet_protected.REFUSE][1]
    raw = symbols[packet_protected.RAW][1]
    resume = symbols[packet_protected.RESUME][1]
    call_word = dialect.encode("cjalr", [1, 14, 0], resume - 4)
    return_word = dialect.encode("cjalr", [0, 1, 0], 0)

    boundary: list[int] = []
    registers: dict[int, tuple[int, int]] = {}
    sentry: tuple[int, int] | None = None
    sentry_used: tuple[int, int] | None = None
    previous_pc = previous_word = None
    guard_steps: list[tuple[int, int, tuple[str, ...]]] = []
    guard_cursor = 0
    guard_steps_executed = 0
    refusal_result: tuple[int, int] | None = None
    frame: int | None = None

    for instruction, effects in packet_entry._instructions(records):
        _, pc_text, word_text = instruction.split()
        pc, word = int(pc_text, 16), int(word_text, 16)
        if pc == raw:
            raise ValueError(f"{case_name}: refusal case reached RAW entry at {raw:#x}")
        if pc in (guard, refused, resume):
            boundary.append(pc)
        in_guard = boundary in ([guard], [guard, refused])

        if pc == guard:
            tag14, bits14 = registers.get(14, (0, 0))
            sentry = registers.get(1, (0, 0))
            if (
                (previous_pc, previous_word) != (resume - 4, call_word)
                or tag14 != 1
                or (bits14 & packet_entry.CURSOR_MASK) != guard
                or sentry[0] != 1
                or (sentry[1] & packet_entry.CURSOR_MASK) != resume
            ):
                raise ValueError(f"{case_name}: caller did not enter GUARD via sealed capability call")
            tag2, cap2 = registers.get(2, (0, 0))
            if tag2 != 1:
                raise ValueError(f"{case_name}: caller stack capability is missing")
            frame = cap2 & packet_entry.CURSOR_MASK
            if frame % 8 or frame + packet_protected.FRAME > packet_entry.CURSOR_MASK + 1:
                raise ValueError(f"{case_name}: caller frame leaves the aligned address range")
            guard_steps = list(packet_protected._guard_steps(symbols, frame, fault=case.fault))
            guard_cursor = 0

        if pc == resume:
            if previous_word != return_word or sentry is None or sentry_used != sentry or registers.get(1) != sentry:
                raise ValueError(f"{case_name}: refusal did not return through original link capability")
            refusal_result = registers.get(10)

        if in_guard:
            if any(effect.startswith(("R ", "W ")) for effect in effects):
                raise ValueError(f"{case_name}: guard touched memory on refusal path")
            if guard_cursor >= len(guard_steps) or guard_steps[guard_cursor][:2] != (pc, word):
                raise ValueError(f"{case_name}: unexpected guard or refusal instruction at {pc:#x}")
            if tuple(effects) != guard_steps[guard_cursor][2]:
                raise ValueError(f"{case_name}: unexpected scalar effects at {pc:#x}")
            guard_cursor += 1
            if boundary == [guard]:
                guard_steps_executed += 1

        sentry_used = registers.get(1)
        previous_pc, previous_word = pc, word
        for effect in effects:
            parts = effect.split()
            if parts[0] == "T":
                raise ValueError(f"{case_name}: protected entry trapped")
            if parts[0] == "X":
                registers[int(parts[1])] = (int(parts[2]), int(parts[3], 16))

    if boundary != [guard, refused, resume]:
        raise ValueError(f"{case_name}: expected boundary [guard, refused, resume], got {boundary!r}")
    if guard_cursor != len(guard_steps):
        raise ValueError(f"{case_name}: incomplete refusal path")
    if refusal_result != (0, packet_protected.REFUSAL):
        raise ValueError(f"{case_name}: expected return code {packet_protected.REFUSAL} in a0, got {refusal_result!r}")
    return {
        "guard_pc": guard,
        "refusal_pc": refused,
        "resume_pc": resume,
        "raw_reached": False,
        "guard_steps_executed": guard_steps_executed,
        "guard_memory_events": 0,
        "return_code": packet_protected.REFUSAL,
        "frame_address": frame,
    }


def _resolve_sail(
    simulator_path: Path | None,
    profile_path: Path | None,
) -> tuple[Path, Path] | None:
    target = env.freehold_target()
    build = Path("/root/build") / target.model_tree
    default_simulator = build / "c_emulator/sail_riscv_sim"
    default_profile = build / target.profile_config
    if simulator_path is not None or profile_path is not None:
        sim = simulator_path
        prof = profile_path
        if sim is None or prof is None:
            loaded = env.load(toolchain=False)
            if sim is None:
                sim = loaded.simulator if loaded.simulator.is_file() else default_simulator
            if prof is None:
                prof = loaded.profile if loaded.profile.is_file() else default_profile
        if not sim.is_file() or not os.access(sim, os.X_OK):
            raise ValueError(f"executable Sail simulator not found at {sim}")
        if not prof.is_file() or not os.access(prof, os.R_OK):
            raise ValueError(f"readable Sail profile configuration not found at {prof}")
        return sim.resolve(), prof.resolve()

    loaded = env.load(toolchain=False)
    if (loaded.simulator.is_file() and os.access(loaded.simulator, os.X_OK)
            and loaded.profile.is_file() and os.access(loaded.profile, os.R_OK)):
        return loaded.simulator.resolve(), loaded.profile.resolve()
    if (default_simulator.is_file() and os.access(default_simulator, os.X_OK)
            and default_profile.is_file() and os.access(default_profile, os.R_OK)):
        return default_simulator.resolve(), default_profile.resolve()
    return None


def localize_component_exports(stream: str) -> tuple[str, tuple[str, ...]]:
    """Strip `.globl`/`.global` directives from a compiled component before linking behind GUARD."""
    localized: set[str] = set()
    kept_lines: list[str] = []
    for raw in stream.splitlines(keepends=True):
        text = raw.split("#", 1)[0].split("//", 1)[0].strip()
        matched = _GLOBL_RE.match(text)
        if matched is not None:
            for token in matched.group(1).split(","):
                sym = token.strip()
                if sym:
                    localized.add(sym)
            continue
        kept_lines.append(raw)
    return "".join(kept_lines), tuple(sorted(localized))


def _compile_raw_component(root: Path, ccomp: Path | None, workdir: Path) -> tuple[str, bool]:
    if ccomp is None:
        return raw_stub_assembly(export_raw_entry=False), False
    prepared = root / first_slice.EXAMPLE
    source = prepared.read_bytes()
    with holdfast_parser.cached_build(root) as compiled_parser:
        parsed = holdfast_parser.parse_source(compiled_parser, source, surface=True)
    generated = first_slice.lower_protected_component(source, parsed)
    component = workdir / "packet_component.c"
    component.write_text(generated, encoding="utf-8", newline="\n")
    compiled = cd.compile_c([str(ccomp), env.typed_ccomp_flag(), "-dclight"], component, workdir / "compiler")
    if compiled.stream is None:
        raise ValueError(f"packet protected component compilation failed: {compiled.output}")
    if f"{packet_protected.RAW}:" not in compiled.stream:
        raise ValueError(f"compiled packet component omitted {packet_protected.RAW}")
    localized_stream, _ = localize_component_exports(compiled.stream)
    return localized_stream, True


def _run_sail_case(
    simulator: Path,
    profile: Path,
    elf_path: Path,
    workdir: Path,
    elf_bytes: bytes,
) -> tuple[list[str], dict[str, object]]:
    processes: list[dict[str, object]] = []
    cd.run_image(
        [str(simulator)], profile, elf_path, workdir,
        inst_limit=packet_protected.INSTRUCTION_LIMIT, observations=processes,
    )
    if len(processes) != 1:
        raise ValueError(f"Sail simulator produced no transcript for {elf_path.name}")
    log_path = workdir / f"{elf_path.stem}.sail.log"
    returncode = processes[0].get("returncode")
    if not isinstance(returncode, int):
        raise TypeError(f"Sail simulator exit code missing for {elf_path.name}")
    verdict, htif, records = first_slice.validate_simulator_transcript(
        log_path.read_text(encoding="utf-8"), returncode, text=first_slice._linked_text(elf_bytes),
    )
    if (verdict, htif) != ("pass", 0):
        raise ValueError(f"Sail execution failed for {elf_path.stem}: verdict={verdict}, htif={htif}")
    return records, processes[0]


def entry_bridge_proof_audit(root: Path, *, replay_rocq: bool) -> dict[str, object]:
    """Bind the abstract guard-to-layout proof, independent of machine tools."""
    units = []
    for source_path in (PACKET_ENTRY_EXCLUSION_V, PACKET_SPAN_LAYOUT_V, PACKET_ENTRY_BRIDGE_V):
        path = root / "tools" / "rocq" / source_path.name
        raw = path.read_bytes()
        source_text = raw.decode("utf-8")
        solver_ledger.check_kernel_profile(source_text)
        if ledger := solver_ledger.ledger(source_text):
            raise ValueError(f"{path.name} must declare zero axioms, found {ledger}")
        units.append((path.name, raw))
    axioms: list[str] = []
    if replay_rocq:
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            units,
            audit_imports=("packet_entry_bridge",),
            theorem_refs=[f"PacketEntryBridge.{name}"
                          for name in (*PACKET_ENTRY_BRIDGE_THEOREMS, *PACKET_STORE_HISTORY_THEOREMS)],
            module_name="PacketEntryBridge",
            audit_filename="AuditPacketEntryBridge.v",
            prefix="holdfast-packet-entry-bridge-rocq-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in PacketEntryBridge: {axioms}")
    return {
        "rocq_verified": replay_rocq,
        "axioms": axioms,
        "theorems": list(PACKET_ENTRY_BRIDGE_THEOREMS),
        "unit_sha256": {name: sha256_bytes(raw) for name, raw in units},
        "premises": list(PACKET_ENTRY_BRIDGE_PREMISES),
        "store_history": {
            "theorems": list(PACKET_STORE_HISTORY_THEOREMS),
            "premises": [
                "decoded_tag_seal_and_permissions", "36_bit_address_bounds",
                "exact_pre_entry_store_history", "successful_destination_and_packet_decoding",
            ],
        },
        "deployed_claims_closed": False,
    }


def audit_packet_entry(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    simulator_path: Path | None = None,
    profile_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Run the Q25ap/Q25aq protected-entry audit across Rocq, ELF encoding/symtab, scalar profile, and Sail."""
    rocq_source = PACKET_ENTRY_EXCLUSION_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    if ledger := solver_ledger.ledger(rocq_source):
        raise ValueError(f"packet_entry_exclusion.v must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            [("packet_entry_exclusion.v", rocq_source.encode("utf-8"))],
            audit_imports=("packet_entry_exclusion",),
            theorem_refs=[f"PacketEntryExclusion.{name}" for name in PACKET_ENTRY_EXCLUSION_THEOREMS],
            module_name="PacketEntryExclusion",
            audit_filename="AuditPacketEntryExclusion.v",
            prefix="holdfast-packet-entry-audit-rocq-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in PacketEntryExclusion: {axioms}")
        rocq_verified = True

    entry_bridge = entry_bridge_proof_audit(root, replay_rocq=replay_rocq)
    ccomp = first_slice._resolve_ccomp(ccomp_path)
    sail = _resolve_sail(simulator_path, profile_path)
    target_paths = {"ccomp": ccomp, "simulator": sail[0] if sail else None, "profile": sail[1] if sail else None}

    def target_inputs() -> dict[str, dict[str, str]]:
        return {role: {"path": str(path), "sha256": file_sha256(path)}
                for role, path in target_paths.items() if path is not None}

    inputs = target_inputs()
    sail_executed = sail is not None
    allowed_rows = SCALAR_COMPILER_ROWS if ccomp is not None else SCALAR_ENTRY_ROWS

    case_reports: dict[str, dict[str, object]] = {}
    passing_short_elf: bytes | None = None
    passing_short_labels: dict[str, tuple[str, int]] | None = None
    passing_short_records: list[str] | None = None

    with tempfile.TemporaryDirectory(prefix="holdfast-packet-entry-audit-") as tmp:
        workdir = Path(tmp)
        raw_stream, ccomp_used = _compile_raw_component(root, ccomp, workdir)

        for case in ADVERSARIAL_CASES:
            stream = build_case_assembly(case.name, export_guard=True) + raw_stream
            elf_path = workdir / f"{case.name}.elf"
            labels: dict[str, tuple[str, int]] = {}
            elf_bytes = assemble_protected_elf(stream, case.name, elf_path, labels=labels)
            packet_protected.verify_guard_elf(elf_bytes, labels)
            symtab_report = audit_raw_entry_exclusion(elf_bytes)
            word_count = check_scalar_profile(elf_bytes, allowed_rows=allowed_rows)

            entry_report: dict[str, object] = {
                "expect_raw": case.expect_raw,
                "expected_return": case.expected_return,
                "fault_kind": case.fault_kind,
                "theorem_ref": case.theorem_ref,
                "elf_sha256": sha256_bytes(elf_bytes),
                "scalar_profile_words": word_count,
                "guard_verified": True,
                "symtab": symtab_report,
            }

            if sail is not None:
                simulator, profile = sail
                records, process = _run_sail_case(simulator, profile, elf_path, workdir, elf_bytes)
                if case.expect_raw:
                    observed = packet_protected.observe(case.name, records, labels)
                else:
                    observed = verify_refusal_trace(case.name, records, labels)
                entry_report["sail"] = {
                    "observed": observed,
                    "trace_digest": commit_trace.digest(records),
                    "returncode": process["returncode"],
                }
                if case.name == "short":
                    passing_short_records = records

            if case.name == "short":
                passing_short_elf = elf_bytes
                passing_short_labels = dict(labels)
            case_reports[case.name] = entry_report

        # Raw-entry export negative control: mark RAW .globl and assert refusal with raw_entry_exported.
        bad_raw_stream = (
            build_case_assembly("short", export_guard=True)
            + raw_stub_assembly(export_raw_entry=True)
        )
        bad_raw_elf = assemble_protected_elf(bad_raw_stream, "short_raw_exported", workdir / "short_raw_exported.elf")
        try:
            audit_raw_entry_exclusion(bad_raw_elf)
        except ValueError as err:
            if "raw_entry_exported" not in str(err):
                raise ValueError(f"raw-entry negative control failed with unexpected error: {err}") from err
            raw_exclusion_control = {"refused": True, "reason": str(err)}
        else:
            raise ValueError("raw-entry negative control unexpectedly passed when RAW was exported as .globl")

        # Cold-branch scalar-profile negative control (Q25aq): patch 0x022180D7 into untaken REFUSE word.
        if passing_short_elf is None or passing_short_labels is None:
            raise AssertionError("short baseline ELF was not constructed")
        mutated_elf, cold_pc = patch_cold_branch_word(
            passing_short_elf, passing_short_labels, first_slice.SCALAR_COLD_BRANCH_WORD,
        )
        try:
            check_scalar_profile(mutated_elf, allowed_rows=allowed_rows)
        except ValueError as err:
            message = str(err)
            if f"{cold_pc:#x}" not in message or f"{first_slice.SCALAR_COLD_BRANCH_WORD:#010x}" not in message:
                raise ValueError(f"cold-branch scanner error omitted PC or encoding: {message}") from err
            cold_branch_error = message
        else:
            raise ValueError("cold-branch scalar-profile control unexpectedly accepted 0x022180d7")

        cold_sail_trace_matches: bool | None = None
        if sail is not None:
            simulator, profile = sail
            mutated_path = workdir / "short_cold_branch.elf"
            mutated_path.write_bytes(mutated_elf)
            mutated_records, _ = _run_sail_case(simulator, profile, mutated_path, workdir, mutated_elf)
            if mutated_records != passing_short_records:
                raise ValueError("cold-branch mutation altered the passing Sail execution trace")
            cold_sail_trace_matches = True

    if inputs != target_inputs():
        raise ValueError("packet entry target tools changed during the audit")
    return {
        "schema": 1,
        "item": "Q25ap",
        "related_items": ["Q25ap", "Q25aq"],
        "production_admission": False,
        "sail_executed": sail_executed,
        "sail_producers": {role: inputs[role] for role in ("simulator", "profile")} if sail else None,
        "ccomp_used": ccomp_used,
        "ccomp_producer": inputs.get("ccomp"),
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(PACKET_ENTRY_EXCLUSION_THEOREMS),
        "entry_bridge": entry_bridge,
        "cases": case_reports,
        "raw_entry_exclusion": {
            "guard_binding": "STB_GLOBAL",
            "raw_binding": "STB_LOCAL",
            "negative_control": raw_exclusion_control,
        },
        "cold_branch_control": {
            "pc": cold_pc,
            "pc_hex": f"{cold_pc:#x}",
            "word": first_slice.SCALAR_COLD_BRANCH_WORD,
            "word_hex": f"{first_slice.SCALAR_COLD_BRANCH_WORD:#010x}",
            "scanner_refused": True,
            "scanner_error": cold_branch_error,
            "sail_passing_trace_matches": cold_sail_trace_matches,
        },
        "open_blockers": {
            "deployed_installation": "Protected-entry service and toolchain are not installed on a deployed target",
            "Q35*": "FreeHold kernel and capability obligations remain external and open",
            "Q39": "FreeHold integration obligations remain external and open",
            "Q25am": "Machine-logic operational adequacy on qualified canonical Sail remains open",
            "Q25an": "Concrete CHERI-RISC-V byte, frame, initialization, and scoped-resource laws over canonical Sail remain open",
            "Q25ao": "Compilation preservation remains open",
            "Q25ap": "Contextual security preservation at the installed purecap service endpoint remains open",
            "Q25aq": "Independently checked TAL and exact-image admission receipt remains open",
        },
    }


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for the Q25ap/Q25aq protected-entry audit."""
    parser = argparse.ArgumentParser(description="Audit protected packet entry exclusion, guards, and scalar profile.")
    parser.add_argument("--ccomp", type=Path, default=None, help="Path to FreeHold typed CompCert executable")
    parser.add_argument("--simulator", type=Path, default=None, help="Path to sail_riscv_sim executable")
    parser.add_argument("--profile", type=Path, default=None, help="Path to the FreeHold scalar profile")
    parser.add_argument("--no-rocq", dest="replay_rocq", action="store_false", help="Skip Rocq/rocqchk replay")
    args = parser.parse_args(argv)
    root = Path(__file__).resolve().parents[2]
    report = audit_packet_entry(
        root,
        ccomp_path=args.ccomp,
        simulator_path=args.simulator,
        profile_path=args.profile,
        replay_rocq=args.replay_rocq,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
