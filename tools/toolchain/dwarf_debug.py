# SPDX-License-Identifier: Apache-2.0
"""Emit and verify ELF64 RISC-V DWARF v4 sidecars for exact packet images.
Non-allocatable sections (SHF_ALLOC = 0) keep debug data outside execution SRAM.
Bind the executable and manifest with a SHA-256 .note.gnu.build-id (R-13-010c).
"""

import json
import re
import struct
import subprocess
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path
from typing import Final, cast

from elftools.common.exceptions import DWARFError, ELFError
from elftools.construct import ConstructError
from elftools.dwarf.callframe import FDE
from elftools.dwarf.enums import ENUM_DW_AT, ENUM_DW_TAG
from elftools.elf.constants import SH_FLAGS
from elftools.elf.elffile import ELFFile
from elftools.elf.sections import NoteSection

from cheriasm import image
from toolchain import asm, compiler_diff, dialect, first_slice, simulator_debug
from toolchain.atomic import publish_report
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes
from toolchain.jsonutil import exceeds_nesting, finite_float, unique_object

CONTROLS: Final[tuple[str, ...]] = simulator_debug.CONTROLS
MANIFEST_SCHEMA: Final = "holdfast-dwarf-sidecar-v1"
DWARF_VERSION: Final = 4
# Documented user-range DWARF language code (DW_LANG_lo_user + 0x48).
HOLDFAST_DW_LANG: Final = 0x8048

SHT_NULL: Final = 0
SHT_PROGBITS: Final = 1
SHT_STRTAB: Final = 3
SHT_NOTE: Final = 7
SHF_ALLOC: Final = image.SHF_ALLOC
NT_GNU_BUILD_ID: Final = 3

MAX_FILE_BYTES: Final = 16 * 1024 * 1024
MAX_SECTION_BYTES: Final = 8 * 1024 * 1024
MAX_MANIFEST_BYTES: Final = 1 * 1024 * 1024
MAX_MANIFEST_DEPTH: Final = 16
MAX_READELF_BYTES: Final = 4 * 1024 * 1024

# DWARF v4 tags, attributes, forms, encodings, and CFA opcodes.
DW_TAG_LEXICAL_BLOCK: Final = 0x0B
DW_TAG_COMPILE_UNIT: Final = 0x11
DW_TAG_BASE_TYPE: Final = 0x24
DW_TAG_SUBPROGRAM: Final = 0x2E
DW_TAG_VARIABLE: Final = 0x34

DW_CHILDREN_NO: Final = 0x00
DW_CHILDREN_YES: Final = 0x01

DW_AT_LOCATION: Final = 0x02
DW_AT_NAME: Final = 0x03
DW_AT_BYTE_SIZE: Final = 0x0B
DW_AT_STMT_LIST: Final = 0x10
DW_AT_LOW_PC: Final = 0x11
DW_AT_HIGH_PC: Final = 0x12
DW_AT_LANGUAGE: Final = 0x13
DW_AT_COMP_DIR: Final = 0x1B
DW_AT_PRODUCER: Final = 0x25
DW_AT_DECL_COLUMN: Final = 0x39
DW_AT_DECL_FILE: Final = 0x3A
DW_AT_DECL_LINE: Final = 0x3B
DW_AT_ENCODING: Final = 0x3E
DW_AT_FRAME_BASE: Final = 0x40
DW_AT_TYPE: Final = 0x49

DW_FORM_ADDR: Final = 0x01
DW_FORM_DATA2: Final = 0x05
DW_FORM_DATA1: Final = 0x0B
DW_FORM_STRP: Final = 0x0E
DW_FORM_REF4: Final = 0x13
DW_FORM_SEC_OFFSET: Final = 0x17
DW_FORM_EXPRLOC: Final = 0x18

DW_ATE_ADDRESS: Final = 0x01
DW_ATE_UNSIGNED: Final = 0x07

DW_OP_REG0: Final = 0x50
DW_OP_CALL_FRAME_CFA: Final = 0x9C

DW_LNS_COPY: Final = 1
DW_LNS_ADVANCE_PC: Final = 2
DW_LNS_ADVANCE_LINE: Final = 3
DW_LNS_SET_COLUMN: Final = 5
DW_LNE_END_SEQUENCE: Final = 1
DW_LNE_SET_ADDRESS: Final = 2

DW_CFA_NOP: Final = 0x00
DW_CFA_ADVANCE_LOC4: Final = 0x04
DW_CFA_DEF_CFA: Final = 0x0C
DW_CFA_DEF_CFA_OFFSET: Final = 0x0E
DW_CFA_ADVANCE_LOC: Final = 0x40
DW_CFA_OFFSET: Final = 0x80
DW_CFA_RESTORE: Final = 0xC0

_REQUIRED_DEBUG_SECTIONS: Final[tuple[str, ...]] = (
    ".debug_abbrev",
    ".debug_info",
    ".debug_line",
    ".debug_str",
    ".debug_frame",
)

_DEBUG_SECTION_PREFIX: Final = ".debug_"


@dataclass(frozen=True)
class LineEntry:
    """One DWARF line mapping from a `.text` PC to a 1-based source location."""

    pc: int
    line: int
    column: int


@dataclass(frozen=True)
class SubprogramInfo:
    """One subprogram range in `.text`."""

    name: str
    low_pc: int
    high_pc: int
    decl_line: int


@dataclass(frozen=True)
class VariableInfo:
    """One declared variable (either live in a register or erased/locationless)."""

    name: str
    type_name: str
    decl_line: int
    decl_col: int
    reg: int | None
    scope: str
    erased: bool
    reason: str = ""


@dataclass(frozen=True)
class DwarfBundle:
    """Emitted executable, DWARF v4 debug sidecar, source, and bound manifest."""

    control: str
    executable_path: Path
    sidecar_path: Path
    manifest_path: Path
    source_path: Path
    source: str
    executable_sha256: str
    sidecar_sha256: str
    source_sha256: str
    text_addr: int
    text_size: int
    entry: int
    subprograms: tuple[SubprogramInfo, ...]
    line_entries: tuple[LineEntry, ...]
    variables: tuple[VariableInfo, ...]


@dataclass(frozen=True)
class _SidecarSection:
    name: str
    sh_type: int
    sh_flags: int
    sh_addr: int
    sh_addralign: int
    data: bytes


class _DebugStr:
    def __init__(self) -> None:
        self._offsets: dict[str, int] = {}
        self.blob = bytearray()

    def add(self, text: str) -> int:
        if "\0" in text:
            raise ValueError(f"DWARF string contains NUL: {text!r}")
        existing = self._offsets.get(text)
        if existing is not None:
            return existing
        offset = len(self.blob)
        self._offsets[text] = offset
        self.blob += text.encode("utf-8") + b"\0"
        return offset


def _encode_uleb128(value: int) -> bytes:
    if value < 0:
        raise ValueError(f"ULEB128 requires non-negative integer, got {value}")
    out = bytearray()
    while True:
        byte = value & 0x7F
        value >>= 7
        if value:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            return out.take_bytes()


def _encode_sleb128(value: int) -> bytes:
    out = bytearray()
    while True:
        byte = value & 0x7F
        value >>= 7
        done = (value == 0 and (byte & 0x40) == 0) or (value == -1 and (byte & 0x40) != 0)
        if not done:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            return out.take_bytes()


def _decode_uleb128(data: bytes, offset: int) -> tuple[int, int]:
    result = 0
    shift = 0
    at = offset
    while True:
        if at >= len(data):
            raise ValueError("truncated ULEB128 in DWARF section")
        if shift >= 70:
            raise ValueError("overlong ULEB128 in DWARF section")
        byte = data[at]
        at += 1
        result |= (byte & 0x7F) << shift
        if (byte & 0x80) == 0:
            return result, at
        shift += 7


def _decode_sleb128(data: bytes, offset: int) -> tuple[int, int]:
    result = 0
    shift = 0
    at = offset
    while True:
        if at >= len(data):
            raise ValueError("truncated SLEB128 in DWARF section")
        if shift >= 70:
            raise ValueError("overlong SLEB128 in DWARF section")
        byte = data[at]
        at += 1
        result |= (byte & 0x7F) << shift
        shift += 7
        if (byte & 0x80) == 0:
            if byte & 0x40:
                result |= -(1 << shift)
            return result, at


def _instruction_column(raw_line: str) -> int:
    """Return 1-based column of the instruction mnemonic on an assembly line."""
    without_comment = asm.without_comment(raw_line)
    pos = 0
    while pos < len(without_comment):
        while pos < len(without_comment) and without_comment[pos] in " \t":
            pos += 1
        label = asm.LABEL_RE.match(without_comment[pos:])
        if not label:
            break
        pos += label.end()
    while pos < len(without_comment) and without_comment[pos] in " \t":
        pos += 1
    return pos + 1


def _find_line(lines: list[str], prefix: str, *, fallback: int) -> int:
    for idx, raw in enumerate(lines, 1):
        if raw.strip().startswith(prefix):
            return idx
    return fallback


def _collect_assembly_metadata(
    control: str,
) -> tuple[
    str,
    list[image.Section],
    dict[str, tuple[str, int]],
    int,
    tuple[SubprogramInfo, ...],
    tuple[LineEntry, ...],
    tuple[VariableInfo, ...],
    int,
    int,
    int | None,
]:
    if control not in CONTROLS:
        raise ValueError(f"unsupported assembly control: {control!r}")
    source = compiler_diff.compose(first_slice._purecap_cheri_asm_stream(control))
    assembly = asm.Assembler(source)
    sections, symbols, entry = assembly.assemble(record_sites=False)
    text = next(section for section in sections if section.name == ".text")
    text_addr = text.addr
    text_end = text_addr + len(text.data)
    source_lines = source.splitlines()

    entries: list[LineEntry] = []
    for item in assembly.items:
        if item.kind == "insn" and item.section == ".text":
            col = _instruction_column(source_lines[item.line - 1])
            entries.extend(
                LineEntry(pc=pc, line=item.line, column=col)
                for pc in range(item.address, item.address + item.size, 4)
            )

    label_lines: dict[str, int] = {
        item.text: item.line
        for item in assembly.items
        if item.kind == "label" and item.section == ".text"
    }
    ordered_names = sorted(
        ("_start", "__holdfast_handler", "main"),
        key=lambda name: symbols[name][1],
    )
    subprograms: list[SubprogramInfo] = []
    for index, name in enumerate(ordered_names):
        low_pc = symbols[name][1]
        high_pc = symbols[ordered_names[index + 1]][1] if index + 1 < len(ordered_names) else text_end
        subprograms.append(
            SubprogramInfo(
                name=name,
                low_pc=low_pc,
                high_pc=high_pc,
                decl_line=label_lines[name],
            )
        )

    main_info = next(sp for sp in subprograms if sp.name == "main")
    start_info = next(sp for sp in subprograms if sp.name == "_start")
    handler_info = next(sp for sp in subprograms if sp.name == "__holdfast_handler")

    # Lexical block inside `main` covering the narrowed PayloadView region.
    narrow_item = next(
        (
            item
            for item in assembly.items
            if item.kind == "insn"
            and item.section == ".text"
            and item.text == "cincoffsetimm"
            and item.args[:2] == ["c13", "c12"]
        ),
        None,
    )
    block_low_pc = narrow_item.address if narrow_item is not None else main_info.low_pc
    block_high_pc = symbols.get("__slice_ret", (".text", main_info.high_pc))[1]
    if block_high_pc <= block_low_pc:
        block_high_pc = main_info.high_pc

    cgetlen_item = next(
        (
            item
            for item in assembly.items
            if item.kind == "insn"
            and item.section == ".text"
            and item.text == "cgetlen"
            and item.args == ["t0", "c13"]
        ),
        None,
    )

    cgetlen_line = cgetlen_item.line if cgetlen_item is not None else main_info.decl_line
    cgetlen_col = _instruction_column(source_lines[cgetlen_line - 1])
    narrow_line = narrow_item.line if narrow_item is not None else main_info.decl_line
    narrow_col = _instruction_column(source_lines[narrow_line - 1])

    variables = (
        VariableInfo(
            name="root_cap",
            type_name="cheri_cap128",
            decl_line=_find_line(source_lines, "cmove   c4, c1", fallback=start_info.decl_line),
            decl_col=9,
            reg=dialect.REGISTERS["c4"],
            scope="_start",
            erased=False,
        ),
        VariableInfo(
            name="stack_cap",
            type_name="cheri_cap128",
            decl_line=_find_line(source_lines, "csetaddr csp, c4, t0", fallback=start_info.decl_line),
            decl_col=9,
            reg=dialect.REGISTERS["csp"],
            scope="_start",
            erased=False,
        ),
        VariableInfo(
            name="trap_cause",
            type_name="u64",
            decl_line=_find_line(source_lines, "csrr    t0, mcause", fallback=handler_info.decl_line),
            decl_col=9,
            reg=dialect.REGISTERS["t0"],
            scope="__holdfast_handler",
            erased=False,
        ),
        VariableInfo(
            name="dst",
            type_name="cheri_cap128",
            decl_line=_find_line(source_lines, "cmove   c12, c2", fallback=main_info.decl_line),
            decl_col=9,
            reg=dialect.REGISTERS["c12"],
            scope="main",
            erased=False,
        ),
        VariableInfo(
            name="pkt",
            type_name="cheri_cap128",
            decl_line=_find_line(source_lines, "cincoffsetimm c14, c2, 8", fallback=main_info.decl_line),
            decl_col=9,
            reg=dialect.REGISTERS["c14"],
            scope="main",
            erased=False,
        ),
        VariableInfo(
            name="payload_view",
            type_name="cheri_cap128",
            decl_line=narrow_line,
            decl_col=narrow_col,
            reg=dialect.REGISTERS["c13"],
            scope="main::payload_block",
            erased=False,
        ),
        VariableInfo(
            name="observed_len",
            type_name="u64",
            decl_line=cgetlen_line,
            decl_col=cgetlen_col,
            reg=dialect.REGISTERS["t0"],
            scope="main::payload_block",
            erased=False,
        ),
        VariableInfo(
            name="payload_proof",
            type_name="holdfast_ghost_proof",
            decl_line=narrow_line,
            decl_col=narrow_col,
            reg=None,
            scope="main::payload_block",
            erased=True,
            reason="erased_ghost_proof",
        ),
        VariableInfo(
            name="erased_bounds_witness",
            type_name="holdfast_ghost_proof",
            decl_line=cgetlen_line,
            decl_col=cgetlen_col,
            reg=None,
            scope="main::payload_block",
            erased=True,
            reason="optimized_away",
        ),
    )

    # Locate main's epilogue `lc c1, 16(c2)` if present for accurate CFA restore.
    epilogue_lc_pc: int | None = None
    for item in assembly.items:
        if (
            item.kind == "insn"
            and item.section == ".text"
            and item.address >= main_info.low_pc
            and item.text == "lc"
            and item.args == ["c1", "16(c2)"]
        ):
            epilogue_lc_pc = item.address
            break

    return (
        source,
        sections,
        symbols,
        entry,
        tuple(subprograms),
        tuple(entries),
        variables,
        block_low_pc,
        block_high_pc,
        epilogue_lc_pc,
    )


def _build_debug_abbrev() -> bytes:
    """Build DWARF v4 `.debug_abbrev` section bytes."""
    specs: list[tuple[int, int, int, list[tuple[int, int]]]] = [
        (
            1,
            DW_TAG_COMPILE_UNIT,
            DW_CHILDREN_YES,
            [
                (DW_AT_PRODUCER, DW_FORM_STRP),
                (DW_AT_LANGUAGE, DW_FORM_DATA2),
                (DW_AT_NAME, DW_FORM_STRP),
                (DW_AT_COMP_DIR, DW_FORM_STRP),
                (DW_AT_LOW_PC, DW_FORM_ADDR),
                (DW_AT_HIGH_PC, DW_FORM_ADDR),
                (DW_AT_STMT_LIST, DW_FORM_SEC_OFFSET),
            ],
        ),
        (
            2,
            DW_TAG_BASE_TYPE,
            DW_CHILDREN_NO,
            [
                (DW_AT_NAME, DW_FORM_STRP),
                (DW_AT_ENCODING, DW_FORM_DATA1),
                (DW_AT_BYTE_SIZE, DW_FORM_DATA1),
            ],
        ),
        (
            3,
            DW_TAG_SUBPROGRAM,
            DW_CHILDREN_YES,
            [
                (DW_AT_NAME, DW_FORM_STRP),
                (DW_AT_DECL_FILE, DW_FORM_DATA1),
                (DW_AT_DECL_LINE, DW_FORM_DATA2),
                (DW_AT_LOW_PC, DW_FORM_ADDR),
                (DW_AT_HIGH_PC, DW_FORM_ADDR),
                (DW_AT_FRAME_BASE, DW_FORM_EXPRLOC),
            ],
        ),
        (
            4,
            DW_TAG_LEXICAL_BLOCK,
            DW_CHILDREN_YES,
            [
                (DW_AT_LOW_PC, DW_FORM_ADDR),
                (DW_AT_HIGH_PC, DW_FORM_ADDR),
            ],
        ),
        (
            5,
            DW_TAG_VARIABLE,
            DW_CHILDREN_NO,
            [
                (DW_AT_NAME, DW_FORM_STRP),
                (DW_AT_DECL_FILE, DW_FORM_DATA1),
                (DW_AT_DECL_LINE, DW_FORM_DATA2),
                (DW_AT_DECL_COLUMN, DW_FORM_DATA2),
                (DW_AT_TYPE, DW_FORM_REF4),
                (DW_AT_LOCATION, DW_FORM_EXPRLOC),
            ],
        ),
        (
            6,
            DW_TAG_VARIABLE,
            DW_CHILDREN_NO,
            [
                (DW_AT_NAME, DW_FORM_STRP),
                (DW_AT_DECL_FILE, DW_FORM_DATA1),
                (DW_AT_DECL_LINE, DW_FORM_DATA2),
                (DW_AT_DECL_COLUMN, DW_FORM_DATA2),
                (DW_AT_TYPE, DW_FORM_REF4),
            ],
        ),
    ]
    out = bytearray()
    for code, tag, children, attrs in specs:
        out += _encode_uleb128(code)
        out += _encode_uleb128(tag)
        out.append(children)
        for attr_name, attr_form in attrs:
            out += _encode_uleb128(attr_name)
            out += _encode_uleb128(attr_form)
        out += b"\x00\x00"
    out.append(0)
    return out.take_bytes()


def _exprloc(expr: bytes) -> bytes:
    return _encode_uleb128(len(expr)) + expr


def _build_debug_info(
    source_name: str,
    text_addr: int,
    text_end: int,
    subprograms: tuple[SubprogramInfo, ...],
    variables: tuple[VariableInfo, ...],
    block_low_pc: int,
    block_high_pc: int,
    strtab: _DebugStr,
) -> bytes:
    """Build DWARF v4 `.debug_info` CU with subprograms, types, and live/erased variables."""
    body = bytearray()
    # DWARF v4 CU header fields following unit_length: version (u16), abbrev_offset (u32), addr_size (u8).
    body += struct.pack("<HIB", DWARF_VERSION, 0, 8)

    # Abbrev 1: DW_TAG_compile_unit
    body += _encode_uleb128(1)
    body += struct.pack("<I", strtab.add("HoldFast purecap DWARF v4 emitter"))
    body += struct.pack("<H", HOLDFAST_DW_LANG)
    body += struct.pack("<I", strtab.add(source_name))
    body += struct.pack("<I", strtab.add("."))
    body += struct.pack("<QQ", text_addr, text_end)
    body += struct.pack("<I", 0)

    type_offsets: dict[str, int] = {}
    for type_name, encoding, byte_size in (
        ("u64", DW_ATE_UNSIGNED, 8),
        ("cheri_cap128", DW_ATE_ADDRESS, 16),
        ("holdfast_ghost_proof", DW_ATE_UNSIGNED, 0),
    ):
        # CU-relative offset includes the 4-byte unit_length field.
        type_offsets[type_name] = 4 + len(body)
        body += _encode_uleb128(2)
        body += struct.pack("<IBB", strtab.add(type_name), encoding, byte_size)

    def emit_variable(var: VariableInfo) -> None:
        if var.erased:
            body.extend(_encode_uleb128(6))
            body.extend(struct.pack("<IBHHI", strtab.add(var.name), 1, var.decl_line, var.decl_col,
                                    type_offsets[var.type_name]))
        else:
            if var.reg is None or not 0 <= var.reg < 32:
                raise ValueError(f"live variable {var.name} has invalid register {var.reg}")
            body.extend(_encode_uleb128(5))
            body.extend(struct.pack("<IBHHI", strtab.add(var.name), 1, var.decl_line, var.decl_col,
                                    type_offsets[var.type_name]))
            body.extend(_exprloc(bytes([DW_OP_REG0 + var.reg])))

    for sp in subprograms:
        body += _encode_uleb128(3)
        body += struct.pack("<IBHQQ", strtab.add(sp.name), 1, sp.decl_line, sp.low_pc, sp.high_pc)
        body += _exprloc(bytes([DW_OP_CALL_FRAME_CFA]))

        for var in variables:
            if var.scope == sp.name:
                emit_variable(var)

        if sp.name == "main":
            body += _encode_uleb128(4)
            body += struct.pack("<QQ", block_low_pc, block_high_pc)
            for var in variables:
                if var.scope == "main::payload_block":
                    emit_variable(var)
            body.append(0)  # end lexical_block children

        body.append(0)  # end subprogram children

    body.append(0)  # end compile_unit children
    return struct.pack("<I", len(body)) + body


def _build_debug_line(
    source_name: str,
    source_size: int,
    entries: tuple[LineEntry, ...],
    text_end: int,
) -> bytes:
    """Build DWARF v4 `.debug_line` program mapping every `.text` PC to 1-based line & column."""
    header_body = bytearray()
    header_body += struct.pack("<BBBbBB", 1, 1, 1, -5, 14, 13)
    header_body += bytes((0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1))
    header_body += b"\0"  # empty include_directories
    header_body += source_name.encode("utf-8") + b"\0"
    header_body += _encode_uleb128(0) + _encode_uleb128(0) + _encode_uleb128(source_size)
    header_body += b"\0"  # end file_names

    prog = bytearray()
    cur_addr = 0
    cur_line = 1
    cur_col = 0
    for idx, entry in enumerate(entries):
        if idx == 0:
            prog += b"\x00" + _encode_uleb128(9) + bytes([DW_LNE_SET_ADDRESS]) + struct.pack("<Q", entry.pc)
        else:
            delta_pc = entry.pc - cur_addr
            if delta_pc < 0:
                raise ValueError("line entries must be sorted by PC")
            if delta_pc:
                prog.append(DW_LNS_ADVANCE_PC)
                prog += _encode_uleb128(delta_pc)
        cur_addr = entry.pc
        if entry.line != cur_line:
            prog.append(DW_LNS_ADVANCE_LINE)
            prog += _encode_sleb128(entry.line - cur_line)
            cur_line = entry.line
        if entry.column != cur_col:
            prog.append(DW_LNS_SET_COLUMN)
            prog += _encode_uleb128(entry.column)
            cur_col = entry.column
        prog.append(DW_LNS_COPY)

    if entries:
        end_delta = text_end - cur_addr
        if end_delta > 0:
            prog.append(DW_LNS_ADVANCE_PC)
            prog += _encode_uleb128(end_delta)
    prog += b"\x00\x01" + bytes([DW_LNE_END_SEQUENCE])

    header = struct.pack("<HI", DWARF_VERSION, len(header_body))
    unit_length = len(header) + len(header_body) + len(prog)
    return b"".join((struct.pack("<I", unit_length), header, header_body, prog))


def _pad_cfi(body: bytearray) -> bytes:
    rem = (4 + len(body)) % 8
    if rem:
        body += bytes([DW_CFA_NOP]) * (8 - rem)
    return struct.pack("<I", len(body)) + body


def _build_debug_frame(
    subprograms: tuple[SubprogramInfo, ...],
    epilogue_lc_pc: int | None,
) -> bytes:
    """Build DWARF v4 `.debug_frame` CIE and FDEs for `_start`, `__holdfast_handler`, and `main`."""
    out = bytearray()
    # CIE at offset 0.
    cie = bytearray()
    cie += struct.pack("<I", 0xFFFFFFFF)
    cie.append(DWARF_VERSION)
    cie += b"\0"  # augmentation
    cie += struct.pack("<BB", 8, 0)  # address_size=8, segment_selector_size=0
    cie += _encode_uleb128(1)   # code_alignment_factor
    cie += _encode_sleb128(-8)  # data_alignment_factor
    cie += _encode_uleb128(1)   # return_address_register = ra (x1)
    # Initial rule: CFA = sp (reg 2) + 0
    cie.append(DW_CFA_DEF_CFA)
    cie += _encode_uleb128(2)
    cie += _encode_uleb128(0)
    out += _pad_cfi(cie)

    for sp in subprograms:
        fde = bytearray()
        fde += struct.pack("<IQQ", 0, sp.low_pc, sp.high_pc - sp.low_pc)
        if sp.name == "main" and sp.high_pc - sp.low_pc >= 12:
            # Prologue: cincoffsetimm c2, c2, -32; sc c1, 16(c2)
            fde.append(DW_CFA_ADVANCE_LOC | 4)
            fde.append(DW_CFA_DEF_CFA_OFFSET)
            fde += _encode_uleb128(32)
            fde.append(DW_CFA_ADVANCE_LOC | 4)
            fde.append(DW_CFA_OFFSET | 1)
            fde += _encode_uleb128(2)  # ra at CFA - 16
            if epilogue_lc_pc is not None and epilogue_lc_pc > sp.low_pc + 8:
                delta = (epilogue_lc_pc + 4) - (sp.low_pc + 8)
                fde.append(DW_CFA_ADVANCE_LOC4)
                fde += struct.pack("<I", delta)
                fde.append(DW_CFA_RESTORE | 1)
                fde.append(DW_CFA_ADVANCE_LOC | 4)
                fde.append(DW_CFA_DEF_CFA_OFFSET)
                fde += _encode_uleb128(0)
        out += _pad_cfi(fde)

    return out.take_bytes()


def _build_gnu_build_id(exe_sha256_hex: str) -> bytes:
    digest = bytes.fromhex(exe_sha256_hex)
    if len(digest) != 32:
        raise ValueError("build-id requires 32-byte SHA-256 digest")
    return struct.pack("<III", 4, len(digest), NT_GNU_BUILD_ID) + b"GNU\0" + digest


def _sidecar_elf_bytes(entry: int, sections: list[_SidecarSection]) -> bytes:
    """Build an ELF64 RISC-V debug sidecar whose sections all stay outside execution SRAM."""
    for section in sections:
        if section.sh_flags & SHF_ALLOC:
            raise ValueError(f"debug sidecar section {section.name} must not set SHF_ALLOC")

    shstrtab = bytearray(b"\0")
    sh_names = [0]
    for section in sections:
        sh_names.append(len(shstrtab))
        shstrtab += section.name.encode("ascii") + b"\0"
    sh_names.append(len(shstrtab))
    shstrtab += b".shstrtab\0"

    all_sections = [*sections, _SidecarSection(".shstrtab", SHT_STRTAB, 0, 0, 1, shstrtab.take_bytes())]

    offset = image.EHDR_SIZE
    offsets: list[int] = []
    out = bytearray(image.EHDR_SIZE)
    for section in all_sections:
        align = max(1, section.sh_addralign)
        aligned = (offset + align - 1) // align * align
        out += b"\0" * (aligned - offset)
        offsets.append(aligned)
        out += section.data
        offset = aligned + len(section.data)

    shoff = (offset + 7) // 8 * 8
    out += b"\0" * (shoff - offset)

    shstrndx = len(all_sections)
    struct.pack_into(
        "<4sBBBBB7xHHIQQQIHHHHHH",
        out,
        0,
        b"\x7fELF",
        2,
        1,
        1,
        0,
        0,
        image.ET_EXEC,
        image.EM_RISCV,
        1,
        entry,
        0,
        shoff,
        0,
        image.EHDR_SIZE,
        0,
        0,
        image.SHDR_SIZE,
        len(all_sections) + 1,
        shstrndx,
    )

    out += bytes(image.SHDR_SIZE)  # null section header
    for idx, (section, sec_offset) in enumerate(zip(all_sections, offsets, strict=True), 1):
        out += struct.pack(
            "<IIQQQQIIQQ",
            sh_names[idx],
            section.sh_type,
            section.sh_flags,
            section.sh_addr,
            sec_offset,
            len(section.data),
            0,
            0,
            section.sh_addralign,
            0,
        )

    return out.take_bytes()


def emit_packet_debug_bundle(
    control: str,
    directory: Path,
    *,
    executable_path: Path | None = None,
    sidecar_path: Path | None = None,
    manifest_path: Path | None = None,
    source_path: Path | None = None,
) -> DwarfBundle:
    """Assemble `control`, emit its executable ELF, DWARF v4 `.debug.elf` sidecar, and bound manifest."""
    directory.mkdir(parents=True, exist_ok=True)
    (
        source,
        sections,
        symbols,
        entry,
        subprograms,
        line_entries,
        variables,
        block_low_pc,
        block_high_pc,
        epilogue_lc_pc,
    ) = _collect_assembly_metadata(control)

    exe_path = executable_path or (directory / f"packet-{control}.elf")
    dbg_path = sidecar_path or exe_path.with_name(f"{exe_path.name}.debug.elf")
    man_path = manifest_path or (directory / "manifest.json")
    src_path = source_path or (directory / f"packet-{control}.s")

    src_bytes = source.encode("utf-8")
    src_path.write_bytes(src_bytes)
    image.write_elf(exe_path, sections, symbols, entry)
    exe_bytes = exe_path.read_bytes()
    first_slice._check_purecap_control_image(exe_bytes)
    exe_sha256 = sha256_bytes(exe_bytes)
    source_sha256 = sha256_bytes(src_bytes)

    text_sec = next(section for section in sections if section.name == ".text")
    text_addr = text_sec.addr
    text_size = len(text_sec.data)
    text_end = text_addr + text_size

    strtab = _DebugStr()
    debug_abbrev = _build_debug_abbrev()
    debug_info = _build_debug_info(
        src_path.name,
        text_addr,
        text_end,
        subprograms,
        variables,
        block_low_pc,
        block_high_pc,
        strtab,
    )
    debug_line = _build_debug_line(src_path.name, len(src_bytes), line_entries, text_end)
    debug_frame = _build_debug_frame(subprograms, epilogue_lc_pc)
    build_id_note = _build_gnu_build_id(exe_sha256)

    sidecar_sections = [
        _SidecarSection(".note.gnu.build-id", SHT_NOTE, 0, 0, 4, build_id_note),
        _SidecarSection(".debug_abbrev", SHT_PROGBITS, 0, 0, 1, debug_abbrev),
        _SidecarSection(".debug_info", SHT_PROGBITS, 0, 0, 1, debug_info),
        _SidecarSection(".debug_line", SHT_PROGBITS, 0, 0, 1, debug_line),
        _SidecarSection(".debug_str", SHT_PROGBITS, 0, 0, 1, strtab.blob.take_bytes()),
        _SidecarSection(".debug_frame", SHT_PROGBITS, 0, 0, 8, debug_frame),
    ]
    dbg_path.write_bytes(_sidecar_elf_bytes(entry, sidecar_sections))
    sidecar_bytes = dbg_path.read_bytes()
    sidecar_sha256 = sha256_bytes(sidecar_bytes)

    manifest: dict[str, object] = {
        "schema": MANIFEST_SCHEMA,
        "control": control,
        "target": "riscv64-purecap-cheri",
        "abi": "purecap",
        "dwarf_version": DWARF_VERSION,
        "language_code": HOLDFAST_DW_LANG,
        "build_id": exe_sha256,
        "executable": {
            "name": exe_path.name,
            "size": len(exe_bytes),
            "sha256": exe_sha256,
            "entry": entry,
            "text_addr": text_addr,
            "text_size": text_size,
        },
        "sidecar": {
            "name": dbg_path.name,
            "size": len(sidecar_bytes),
            "sha256": sidecar_sha256,
        },
        "source": {
            "name": src_path.name,
            "size": len(src_bytes),
            "sha256": source_sha256,
            "lines": len(source.splitlines()),
        },
        "subprograms": [
            {"name": sp.name, "low_pc": sp.low_pc, "high_pc": sp.high_pc, "decl_line": sp.decl_line}
            for sp in subprograms
        ],
        "erased_variables": [
            {
                "name": var.name,
                "scope": var.scope,
                "decl_line": var.decl_line,
                "decl_col": var.decl_col,
                "reason": var.reason,
            }
            for var in variables
            if var.erased
        ],
        "line_count": len(line_entries),
    }
    publish_report(man_path, manifest)

    return DwarfBundle(
        control=control,
        executable_path=exe_path,
        sidecar_path=dbg_path,
        manifest_path=man_path,
        source_path=src_path,
        source=source,
        executable_sha256=exe_sha256,
        sidecar_sha256=sidecar_sha256,
        source_sha256=source_sha256,
        text_addr=text_addr,
        text_size=text_size,
        entry=entry,
        subprograms=subprograms,
        line_entries=line_entries,
        variables=variables,
    )


# ---------------------------------------------------------------------------
# Verification and decoding
# ---------------------------------------------------------------------------


def _read_bounded_file(path: Path, limit: int, label: str) -> bytes:
    if not path.is_file():
        raise ValueError(f"missing {label}: {path}")
    with path.open("rb") as stream:
        data = read_bounded(stream, limit)
    if len(data) > limit:
        raise ValueError(f"{label} exceeds {limit} byte limit")
    return data


def _reject_constant(value: str) -> object:
    raise ValueError(f"non-finite JSON constant in manifest: {value}")


def _parse_manifest(raw: bytes) -> dict[str, object]:
    if len(raw) > MAX_MANIFEST_BYTES:
        raise ValueError("DWARF manifest exceeds size limit")
    if exceeds_nesting(raw, MAX_MANIFEST_DEPTH):
        raise ValueError("DWARF manifest exceeds JSON nesting limit")
    try:
        parsed = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=unique_object,
            parse_float=finite_float,
            parse_constant=_reject_constant,
        )
    except (UnicodeError, json.JSONDecodeError) as error:
        raise ValueError(f"malformed DWARF manifest JSON: {error}") from error
    if type(parsed) is not dict:
        raise ValueError("DWARF manifest must be a JSON object")
    return cast("dict[str, object]", parsed)


@dataclass(frozen=True)
class ParsedSection:
    """One parsed ELF64 section header and payload slice."""

    name: str
    sh_type: int
    sh_flags: int
    sh_addr: int
    sh_offset: int
    sh_size: int
    data: bytes


def _parse_elf_sections(raw: bytes, label: str) -> tuple[int, int, dict[str, ParsedSection]]:
    if len(raw) < image.EHDR_SIZE:
        raise ValueError(f"{label} is shorter than ELF64 header")
    (
        magic,
        ei_class,
        ei_data,
        ei_version,
        _osabi,
        _abiversion,
        _e_type,
        e_machine,
        e_version,
        e_entry,
        e_phoff,
        e_shoff,
        _e_flags,
        e_ehsize,
        _e_phentsize,
        e_phnum,
        e_shentsize,
        e_shnum,
        e_shstrndx,
    ) = struct.unpack_from("<4sBBBBB7xHHIQQQIHHHHHH", raw, 0)
    if magic != b"\x7fELF" or ei_class != 2 or ei_data != 1 or ei_version != 1 or e_version != 1:
        raise ValueError(f"{label} is not a valid little-endian ELF64 object")
    if e_machine != image.EM_RISCV or e_ehsize != image.EHDR_SIZE or e_shentsize != image.SHDR_SIZE:
        raise ValueError(f"{label} has unexpected ELF64 RISC-V header geometry")
    if e_phoff and e_phoff + e_phnum * image.PHDR_SIZE > len(raw):
        raise ValueError(f"{label} program headers extend past EOF")
    if e_shnum == 0 or e_shoff == 0 or e_shoff + e_shnum * image.SHDR_SIZE > len(raw):
        raise ValueError(f"{label} section headers are missing or truncated")
    if e_shstrndx >= e_shnum:
        raise ValueError(f"{label} has invalid e_shstrndx")

    raw_headers: list[tuple[int, int, int, int, int, int]] = []
    for idx in range(e_shnum):
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, _link, _info, _align, _entsize = (
            struct.unpack_from("<IIQQQQIIQQ", raw, e_shoff + idx * image.SHDR_SIZE)
        )
        if sh_type != 8 and (sh_offset + sh_size > len(raw)):  # SHT_NOBITS=8 occupies no file bytes
            raise ValueError(f"{label} section {idx} is truncated past EOF")
        if sh_size > MAX_SECTION_BYTES:
            raise ValueError(f"{label} section {idx} exceeds size budget")
        raw_headers.append((sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size))

    _, str_type, _, _, str_off, str_size = raw_headers[e_shstrndx]
    if str_type != SHT_STRTAB:
        raise ValueError(f"{label} .shstrtab is not SHT_STRTAB")
    shstrtab = raw[str_off:str_off + str_size]

    sections: dict[str, ParsedSection] = {}
    for sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size in raw_headers:
        if sh_name >= len(shstrtab):
            raise ValueError(f"{label} section name offset out of bounds")
        end = shstrtab.find(b"\0", sh_name)
        if end < 0:
            raise ValueError(f"{label} unterminated section name")
        name = shstrtab[sh_name:end].decode("ascii")
        if name in sections:
            raise ValueError(f"{label} has duplicate section {name!r}")
        sec_data = b"" if sh_type == 8 else raw[sh_offset:sh_offset + sh_size]
        sections[name] = ParsedSection(name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sec_data)

    return int(e_entry), int(e_machine), sections


def _read_cstr(blob: bytes, offset: int, label: str) -> str:
    if offset < 0 or offset >= len(blob):
        raise ValueError(f"{label} string offset {offset} out of bounds")
    end = blob.find(b"\0", offset)
    if end < 0:
        raise ValueError(f"{label} string at {offset} is unterminated")
    try:
        return blob[offset:end].decode("utf-8")
    except UnicodeError as error:
        raise ValueError(f"{label} string is not valid UTF-8") from error


def _parse_abbrev(data: bytes) -> dict[int, tuple[int, bool, list[tuple[int, int]]]]:
    table: dict[int, tuple[int, bool, list[tuple[int, int]]]] = {}
    at = 0
    while at < len(data):
        code, at = _decode_uleb128(data, at)
        if code == 0:
            return table
        tag, at = _decode_uleb128(data, at)
        if at >= len(data):
            raise ValueError("truncated .debug_abbrev children flag")
        has_children = data[at] == DW_CHILDREN_YES
        if data[at] not in (DW_CHILDREN_NO, DW_CHILDREN_YES):
            raise ValueError("invalid DW_CHILDREN flag in .debug_abbrev")
        at += 1
        attrs: list[tuple[int, int]] = []
        while True:
            attr_name, at = _decode_uleb128(data, at)
            attr_form, at = _decode_uleb128(data, at)
            if attr_name == 0 and attr_form == 0:
                break
            if attr_name == 0 or attr_form == 0:
                raise ValueError("malformed attribute specification in .debug_abbrev")
            attrs.append((attr_name, attr_form))
        if code in table:
            raise ValueError(f"duplicate abbrev code {code}")
        table[code] = (tag, has_children, attrs)
    raise ValueError("unterminated .debug_abbrev section")


def _decode_form(form: int, data: bytes, at: int, strtab: bytes) -> tuple[object, int]:
    if form == DW_FORM_ADDR:
        if at + 8 > len(data):
            raise ValueError("truncated DW_FORM_addr in .debug_info")
        return struct.unpack_from("<Q", data, at)[0], at + 8
    if form == DW_FORM_DATA1:
        if at + 1 > len(data):
            raise ValueError("truncated DW_FORM_data1 in .debug_info")
        return data[at], at + 1
    if form == DW_FORM_DATA2:
        if at + 2 > len(data):
            raise ValueError("truncated DW_FORM_data2 in .debug_info")
        return struct.unpack_from("<H", data, at)[0], at + 2
    if form == DW_FORM_STRP:
        if at + 4 > len(data):
            raise ValueError("truncated DW_FORM_strp in .debug_info")
        off = struct.unpack_from("<I", data, at)[0]
        return _read_cstr(strtab, off, ".debug_str"), at + 4
    if form == DW_FORM_REF4:
        if at + 4 > len(data):
            raise ValueError("truncated DW_FORM_ref4 in .debug_info")
        return struct.unpack_from("<I", data, at)[0], at + 4
    if form == DW_FORM_SEC_OFFSET:
        if at + 4 > len(data):
            raise ValueError("truncated DW_FORM_sec_offset in .debug_info")
        return struct.unpack_from("<I", data, at)[0], at + 4
    if form == DW_FORM_EXPRLOC:
        size, at = _decode_uleb128(data, at)
        if at + size > len(data):
            raise ValueError("truncated DW_FORM_exprloc in .debug_info")
        return data[at:at + size], at + size
    raise ValueError(f"unsupported DWARF form {form:#x} in .debug_info")


@dataclass(frozen=True)
class DecodedDie:
    """One decoded DIE from `.debug_info`."""

    offset: int
    tag: int
    depth: int
    attrs: dict[int, object]


@dataclass(frozen=True)
class DecodedVariable:
    """One variable decoded from `.debug_info` DIEs."""

    name: str
    scope: str
    type_name: str
    byte_size: int | None
    decl_line: int
    decl_col: int
    reg: int | None
    erased: bool


def _decode_unit(
    info_data: bytes,
    abbrev_data: bytes,
    strtab: bytes,
    text_addr: int,
    text_end: int,
    *,
    check_lexical_ranges: bool,
) -> tuple[int, list[DecodedDie]]:
    if len(info_data) < 11:
        raise ValueError(".debug_info is truncated")
    unit_length, version, abbrev_offset, addr_size = struct.unpack_from("<IHIB", info_data, 0)
    if 4 + unit_length != len(info_data):
        raise ValueError(".debug_info unit_length does not match section size")
    if version != DWARF_VERSION:
        raise ValueError(f"unsupported .debug_info DWARF version {version} (expected {DWARF_VERSION})")
    if abbrev_offset != 0:
        raise ValueError(f"unexpected .debug_info abbrev_offset {abbrev_offset}")
    if addr_size != 8:
        raise ValueError(f"unexpected .debug_info address_size {addr_size}")

    abbrevs = _parse_abbrev(abbrev_data)
    dies: list[DecodedDie] = []
    at = 11
    depth = 0
    while at < len(info_data):
        die_offset = at
        code, at = _decode_uleb128(info_data, at)
        if code == 0:
            if depth == 0:
                raise ValueError("unexpected null DIE at depth 0 in .debug_info")
            depth -= 1
            if depth == 0:
                break
            continue
        if code not in abbrevs:
            raise ValueError(f"unknown abbrev code {code} in .debug_info")
        tag, has_children, attr_specs = abbrevs[code]
        attrs: dict[int, object] = {}
        for attr_name, attr_form in attr_specs:
            val, at = _decode_form(attr_form, info_data, at, strtab)
            attrs[attr_name] = val
        dies.append(DecodedDie(die_offset, tag, depth, attrs))
        if has_children:
            depth += 1
        if depth == 0:
            break
    if at != len(info_data) or depth != 0:
        raise ValueError(".debug_info DIE tree is truncated or unbalanced")
    if not dies or dies[0].tag != DW_TAG_COMPILE_UNIT:
        raise ValueError(".debug_info root DIE must be DW_TAG_compile_unit")
    cu_lang = dies[0].attrs.get(DW_AT_LANGUAGE)
    if type(cu_lang) is not int or cu_lang != HOLDFAST_DW_LANG:
        raise ValueError(f"unexpected DW_AT_language {cu_lang!r} (expected {HOLDFAST_DW_LANG:#x})")

    for die in dies:
        if die.tag in (DW_TAG_COMPILE_UNIT, DW_TAG_SUBPROGRAM) or (check_lexical_ranges and die.tag == DW_TAG_LEXICAL_BLOCK):
            low = die.attrs.get(DW_AT_LOW_PC)
            high = die.attrs.get(DW_AT_HIGH_PC)
            if not isinstance(low, int) or not isinstance(high, int):
                raise ValueError(f"DIE at {die.offset:#x} missing low_pc/high_pc")
            if low % 4 or high % 4 or not (text_addr <= low < high <= text_end):
                raise ValueError(
                    f"DIE at {die.offset:#x} has PC range [{low:#x}, {high:#x}) outside .text [{text_addr:#x}, {text_end:#x})"
                )
    return cu_lang, dies


def _decode_debug_info(
    info_data: bytes, abbrev_data: bytes, strtab: bytes, text_addr: int, text_end: int,
) -> tuple[int, list[DecodedDie]]:
    cu_lang, dies = _decode_unit(info_data, abbrev_data, strtab, text_addr, text_end, check_lexical_ranges=True)
    has_cap_type = any(
        die.tag == DW_TAG_BASE_TYPE
        and die.attrs.get(DW_AT_NAME) == "cheri_cap128"
        and die.attrs.get(DW_AT_BYTE_SIZE) == 16
        for die in dies
    )
    if not has_cap_type:
        raise ValueError(".debug_info missing 16-byte cheri_cap128 purecap base type")
    if not any(die.tag == DW_TAG_LEXICAL_BLOCK for die in dies):
        raise ValueError(".debug_info missing DW_TAG_lexical_block")
    return cu_lang, dies


def _decoded_variables(dies: list[DecodedDie]) -> list[DecodedVariable]:
    types_by_offset: dict[int, tuple[str, int | None]] = {}
    for die in dies:
        if die.tag == DW_TAG_BASE_TYPE:
            tname = die.attrs.get(DW_AT_NAME)
            tsize = die.attrs.get(DW_AT_BYTE_SIZE)
            if isinstance(tname, str):
                types_by_offset[die.offset] = (tname, tsize if isinstance(tsize, int) else None)

    result: list[DecodedVariable] = []
    current_subprogram = "<unit>"
    for die in dies:
        if die.depth <= 1:
            current_subprogram = "<unit>"
        if die.tag == DW_TAG_SUBPROGRAM:
            sp_name = die.attrs.get(DW_AT_NAME)
            if isinstance(sp_name, str):
                current_subprogram = sp_name
        elif die.tag == DW_TAG_VARIABLE:
            name = die.attrs.get(DW_AT_NAME)
            if not isinstance(name, str):
                continue
            type_ref = die.attrs.get(DW_AT_TYPE)
            type_name, byte_size = types_by_offset.get(
                type_ref if isinstance(type_ref, int) else -1, ("unknown", None)
            )
            decl_line = die.attrs.get(DW_AT_DECL_LINE)
            decl_col = die.attrs.get(DW_AT_DECL_COLUMN)
            loc = die.attrs.get(DW_AT_LOCATION)
            reg: int | None = None
            if isinstance(loc, bytes) and len(loc) == 1 and DW_OP_REG0 <= loc[0] <= DW_OP_REG0 + 31:
                reg = loc[0] - DW_OP_REG0
            result.append(
                DecodedVariable(
                    name=name,
                    scope=current_subprogram,
                    type_name=type_name,
                    byte_size=byte_size,
                    decl_line=decl_line if isinstance(decl_line, int) else 0,
                    decl_col=decl_col if isinstance(decl_col, int) else 0,
                    reg=reg,
                    erased=DW_AT_LOCATION not in die.attrs,
                )
            )
    return result


def _decode_debug_line(line_data: bytes, text_addr: int, text_end: int) -> list[LineEntry]:
    if len(line_data) < 22:
        raise ValueError(".debug_line is truncated")
    unit_length, version, header_length = struct.unpack_from("<IHI", line_data, 0)
    if 4 + unit_length != len(line_data):
        raise ValueError(".debug_line unit_length does not match section size")
    if version != DWARF_VERSION:
        raise ValueError(f"unsupported .debug_line DWARF version {version} (expected {DWARF_VERSION})")
    prog_start = 10 + header_length
    if prog_start > len(line_data) or header_length < 15:
        raise ValueError(".debug_line header_length out of bounds")
    min_insn_len, max_ops, default_is_stmt, line_base, line_range, opcode_base = struct.unpack_from(
        "<BBBbBB", line_data, 10
    )
    if min_insn_len not in (1, 4) or max_ops != 1 or opcode_base < 1:
        raise ValueError("invalid .debug_line state-machine parameters")
    if default_is_stmt not in (0, 1) or line_range == 0:
        raise ValueError("invalid .debug_line special-opcode parameters")
    std_lengths_end = 16 + (opcode_base - 1)
    if std_lengths_end > prog_start:
        raise ValueError("truncated .debug_line standard_opcode_lengths")

    # Parse include_directories and file_names inside header bounds.
    at = std_lengths_end
    while at < prog_start and line_data[at] != 0:
        end = line_data.find(b"\0", at, prog_start)
        if end < 0:
            raise ValueError("unterminated include directory in .debug_line")
        at = end + 1
    if at >= prog_start:
        raise ValueError("missing include_directories terminator in .debug_line")
    at += 1
    file_count = 0
    while at < prog_start and line_data[at] != 0:
        end = line_data.find(b"\0", at, prog_start)
        if end < 0:
            raise ValueError("unterminated file name in .debug_line")
        at = end + 1
        _, at = _decode_uleb128(line_data, at)
        _, at = _decode_uleb128(line_data, at)
        _, at = _decode_uleb128(line_data, at)
        file_count += 1
    if at != prog_start - 1 or line_data[at] != 0 or file_count == 0:
        raise ValueError("malformed file_names table in .debug_line")

    addr = 0
    line = 1
    col = 0
    rows: list[LineEntry] = []
    at = prog_start
    ended = False
    while at < len(line_data):
        op = line_data[at]
        at += 1
        if op == 0:
            ext_len, at = _decode_uleb128(line_data, at)
            if ext_len == 0 or at + ext_len > len(line_data):
                raise ValueError("truncated extended opcode in .debug_line")
            sub = line_data[at]
            payload = line_data[at + 1:at + ext_len]
            at += ext_len
            if sub == DW_LNE_END_SEQUENCE:
                if addr != text_end:
                    raise ValueError(f".debug_line end_sequence at {addr:#x} != .text end {text_end:#x}")
                ended = True
                break
            if sub == DW_LNE_SET_ADDRESS:
                if len(payload) != 8:
                    raise ValueError("invalid DW_LNE_set_address length")
                addr = struct.unpack_from("<Q", payload, 0)[0]
            else:
                raise ValueError(f"unsupported extended line opcode {sub}")
        elif op < opcode_base:
            if op == DW_LNS_COPY:
                if addr % 4 or not (text_addr <= addr < text_end):
                    raise ValueError(f".debug_line mapped PC {addr:#x} outside .text [{text_addr:#x}, {text_end:#x})")
                if line < 1 or col < 1:
                    raise ValueError(f".debug_line emitted invalid 1-based position ({line}, {col})")
                rows.append(LineEntry(addr, line, col))
            elif op == DW_LNS_ADVANCE_PC:
                delta, at = _decode_uleb128(line_data, at)
                addr += delta * min_insn_len
            elif op == DW_LNS_ADVANCE_LINE:
                delta, at = _decode_sleb128(line_data, at)
                line += delta
            elif op == DW_LNS_SET_COLUMN:
                col, at = _decode_uleb128(line_data, at)
            else:
                raise ValueError(f"unsupported standard line opcode {op}")
        else:
            adjusted = op - opcode_base
            addr += (adjusted // line_range) * min_insn_len
            line += line_base + (adjusted % line_range)
            if addr % 4 or not (text_addr <= addr < text_end):
                raise ValueError(f".debug_line special PC {addr:#x} outside .text")
            rows.append(LineEntry(addr, line, col))

    if not ended or at != len(line_data) or not rows:
        raise ValueError(".debug_line program did not terminate cleanly with DW_LNE_end_sequence")
    return rows


def _decode_debug_frame(frame_data: bytes, text_addr: int, text_end: int) -> list[tuple[int, int]]:
    at = 0
    cies: set[int] = set()
    fdes: list[tuple[int, int]] = []
    while at < len(frame_data):
        record_offset = at
        if at + 8 > len(frame_data):
            raise ValueError("truncated record header in .debug_frame")
        length, cie_id = struct.unpack_from("<II", frame_data, at)
        if length == 0:
            break
        end = at + 4 + length
        if end > len(frame_data):
            raise ValueError("truncated CIE/FDE in .debug_frame")
        if cie_id == 0xFFFFFFFF:
            if at + 9 > end:
                raise ValueError("truncated CIE version in .debug_frame")
            version = frame_data[at + 8]
            if version not in (1, DWARF_VERSION):
                raise ValueError(f"unsupported .debug_frame CIE version {version}")
            cies.add(record_offset)
        else:
            if cie_id not in cies:
                raise ValueError(f"FDE at {record_offset:#x} references unknown CIE {cie_id:#x}")
            if at + 24 > end:
                raise ValueError("truncated FDE address range in .debug_frame")
            init_loc, addr_range = struct.unpack_from("<QQ", frame_data, at + 8)
            if init_loc % 4 or addr_range == 0 or addr_range % 4:
                raise ValueError("unaligned or empty FDE range in .debug_frame")
            if not (text_addr <= init_loc and init_loc + addr_range <= text_end):
                raise ValueError(
                    f"FDE range [{init_loc:#x}, {init_loc + addr_range:#x}) outside .text [{text_addr:#x}, {text_end:#x})"
                )
            fdes.append((init_loc, init_loc + addr_range))
        at = end
    if at != len(frame_data) or not cies or not fdes:
        raise ValueError(".debug_frame does not cover valid CIE and FDE records")
    return fdes


def _parse_gnu_build_id(note_data: bytes) -> str:
    if len(note_data) < 12:
        raise ValueError(".note.gnu.build-id is truncated")
    namesz, descsz, note_type = struct.unpack_from("<III", note_data, 0)
    if namesz != 4 or descsz != 32 or note_type != NT_GNU_BUILD_ID:
        raise ValueError("unexpected .note.gnu.build-id header")
    if len(note_data) != 12 + namesz + descsz:
        raise ValueError(".note.gnu.build-id length mismatch")
    if note_data[12:16] != b"GNU\0":
        raise ValueError(".note.gnu.build-id owner is not GNU")
    return note_data[16:48].hex()


def _verify_with_pyelftools(
    sidecar: bytes, sections: dict[str, ParsedSection], build_id: str,
    dies: list[DecodedDie], lines: list[LineEntry], frames: list[tuple[int, int]],
) -> None:
    """Compare both readers on the same bounded, standalone [sidecar](../../docs/tooling/tooling-protocols.md#dwarf-native-debug-information)."""
    # The byte limits apply before calling pyelftools. Never expand compressed input.
    if any(name.startswith(".zdebug_") or section.sh_flags & SH_FLAGS.SHF_COMPRESSED
           for name, section in sections.items()):
        raise ValueError("compressed sections are unsupported in a DWARF sidecar")
    try:
        elf = ELFFile(BytesIO(sidecar))
        note = elf.get_section_by_name(".note.gnu.build-id")
        if not isinstance(note, NoteSection) or [n["n_desc"] for n in note.iter_notes()] != [build_id]:
            raise ValueError("pyelftools disagrees with the GNU build ID")
        dwarf = elf.get_dwarf_info(relocate_dwarf_sections=False, follow_links=False)
        unit, = dwarf.iter_CUs()
        depth = 0
        observed: list[DecodedDie] = []
        for die in unit.iter_DIEs():
            if die.tag is None:
                depth -= 1
                continue
            attrs: dict[int, object] = {}
            for key, attr in die.attributes.items():
                value = attr.value
                if attr.form == "DW_FORM_strp":
                    value = value.decode("utf-8")
                elif attr.form == "DW_FORM_exprloc":
                    value = bytes(value)
                attrs[ENUM_DW_AT[key]] = value
            tag = die.tag if isinstance(die.tag, int) else ENUM_DW_TAG[die.tag]
            observed.append(DecodedDie(die.offset, tag, depth, attrs))
            if die.has_children is True:
                depth += 1
        if observed != dies or depth:
            raise ValueError("pyelftools disagrees with DWARF entries or their scopes")
        program = dwarf.line_program_for_CU(unit)
        if program is None or lines != [
            LineEntry(state.address, state.line, state.column)
            for entry in program.get_entries() if (state := entry.state) is not None and not state.end_sequence
        ]:
            raise ValueError("pyelftools disagrees with the DWARF line table")
        if frames != [
            (fde["initial_location"], fde["initial_location"] + fde["address_range"])
            for fde in dwarf.CFI_entries() if isinstance(fde, FDE)
        ]:
            raise ValueError("pyelftools disagrees with DWARF frame ranges")
    except (ELFError, DWARFError, ConstructError, AssertionError, KeyError, IndexError, struct.error) as error:
        raise ValueError(f"pyelftools rejected DWARF sidecar: {error}") from error


def _check_section_flags(sidecar_sections: dict[str, ParsedSection]) -> None:
    for name, sec in sidecar_sections.items():
        if sec.sh_flags & SHF_ALLOC:
            raise ValueError(f"sidecar section {name} has SHF_ALLOC set (violates R-13-010c)")
        if (name.startswith(_DEBUG_SECTION_PREFIX) or name == ".note.gnu.build-id") and (
            sec.sh_flags != 0 or sec.sh_addr != 0
        ):
            raise ValueError(f"sidecar section {name} must have sh_flags=0 and sh_addr=0")


def _check_build_id(sidecar_sections: dict[str, ParsedSection], exe_sha256: str) -> str:
    if ".note.gnu.build-id" not in sidecar_sections:
        raise ValueError("DWARF sidecar missing required section .note.gnu.build-id")
    note_build_id = _parse_gnu_build_id(sidecar_sections[".note.gnu.build-id"].data)
    if note_build_id != exe_sha256:
        raise ValueError(".note.gnu.build-id does not match executable SHA-256")
    return note_build_id


@dataclass(frozen=True)
class _BoundSidecar:
    manifest: dict[str, object]
    exe_meta: dict[str, object]
    src_meta: dict[str, object]
    exe_bytes: bytes
    sidecar_bytes: bytes
    exe_sha256: str
    sidecar_sha256: str


def _read_bound_sidecar(
    sidecar_path: Path, manifest_path: Path, executable_path: Path, schema: str,
) -> _BoundSidecar:
    exe_bytes = _read_bounded_file(executable_path, MAX_FILE_BYTES, "executable ELF")
    sidecar_bytes = _read_bounded_file(sidecar_path, MAX_FILE_BYTES, "DWARF sidecar ELF")
    manifest = _parse_manifest(_read_bounded_file(manifest_path, MAX_MANIFEST_BYTES, "DWARF manifest"))

    label = "DWARF" if schema == MANIFEST_SCHEMA else "sync DWARF"
    if manifest.get("schema") != schema:
        raise ValueError(f"unexpected {label} manifest schema")
    if manifest.get("dwarf_version") != DWARF_VERSION:
        raise ValueError(f"unexpected {label} manifest dwarf_version")
    if manifest.get("language_code") != HOLDFAST_DW_LANG:
        raise ValueError(f"unexpected {label} manifest language_code")

    exe_meta_raw = manifest.get("executable")
    dbg_meta_raw = manifest.get("sidecar")
    src_meta_raw = manifest.get("source")
    if type(exe_meta_raw) is not dict or type(dbg_meta_raw) is not dict or type(src_meta_raw) is not dict:
        raise ValueError(f"{label} manifest missing executable/sidecar/source metadata")
    exe_meta = cast("dict[str, object]", exe_meta_raw)
    dbg_meta = cast("dict[str, object]", dbg_meta_raw)
    src_meta = cast("dict[str, object]", src_meta_raw)

    exe_sha256 = sha256_bytes(exe_bytes)
    sidecar_sha256 = sha256_bytes(sidecar_bytes)
    if exe_meta.get("sha256") != exe_sha256 or exe_meta.get("size") != len(exe_bytes):
        raise ValueError("executable ELF bytes do not match bound DWARF manifest")
    if dbg_meta.get("sha256") != sidecar_sha256 or dbg_meta.get("size") != len(sidecar_bytes):
        raise ValueError("DWARF sidecar bytes do not match bound DWARF manifest")
    if manifest.get("build_id") != exe_sha256:
        raise ValueError("DWARF manifest build_id does not match executable SHA-256")
    return _BoundSidecar(manifest, exe_meta, src_meta, exe_bytes, sidecar_bytes, exe_sha256, sidecar_sha256)


def _check_elf(bound: _BoundSidecar) -> tuple[int, ParsedSection, dict[str, ParsedSection]]:
    """Verify the executable layout, non-allocating sidecar sections and exact build ID."""
    exe_meta = bound.exe_meta
    exe_entry, _, exe_sections = _parse_elf_sections(bound.exe_bytes, "executable ELF")
    if ".text" not in exe_sections:
        raise ValueError("executable ELF missing .text section")
    exe_text = exe_sections[".text"]
    text_addr = exe_text.sh_addr
    text_size = exe_text.sh_size
    if text_size == 0 or text_size % 4 != 0:
        raise ValueError("executable .text size must be a positive multiple of 4")
    if (
        exe_meta.get("text_addr") != text_addr
        or exe_meta.get("text_size") != text_size
        or exe_meta.get("entry") != exe_entry
    ):
        raise ValueError("executable ELF layout disagrees with DWARF manifest")

    sidecar_entry, _, sidecar_sections = _parse_elf_sections(bound.sidecar_bytes, "DWARF sidecar ELF")
    if sidecar_entry != exe_entry:
        raise ValueError("DWARF sidecar entry point disagrees with executable ELF")

    _check_section_flags(sidecar_sections)
    for req in _REQUIRED_DEBUG_SECTIONS:
        if req not in sidecar_sections:
            raise ValueError(f"DWARF sidecar missing required section {req}")
    _check_build_id(sidecar_sections, bound.exe_sha256)
    return exe_entry, exe_text, sidecar_sections


def _check_frame_coverage(fdes: list[tuple[int, int]], subprograms: list[tuple[str, int, int]]) -> None:
    fde_ranges = set(fdes)
    for sp_name, low, high in subprograms:
        if (low, high) not in fde_ranges:
            raise ValueError(f".debug_frame missing FDE for subprogram {sp_name} [{low:#x}, {high:#x})")


def _readelf_output(readelf_path: Path, sidecar_path: Path, exe_sha256: str, *options: str) -> str:
    proc = subprocess.run(
        [str(readelf_path), *options, "--notes", str(sidecar_path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        timeout=15,
        check=False,
    )
    if len(proc.stdout) + len(proc.stderr) > MAX_READELF_BYTES:
        raise ValueError("readelf output exceeded size limit")
    stdout = proc.stdout.decode("utf-8", errors="strict")
    stderr = proc.stderr.decode("utf-8", errors="strict")
    if proc.returncode != 0 or stderr.strip():
        raise ValueError(f"readelf failed ({proc.returncode}): {stderr.strip()}")
    if "Warning:" in stdout or "Error:" in stdout:
        raise ValueError("readelf reported DWARF/ELF warnings or errors")
    if f"Build ID: {exe_sha256}" not in stdout:
        raise ValueError("readelf did not confirm exact GNU Build ID")
    if f"{HOLDFAST_DW_LANG:#x}" not in stdout:
        raise ValueError("readelf did not report CU language 0x8048")
    return stdout


def _check_readelf_locations(
    stdout: str, subprograms: list[tuple[str, int, int]], line_entries: list[LineEntry],
) -> None:
    for entry in line_entries:
        expected_addr = f"{entry.pc:#x}"
        if not re.search(rf"\b{entry.line}\s+{re.escape(expected_addr)}\b", stdout):
            raise ValueError(f"readelf line table missing line {entry.line} -> {expected_addr}")
    for _, low_pc, high_pc in subprograms:
        if f"pc={low_pc:016x}..{high_pc:016x}" not in stdout:
            raise ValueError(f"readelf .debug_frame missing FDE pc={low_pc:016x}..{high_pc:016x}")


def _verify_with_readelf(
    readelf_path: Path,
    sidecar_path: Path,
    exe_sha256: str,
    subprograms: list[tuple[str, int, int]],
    line_entries: list[LineEntry],
    erased_names: set[str],
) -> str:
    stdout = _readelf_output(
        readelf_path, sidecar_path, exe_sha256, "--wide", "--debug-dump=info,line,decodedline,abbrev,frames",
    )
    for name, low_pc, high_pc in subprograms:
        if name not in stdout or f"{low_pc:#x}" not in stdout or f"{high_pc:#x}" not in stdout:
            raise ValueError(f"readelf output missing subprogram {name} [{low_pc:#x}, {high_pc:#x})")
    _check_readelf_locations(stdout, subprograms, line_entries)
    die_blocks = re.split(r"(?=^\s*<\d+><[0-9a-fA-F]+>:)", stdout, flags=re.MULTILINE)
    for erased_name in erased_names:
        matching_dies = [
            block
            for block in die_blocks
            if "DW_TAG_variable" in block
            and re.search(rf"DW_AT_name\s*:.*:\s*{re.escape(erased_name)}\s*$", block, re.MULTILINE)
        ]
        if len(matching_dies) != 1:
            raise ValueError(f"readelf missing unique erased variable DIE {erased_name}")
        if "DW_AT_location" in matching_dies[0]:
            raise ValueError(f"readelf reported DW_AT_location on erased variable {erased_name}")
    return stdout


def verify_dwarf_sidecar(
    sidecar_path: Path,
    manifest_path: Path,
    executable_path: Path,
    *,
    readelf_path: Path | None = None,
    source_path: Path | None = None,
) -> dict[str, object]:
    """Verify exact executable/source bindings, ELF flags, DWARF v4 structure, and optional `readelf` output."""
    bound = _read_bound_sidecar(sidecar_path, manifest_path, executable_path, MANIFEST_SCHEMA)
    manifest, src_meta = bound.manifest, bound.src_meta

    resolved_source = source_path
    src_name = src_meta.get("name")
    if resolved_source is None and isinstance(src_name, str):
        resolved_source = manifest_path.parent / src_name
    if resolved_source is None or not resolved_source.is_file():
        raise ValueError("missing bound assembly source file")
    src_bytes = _read_bounded_file(resolved_source, MAX_FILE_BYTES, "assembly source")
    src_sha256 = sha256_bytes(src_bytes)
    if src_meta.get("sha256") != src_sha256 or src_meta.get("size") != len(src_bytes):
        raise ValueError("assembly source does not match bound DWARF manifest")

    exe_entry, text, sidecar_sections = _check_elf(bound)
    text_addr, text_size = text.sh_addr, text.sh_size
    text_end = text_addr + text_size

    _, dies = _decode_debug_info(
        sidecar_sections[".debug_info"].data,
        sidecar_sections[".debug_abbrev"].data,
        sidecar_sections[".debug_str"].data,
        text_addr,
        text_end,
    )
    line_entries = _decode_debug_line(sidecar_sections[".debug_line"].data, text_addr, text_end)
    fdes = _decode_debug_frame(sidecar_sections[".debug_frame"].data, text_addr, text_end)

    subprograms: list[tuple[str, int, int]] = []
    erased_names: set[str] = set()
    for die in dies:
        if die.tag == DW_TAG_SUBPROGRAM:
            name = die.attrs.get(DW_AT_NAME)
            low = die.attrs.get(DW_AT_LOW_PC)
            high = die.attrs.get(DW_AT_HIGH_PC)
            if isinstance(name, str) and isinstance(low, int) and isinstance(high, int):
                subprograms.append((name, low, high))
        elif die.tag == DW_TAG_VARIABLE and DW_AT_LOCATION not in die.attrs:
            name = die.attrs.get(DW_AT_NAME)
            if isinstance(name, str):
                erased_names.add(name)

    expected_sp = {"_start", "main", "__holdfast_handler"}
    if not expected_sp.issubset({sp[0] for sp in subprograms}):
        raise ValueError("DWARF .debug_info missing required subprograms")

    _check_frame_coverage(fdes, subprograms)

    erased_manifest = manifest.get("erased_variables")
    if not isinstance(erased_manifest, list) or not erased_manifest:
        raise ValueError("DWARF manifest missing erased_variables records")
    for item in erased_manifest:
        if not isinstance(item, dict) or item.get("name") not in erased_names:
            raise ValueError("manifest erased variable missing or unexpectedly has a location in DWARF")

    if manifest.get("line_count") != len(line_entries):
        raise ValueError("DWARF .debug_line entry count disagrees with manifest")

    _verify_with_pyelftools(bound.sidecar_bytes, sidecar_sections, bound.exe_sha256, dies, line_entries, fdes)
    readelf_output = ""
    if readelf_path is not None:
        readelf_output = _verify_with_readelf(
            readelf_path,
            sidecar_path,
            bound.exe_sha256,
            subprograms,
            line_entries,
            erased_names,
        )

    return {
        "schema": MANIFEST_SCHEMA,
        "control": manifest.get("control"),
        "executable_sha256": bound.exe_sha256,
        "sidecar_sha256": bound.sidecar_sha256,
        "source_sha256": src_sha256,
        "build_id": bound.exe_sha256,
        "language_code": HOLDFAST_DW_LANG,
        "text_addr": text_addr,
        "text_size": text_size,
        "entry": exe_entry,
        "source_name": resolved_source.name,
        "source_path": str(resolved_source),
        "subprograms": [{"name": n, "low_pc": lo, "high_pc": hi} for n, lo, hi in subprograms],
        "line_entries": line_entries,
        "dies": dies,
        "variables": _decoded_variables(dies),
        "erased_variables": sorted(erased_names),
        "pyelftools_verified": True,
        "readelf_verified": readelf_path is not None,
        "readelf_output": readelf_output,
    }


def load_sidecar_debug_model(
    sidecar_path: Path,
    manifest_path: Path,
    executable_path: Path,
    *,
    readelf_path: Path | None = None,
    source_path: Path | None = None,
) -> dict[str, object]:
    """Verify the sidecar and return structured line/subprogram/variable maps for DAP consumers."""
    verified = verify_dwarf_sidecar(
        sidecar_path,
        manifest_path,
        executable_path,
        readelf_path=readelf_path,
        source_path=source_path,
    )
    # Use file_sha256 check for consistency with simulator_debug.Session.
    if file_sha256(executable_path) != verified["executable_sha256"]:
        raise ValueError("executable changed during verification")
    return verified
