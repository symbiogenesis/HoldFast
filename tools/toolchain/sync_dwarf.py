# SPDX-License-Identifier: Apache-2.0
"""Emit and verify ELF64 RISC-V DWARF v4 sidecars for general synchronous HoldFast lowering.

Contract owners:
- [DWARF native debug information](../../docs/tooling/tooling-protocols.md#dwarf-native-debug-information)
- [Q25cq](../../PLAN.md#q25cq)
- [Q25az](../../PLAN.md#q25az)
"""

from __future__ import annotations

import re
import shutil
import struct
import subprocess
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final, cast

from cheriasm import image
from toolchain import (
    asm,
    compiler_diff,
    dwarf_debug,
    env,
    first_slice,
    solver_ledger,
    sync_lowering,
)
from toolchain import (
    elaborate as holdfast_elaborate,
)
from toolchain import (
    parser as holdfast_parser,
)
from toolchain.ast import MAX_SOURCE_BYTES
from toolchain.atomic import publish_report
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes
from toolchain.source import SourceIndex

MANIFEST_SCHEMA: Final = "holdfast-sync-dwarf-sidecar-v1"
DWARF_VERSION: Final = dwarf_debug.DWARF_VERSION
HOLDFAST_DW_LANG: Final = dwarf_debug.HOLDFAST_DW_LANG
SHF_ALLOC: Final = dwarf_debug.SHF_ALLOC

SHT_PROGBITS: Final = dwarf_debug.SHT_PROGBITS
SHT_NOTE: Final = dwarf_debug.SHT_NOTE

DW_TAG_COMPILE_UNIT: Final = dwarf_debug.DW_TAG_COMPILE_UNIT
DW_TAG_BASE_TYPE: Final = dwarf_debug.DW_TAG_BASE_TYPE
DW_TAG_SUBPROGRAM: Final = dwarf_debug.DW_TAG_SUBPROGRAM
DW_TAG_VARIABLE: Final = dwarf_debug.DW_TAG_VARIABLE

DW_AT_LOCATION: Final = dwarf_debug.DW_AT_LOCATION
DW_AT_NAME: Final = dwarf_debug.DW_AT_NAME
DW_AT_BYTE_SIZE: Final = dwarf_debug.DW_AT_BYTE_SIZE
DW_AT_STMT_LIST: Final = dwarf_debug.DW_AT_STMT_LIST
DW_AT_LOW_PC: Final = dwarf_debug.DW_AT_LOW_PC
DW_AT_HIGH_PC: Final = dwarf_debug.DW_AT_HIGH_PC
DW_AT_LANGUAGE: Final = dwarf_debug.DW_AT_LANGUAGE
DW_AT_COMP_DIR: Final = dwarf_debug.DW_AT_COMP_DIR
DW_AT_PRODUCER: Final = dwarf_debug.DW_AT_PRODUCER
DW_AT_DECL_COLUMN: Final = dwarf_debug.DW_AT_DECL_COLUMN
DW_AT_DECL_FILE: Final = dwarf_debug.DW_AT_DECL_FILE
DW_AT_DECL_LINE: Final = dwarf_debug.DW_AT_DECL_LINE
DW_AT_ENCODING: Final = dwarf_debug.DW_AT_ENCODING
DW_AT_FRAME_BASE: Final = dwarf_debug.DW_AT_FRAME_BASE
DW_AT_TYPE: Final = dwarf_debug.DW_AT_TYPE

DW_ATE_ADDRESS: Final = dwarf_debug.DW_ATE_ADDRESS
DW_ATE_UNSIGNED: Final = dwarf_debug.DW_ATE_UNSIGNED

DW_OP_CALL_FRAME_CFA: Final = dwarf_debug.DW_OP_CALL_FRAME_CFA
DW_CFA_ADVANCE_LOC: Final = dwarf_debug.DW_CFA_ADVANCE_LOC
DW_CFA_ADVANCE_LOC4: Final = dwarf_debug.DW_CFA_ADVANCE_LOC4
DW_CFA_DEF_CFA: Final = dwarf_debug.DW_CFA_DEF_CFA
DW_CFA_DEF_CFA_OFFSET: Final = dwarf_debug.DW_CFA_DEF_CFA_OFFSET
DW_CFA_OFFSET: Final = dwarf_debug.DW_CFA_OFFSET
DW_CFA_RESTORE: Final = dwarf_debug.DW_CFA_RESTORE

_REQUIRED_DEBUG_SECTIONS: Final[tuple[str, ...]] = (
    ".debug_abbrev",
    ".debug_info",
    ".debug_line",
    ".debug_str",
    ".debug_frame",
)
_DEBUG_SECTION_PREFIX: Final = ".debug_"


@dataclass(frozen=True)
class _Artifacts:
    stem: str
    executable: bytes
    sidecar: bytes
    lowered_c: bytes
    manifest: dict[str, object]


def default_readelf() -> Path | None:
    """Return `/usr/bin/readelf` or `readelf` from `PATH` when available."""
    preferred = Path("/usr/bin/readelf")
    if preferred.is_file():
        return preferred
    found = shutil.which("readelf")
    return Path(found) if found is not None else None


def _unique_erased_vars(
    erased_sites: Sequence[Mapping[str, object]],
    subprogram_names: set[str],
) -> list[dict[str, object]]:
    seen: set[str] = set()
    records: list[dict[str, object]] = []
    for idx, site in enumerate(erased_sites):
        decl = str(site["declaration"])
        kind = str(site["kind"])
        line = int(cast("int", site["source_line"]))
        col = int(cast("int", site["source_column"]))
        span = [int(x) for x in cast("Sequence[int]", site["span"])]
        base_name = (
            f"erased_{kind}_{decl}"
            if kind in {"theorem", "lemma", "definition"}
            else f"erased_{kind}_{decl}_L{line}_C{col}"
        )
        safe = re.sub(r"[^A-Za-z0-9_]", "_", base_name)
        name = safe
        if name in seen:
            name = f"{safe}_{idx}"
        seen.add(name)
        scope = decl if decl in subprogram_names else "<unit>"
        records.append({
            "name": name,
            "declaration": decl,
            "kind": kind,
            "scope": scope,
            "decl_line": line,
            "decl_col": col,
            "span": span,
            "reason": "erased_proof_site",
        })
    return records


def _build_sync_asm_and_metadata(
    index: SourceIndex,
    lowered: sync_lowering.LoweredModule,
) -> tuple[
    str,
    list[image.Section],
    dict[str, tuple[str, int]],
    int,
    tuple[dwarf_debug.SubprogramInfo, ...],
    tuple[dwarf_debug.LineEntry, ...],
    dict[str, int | None],
    list[dict[str, object]],
]:
    receipt = lowered.receipt
    exec_sigs = cast("list[dict[str, object]]", receipt["executable_signatures"])
    exec_names = [str(sig["name"]) for sig in exec_sigs]

    maps_by_decl: dict[str, list[Mapping[str, object]]] = {name: [] for name in exec_names}
    for entry in lowered.source_map:
        decl = str(entry.get("declaration", ""))
        c_start = int(cast("int", entry.get("c_start_line", 0)))
        if decl in maps_by_decl and c_start > 0 and entry.get("rule_family") != "erased_proof":
            maps_by_decl[decl].append(entry)

    for decl_maps in maps_by_decl.values():
        decl_maps.sort(
            key=lambda e: (
                int(cast("int", e["c_start_line"])),
                int(cast("int", e["c_end_line"])),
                int(cast("int", e["source_line"])),
                int(cast("int", e["source_column"])),
            )
        )

    stream_lines: list[str] = ["        .text"]
    # Track exact 1-based assembly lines for each emitted map instruction and epilogue lc.
    asm_line_to_map: dict[int, Mapping[str, object]] = {}
    epilogue_asm_lines: dict[str, int] = {}

    prologue_line_count = compiler_diff.PROLOGUE.count("\n")

    def emit_line(text: str) -> int:
        stream_lines.append(text)
        return prologue_line_count + len(stream_lines)

    for sig in exec_sigs:
        fn_name = str(sig["name"])
        if fn_name == "main":
            emit_line("        .globl main")
        emit_line(f"{fn_name}:")
        emit_line("        cincoffsetimm c2, c2, -32")
        emit_line("        sc      c1, 16(c2)")

        fn_maps = maps_by_decl.get(fn_name, [])
        if fn_maps:
            for entry in fn_maps:
                lineno = emit_line("        addi    zero, zero, 0")
                asm_line_to_map[lineno] = entry
        else:
            emit_line("        addi    zero, zero, 0")

        if fn_name == "main":
            emit_line("        li      a0, 0")
        epilogue_asm_lines[fn_name] = emit_line("        lc      c1, 16(c2)")
        emit_line("        cincoffsetimm c2, c2, 32")
        emit_line("        cjalr   cnull, cra, 0")

    if "main" not in maps_by_decl:
        emit_line("        .globl main")
        emit_line("main:")
        emit_line("        li      a0, 0")
        emit_line("        cjalr   cnull, cra, 0")

    stream = "\n".join(stream_lines) + "\n"
    full_asm = compiler_diff.compose(stream)
    assembly = asm.Assembler(full_asm)
    sections, symbols, entry = assembly.assemble(record_sites=False)
    text_sec = next(sec for sec in sections if sec.name == ".text")
    text_end = text_sec.addr + len(text_sec.data)

    # Map lowered functions (plus main fallback only when exec_sigs is empty) in PC order.
    ordered_names = sorted(exec_names, key=lambda n: symbols[n][1])
    non_exec_text_addrs = sorted(
        addr
        for sym, (sec_name, addr) in symbols.items()
        if sec_name == ".text" and sym not in set(exec_names) and sym not in {"_start", "__holdfast_handler"}
    )

    subprograms: list[dwarf_debug.SubprogramInfo] = []
    epilogue_lc_pcs: dict[str, int | None] = {}
    sig_by_name = {str(s["name"]): s for s in exec_sigs}

    # Build ordered list of top-level text labels to compute tight function high_pc.
    all_fn_addrs = sorted(
        {symbols[n][1] for n in ordered_names}
        | {addr for addr in non_exec_text_addrs if "main" in symbols and addr == symbols["main"][1]}
    )
    for fn_name in ordered_names:
        low_pc = symbols[fn_name][1]
        next_addrs = [a for a in all_fn_addrs if a > low_pc]
        high_pc = min(next_addrs) if next_addrs else text_end
        sig = sig_by_name[fn_name]
        span = cast("Sequence[int]", sig["span"])
        decl_line, _ = index.line_col(span[0])
        subprograms.append(
            dwarf_debug.SubprogramInfo(
                name=fn_name,
                low_pc=low_pc,
                high_pc=high_pc,
                decl_line=decl_line,
            )
        )
        ep_line = epilogue_asm_lines.get(fn_name)
        ep_item = next(
            (
                item
                for item in assembly.items
                if item.kind == "insn" and item.section == ".text" and item.line == ep_line
            ),
            None,
        )
        epilogue_lc_pcs[fn_name] = ep_item.address if ep_item is not None else None

    line_entries: list[dwarf_debug.LineEntry] = []
    line_map_records: list[dict[str, object]] = []
    for item in assembly.items:
        if item.kind == "insn" and item.section == ".text" and item.line in asm_line_to_map:
            mapped = asm_line_to_map[item.line]
            src_line = int(cast("int", mapped["source_line"]))
            src_col = int(cast("int", mapped["source_column"]))
            line_entries.append(dwarf_debug.LineEntry(pc=item.address, line=src_line, column=src_col))
            line_map_records.append({
                "pc": item.address,
                "declaration": mapped["declaration"],
                "source_line": src_line,
                "source_column": src_col,
                "c_start_line": mapped["c_start_line"],
                "c_end_line": mapped["c_end_line"],
                "rule_family": mapped["rule_family"],
            })

    if not line_entries:
        # Guarantee at least one valid line entry when a module has no mapped statements.
        first_fn = subprograms[0] if subprograms else None
        fallback_pc = first_fn.low_pc if first_fn is not None else text_sec.addr
        fallback_line = first_fn.decl_line if first_fn is not None else 1
        line_entries.append(dwarf_debug.LineEntry(pc=fallback_pc, line=fallback_line, column=1))

    return (
        full_asm,
        sections,
        symbols,
        entry,
        tuple(subprograms),
        tuple(line_entries),
        epilogue_lc_pcs,
        line_map_records,
    )


def _build_sync_debug_info(
    source_name: str,
    text_addr: int,
    text_end: int,
    subprograms: tuple[dwarf_debug.SubprogramInfo, ...],
    erased_vars: Sequence[Mapping[str, object]],
    strtab: dwarf_debug._DebugStr,
) -> bytes:
    """Build DWARF v4 `.debug_info` CU for lowered functions and locationless erased proof DIEs."""
    body = bytearray()
    body += struct.pack("<HIB", DWARF_VERSION, 0, 8)

    # Abbrev 1: DW_TAG_compile_unit
    body += dwarf_debug._encode_uleb128(1)
    body += struct.pack("<I", strtab.add("HoldFast sync-lowering DWARF v4 emitter"))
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
        type_offsets[type_name] = 4 + len(body)
        body += dwarf_debug._encode_uleb128(2)
        body += struct.pack("<IBB", strtab.add(type_name), encoding, byte_size)

    def emit_erased(var: Mapping[str, object]) -> None:
        # Abbrev 6: DW_TAG_variable without DW_AT_location.
        body.extend(dwarf_debug._encode_uleb128(6))
        body.extend(
            struct.pack(
                "<IBHHI",
                strtab.add(str(var["name"])),
                1,
                int(cast("int", var["decl_line"])),
                int(cast("int", var["decl_col"])),
                type_offsets["holdfast_ghost_proof"],
            )
        )

    for sp in subprograms:
        body += dwarf_debug._encode_uleb128(3)
        body += struct.pack("<IBHQQ", strtab.add(sp.name), 1, sp.decl_line, sp.low_pc, sp.high_pc)
        body += dwarf_debug._exprloc(bytes([DW_OP_CALL_FRAME_CFA]))
        for var in erased_vars:
            if var["scope"] == sp.name:
                emit_erased(var)
        body.append(0)  # end subprogram children

    for var in erased_vars:
        if var["scope"] == "<unit>":
            emit_erased(var)

    body.append(0)  # end compile_unit children
    return struct.pack("<I", len(body)) + bytes(body)


def _build_sync_debug_frame(
    subprograms: tuple[dwarf_debug.SubprogramInfo, ...],
    epilogue_lc_pcs: Mapping[str, int | None],
    fallback_range: tuple[int, int] | None = None,
) -> bytes:
    """Build DWARF v4 `.debug_frame` CIE and FDEs for every lowered subprogram."""
    out = bytearray()
    cie = bytearray()
    cie += struct.pack("<I", 0xFFFFFFFF)
    cie.append(DWARF_VERSION)
    cie += b"\0"
    cie += struct.pack("<BB", 8, 0)
    cie += dwarf_debug._encode_uleb128(1)
    cie += dwarf_debug._encode_sleb128(-8)
    cie += dwarf_debug._encode_uleb128(1)
    cie.append(DW_CFA_DEF_CFA)
    cie += dwarf_debug._encode_uleb128(2)
    cie += dwarf_debug._encode_uleb128(0)
    out += dwarf_debug._pad_cfi(cie)

    ranges: list[tuple[str, int, int]] = [(sp.name, sp.low_pc, sp.high_pc) for sp in subprograms]
    if not ranges and fallback_range is not None:
        ranges.append(("main", fallback_range[0], fallback_range[1]))

    for name, low_pc, high_pc in ranges:
        fde = bytearray()
        fde += struct.pack("<IQQ", 0, low_pc, high_pc - low_pc)
        epilogue_lc_pc = epilogue_lc_pcs.get(name)
        if high_pc - low_pc >= 12 and epilogue_lc_pc is not None and epilogue_lc_pc > low_pc + 8:
            fde.append(DW_CFA_ADVANCE_LOC | 4)
            fde.append(DW_CFA_DEF_CFA_OFFSET)
            fde += dwarf_debug._encode_uleb128(32)
            fde.append(DW_CFA_ADVANCE_LOC | 4)
            fde.append(DW_CFA_OFFSET | 1)
            fde += dwarf_debug._encode_uleb128(2)
            delta = (epilogue_lc_pc + 4) - (low_pc + 8)
            fde.append(DW_CFA_ADVANCE_LOC4)
            fde += struct.pack("<I", delta)
            fde.append(DW_CFA_RESTORE | 1)
            fde.append(DW_CFA_ADVANCE_LOC | 4)
            fde.append(DW_CFA_DEF_CFA_OFFSET)
            fde += dwarf_debug._encode_uleb128(0)
        out += dwarf_debug._pad_cfi(fde)

    return bytes(out)


def _extract_ccomp_instruction_metadata(stream: str) -> dict[str, object]:
    """Summarize mnemonics and instruction count from CompCert RISC-V assembly."""
    mnemonics: dict[str, int] = {}
    insn_count = 0
    labels: list[str] = []
    for raw in compiler_diff.normalize(stream).splitlines():
        line_labels, _text = compiler_diff._split(raw)
        labels.extend(line_labels)
        parsed = compiler_diff._head(raw)
        if parsed is None:
            continue
        head, _ = parsed
        if not head.startswith("."):
            insn_count += 1
            mnemonics[head] = mnemonics.get(head, 0) + 1
    return {
        "instruction_count": insn_count,
        "labels": labels,
        "mnemonics": dict(sorted(mnemonics.items())),
    }


def verify_executable_build_id(sidecar_path: Path, executable_path: Path) -> str:
    """Verify `.note.gnu.build-id` in `sidecar_path` matches the exact SHA-256 of `executable_path`."""
    exe_bytes = dwarf_debug._read_bounded_file(executable_path, dwarf_debug.MAX_FILE_BYTES, "executable ELF")
    sidecar_bytes = dwarf_debug._read_bounded_file(sidecar_path, dwarf_debug.MAX_FILE_BYTES, "DWARF sidecar ELF")
    exe_sha256 = sha256_bytes(exe_bytes)
    _, _, sidecar_sections = dwarf_debug._parse_elf_sections(sidecar_bytes, "DWARF sidecar ELF")
    if ".note.gnu.build-id" not in sidecar_sections:
        raise ValueError("DWARF sidecar missing required section .note.gnu.build-id")
    note_build_id = dwarf_debug._parse_gnu_build_id(sidecar_sections[".note.gnu.build-id"].data)
    if note_build_id != exe_sha256:
        raise ValueError(".note.gnu.build-id does not match executable SHA-256")
    return note_build_id


def verify_no_alloc_debug_sections(sidecar_path: Path) -> dict[str, dwarf_debug.ParsedSection]:
    """Verify every section in `sidecar_path` has `SHF_ALLOC == 0` and debug/note sections have `sh_addr == 0`."""
    sidecar_bytes = dwarf_debug._read_bounded_file(sidecar_path, dwarf_debug.MAX_FILE_BYTES, "DWARF sidecar ELF")
    _, _, sidecar_sections = dwarf_debug._parse_elf_sections(sidecar_bytes, "DWARF sidecar ELF")
    _check_section_flags(sidecar_sections)
    return sidecar_sections


def _check_section_flags(sidecar_sections: Mapping[str, dwarf_debug.ParsedSection]) -> None:
    for name, sec in sidecar_sections.items():
        if sec.sh_flags & SHF_ALLOC:
            raise ValueError(f"sidecar section {name} has SHF_ALLOC set (violates R-13-010c)")
        if (name.startswith(_DEBUG_SECTION_PREFIX) or name == ".note.gnu.build-id") and (
            sec.sh_flags != 0 or sec.sh_addr != 0
        ):
            raise ValueError(f"sidecar section {name} must have sh_flags=0 and sh_addr=0")


def _decode_sync_debug_info(
    info_data: bytes,
    abbrev_data: bytes,
    strtab: bytes,
    text_addr: int,
    text_end: int,
) -> tuple[int, list[dwarf_debug.DecodedDie]]:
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

    abbrevs = dwarf_debug._parse_abbrev(abbrev_data)
    dies: list[dwarf_debug.DecodedDie] = []
    at = 11
    depth = 0
    while at < len(info_data):
        die_offset = at
        code, at = dwarf_debug._decode_uleb128(info_data, at)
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
            val, at = dwarf_debug._decode_form(attr_form, info_data, at, strtab)
            attrs[attr_name] = val
        dies.append(dwarf_debug.DecodedDie(die_offset, tag, depth, attrs))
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
        if die.tag in (DW_TAG_COMPILE_UNIT, DW_TAG_SUBPROGRAM):
            low = die.attrs.get(DW_AT_LOW_PC)
            high = die.attrs.get(DW_AT_HIGH_PC)
            if not isinstance(low, int) or not isinstance(high, int):
                raise ValueError(f"DIE at {die.offset:#x} missing low_pc/high_pc")
            if low % 4 or high % 4 or not (text_addr <= low < high <= text_end):
                raise ValueError(
                    f"DIE at {die.offset:#x} has PC range [{low:#x}, {high:#x}) "
                    f"outside .text [{text_addr:#x}, {text_end:#x})"
                )

    has_ghost_type = any(
        die.tag == DW_TAG_BASE_TYPE
        and die.attrs.get(DW_AT_NAME) == "holdfast_ghost_proof"
        and die.attrs.get(DW_AT_BYTE_SIZE) == 0
        for die in dies
    )
    if not has_ghost_type:
        raise ValueError(".debug_info missing zero-byte holdfast_ghost_proof base type")
    return cu_lang, dies


def _check_readelf_dies(output: str, dies: list[dwarf_debug.DecodedDie]) -> None:
    """Check each reader attribute on its owning DIE, including depth and type references."""
    blocks = {}
    for block in re.split(r"(?=^[ \t]*<\d+><[0-9a-fA-F]+>:)", output, flags=re.MULTILINE):
        header = re.match(r"\s*<(\d+)><([0-9a-fA-F]+)>:[^\n]*\(DW_TAG_(\w+)\)", block)
        if header:
            offset = int(header[2], 16)
            if offset in blocks:
                raise ValueError("readelf returned duplicate DWARF entries")
            blocks[offset] = (int(header[1]), header[3], block)
    tags = {DW_TAG_COMPILE_UNIT: "compile_unit", DW_TAG_BASE_TYPE: "base_type",
            DW_TAG_SUBPROGRAM: "subprogram", DW_TAG_VARIABLE: "variable"}
    if set(blocks) != {die.offset for die in dies}:
        raise ValueError("readelf debug entry inventory differs from sidecar")
    for die in dies:
        depth, tag, block = blocks[die.offset]
        if depth != die.depth or tag != tags.get(die.tag):
            raise ValueError(f"readelf scope or tag differs at {die.offset:#x}")
        name = re.escape(str(die.attrs[DW_AT_NAME]))
        if not re.search(rf"DW_AT_name\s*:.*:\s*{name}\s*$", block, re.MULTILINE):
            raise ValueError(f"readelf name differs at {die.offset:#x}")
        for attribute, spelling in ((DW_AT_LOW_PC, "low_pc"), (DW_AT_HIGH_PC, "high_pc"),
                                    (DW_AT_DECL_LINE, "decl_line"), (DW_AT_DECL_COLUMN, "decl_column"),
                                    (DW_AT_BYTE_SIZE, "byte_size")):
            if attribute not in die.attrs:
                continue
            value = re.search(rf"DW_AT_{spelling}\s*:\s*(?:\(\w+\)\s*)?(0x[\da-fA-F]+|\d+)\s*$",
                              block, re.MULTILINE)
            if value is None or int(value[1], 0) != die.attrs[attribute]:
                raise ValueError(f"readelf {spelling} differs at {die.offset:#x}")
        if die.tag == DW_TAG_VARIABLE:
            reference = re.search(r"DW_AT_type\s*:[^\n]*<(0x[\da-fA-F]+)>", block)
            if reference is None or int(reference[1], 16) != die.attrs[DW_AT_TYPE] or "DW_AT_location" in block:
                raise ValueError(f"readelf erased variable type or location differs at {die.offset:#x}")


def _verify_sync_with_readelf(
    readelf_path: Path,
    sidecar_path: Path,
    exe_sha256: str,
    subprograms: list[tuple[str, int, int]],
    line_entries: list[dwarf_debug.LineEntry],
    dies: list[dwarf_debug.DecodedDie],
) -> str:
    proc = subprocess.run(
        [
            str(readelf_path),
            "-WS",
            "--debug-dump=info,decodedline,frames",
            "--notes",
            str(sidecar_path),
        ],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        timeout=15,
        check=False,
    )
    if len(proc.stdout) + len(proc.stderr) > dwarf_debug.MAX_READELF_BYTES:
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

    # Verify section flags from `-WS`: no `.debug_*` or `.note.gnu.build-id` section may set `A` (SHF_ALLOC).
    for line in stdout.splitlines():
        if ".debug_" in line or ".note.gnu.build-id" in line:
            match = re.search(r"\[\s*\d+\]\s+(\S+)\s+\S+\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+(?:\s+(\S+))?", line)
            if match is not None and match.group(1).startswith((".debug_", ".note.gnu.build-id")):
                flags = match.group(2) or ""
                if "A" in flags and not flags.startswith("0"):
                    raise ValueError(f"readelf reported SHF_ALLOC flag on {match.group(1)}: {flags!r}")

    _check_readelf_dies(stdout, dies)
    for _, low_pc, high_pc in subprograms:
        if f"pc={low_pc:016x}..{high_pc:016x}" not in stdout:
            raise ValueError(f"readelf .debug_frame missing FDE pc={low_pc:016x}..{high_pc:016x}")

    for entry in line_entries:
        expected_addr = f"{entry.pc:#x}"
        if not re.search(rf"\b{entry.line}\s+{re.escape(expected_addr)}\b", stdout):
            raise ValueError(f"readelf decodedline missing line {entry.line} -> {expected_addr}")

    return stdout


def verify_sync_dwarf_sidecar(
    sidecar_path: Path,
    manifest_path: Path,
    executable_path: Path,
    *,
    readelf_path: Path | None = None,
    source_path: Path | None = None,
) -> dict[str, object]:
    """Replay lowering and the mapping control against the bundle and optional caller-supplied source."""
    return _verify_sidecar(sidecar_path, manifest_path, executable_path, readelf_path=readelf_path,
                           source_path=source_path, artifacts=None)


def verify_sync_debug_bundle(root: Path, source_path: Path, directory: Path) -> dict[str, object]:
    """Locate retained artifacts by the freshly checked module, never by paths in the manifest."""
    source = holdfast_parser.read_source(source_path)
    artifacts = _build_artifacts(root, source_path.name, source)
    result = _verify_sidecar(
        directory / f"{artifacts.stem}.elf.debug.elf", directory / "manifest.json",
        directory / f"{artifacts.stem}.elf", readelf_path=default_readelf(),
        source_path=source_path, artifacts=artifacts,
    )
    if holdfast_parser.read_source(source_path) != source:
        raise ValueError("HoldFast source changed during debug verification")
    return result


def _verify_sidecar(
    sidecar_path: Path,
    manifest_path: Path,
    executable_path: Path,
    *,
    readelf_path: Path | None,
    source_path: Path | None,
    artifacts: _Artifacts | None,
) -> dict[str, object]:
    exe_bytes = dwarf_debug._read_bounded_file(executable_path, dwarf_debug.MAX_FILE_BYTES, "executable ELF")
    sidecar_bytes = dwarf_debug._read_bounded_file(sidecar_path, dwarf_debug.MAX_FILE_BYTES, "DWARF sidecar ELF")
    manifest = dwarf_debug._parse_manifest(
        dwarf_debug._read_bounded_file(manifest_path, dwarf_debug.MAX_MANIFEST_BYTES, "DWARF manifest")
    )

    if manifest.get("schema") != MANIFEST_SCHEMA:
        raise ValueError("unexpected sync DWARF manifest schema")
    if manifest.get("dwarf_version") != DWARF_VERSION:
        raise ValueError("unexpected sync DWARF manifest dwarf_version")
    if manifest.get("language_code") != HOLDFAST_DW_LANG:
        raise ValueError("unexpected sync DWARF manifest language_code")

    exe_meta = cast("dict[str, object]", manifest.get("executable"))
    dbg_meta = cast("dict[str, object]", manifest.get("sidecar"))
    src_meta = cast("dict[str, object]", manifest.get("source"))
    if type(exe_meta) is not dict or type(dbg_meta) is not dict or type(src_meta) is not dict:
        raise ValueError("sync DWARF manifest missing executable/sidecar/source metadata")

    exe_sha256 = sha256_bytes(exe_bytes)
    sidecar_sha256 = sha256_bytes(sidecar_bytes)
    if exe_meta.get("sha256") != exe_sha256 or exe_meta.get("size") != len(exe_bytes):
        raise ValueError("executable ELF bytes do not match bound DWARF manifest")
    if dbg_meta.get("sha256") != sidecar_sha256 or dbg_meta.get("size") != len(sidecar_bytes):
        raise ValueError("DWARF sidecar bytes do not match bound DWARF manifest")
    if manifest.get("build_id") != exe_sha256:
        raise ValueError("DWARF manifest build_id does not match executable SHA-256")

    src_name = src_meta.get("name")
    if (not isinstance(src_name, str) or src_name in {"", ".", ".."} or Path(src_name).name != src_name
            or "\\" in src_name or ":" in src_name):
        raise ValueError("invalid bound HoldFast source name")
    bundled_source = manifest_path.parent / src_name
    resolved_source = source_path or bundled_source
    if bundled_source.is_symlink() or resolved_source.name != src_name:
        raise ValueError("HoldFast source name differs from the bound source")
    src_bytes = dwarf_debug._read_bounded_file(bundled_source, MAX_SOURCE_BYTES, "HoldFast source")
    if resolved_source != bundled_source and holdfast_parser.read_source(resolved_source) != src_bytes:
        raise ValueError("HoldFast source differs from the retained copy")
    src_sha256 = sha256_bytes(src_bytes)
    if src_meta.get("sha256") != src_sha256 or src_meta.get("size") != len(src_bytes):
        raise ValueError("HoldFast source does not match bound DWARF manifest")

    exe_entry, _, exe_sections = dwarf_debug._parse_elf_sections(exe_bytes, "executable ELF")
    if ".text" not in exe_sections:
        raise ValueError("executable ELF missing .text section")
    exe_text = exe_sections[".text"]
    text_addr = exe_text.sh_addr
    text_size = exe_text.sh_size
    text_end = text_addr + text_size
    if text_size == 0 or text_size % 4 != 0:
        raise ValueError("executable .text size must be a positive multiple of 4")
    if (
        exe_meta.get("text_addr") != text_addr
        or exe_meta.get("text_size") != text_size
        or exe_meta.get("entry") != exe_entry
    ):
        raise ValueError("executable ELF layout disagrees with DWARF manifest")

    sidecar_entry, _, sidecar_sections = dwarf_debug._parse_elf_sections(sidecar_bytes, "DWARF sidecar ELF")
    if sidecar_entry != exe_entry:
        raise ValueError("DWARF sidecar entry point disagrees with executable ELF")

    _check_section_flags(sidecar_sections)

    for req in (*_REQUIRED_DEBUG_SECTIONS, ".note.gnu.build-id"):
        if req not in sidecar_sections:
            raise ValueError(f"DWARF sidecar missing required section {req}")

    note_build_id = dwarf_debug._parse_gnu_build_id(sidecar_sections[".note.gnu.build-id"].data)
    if note_build_id != exe_sha256:
        raise ValueError(".note.gnu.build-id does not match executable SHA-256")

    _, dies = _decode_sync_debug_info(
        sidecar_sections[".debug_info"].data,
        sidecar_sections[".debug_abbrev"].data,
        sidecar_sections[".debug_str"].data,
        text_addr,
        text_end,
    )
    line_entries = dwarf_debug._decode_debug_line(sidecar_sections[".debug_line"].data, text_addr, text_end)
    fdes = dwarf_debug._decode_debug_frame(sidecar_sections[".debug_frame"].data, text_addr, text_end)

    subprograms: list[tuple[str, int, int]] = []
    erased_names: set[str] = set()
    for die in dies:
        if die.tag == DW_TAG_SUBPROGRAM:
            name = die.attrs.get(DW_AT_NAME)
            low = die.attrs.get(DW_AT_LOW_PC)
            high = die.attrs.get(DW_AT_HIGH_PC)
            if isinstance(name, str) and isinstance(low, int) and isinstance(high, int):
                subprograms.append((name, low, high))
        elif die.tag == DW_TAG_VARIABLE:
            if DW_AT_LOCATION in die.attrs:
                raise ValueError(f"erased proof DIE {die.attrs.get(DW_AT_NAME)!r} unexpectedly carries DW_AT_location")
            name = die.attrs.get(DW_AT_NAME)
            if isinstance(name, str):
                erased_names.add(name)

    manifest_subprograms = manifest.get("subprograms")
    if type(manifest_subprograms) is not list:
        raise ValueError("DWARF manifest missing subprograms list")
    decoded_subprograms = [
        {"name": die.attrs.get(DW_AT_NAME), "low_pc": die.attrs.get(DW_AT_LOW_PC),
         "high_pc": die.attrs.get(DW_AT_HIGH_PC), "decl_line": die.attrs.get(DW_AT_DECL_LINE)}
        for die in dies if die.tag == DW_TAG_SUBPROGRAM
    ]
    if canonical_bytes(manifest_subprograms) != canonical_bytes(decoded_subprograms):
        raise ValueError("DWARF .debug_info subprogram ranges or declarations disagree with manifest")

    fde_ranges = set(fdes)
    for sp_name, low, high in subprograms:
        if (low, high) not in fde_ranges:
            raise ValueError(f".debug_frame missing FDE for subprogram {sp_name} [{low:#x}, {high:#x})")

    erased_manifest = manifest.get("erased_variables")
    if type(erased_manifest) is not list:
        raise ValueError("DWARF manifest missing erased_variables list")
    variables = dwarf_debug._decoded_variables(dies)
    by_name = {v.name: v for v in variables}
    if len(by_name) != len(variables) or len(variables) != len(erased_manifest):
        raise ValueError("DWARF erased variable inventory differs from manifest")
    for item in erased_manifest:
        if not isinstance(item, dict) or not isinstance(name := item.get("name"), str) or not name:
            raise ValueError("invalid erased variable in manifest")
        variable = by_name.get(name)
        if (variable is None or variable.type_name != "holdfast_ghost_proof" or variable.byte_size != 0
                or (variable.scope, variable.decl_line, variable.decl_col)
                != (item.get("scope"), item.get("decl_line"), item.get("decl_col"))):
            raise ValueError("DWARF erased proof scope, coordinates or type disagree with manifest")

    if manifest.get("line_count") != len(line_entries):
        raise ValueError("DWARF .debug_line entry count disagrees with manifest")

    if artifacts is None:
        artifacts = _build_artifacts(Path(__file__).resolve().parents[2], src_name, src_bytes)
    c_path = manifest_path.parent / f"{artifacts.stem}.c"
    if (c_path.is_symlink() or dwarf_debug._read_bounded_file(c_path, dwarf_debug.MAX_FILE_BYTES, "lowered C")
            != artifacts.lowered_c):
        raise ValueError("retained C differs from checked synchronous lowering")
    if exe_bytes != artifacts.executable:
        raise ValueError("executable ELF differs from the regenerated mapping control")
    if sidecar_bytes != artifacts.sidecar:
        raise ValueError("DWARF sidecar differs from regenerated mapping control")
    for key, value in artifacts.manifest.items():
        if canonical_bytes(manifest.get(key)) != canonical_bytes(value):
            raise ValueError(f"DWARF manifest {key} differs from checked synchronous lowering")
    if set(manifest) != {*artifacts.manifest, "ccomp"} or not isinstance(manifest.get("ccomp"), dict):
        raise ValueError("unexpected synchronous DWARF manifest fields")

    dwarf_debug._verify_with_pyelftools(sidecar_bytes, sidecar_sections, exe_sha256, dies, line_entries, fdes)
    readelf_output = ""
    if readelf_path is not None:
        readelf_output = _verify_sync_with_readelf(
            readelf_path,
            sidecar_path,
            exe_sha256,
            subprograms,
            line_entries,
            dies,
        )

    return {
        "schema": MANIFEST_SCHEMA,
        "module": manifest.get("module"),
        "executable_sha256": exe_sha256,
        "sidecar_sha256": sidecar_sha256,
        "source_sha256": src_sha256,
        "lowered_c_sha256": sha256_bytes(artifacts.lowered_c),
        "scope": "synchronous-mapping-control",
        "build_id": note_build_id,
        "language_code": HOLDFAST_DW_LANG,
        "text_addr": text_addr,
        "text_size": text_size,
        "entry": exe_entry,
        "source_name": resolved_source.name,
        "source_path": str(resolved_source),
        "subprograms": [{"name": n, "low_pc": lo, "high_pc": hi} for n, lo, hi in subprograms],
        "line_entries": [{"pc": e.pc, "line": e.line, "column": e.column} for e in line_entries],
        "variables": [
            {
                "name": v.name,
                "scope": v.scope,
                "type_name": v.type_name,
                "decl_line": v.decl_line,
                "decl_col": v.decl_col,
                "erased": v.erased,
            }
            for v in variables
        ],
        "erased_variables": sorted(erased_names),
        "pyelftools_verified": True,
        "readelf_verified": readelf_path is not None,
        "readelf_output": readelf_output,
    }


def _build_artifacts(root: Path, source_name: str, source_bytes: bytes) -> _Artifacts:
    """Construct the mapping control entirely from the checked source, without invoking an external C compiler."""
    with holdfast_parser.cached_build(root) as compiled:
        parsed = holdfast_parser.parse_source(compiled, source_bytes, surface=True)
    checked = holdfast_elaborate.elaborate(source_bytes, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"{source_name} relies on solver axioms: {ledger}")

    index = SourceIndex(source_bytes)
    lowered = sync_lowering.lower_module(index, parsed, checked=checked)
    receipt = lowered.receipt

    (
        _full_asm,
        sections,
        symbols,
        entry,
        subprograms,
        line_entries,
        epilogue_lc_pcs,
        line_map_records,
    ) = _build_sync_asm_and_metadata(index, lowered)

    stem = re.sub(r"[^A-Za-z0-9_.-]", "_", lowered.module_name)
    exe_bytes = image.elf_bytes(sections, symbols, entry)
    first_slice._check_purecap_control_image(exe_bytes)

    exe_sha256 = sha256_bytes(exe_bytes)
    source_sha256 = sha256_bytes(source_bytes)
    c_bytes = lowered.c_source.encode("utf-8")

    text_sec = next(sec for sec in sections if sec.name == ".text")
    text_addr = text_sec.addr
    text_size = len(text_sec.data)
    text_end = text_addr + text_size

    erased_vars = _unique_erased_vars(
        cast("list[dict[str, object]]", receipt["erased_proof_sites"]),
        {sp.name for sp in subprograms},
    )

    strtab = dwarf_debug._DebugStr()
    debug_abbrev = dwarf_debug._build_debug_abbrev()
    debug_info = _build_sync_debug_info(
        source_name,
        text_addr,
        text_end,
        subprograms,
        erased_vars,
        strtab,
    )
    debug_line = dwarf_debug._build_debug_line(
        source_name,
        len(source_bytes),
        line_entries,
        text_end,
    )
    main_low = symbols["main"][1] if "main" in symbols else text_addr
    debug_frame = _build_sync_debug_frame(
        subprograms,
        epilogue_lc_pcs,
        fallback_range=(main_low, text_end),
    )
    build_id_note = dwarf_debug._build_gnu_build_id(exe_sha256)

    sidecar_sections = [
        dwarf_debug._SidecarSection(".note.gnu.build-id", SHT_NOTE, 0, 0, 4, build_id_note),
        dwarf_debug._SidecarSection(".debug_abbrev", SHT_PROGBITS, 0, 0, 1, debug_abbrev),
        dwarf_debug._SidecarSection(".debug_info", SHT_PROGBITS, 0, 0, 1, debug_info),
        dwarf_debug._SidecarSection(".debug_line", SHT_PROGBITS, 0, 0, 1, debug_line),
        dwarf_debug._SidecarSection(".debug_str", SHT_PROGBITS, 0, 0, 1, bytes(strtab.blob)),
        dwarf_debug._SidecarSection(".debug_frame", SHT_PROGBITS, 0, 0, 8, debug_frame),
    ]
    sidecar_bytes = dwarf_debug._sidecar_elf_bytes(entry, sidecar_sections)
    sidecar_sha256 = sha256_bytes(sidecar_bytes)

    manifest: dict[str, object] = {
        "schema": MANIFEST_SCHEMA,
        "module": lowered.module_name,
        "target": "riscv64-purecap-cheri",
        "abi": "purecap",
        "dwarf_version": DWARF_VERSION,
        "language_code": HOLDFAST_DW_LANG,
        "build_id": exe_sha256,
        "executable": {
            "name": f"{stem}.elf",
            "size": len(exe_bytes),
            "sha256": exe_sha256,
            "entry": entry,
            "text_addr": text_addr,
            "text_size": text_size,
        },
        "sidecar": {
            "name": f"{stem}.elf.debug.elf",
            "size": len(sidecar_bytes),
            "sha256": sidecar_sha256,
        },
        "source": {
            "name": source_name,
            "size": len(source_bytes),
            "sha256": source_sha256,
            "lines": index.physical_line_count,
        },
        "lowered_c": {
            "name": f"{stem}.c",
            "size": len(c_bytes),
            "sha256": sha256_bytes(c_bytes),
            "source_map_sha256": receipt["source_map_sha256"],
        },
        "subprograms": [
            {"name": sp.name, "low_pc": sp.low_pc, "high_pc": sp.high_pc, "decl_line": sp.decl_line}
            for sp in subprograms
        ],
        "erased_variables": erased_vars,
        "line_count": len(line_entries),
        "line_mappings": line_map_records,
    }
    return _Artifacts(stem, exe_bytes, sidecar_bytes, c_bytes, manifest)


def emit_sync_debug_bundle(
    root: Path,
    source_path: Path,
    output_dir: Path,
    *,
    ccomp_path: Path | None = None,
) -> dict[str, object]:
    """Emit the mapping control, DWARF v4 sidecar and lowered source for one synchronous module."""
    source_bytes = holdfast_parser.read_source(source_path)
    artifacts = _build_artifacts(root, source_path.name, source_bytes)
    stem = artifacts.stem
    exe_path = output_dir / f"{stem}.elf"
    dbg_path = output_dir / f"{stem}.elf.debug.elf"
    man_path = output_dir / "manifest.json"
    bound_src_path = output_dir / source_path.name
    c_path = output_dir / f"{stem}.c"
    if bound_src_path in (exe_path, dbg_path, man_path, c_path):
        raise ValueError("HoldFast source name collides with a debug bundle output")
    output_dir.mkdir(parents=True, exist_ok=True)
    bound_src_path.write_bytes(source_bytes)
    c_path.write_bytes(artifacts.lowered_c)
    exe_path.write_bytes(artifacts.executable)
    dbg_path.write_bytes(artifacts.sidecar)

    resolved_ccomp = env.resolve_ccomp(ccomp_path)
    if resolved_ccomp is not None:
        comp_res = compiler_diff.compile_c([str(resolved_ccomp)], c_path, output_dir / "ccomp")
        if comp_res.exit_code != 0 or comp_res.stream is None:
            raise RuntimeError(f"CompCert compilation failed for {source_path}: {comp_res.output}")
        ccomp_meta: dict[str, object] = {
            "available": True,
            "ccomp": str(resolved_ccomp),
            "exit_code": comp_res.exit_code,
            "assembly_sha256": comp_res.stream_sha256,
            "assembly_line_count": comp_res.assembly_line_count,
            **_extract_ccomp_instruction_metadata(comp_res.stream),
        }
    else:
        ccomp_meta = {"available": False, "reason": "FreeHold ccomp executable not available"}
    manifest = {**artifacts.manifest, "ccomp": ccomp_meta}
    publish_report(man_path, manifest)

    verified = _verify_sidecar(
        dbg_path,
        man_path,
        exe_path,
        readelf_path=default_readelf(),
        source_path=bound_src_path,
        artifacts=artifacts,
    )

    return {
        "schema": MANIFEST_SCHEMA,
        "module": manifest["module"],
        "executable_path": str(exe_path),
        "sidecar_path": str(dbg_path),
        "manifest_path": str(man_path),
        "source_path": str(bound_src_path),
        "c_path": str(c_path),
        "executable_sha256": verified["executable_sha256"],
        "sidecar_sha256": verified["sidecar_sha256"],
        "source_sha256": verified["source_sha256"],
        "lowered_c_sha256": verified["lowered_c_sha256"],
        "build_id": verified["build_id"],
        "language_code": HOLDFAST_DW_LANG,
        "text_addr": verified["text_addr"],
        "text_size": verified["text_size"],
        "entry": verified["entry"],
        "subprograms": manifest["subprograms"],
        "erased_variables": manifest["erased_variables"],
        "line_count": manifest["line_count"],
        "ccomp": ccomp_meta,
        "verified": verified,
    }
