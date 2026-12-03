# SPDX-License-Identifier: Apache-2.0
"""Write fixed-address RISC-V ELF64 with physical PT_LOAD segments and .symtab, .strtab and
.shstrtab for tohost, signature bounds and program symbols used by the simulator's loader.
"""

import struct
from dataclasses import dataclass, field
from math import gcd
from pathlib import Path

EM_RISCV = 243
ET_EXEC = 2

PT_LOAD = 1
PF_X, PF_W, PF_R = 1, 2, 4

SHT_PROGBITS, SHT_SYMTAB, SHT_STRTAB = 1, 2, 3
SHF_WRITE, SHF_ALLOC, SHF_EXECINSTR = 0x1, 0x2, 0x4

STB_GLOBAL = 1
STT_NOTYPE = 0

EHDR_SIZE, PHDR_SIZE, SHDR_SIZE, SYM_SIZE = 64, 56, 64, 24


@dataclass
class Section:
    """One loadable section: a name, the address it is composed at, and bytes."""

    name: str
    addr: int
    data: bytearray = field(default_factory=bytearray)
    writable: bool = False
    executable: bool = False

    @property
    def flags(self) -> int:
        return (SHF_ALLOC | (SHF_WRITE if self.writable else 0)
                | (SHF_EXECINSTR if self.executable else 0))

    @property
    def p_flags(self) -> int:
        return PF_R | (PF_W if self.writable else 0) | (PF_X if self.executable else 0)


class _Strtab:
    def __init__(self) -> None:
        self.blob = bytearray(b"\0")

    def add(self, name: str) -> int:
        if "\0" in name:
            raise ValueError(f"ELF name contains NUL: {name!r}")
        if not name:
            return 0
        offset = len(self.blob)
        self.blob += name.encode() + b"\0"
        return offset


def build_elf_bytes(sections: list[Section], symbols: dict[str, tuple[str, int]], entry: int) -> bytes:
    """Assemble ELF64 sections and symbol table in memory. Symbols map names to sections and addresses."""
    # Keep empty sections that define symbols so those symbols have section indices.
    named = {section for section, _ in symbols.values()}
    sections = [s for s in sections if s.data or s.name in named]
    # Unique names keep symbol and loader lookups unambiguous.
    section_names = {".symtab", ".strtab", ".shstrtab"}
    for section in sections:
        if section.name in section_names:
            raise ValueError(f"duplicate or reserved ELF section name: {section.name}")
        section_names.add(section.name)
    index_of = {s.name: i + 1 for i, s in enumerate(sections)}
    for name, (section, _) in symbols.items():
        if section not in index_of:
            raise ValueError(f"symbol {name} is in no emitted section")

    shstrtab, strtab = _Strtab(), _Strtab()
    sh_names = [shstrtab.add("")] + [shstrtab.add(s.name) for s in sections]
    sh_names += [shstrtab.add(n) for n in (".symtab", ".strtab", ".shstrtab")]

    symtab = bytearray(SYM_SIZE)  # the null symbol
    for name, (section, value) in sorted(symbols.items()):
        symtab += struct.pack("<IBBHQQ", strtab.add(name),
                              (STB_GLOBAL << 4) | STT_NOTYPE, 0,
                              index_of[section], value, 0)

    # After ELF/program headers, emit section data, symbols, strings and section headers in order.
    offset = EHDR_SIZE + PHDR_SIZE * len(sections)
    blobs: list[tuple[int, bytes]] = []
    sh_offsets: list[int] = []
    for section in sections:
        # Align file offsets to 16 bytes. Declare only alignment also satisfied by the absolute address.
        offset = _align_up(offset, 16)
        sh_offsets.append(offset)
        blobs.append((offset, bytes(section.data)))
        offset += len(section.data)

    tables = []
    for blob in (bytes(symtab), bytes(strtab.blob), bytes(shstrtab.blob)):
        offset = _align_up(offset, 8)
        tables.append((offset, blob))
        blobs.append((offset, blob))
        offset += len(blob)

    shoff = _align_up(offset, 8)

    out = bytearray()
    out += struct.pack(
        "<4sBBBBB7xHHIQQQIHHHHHH",
        b"\x7fELF", 2, 1, 1, 0, 0,          # class 64, little-endian, SYSV
        ET_EXEC, EM_RISCV, 1,
        entry, EHDR_SIZE, shoff, 0,
        EHDR_SIZE, PHDR_SIZE, len(sections),
        SHDR_SIZE, len(sections) + 4, len(sections) + 3,
    )
    for section, file_offset in zip(sections, sh_offsets, strict=True):
        out += struct.pack("<IIQQQQQQ", PT_LOAD, section.p_flags, file_offset,
                           section.addr, section.addr,
                           len(section.data), len(section.data), gcd(section.addr, 16))

    for at, blob in blobs:
        out += b"\0" * (at - len(out))
        out += blob
    out += b"\0" * (shoff - len(out))

    out += bytes(SHDR_SIZE)  # the null section header
    for i, (section, file_offset) in enumerate(zip(sections, sh_offsets, strict=True)):
        out += struct.pack("<IIQQQQIIQQ", sh_names[i + 1], SHT_PROGBITS,
                           section.flags, section.addr, file_offset,
                           len(section.data), 0, 0, gcd(section.addr, 16), 0)
    symtab_off, symtab_blob = tables[0]
    strtab_off, strtab_blob = tables[1]
    shstrtab_off, shstrtab_blob = tables[2]
    out += struct.pack("<IIQQQQIIQQ", sh_names[-3], SHT_SYMTAB, 0, 0, symtab_off,
                       len(symtab_blob), len(sections) + 2, 1, 8, SYM_SIZE)
    out += struct.pack("<IIQQQQIIQQ", sh_names[-2], SHT_STRTAB, 0, 0, strtab_off,
                       len(strtab_blob), 0, 0, 1, 0)
    out += struct.pack("<IIQQQQIIQQ", sh_names[-1], SHT_STRTAB, 0, 0, shstrtab_off,
                       len(shstrtab_blob), 0, 0, 1, 0)

    return bytes(out)


def write_elf(path: Path, sections: list[Section], symbols: dict[str, tuple[str, int]],
              entry: int) -> None:
    """Emit ELF64 sections. Symbols map names to sections and absolute addresses."""
    path.write_bytes(build_elf_bytes(sections, symbols, entry))


def _align_up(value: int, alignment: int) -> int:
    return (value + alignment - 1) // alignment * alignment
