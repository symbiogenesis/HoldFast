# SPDX-License-Identifier: Apache-2.0
"""Closed AArch64 decoder for the [search leaf](find_byte.S) and its static audit.

Accept exactly the reviewed operands. Compute branch destinations from the
instruction, including untaken edges. No calls, stack space or spills are
allowed in the leaf. An unclassified stack store cannot prove a spill.
"""

import struct
from dataclasses import dataclass
from io import BytesIO

from elftools.elf.constants import SH_FLAGS
from elftools.elf.elffile import ELFFile
from elftools.elf.sections import SymbolTableSection

from toolchain.hashing import sha256_bytes

# The reviewed layout fixes the spill-free allocation and the call graph.
# [Load bounds](../rocq/find_byte.v#address) concern the two indicated sites.
WORDS = (
    0xD2800005, 0xD2800026, 0xF100047F, 0x540002E0, 0xF100087F, 0x54000068,
    0xB5000084, 0xB4000263, 0xD2800006, 0x14000018, 0xD2800046, 0x4E010C40,
    0xCB050027, 0xF10080FF, 0x54000183, 0x8B050007, 0xAD4008E1, 0x910010C6,
    0x6E208C21, 0x6E208C42, 0x4EA21C21, 0x6E30A821, 0x0E013C27, 0x35000067,
    0x910080A5, 0x17FFFFF3, 0xEB0100BF, 0x540000C2, 0x38656807, 0x6B0200FF,
    0x54000060, 0x910004A5, 0x17FFFFFA, 0xAA0503E0, 0xAA0603E1, 0xD65F03C0,
)
_SPILL = 0xF90003E5  # str x5, [sp]
_FORBIDDEN = {0xD10043FF: "stack allocation", 0xD63F00E0: "indirect call", _SPILL: "spill"}
# Bind the one-line-per-instruction source map, including labels and
# directives. Comments and indentation may move a site to a new line.
_LAYOUT = "bf6a09316efba9d63fbdb150b250c4a6657148cb3ec0ae9d4d8ea32194023ef5"


@dataclass(frozen=True)
class Region:
    digest: str
    offset: int
    address: int
    size: int
    source: str
    lines: tuple[int, ...]


def function(image: bytes, name: str) -> tuple[int, int, int]:
    elf = ELFFile(BytesIO(image))
    if (elf.elfclass != 64 or not elf.little_endian or elf["e_machine"] != "EM_AARCH64"
            or elf["e_type"] != "ET_EXEC"):
        raise ValueError("expected a little-endian AArch64 executable")
    table = elf.get_section_by_name(".symtab")
    if not isinstance(table, SymbolTableSection):
        raise TypeError("missing search symbol table")
    symbols = table.get_symbol_by_name(name)
    if symbols is None or len(symbols) != 1 or symbols[0]["st_info"]["type"] != "STT_FUNC":
        raise ValueError(f"expected a unique search function for {name}")
    symbol = symbols[0]
    section = elf.get_section(symbol["st_shndx"])
    start, size = symbol["st_value"], symbol["st_size"]
    if not isinstance(start, int) or not isinstance(size, int):
        raise ValueError("non-integer search function address or size")
    offset = section["sh_offset"] + start - section["sh_addr"]
    if (not isinstance(offset, int) or start % 4 or size <= 0 or size % 4 or offset < 0 or offset + size > len(image)
            or not section["sh_flags"] & SH_FLAGS.SHF_EXECINSTR
            or start < section["sh_addr"] or start + size > section["sh_addr"] + section["sh_size"]
            or not any(p["p_type"] == "PT_LOAD" and p["p_flags"] & 1 and p["p_offset"] <= offset
                       and offset + size <= p["p_offset"] + p["p_filesz"]
                       and start == p["p_vaddr"] + offset - p["p_offset"] for p in elf.iter_segments())):
        raise ValueError("unmapped search code")
    return offset, start, size


def locate(image: bytes, assembly: bytes) -> Region:
    offset, start, size = function(image, "hf_find")
    statements = [(i, line.strip()) for i, line in enumerate(assembly.splitlines(), 1)
                  if line.strip() and not line.lstrip().startswith(b"//")]
    if sha256_bytes(b"\n".join(line for _, line in statements)) != _LAYOUT:
        raise ValueError("unreviewed search assembly layout")
    lines = tuple(i for i, line in statements if not line.startswith(b".") and not line.endswith(b":"))
    return Region(sha256_bytes(image), offset, start, size, sha256_bytes(assembly), lines)


def _target(pc: int, word: int) -> int:
    bits, shift = (26, 0) if word >> 26 == 5 else (19, 5)
    sign = 1 << (bits - 1)
    delta = (word >> shift) & (2 * sign - 1)
    return pc + ((delta ^ sign) - sign)


def edges(pc: int, word: int) -> tuple[int, ...]:
    if word == 0xD65F03C0:
        return ()
    if word >> 26 == 5:
        return (_target(pc, word),)
    if word >> 24 in (0x54, 0xB4, 0xB5, 0x35):
        return (pc + 1, _target(pc, word))
    return (pc + 1,)


def words(image: bytes, region: Region) -> tuple[int, ...]:
    return tuple(int.from_bytes(image[i:i+4], "little")
                 for i in range(region.offset, region.offset + region.size, 4))


# Independent expected register access encodings for the three
# [driver functions](find_byte_mmio.S). Kernel replay reconstructs
# these from the typed register operations.
DRIVER = {
    "hf_submit": (
        0xB9000401, 0xB9000802, 0xB9000C03, 0xB9001004, 0xB9001405, 0xF9000C06, 0xD50332BF,
        0xB9000002, 0xD65F03C0,
    ),
    "hf_cancel": (0xD50332BF, 0xB9002001, 0xD65F03C0),
    "hf_receive": (
        0xB9402802, 0xD50331BF, 0xB9402C03, 0xB9403004, 0xB9403405, 0xB9403806, 0xB9403C07,
        0xF9402008, 0xD50333BF, 0xB9000022, 0xB9000423, 0xB9000824, 0xB9000C25, 0xB9001026,
        0xB9001427, 0xF9000C28, 0xD65F03C0,
    ),
}


def driver(image: bytes) -> dict[str, tuple[int, ...]]:
    result = {}
    for name, expected in DRIVER.items():
        offset, _, size = function(image, name)
        actual = tuple(int.from_bytes(image[i:i+4], "little") for i in range(offset, offset + size, 4))
        if actual != expected:
            raise ValueError(f"changed register transfer or barrier in {name}")
        result[name] = actual
    return result


def audit(image: bytes, assembly: bytes, region: Region, *, spill_pc: int | None = None) -> dict[str, object]:
    if region.digest != sha256_bytes(image) or region.source != sha256_bytes(assembly):
        raise ValueError("stale search image or assembly")
    if region != locate(image, assembly):
        raise ValueError("stale search region map")
    if region.size != 4 * len(WORDS) or len(region.lines) != len(WORDS):
        return {"verdict": "inconclusive", "reason": "incomplete region"}
    code = words(image, region)
    pending = [0]
    sites: dict[int, dict[str, object]] = {}
    while pending:
        pc = pending.pop()
        if pc in sites:
            continue
        if not 0 <= pc < len(code):
            return {"verdict": "inconclusive", "reason": "unresolved control flow"}
        word = code[pc]
        site = {"file_offset": region.offset + 4 * pc, "line": region.lines[pc], "word": f"{word:08x}"}
        if word == _SPILL and pc != spill_pc:
            return site | {"verdict": "inconclusive", "reason": "missing allocation provenance"}
        if word in _FORBIDDEN:
            return site | {"verdict": "refused", "reason": _FORBIDDEN[word]}
        if word != WORDS[pc]:
            return site | {"verdict": "inconclusive", "reason": "unreviewed instruction or edge"}
        targets = edges(pc, word)
        sites[pc] = site | {"next_offsets": [region.offset + 4 * q for q in targets]}
        pending.extend(targets)
    if len(sites) != len(code):
        return {"verdict": "inconclusive", "reason": "partial control-flow coverage"}
    return {
        "verdict": "passed", "symbol": "hf_find", "address": region.address, "bytes": region.size,
        "image_sha256": region.digest, "assembly_sha256": region.source, "forbidden": list(_FORBIDDEN.values()),
        "sites": [sites[i] for i in range(len(code))],
    }


def controls(image: bytes, assembly: bytes, region: Region) -> dict[str, object]:
    reports: dict[str, object] = {}
    # Replace the unexecuted refusal-arm assignment. Bind a fresh map
    # for each changed artifact, then separately check stale evidence.
    pc = 8
    for word, reason in (_FORBIDDEN | {0xFFFFFFFF: "unreviewed instruction or edge"}).items():
        offset = region.offset + 4 * pc
        changed = image[:offset] + struct.pack("<I", word) + image[offset+4:]
        fresh = locate(changed, assembly)
        report = audit(changed, assembly, fresh, spill_pc=pc if word == _SPILL else None)
        verdict = "refused" if word in _FORBIDDEN else "inconclusive"
        if (report["verdict"], report["reason"], report["file_offset"]) != (verdict, reason, offset):
            raise ValueError(f"wrong static control for {reason}")
        reports[reason] = report | {"image_sha256": fresh.digest}
        if word == _SPILL:
            unknown = audit(changed, assembly, fresh)
            if unknown.get("reason") != "missing allocation provenance":
                raise ValueError("unclassified stack store was accepted")
            reports["unclassified"] = unknown
        try:
            audit(changed, assembly, region)
        except ValueError as exc:
            if "stale search image" not in str(exc):
                raise
        else:
            raise ValueError("stale search audit accepted")
    return reports


@dataclass(frozen=True)
class Execution:
    index: int
    evidence: int
    reads: tuple[tuple[int, int], ...]
    steps: int


def execute(code: tuple[int, ...], data: bytes, key: int, mode: int, feature: bool) -> Execution:
    """Interpret the reviewed leaf. The register arguments are immutable until return."""
    if code != WORDS:
        raise ValueError("unexpected search body")
    pc = pos = evidence = scratch = answer = tag = 0
    condition = False
    a = b = splat = b""
    accesses: list[tuple[int, int]] = []
    for step in range(1, 40 + 8 * len(data)):
        word = code[pc]
        target = pc + 1
        match word:
            case 0xD2800005:
                pos = 0
            case 0xD2800026 | 0xD2800006 | 0xD2800046:
                evidence = (word >> 5) & 0xFFFF
            case 0xF100047F:
                condition = mode == 1
            case 0xF100087F:
                condition = mode > 2
            case 0x540002E0 | 0x54000068 | 0x54000183 | 0x540000C2 | 0x54000060:
                if condition:
                    target = _target(pc, word)
            case 0xB5000084:
                if feature:
                    target = _target(pc, word)
            case 0xB4000263:
                if mode == 0:
                    target = _target(pc, word)
            case 0x14000018 | 0x17FFFFF3 | 0x17FFFFFA:
                target = _target(pc, word)
            case 0x4E010C40:
                if not feature:
                    raise ValueError("vector instruction without feature")
                splat = bytes([key]) * 16
            case 0xCB050027:
                if pos > len(data):
                    raise ValueError("wrapped remaining length")
                scratch = len(data) - pos
            case 0xF10080FF:
                condition = scratch < 32
            case 0x8B050007:
                scratch = pos
            case 0xAD4008E1:
                if scratch + 32 > len(data):
                    raise ValueError("widened tail read")
                a, b = data[scratch:scratch+16], data[scratch+16:scratch+32]
                accesses.append((scratch, 32))
            case 0x910010C6:
                evidence += 4
            case 0x6E208C21:
                a = bytes(255 * (x == y) for x, y in zip(a, splat, strict=True))
            case 0x6E208C42:
                b = bytes(255 * (x == y) for x, y in zip(b, splat, strict=True))
            case 0x4EA21C21:
                a = bytes(x | y for x, y in zip(a, b, strict=True))
            case 0x6E30A821:
                a = bytes([max(a)])
            case 0x0E013C27:
                scratch = a[0]
            case 0x35000067:
                if scratch:
                    target = _target(pc, word)
            case 0x910080A5:
                pos += 32
            case 0xEB0100BF:
                condition = pos >= len(data)
            case 0x38656807:
                scratch = data[pos]
                accesses.append((pos, 1))
            case 0x6B0200FF:
                condition = scratch == key
            case 0x910004A5:
                pos += 1
            case 0xAA0503E0:
                answer = pos
            case 0xAA0603E1:
                tag = evidence
            case 0xD65F03C0:
                return Execution(answer, tag, tuple(accesses), step)
            case _:
                raise ValueError(f"unknown word {word:08x}")
        pc = target
    raise ValueError("search exceeded the interpreter step limit")
