# SPDX-License-Identifier: Apache-2.0
"""Scalar CHERI-RISC-V fallback for [Find](../../docs/language/systems-profile.md#bounded-byte-search)."""

import struct
import subprocess
import tempfile
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path

from elftools.elf.elffile import ELFFile
from elftools.elf.sections import SymbolTableSection

from toolchain import (
    commit_trace,
    compiler_diff,
    find_byte,
    packet_entry_audit,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.hashing import file_sha256, sha256_bytes

# Arguments are c10 (read-only span), x11 (length), x12 (key), x13 (request).
# Results are x10 (first index or length) and x11 (scalar or refused).
LEAF = """hf_find:
    addi x5, x0, 2
    bgeu x13, x5, rejected
    addi x14, x0, 0
loop:
    beq x14, x11, found
    lbu x5, 0(c10)
    beq x5, x12, found
    cincoffsetimm c10, c10, 1
    addi x14, x14, 1
    j loop
found:
    addi x10, x14, 0
    addi x11, x0, 1
    ret
rejected:
    addi x10, x0, 0
    addi x11, x0, 0
    ret
hf_end:
"""


def examples() -> list[bytes]:
    inputs = [b""]
    for n in (31, 32, 33):
        inputs.extend((bytes(n), bytes(n-1) + b"\xff", b"\x00\xff\xff" + bytes(n-3)))
    return inputs


def program() -> str:
    lines = [".text", "main:", "    cmove c16, c1"]
    inputs = examples()
    for i, data in enumerate(inputs):
        for mode in range(4):
            index, evidence, _ = find_byte.expected(data, 255, mode, False)
            lines.extend((
                f"    li x5, case_{i}", "    csetaddr c10, c4, x5",
                f"    li x11, {len(data)}", "    csetbounds c10, c10, x11",
                "    li x5, 2", "    candperm c10, c10, x5",
                "    li x12, 255", f"    li x13, {mode}", "    call hf_find",
                f"    li x5, {index}", "    bne x10, x5, bad",
                f"    li x5, {evidence}", "    bne x11, x5, bad",
            ))
    lines.extend(("    li x10, 0", "    j finish", "bad:", "    li x10, 1", "finish:",
                  "    cmove c1, c16", "    ret", LEAF, ".data"))
    for i, data in enumerate(inputs):
        lines.extend((f"case_{i}:", "    .byte " + ", ".join(str(b) for b in (data or bytes(1)))))
    return "\n".join(lines) + "\n"


def build(source: str) -> tuple[bytes, dict[str, tuple[str, int]]]:
    refused, image, symbols, _ = compiler_diff.assemble_bytes(source, "rv64-search")
    if refused:
        raise ValueError(f"search assembly refused: {refused[0]}")
    return image, symbols


WORDS = (
    0x00200293, 0x0256F663, 0x00000713,
    0x00B70C63, 0x00054283, 0x00C28863, 0x0015155B, 0x00170713, 0xFEDFF06F,
    0x00070513, 0x00100593, 0x00008067, 0x00000513, 0x00000593, 0x00008067,
)


@dataclass(frozen=True)
class Region:
    digest: str
    start: int
    offset: int
    code: tuple[int, ...]


def locate(image: bytes) -> Region:
    elf = ELFFile(BytesIO(image))
    if (elf.elfclass != 64 or not elf.little_endian or elf["e_machine"] != "EM_RISCV"
            or elf["e_type"] != "ET_EXEC"):
        raise ValueError("expected an RV64 executable")
    table = elf.get_section_by_name(".symtab")
    if not isinstance(table, SymbolTableSection):
        raise TypeError("missing search symbol table")
    addresses = []
    for name in ("hf_find", "hf_end"):
        syms = table.get_symbol_by_name(name)
        if syms is None or len(syms) != 1 or elf.get_section(syms[0]["st_shndx"]).name != ".text":
            raise ValueError(f"missing or ambiguous text symbol {name}")
        addresses.append(int(syms[0]["st_value"]))
    start, end = addresses
    mappings = [p for p in elf.iter_segments() if p["p_type"] == "PT_LOAD"
                and p["p_vaddr"] < end and p["p_vaddr"] + p["p_memsz"] > start]
    if (start % 4 or end-start != 4*len(WORDS) or len(mappings) != 1 or mappings[0]["p_flags"] != 5
            or start < mappings[0]["p_vaddr"] or end > mappings[0]["p_vaddr"] + mappings[0]["p_filesz"]):
        raise ValueError("incomplete or ambiguous executable mapping")
    offset = start - mappings[0]["p_vaddr"] + mappings[0]["p_offset"]
    return Region(sha256_bytes(image), start, offset, struct.unpack_from(f"<{len(WORDS)}I", image, offset))


def edges(pc: int, word: int) -> tuple[int, ...]:
    if word == 0x8067:
        return ()
    op = word & 127
    if op == 0x63:
        delta = ((word >> 31) * -4096 + ((word >> 7) & 1) * 2048 +
                 ((word >> 25) & 63) * 32 + ((word >> 8) & 15) * 2)
    elif op == 0x6F:
        delta = ((word >> 31) * -1048576 + (word & 0xFF000) +
                 ((word >> 20) & 1) * 2048 + ((word >> 21) & 1023) * 2)
    else:
        return (pc+1,)
    if delta % 4:
        raise ValueError("unaligned search branch")
    target = pc + delta // 4
    return (pc+1, target) if op == 0x63 else (target,)


def audit(image: bytes, region: Region) -> dict[str, object]:
    if region != locate(image):
        raise ValueError("stale RV64 search region")
    pending = [0]
    visited: dict[int, tuple[int, ...]] = {}
    while pending:
        pc = pending.pop()
        if pc in visited:
            continue
        if not 0 <= pc < len(WORDS):
            raise ValueError("search branch escapes")
        word = region.code[pc]
        if word != WORDS[pc]:
            reason = {0xFF010113: "stack allocation", 0x000280E7: "indirect call",
                      0x00052283: "widened load"}.get(word, "inconclusive")
            raise ValueError(f"{reason} at leaf word {pc}, ELF offset {region.offset+4*pc}: {word:08x}")
        visited[pc] = edges(pc, word)
        pending.extend(visited[pc])
    if len(visited) != len(WORDS):
        raise ValueError("incomplete control-flow coverage")
    return {"image_sha256": region.digest, "offset": region.offset, "base": region.start,
            "word_edges": visited, "bytes": 4*len(WORDS), "verdict": "passed"}


def proof(root: Path, code: tuple[int, ...]) -> dict[str, object]:
    words = "; ".join(f"0x{word:08x}" for word in code)
    witness = f"""(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List NArith.NArith.
Require Import find_byte find_rv64.
Import ListNotations SearchRV64.
Definition linked : list N := [{words}]%N.
Theorem matches : linked = body.
Proof. reflexivity. Qed.
Definition dispatch := fun m k xs => simulation linked m k xs matches.
Definition scalar := fun m k xs l b => bounded linked m k xs l b matches.
Definition refusal := fun m k xs => denied linked m k xs matches.
"""
    units = [(name, (root / "tools" / "rocq" / name).read_bytes()) for name in ("find_byte.v", "find_rv64.v")]
    units.append(("RVSearchImage.v", witness.encode("ascii")))
    for name, source in units:
        text = source.decode("utf-8")
        solver_ledger.check_kernel_profile(text)
        if solver_ledger.ledger(text):
            raise ValueError(f"unexpected assumption in {name}")
    refs = ["FindByte.earliest", "SearchRV64.loop", "RVSearchImage.matches", "RVSearchImage.dispatch",
            "RVSearchImage.scalar", "RVSearchImage.refusal"]
    try:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=["find_byte", "find_rv64", "RVSearchImage"], theorem_refs=refs,
            module_name="FindRV64", prefix="holdfast-find-rv64-",
        )
    except subprocess.CalledProcessError as exc:
        raise RuntimeError(f"RV64 search replay failed {exc.stderr or exc.stdout}") from exc
    if axioms:
        raise ValueError(f"unexpected search assumptions {axioms}")
    return {"theorems": refs, "rocqchk_axioms": axioms,
            "units": {name: sha256_bytes(data) for name, data in units}}


def replay(trace: list[str], region: Region, symbols: dict[str, tuple[str, int]]) -> dict[str, object]:
    """Compare Sail retirement and effects with the independent first-index oracle."""
    entries = [i for i, row in enumerate(trace) if row.startswith(f"I {region.start:016X} ")]
    inputs = examples()
    if len(entries) != 4*len(inputs) or any(r.startswith("T ") for r in trace):
        raise ValueError("incomplete or trapped search trace")
    steps = loaded = 0
    for call, entry in enumerate(entries):
        cursor = entry
        case, mode = divmod(call, 4)
        data = inputs[case]
        base = symbols[f"case_{case}"][1]
        index, route, reads = find_byte.expected(data, 255, mode, False)
        path = ([0, 1, 12, 13, 14] if not route else
                [0, 1, 2] + [3, 4, 5, 6, 7, 8]*index +
                ([3] if index == len(data) else [3, 4, 5]) + [9, 10, 11])
        site = 0
        for pc in path:
            if cursor >= len(trace) or trace[cursor] != f"I {region.start+4*pc:016X} {region.code[pc]:08X}":
                raise ValueError(f"wrong retired path at call {call}, word {pc}")
            cursor += 1
            begin = cursor
            while cursor < len(trace) and not trace[cursor].startswith("I "):
                cursor += 1
            effects = trace[begin:cursor]
            want: list[str] = []
            if pc == 4:
                off, width = reads[site]
                byte = data[off]
                want = [f"R {base+off:016X} {width} 0 {byte:02X}", f"X 5 0 {byte:016X}"]
                site += 1
            elif pc == 6:
                if (len(effects) != 1 or not effects[0].startswith("X 10 1 ")
                        or not effects[0].endswith(f"{base+site:08X}")):
                    raise ValueError(f"lost capability cursor at call {call}")
                continue
            elif pc in (0, 2, 7, 9, 10, 12, 13):
                reg, value = {0: (5, 2), 2: (14, 0), 7: (14, site),
                              9: (10, index), 10: (11, route), 12: (10, 0), 13: (11, 0)}[pc]
                want = [f"X {reg} 0 {value:016X}"]
            if effects != want:
                raise ValueError(f"wrong effects at call {call}, word {pc}: {effects}")
        if site != len(reads) or len(path) > 6*len(data)+7:
            raise ValueError("incorrect traffic or instruction count")
        steps += len(path)
        loaded += site
    observed = sum(1 for row in trace if row.startswith("I ")
                   and region.start <= int(row.split()[1], 16) < region.start + 4*len(region.code))
    if steps != observed:
        raise ValueError("unexpected leaf execution")
    return {"calls": len(entries), "refused": 2*len(inputs), "scalar": 2*len(inputs),
            "instructions": steps, "read_bytes": loaded, "trace_sha256": sha256_bytes("\n".join(trace).encode())}


def simulate(image: bytes, sim: Path, config: Path) -> tuple[compiler_diff.SimulatorResult, list[str]]:
    with tempfile.TemporaryDirectory(prefix="holdfast-find-rv64-") as tmp:
        work = Path(tmp)
        elf = work / "search.elf"
        elf.write_bytes(image)
        result = compiler_diff.run_image([str(sim)], config, elf, work, observations=[])
        if result.verdict not in ("pass", "trap"):
            raise ValueError(result.detail)
        return result, commit_trace.normalize_records((work / "search.sail.log").read_text().splitlines())


def changed(image: bytes, region: Region, pc: int, word: int) -> bytes:
    patched = bytearray(image)
    struct.pack_into("<I", patched, region.offset + 4*pc, word)
    return bytes(patched)


def qualify(root: Path, simulator: Path | None = None, profile: Path | None = None) -> dict[str, object]:
    paths = packet_entry_audit._resolve_sail(simulator, profile)
    if paths is None:
        raise ValueError("supply a FreeHold Sail simulator and matching profile")
    sim, config = paths
    with parser.cached_build(root) as compiled:
        authored = find_byte.project(compiled, (root / find_byte.SOURCE).read_bytes())
    source = program()
    image, symbols = build(source)
    if (image, symbols) != build(source):
        raise ValueError("RV64 search image did not reproduce")
    region = locate(image)
    checked = audit(image, region)
    result, trace = simulate(image, sim, config)
    if result.verdict != "pass":
        raise ValueError(result.detail)
    replayed = replay(trace, region, symbols)
    fault, log = simulate(changed(image, region, 4, 0x00154283), sim, config)
    if (fault.verdict != "trap" or fault.htif_code != 284 or log.count("T 0 28") != 1
            or f"C 341 {region.start+16:016X}" not in log or "C 343 0000000000000141" not in log):
        raise ValueError("one-byte overread did not trap at the expected load")
    return {"accepted": True, "source": authored, "assembly_sha256": sha256_bytes(source.encode()),
            "scope": "FreeHold CHERI-RISC-V Sail, ordinary immutable memory, scalar only",
            "rebuilt": True, "audit": checked, "replay": replayed, "proof": proof(root, region.code),
            "simulator_sha256": file_sha256(sim), "profile_sha256": file_sha256(config),
            "overread_control": fault.detail, "harness_sha256": file_sha256(Path(__file__))}
