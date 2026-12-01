# SPDX-License-Identifier: Apache-2.0
"""Controls for the protected packet entry transcript reader."""

import struct
import tempfile
from pathlib import Path

from tests.harness import Case, ensure, raises
from toolchain import compiler_diff as cd
from toolchain import dialect, packet_entry, packet_protected

BASE = 0x8000_0000
FRAME = BASE + 0x1000
RESULT = FRAME + packet_protected.RESULT_OFFSET
DESTINATION = FRAME + packet_protected.DESTINATION_OFFSET
PACKET = FRAME + packet_protected.PACKET_OFFSET
GUARD = BASE + 4
READ_LENGTH = BASE + 8
BOUND_CHECK = BASE + 16
REFUSAL = BASE + 24
RAW = BASE + 32
RESUME = BASE + 36
SYMBOLS = {
    label: (".text", address)
    for label, address in (
        (packet_protected.GUARD, GUARD),
        (packet_protected.PACKET_BOUND_CHECK, BOUND_CHECK),
        (packet_protected.REFUSE, REFUSAL),
        (packet_protected.RAW, RAW),
        (packet_protected.RESUME, RESUME),
    )
}


def _write(address: int, data: bytes) -> list[str]:
    return [f"W {address + i:X} 1 0 {byte:02X}" for i, byte in enumerate(data)]


def _trace(case: str) -> list[str]:
    scenario = packet_protected.SCENARIOS["short" if case == "truncated" else case]
    offset = scenario.packet_offset
    dst, pkt = bytes.fromhex(scenario.before), bytes.fromhex(scenario.packet)
    spans = packet_entry.SPAN_LAYOUT
    records = [
        f"I {BASE:016X} 00000000", f"X 2 1 {FRAME:016X}",
        *(f"X {reg} 1 {FRAME + at:016X}" for _, reg, at, _, _ in packet_protected.ARGUMENTS),
        *_write(FRAME + 64, dst), *_write(FRAME + offset, pkt),
        *_write(DESTINATION, spans.pack(64, 64, len(dst), 1, 1, 1)),
        *_write(PACKET, spans.pack(offset, offset, len(pkt), 1, 1, 1)),
        f"I {GUARD:016X} 00000000",
    ]
    cgetlen = dialect.encode("cgetlen", [5, 13], READ_LENGTH)
    bound = packet_protected.TRUNCATED if case == "truncated" else packet_entry.SPAN_OBJECT_BYTES
    records.extend((f"I {READ_LENGTH:016X} {cgetlen:08X}", f"X 5 0 {bound:016X}",
                    f"I {BOUND_CHECK - 4:016X} 00000000", f"I {BOUND_CHECK:016X} 00000000"))
    if case == "truncated":
        records.extend((f"I {REFUSAL:016X} 00000000", "X 10 0 0000000000000001",
                        f"I {REFUSAL + 4:016X} 00000000"))
    else:
        records.extend((f"I {BOUND_CHECK + 4:016X} 00000000", f"I {RAW:016X} 00000000",
                        *_write(RESULT, b"\0" * 4 + b"\1\0\0\0")))
    return [*records, f"I {RESUME:016X} 00000000"]


def _outcomes() -> None:
    for case, outcome in (("short", "FramingShort"), ("overlap", "FramingShort"), ("truncated", "descriptor-refused")):
        report = packet_protected.observe(case, _trace(case), SYMBOLS)
        ensure(report["outcome"] == outcome, f"{case} appends the required result")
        ensure(report["body_pc"] == (None if case == "truncated" else RAW), f"{case} body reachability")
        ensure(report["guard_memory_events"] == 0, f"{case} counts no guard memory events")


def _refusals() -> None:
    short = _trace("short")
    truncated = _trace("truncated")
    guard_at = short.index(f"I {GUARD:016X} 00000000")
    refusal_at = truncated.index(f"I {REFUSAL:016X} 00000000")
    body_at = short.index(f"I {RAW:016X} 00000000")
    missing_field = f"W {PACKET + 35:X} 1 0 00"
    wrong_byte = f"W {PACKET:X} 1 0 00"
    raw_caller_resume = f"I {RESUME:016X} 00000000"
    bound_branch = f"I {BOUND_CHECK:016X} 00000000"
    refusal_return = f"I {REFUSAL + 4:016X} 00000000"
    final_guard_instruction = f"I {BOUND_CHECK + 4:016X} 00000000"
    for case, trace, message in (
        ("short", [line for line in short if line != missing_field], "lacks a recorded write"),
        ("short", [wrong_byte if line == f"W {PACKET:X} 1 0 80" else line for line in short],
         "descriptor fields changed"),
        ("short", [*short[:guard_at + 1], f"R {PACKET:X} 1 0 80", *short[guard_at + 1:]],
         "guard touched memory"),
        ("truncated", [*truncated[:refusal_at], *short[body_at:]], "branch and return sequence changed"),
        ("truncated", [line for line in truncated if line != f"X 5 0 {packet_protected.TRUNCATED:016X}"],
         "did not observe the expected packet capability length"),
        ("truncated", [line for line in truncated if line != bound_branch], "guard instruction path changed"),
        ("truncated", [line for line in truncated if line != refusal_return], "guard instruction path changed"),
        ("short", [line for line in short if line != final_guard_instruction], "guard instruction path changed"),
        ("short", [*short[:body_at + 1], raw_caller_resume], "did not freshly write FramingShort"),
        ("short", [*short, *short[body_at:]], "branch and return sequence changed"),
    ):
        with raises(ValueError, msg=f"{case} accepted changed entry evidence") as failure:
            packet_protected.observe(case, trace, SYMBOLS)
        ensure(message in str(failure.exception), str(failure.exception))


def _guard_elf_verification() -> None:
    stream = packet_protected.assembly("short") + f"{packet_protected.RAW}:\nret\n"
    labels: dict[str, tuple[str, int]] = {}
    with tempfile.TemporaryDirectory(prefix="holdfast-guard-elf-") as tmp:
        elf_path = Path(tmp) / "guard.elf"
        refusals, _ = cd.assemble(stream, "guard", elf_path, labels=labels)
        ensure(not refusals, f"guard assembly failed: {refusals}")
        elf_bytes = elf_path.read_bytes()
    packet_protected.verify_guard_elf(elf_bytes, labels)

    # Locate the executable PT_LOAD offset in the ELF64 header so mutations patch exact code words.
    phoff = struct.unpack_from("<Q", elf_bytes, 32)[0]
    text_file_offset = struct.unpack_from("<Q", elf_bytes, phoff + 8)[0]
    text_base = cd.asm.TEXT_BASE
    nop = dialect.encode("addi", [0, 0, 0], 0)
    bound_check = labels[packet_protected.PACKET_BOUND_CHECK][1]
    refused = labels[packet_protected.REFUSE][1]

    def patch_word(pc: int, word: int) -> bytes:
        offset = text_file_offset + (pc - text_base)
        return elf_bytes[:offset] + struct.pack("<I", word) + elf_bytes[offset + 4:]

    mutations = (
        patch_word(bound_check, nop),
        patch_word(bound_check - 4, dialect.encode("addiw", [7, 0, 32], bound_check - 4)),
        patch_word(refused - 4, nop),
        patch_word(refused, dialect.encode("addiw", [10, 0, 0], refused)),
    )
    for mutated in mutations:
        with raises(ValueError, msg="mutated guard ELF was accepted"):
            packet_protected.verify_guard_elf(mutated, labels)


def cases() -> list[Case]:
    return [Case("protected-packet-entry-distinguishes-framing-from-capability-refusal", _outcomes),
            Case("protected-packet-entry-refuses-changed-transcript", _refusals),
            Case("protected-packet-guard-elf-verifies-instructions-and-refuses-mutations", _guard_elf_verification)]
