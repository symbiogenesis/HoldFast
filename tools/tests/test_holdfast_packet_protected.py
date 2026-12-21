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
CALL = BASE + 4
RESUME = CALL + 4
GUARD = RESUME + 4
BOUND_CHECK = GUARD + 61 * 4
REFUSAL = GUARD + 68 * 4
RAW = REFUSAL + 8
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


def _retired(pc: int, word: int = 0) -> str:
    return f"I {pc:016X} {word:08X}"


def _trace(case: str, symbols: dict[str, tuple[str, int]] = SYMBOLS, *, text: memoryview | None = None) -> list[str]:
    guard, refused, raw, resume = (
        symbols[name][1] for name in (packet_protected.GUARD, packet_protected.REFUSE,
                                     packet_protected.RAW, packet_protected.RESUME)
    )
    call = resume - 4

    def linked(pc: int) -> str:
        word = 0 if text is None else struct.unpack_from("<I", text, pc - BASE)[0]
        return _retired(pc, word)

    scenario = packet_protected.SCENARIOS["short" if case == "truncated" else case]
    offset = scenario.packet_offset
    dst, pkt = bytes.fromhex(scenario.before), bytes.fromhex(scenario.packet)
    spans = packet_entry.SPAN_LAYOUT
    records = [
        linked(BASE), f"X 2 1 {FRAME:016X}", f"X 14 1 {guard:016X}",
        *(f"X {reg} 1 {FRAME + at:016X}" for _, reg, at, _, _ in packet_protected.ARGUMENTS),
        *_write(FRAME + 64, dst), *_write(FRAME + offset, pkt),
        *_write(DESTINATION, spans.pack(64, 64, len(dst), 1, 1, 1)),
        *_write(PACKET, spans.pack(offset, offset, len(pkt), 1, 1, 1)),
        _retired(call, dialect.encode("cjalr", [1, 14, 0], call)), f"X 1 1 {resume:016X}",
    ]
    truncated = case == "truncated"
    fault = packet_protected.TRUNCATED_PACKET if truncated else None
    for pc, word, effects in packet_protected._guard_steps(symbols, FRAME, fault=fault):
        if truncated or pc < refused:
            records.extend((_retired(pc, word), *effects))
    if not truncated:
        result = struct.pack("<IIQQQQIII", 0, 1, 0, 64, 64, len(dst), 0, 0, 0)
        records.extend((linked(raw), f"R {DESTINATION + 16:X} 8 0 {len(dst):016X}", *_write(RESULT, result),
                        _retired(raw + 4, dialect.encode("cjalr", [0, 1, 0], raw + 4))))
    return [*records, linked(resume)]


def _outcomes() -> None:
    for case, outcome in (("short", "FramingShort"), ("overlap", "FramingShort"), ("truncated", "descriptor-refused")):
        report = packet_protected.observe(case, _trace(case), SYMBOLS)
        ensure(report["outcome"] == outcome, f"{case} appends the required result")
        ensure(report["body_pc"] == (None if case == "truncated" else RAW), f"{case} body reachability")
        ensure(report["guard_memory_events"] == 0, f"{case} counts no guard memory events")


def _refusals() -> None:
    short = _trace("short")
    truncated = _trace("truncated")
    guard_at = short.index(_retired(GUARD, dialect.encode("cgettag", [5, 10], GUARD)))
    refusal_at = truncated.index(_retired(REFUSAL, dialect.encode("addiw", [10, 0, 1], REFUSAL)))
    body_at = short.index(_retired(RAW))
    missing_field = f"W {PACKET + 35:X} 1 0 00"
    wrong_byte = f"W {PACKET:X} 1 0 00"
    bound_branch = _retired(BOUND_CHECK, dialect.encode("bne", [5, 7, REFUSAL], BOUND_CHECK))
    refusal_return = _retired(REFUSAL + 4, dialect.encode("cjalr", [0, 1, 0], REFUSAL + 4))
    body_return = _retired(RAW + 4, dialect.encode("cjalr", [0, 1, 0], RAW + 4))
    final_guard_instruction = _retired(REFUSAL - 4, dialect.encode("cjal", [0, RAW], REFUSAL - 4))
    packet_perm = _retired(BOUND_CHECK + 4, dialect.encode("cgetperm", [5, 13], BOUND_CHECK + 4))
    perm_at = short.index(packet_perm)
    for case, trace, message in (
        ("short", [line for line in short if line != missing_field], "lacks a recorded write"),
        ("short", [wrong_byte if line == f"W {PACKET:X} 1 0 80" else line for line in short],
         "descriptor fields changed"),
        ("short", [*short[:guard_at + 1], f"R {PACKET:X} 1 0 80", *short[guard_at + 1:]],
         "guard touched memory"),
        ("truncated", [*truncated[:refusal_at], *short[body_at:]], "branch and return sequence changed"),
        ("truncated", [line for line in truncated if line != f"X 5 0 {packet_protected.TRUNCATED:016X}"],
         "guard scalar effects disagree"),
        ("truncated", [line for line in truncated if line != bound_branch], "guard instruction path changed"),
        ("truncated", [line for line in truncated if line != refusal_return], "original link capability"),
        ("short", [line for line in short if line != final_guard_instruction], "guard instruction path changed"),
        ("short", [*short[:perm_at + 1], "X 5 0 0000000000000006", *short[perm_at + 2:]],
         "guard scalar effects disagree"),
        ("short", [*short[:guard_at - 1], f"X 1 1 {RAW:016X}", *short[guard_at:]], "recorded capability call"),
        ("short", [line for line in short if line != body_return], "original link capability"),
        ("short", [*short[:body_at + 1], body_return, _retired(RESUME)], "did not freshly write FramingShort"),
        ("short", [*short, *short[body_at:]], "branch and return sequence changed"),
    ):
        with raises(ValueError, msg=f"{case} accepted changed entry evidence") as failure:
            packet_protected.observe(case, trace, SYMBOLS)
        ensure(message in str(failure.exception), str(failure.exception))


def _framing_fields() -> None:
    short = _trace("short")
    body = short.index(_retired(RAW))
    for i in range(52):
        store = next(line for line in short if line.startswith(f"W {RESULT + i:X} "))
        at = short.index(store)
        missing = [*short[:at], *short[at + 1:]]
        changed = [*short[:at], f"W {RESULT + i:X} 1 0 FF", *short[at + 1:]]
        stale = [*short[:1], store, *missing[1:]]
        for trace in (missing, changed, stale):
            with raises(ValueError, msg=f"accepted missing, altered or stale result byte {i}") as failure:
                packet_protected.observe("short", trace, SYMBOLS)
            ensure("FramingShort" in str(failure.exception), str(failure.exception))

    for access, expected in (
        (f"R {FRAME + 64:X} 1 0 00", "touched the backing arena"),
        (f"R {DESTINATION + 16:X} 8 0 0000000000000007", "disagrees with the caller"),
        (f"R {PACKET + 35:X} 2 0 0000", "crosses the initialized fields"),
        (f"W {DESTINATION:X} 1 0 40", "wrote an input descriptor"),
        (f"W {PACKET + 32:X} 1 0 01", "wrote an input descriptor"),
        (f"W {RESULT + 48:X} 8 0 0000000000000000", "crosses the initialized fields"),
        (f"W {RESULT + 8:X} 8 1 0000000000000000", "tagged scalar field"),
        (f"R {RESULT:X} 1 0 00", "lacks a recorded write"),
    ):
        altered = [*short[:body + 1], access, *short[body + 1:]]
        with raises(ValueError, msg=f"unexpected protected-body access {access}") as failure:
            packet_protected.observe("short", altered, SYMBOLS)
        ensure(expected in str(failure.exception), str(failure.exception))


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
    with raises(ValueError, msg="guard terminal jump may not target the refusal instructions"):
        packet_protected.verify_guard_elf(elf_bytes, {**labels, packet_protected.RAW: (".text", refused)})


def cases() -> list[Case]:
    return [Case("protected-packet-entry-distinguishes-framing-from-capability-refusal", _outcomes),
            Case("protected-packet-entry-refuses-changed-transcript", _refusals),
            Case("protected-packet-entry-checks-all-result-and-descriptor-fields", _framing_fields),
            Case("protected-packet-guard-elf-verifies-instructions-and-refuses-mutations", _guard_elf_verification)]
