# SPDX-License-Identifier: Apache-2.0
"""Exercise the packet entry's concrete pre-metadata checks in Sail."""

import struct
import tempfile
from pathlib import Path

from toolchain import commit_trace, dialect, env, first_slice, packet_entry
from toolchain import compiler_diff as cd
from toolchain import parser as holdfast_parser
from toolchain.atomic import publish_report
from toolchain.hashing import file_sha256

GUARD = "__holdfast_packet_checked_entry"
REFUSE = "__holdfast_packet_entry_refused"
PACKET_BOUND_CHECK = "__holdfast_packet_descriptor_bound_check"
RESUME = "__holdfast_packet_caller_resume"
RAW = "__holdfast_packet_raw_entry"

LOAD = 2
STORE = 4
RESULT_OFFSET = packet_entry.ARENA_BYTES
DESTINATION_OFFSET = RESULT_OFFSET + packet_entry.RESULT_OBJECT_BYTES
PACKET_OFFSET = DESTINATION_OFFSET + packet_entry.SPAN_OBJECT_BYTES
ARGUMENTS = (
    ("arena", 10, 0, packet_entry.ARENA_BYTES, LOAD | STORE),
    ("result", 11, RESULT_OFFSET, packet_entry.RESULT_OBJECT_BYTES, LOAD | STORE),
    ("destination_descriptor", 12, DESTINATION_OFFSET, packet_entry.SPAN_OBJECT_BYTES, LOAD | STORE),
    ("packet_descriptor", 13, PACKET_OFFSET, packet_entry.SPAN_OBJECT_BYTES, LOAD),
)
FRAME = 320
SAVED_LINK = 304
TRUNCATED = 32
REFUSAL = 1

SCENARIOS = {
    scenario.name: scenario for scenario in packet_entry.SCENARIOS
    if scenario.name in {"short", "overlap"}
}


def assembly(case: str) -> str:
    """Derive and check the four concrete argument capabilities before the raw call."""
    scenario = SCENARIOS["short" if case == "truncated" else case]
    dst, pkt = bytes.fromhex(scenario.before), bytes.fromhex(scenario.packet)
    stores = []
    for offset, data in ((64, dst), (scenario.packet_offset, pkt)):
        for at, value in enumerate(data, offset):
            stores.extend((f"li t0, {value}", f"sb t0, {at}(csp)"))
    for address, offset, size in ((DESTINATION_OFFSET, 64, len(dst)),
                                  (PACKET_OFFSET, scenario.packet_offset, len(pkt))):
        stores.extend((f"li t0, {offset}", f"sd t0, {address}(csp)", f"sd t0, {address + 8}(csp)",
                       f"li t0, {size}", f"sd t0, {address + 16}(csp)", "li t0, 1",
                       *(f"sw t0, {address + field}(csp)" for field in (24, 28, 32))))
    lines = [
        ".text", ".globl main", "main:",
        f"cincoffsetimm csp, csp, -{FRAME}", f"sc cra, {SAVED_LINK}(csp)",
        *stores,
    ]
    for name, reg, offset, size, permission in ARGUMENTS:
        bound = TRUNCATED if name == "packet_descriptor" and case == "truncated" else size
        lines.extend((f"cincoffsetimm c{reg}, csp, {offset}", f"li t0, {bound}", f"csetbounds c{reg}, c{reg}, t0",
                      f"li t0, {permission}", f"candperm c{reg}, c{reg}, t0"))
    lines.extend((f"la c14, {GUARD}", "csealentry c14, c14", "cjalr cra, c14, 0", f"{RESUME}:"))
    if case == "truncated":
        lines.extend((f"li t0, {REFUSAL}", "bne a0, t0, __holdfast_packet_test_fail"))
    else:
        lines.extend((f"lw t0, {RESULT_OFFSET}(csp)", "bnez t0, __holdfast_packet_test_fail",
                      f"li t1, {scenario.error}", f"lw t0, {RESULT_OFFSET + 4}(csp)",
                      "bne t0, t1, __holdfast_packet_test_fail"))
    lines.extend(("li a0, 0", "j __holdfast_packet_test_return", "__holdfast_packet_test_fail:", "li a0, 2",
                  "__holdfast_packet_test_return:", f"lc cra, {SAVED_LINK}(csp)",
                  f"cincoffsetimm csp, csp, {FRAME}", "ret", f"{GUARD}:"))
    for index, (name, reg, _, size, permission) in enumerate(ARGUMENTS):
        lines.extend((f"cgettag t0, c{reg}", f"beqz t0, {REFUSE}",
                      f"cgetsealed t0, c{reg}", f"bnez t0, {REFUSE}",
                      f"cgetbase t1, c{reg}", f"cgetaddr t0, c{reg}", f"bne t0, t1, {REFUSE}",
                      "andi t0, t1, 7", f"bnez t0, {REFUSE}",
                      f"cgetlen t0, c{reg}", f"li t2, {size}"))
        if name == "packet_descriptor":
            lines.append(f"{PACKET_BOUND_CHECK}:")
        lines.extend((f"bne t0, t2, {REFUSE}",
                      f"cgetperm t0, c{reg}", f"li t2, {permission}", f"bne t0, t2, {REFUSE}"))
        if index:
            lines.append(f"bltu t1, t3, {REFUSE}")
        lines.append(f"addi t3, t1, {size}")
    lines.extend((f"j {RAW}", f"{REFUSE}:", f"li a0, {REFUSAL}", "ret"))
    return "\n".join(lines) + "\n"


def verify_guard_elf(elf_bytes: bytes, symbols: dict[str, tuple[str, int]]) -> None:
    """Verify the exact CHERI-RISC-V guard and refusal instructions in the linked ELF."""
    text = first_slice._linked_text(elf_bytes)
    text_base = cd.asm.TEXT_BASE
    text_end = text_base + len(text)
    required = (GUARD, PACKET_BOUND_CHECK, REFUSE, RAW)
    missing = [name for name in required if name not in symbols]
    if missing:
        raise ValueError(f"packet guard ELF is missing symbols: {', '.join(missing)}")
    addresses: dict[str, int] = {}
    for name in required:
        section, address = symbols[name]
        if section != ".text" or address % 4 or not text_base <= address < text_end:
            raise ValueError(f"packet guard symbol {name} is outside aligned executable text")
        addresses[name] = address
    guard, bound_check, refused, raw = (addresses[name] for name in required)
    if not guard < bound_check < refused or refused + 8 > text_end:
        raise ValueError("packet guard symbols have invalid layout order")

    t0, t1, t2, t3, a0 = (dialect.REGISTERS[name] for name in ("t0", "t1", "t2", "t3", "a0"))
    expected: list[tuple[int, int]] = []
    pc = guard
    for index, (name, reg, _, size, permission) in enumerate(ARGUMENTS):
        steps = [
            ("cgettag", [t0, reg]),
            ("beq", [t0, 0, refused]),
            ("cgetsealed", [t0, reg]),
            ("bne", [t0, 0, refused]),
            ("cgetbase", [t1, reg]),
            ("cgetaddr", [t0, reg]),
            ("bne", [t0, t1, refused]),
            ("andi", [t0, t1, 7]),
            ("bne", [t0, 0, refused]),
            ("cgetlen", [t0, reg]),
            ("addiw", [t2, 0, size]),
        ]
        for mnemonic, operands in steps:
            expected.append((pc, dialect.encode(mnemonic, operands, pc)))
            pc += 4
        if name == "packet_descriptor" and pc != bound_check:
            raise ValueError(f"packet guard bound check expected at {pc:#x}, got {bound_check:#x}")
        tail: list[tuple[str, list[int]]] = [
            ("bne", [t0, t2, refused]),
            ("cgetperm", [t0, reg]),
            ("addiw", [t2, 0, permission]),
            ("bne", [t0, t2, refused]),
        ]
        if index:
            tail.append(("bltu", [t1, t3, refused]))
        tail.append(("addi", [t3, t1, size]))
        for mnemonic, operands in tail:
            expected.append((pc, dialect.encode(mnemonic, operands, pc)))
            pc += 4
    expected.append((pc, dialect.encode("cjal", [0, raw], pc)))
    pc += 4
    if pc != refused:
        raise ValueError(f"packet guard end {pc:#x} disagrees with refusal label {refused:#x}")
    for mnemonic, operands in (("addiw", [a0, 0, REFUSAL]), ("cjalr", [0, 1, 0])):
        expected.append((pc, dialect.encode(mnemonic, operands, pc)))
        pc += 4
    for word_pc, want in expected:
        actual, = struct.unpack_from("<I", text, word_pc - text_base)
        if actual != want:
            raise ValueError(
                f"packet guard ELF instruction mismatch at {word_pc:#x}: expected {want:#010x}, got {actual:#010x}"
            )


def observe(case: str, records: list[str], symbols: dict[str, tuple[str, int]]) -> dict[str, object]:
    """Check the fresh caller initialization and memory-free guard-to-entry interval."""
    guard, refused, body, resume = (symbols[name][1] for name in (GUARD, REFUSE, RAW, RESUME))
    expected = refused if case == "truncated" else body
    scenario = SCENARIOS["short" if case == "truncated" else case]
    packet_length_word = dialect.encode("cgetlen", [5, 13], guard)
    expected_length = TRUNCATED if case == "truncated" else packet_entry.SPAN_OBJECT_BYTES
    boundary = []
    guard_path = []
    registers: dict[int, tuple[int, int]] = {}
    caller_writes: dict[int, int] = {}
    result_writes: dict[int, int] = {}
    packet_lengths: list[int] = []
    frame = None
    result_start = None
    refusal_result = None
    for instruction, effects in packet_entry._instructions(records):
        _, pc_text, word_text = instruction.split()
        pc, word = int(pc_text, 16), int(word_text, 16)
        if pc in (guard, refused, body, resume):
            boundary.append(pc)
        in_guard = boundary in ([guard], [guard, refused])
        if in_guard:
            guard_path.append(pc)
        if pc == guard:
            tag, cap = registers.get(2, (0, 0))
            if tag != 1:
                raise ValueError("packet protected caller stack is missing")
            frame = cap & packet_entry.CURSOR_MASK
            result_start = frame + RESULT_OFFSET
            for _, reg, offset, _, _ in ARGUMENTS:
                tag, bits = registers.get(reg, (0, 0))
                if tag != 1 or (bits & packet_entry.CURSOR_MASK) != frame + offset:
                    raise ValueError("packet protected caller argument cursor changed")
            dst, pkt = bytes.fromhex(scenario.before), bytes.fromhex(scenario.packet)
            for offset, at, data in ((DESTINATION_OFFSET, 64, dst), (PACKET_OFFSET, scenario.packet_offset, pkt)):
                descriptor = packet_entry.SpanDescriptor.read(caller_writes, frame + offset)
                if descriptor != packet_entry.SpanDescriptor(at, at, len(data), 1, 1, 1):
                    raise ValueError("packet protected caller descriptor fields changed")
                if packet_entry._read_memory_bytes(caller_writes, frame + at, len(data)) != data:
                    raise ValueError("packet protected caller backing bytes changed")
        if pc == resume and case == "truncated":
            refusal_result = registers.get(10)
        for effect in effects:
            parts = effect.split()
            kind = parts[0]
            if kind == "T":
                raise ValueError("packet protected entry trapped")
            if kind == "X":
                reg, tag, bits = int(parts[1]), int(parts[2]), int(parts[3], 16)
                registers[reg] = (tag, bits)
                if boundary == [guard] and word == packet_length_word and (reg, tag) == (5, 0):
                    packet_lengths.append(bits)
            if kind not in {"R", "W"}:
                continue
            if in_guard:
                raise ValueError("packet protected guard touched memory")
            address, size = int(parts[1], 16), int(parts[2])
            data = bytes.fromhex(parts[4])[::-1]
            if len(data) != size:
                raise ValueError("packet protected entry memory event width changed")
            if not boundary and kind == "W":
                for at, value in enumerate(data, address):
                    if parts[3] == "0":
                        caller_writes[at] = value
                    else:
                        caller_writes.pop(at, None)
            if boundary == [guard, body]:
                if frame is not None and address < frame + packet_entry.ARENA_BYTES and frame < address + size:
                    raise ValueError("packet framing refusal touched the backing arena")
                if kind == "W" and result_start is not None:
                    for at, value in enumerate(data, address):
                        if result_start <= at < result_start + 8:
                            if parts[3] != "0":
                                raise ValueError("packet protected result received a tagged store")
                            result_writes[at] = value
    if boundary != [guard, expected, resume]:
        raise ValueError("packet protected entry, branch and return sequence changed")
    if case == "truncated":
        bound_check = symbols[PACKET_BOUND_CHECK][1]
        expected_path = [*range(guard, bound_check + 4, 4), refused, refused + 4]
    else:
        expected_path = list(range(guard, refused, 4))
    if guard_path != expected_path:
        raise ValueError("packet protected guard instruction path changed")
    if packet_lengths != [expected_length]:
        raise ValueError("packet protected entry did not observe the expected packet capability length")
    if case == "truncated":
        if refusal_result != (0, REFUSAL):
            raise ValueError("packet protected entry returned the wrong refusal")
        outcome = "descriptor-refused"
    else:
        if result_start is None or bytes(result_writes.get(result_start + i, 255) for i in range(8)) != (
            b"\0" * 4 + SCENARIOS[case].error.to_bytes(4, "little")
        ):
            raise ValueError("packet validator did not freshly write FramingShort")
        outcome = "FramingShort"
    return {"guard_pc": guard, "body_pc": body if expected == body else None, "resume_pc": resume,
            "refusal_pc": refused if expected == refused else None,
            "guard_memory_events": 0, "result_address": result_start, "outcome": outcome,
            "packet_capability_length": expected_length}


def qualify(root: Path, ccomp: Path) -> dict[str, object]:
    """Retain the compiler subjects and the three finite compiled development runs."""
    selected = env.load()
    compiler = first_slice._resolve_ccomp(ccomp)
    if compiler is None or env.target_findings():
        raise ValueError("packet protected entry requires the contained compiler and Sail target")
    simulator, profile = selected.simulator.resolve(), selected.profile.resolve()
    files = {name: {"path": str(path), "sha256": file_sha256(path)}
             for name, path in (("ccomp", compiler), ("simulator", simulator), ("configuration", profile))}
    directory = Path(tempfile.mkdtemp(prefix="protected-entry-", dir=first_slice._work_root(root)))
    prepared = root / first_slice.EXAMPLE
    revision = first_slice._revision(root)
    source = prepared.read_bytes()
    with holdfast_parser.cached_build(root) as parser:
        parsed = holdfast_parser.parse_source(parser, source, surface=True)
    generated = first_slice.lower_protected_component(source, parsed)
    component = directory / "packet_component.c"
    component.write_text(generated, encoding="utf-8", newline="\n")
    compile_processes: list[dict[str, object]] = []
    compiled = cd.compile_c([str(compiler), "-fverifiedos-typed", "-dclight"], component, directory / "compiler",
                            observations=compile_processes)
    if compiled.stream is None:
        raise ValueError(f"packet protected component compilation failed: {compiled.output}")
    results = {}
    for case in ("short", "overlap", "truncated"):
        stream = assembly(case) + compiled.stream
        asm_path = directory / f"{case}.s"
        asm_path.write_text(stream, encoding="utf-8", newline="\n")
        elf_path = directory / f"{case}.elf"
        labels: dict[str, tuple[str, int]] = {}
        refusals, _ = cd.assemble(stream, case, elf_path, labels=labels)
        if refusals:
            raise ValueError(f"packet protected entry assembly refused: {refusals}")
        verify_guard_elf(elf_path.read_bytes(), labels)
        processes: list[dict[str, object]] = []
        cd.run_image([str(simulator)], profile, elf_path, directory, inst_limit=2_000, observations=processes)
        if len(processes) != 1:
            raise ValueError("packet protected entry run produced no simulator transcript")
        log = directory / f"{case}.sail.log"
        code = processes[0].get("returncode")
        if not isinstance(code, int):
            raise TypeError("packet protected entry simulator exit is missing")
        verdict, htif, records = first_slice.validate_simulator_transcript(
            log.read_text(encoding="utf-8"), code, text=first_slice._linked_text(elf_path.read_bytes()),
        )
        if (verdict, htif) != ("pass", 0):
            raise ValueError(f"packet protected entry case {case} failed: {verdict}, {htif}")
        results[case] = {**observe(case, records, labels),
                         "symbols": {label: labels[label][1]
                                     for label in (GUARD, REFUSE, PACKET_BOUND_CHECK, RAW, RESUME, "tohost")},
                         "assembly_sha256": file_sha256(asm_path),
                         "elf_sha256": file_sha256(elf_path), "log_sha256": file_sha256(log),
                         "normalized_trace_digest": commit_trace.digest(records), "process": processes[0]}
    for file in files.values():
        if file_sha256(Path(file["path"])) != file["sha256"]:
            raise ValueError("packet protected entry producer changed during replay")
    if first_slice._revision(root) != revision or prepared.read_bytes() != source:
        raise ValueError("packet protected entry source changed during replay")
    report: dict[str, object] = {
        "scope": "compiled-development-protected-packet-entry",
        "producer_revision": revision,
        "source_sha256": first_slice._sha256(source),
        "component_sha256": file_sha256(component),
        "preprocessed_sha256": compiled.preprocessed.sha256,
        "component_assembly_sha256": compiled.stream_sha256,
        "directory": str(directory), "producers": files,
        "compiler_processes": compile_processes, "cases": results,
    }
    publish_report(directory / "report.json", report)
    return report
