# SPDX-License-Identifier: Apache-2.0
"""Exercise the packet entry's concrete pre-metadata checks in Sail."""

import json
import struct
import tempfile
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import cast

from toolchain import (
    commit_trace,
    corpus,
    dialect,
    env,
    first_slice,
    packet_bundle,
    packet_caller_words,
    packet_entry,
    packet_execution,
    packet_flow,
    packet_history,
    packet_machine,
)
from toolchain import compiler_diff as cd
from toolchain import parser as holdfast_parser
from toolchain.atomic import publish_report
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest, unique_object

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
INSTRUCTION_LIMIT = 2_000
REPORT_SCOPE = "compiled-development-protected-packet-entry"
CASES = ("short", "overlap", "truncated")
CASE_SYMBOLS = (GUARD, REFUSE, PACKET_BOUND_CHECK, RAW, RESUME, "tohost")
SUBJECT_BYTES = 1024 * 1024

SCENARIOS = {scenario.name: scenario for scenario in packet_entry.SCENARIOS}
ALL_CASES = (*SCENARIOS, "truncated")
HISTORY_SCOPE = "compiled-development-protected-packet-histories"
OUTCOMES = ("Accepted", "FramingShort", "BadMagicOrFlags", "LengthOutOfBounds", "ChecksumRejected")


@dataclass(frozen=True, slots=True)
class BoundReport:
    identity: dict[str, str]
    scope: dict[str, object]


@dataclass(frozen=True, slots=True)
class GuardFault:
    """Expected changes to a single argument's observed capability fields."""

    register: int
    tag: int = 1
    sealed: int = 0
    base_delta: int = 0
    cursor_delta: int = 0
    length: int | None = None
    permission: int | None = None


TRUNCATED_PACKET = GuardFault(13, length=TRUNCATED)


def _execution_scope(elf_digests: Mapping[str, str], *, validation: str, all_exits: bool = False) -> dict[str, object]:
    return {
        "endpoint": HISTORY_SCOPE if all_exits else REPORT_SCOPE,
        "validation": validation,
        "instruction_limit": INSTRUCTION_LIMIT,
        "cases": {
            case: {
                "elf_sha256": elf_digests[case],
                "linked_path": [GUARD, REFUSE if case == "truncated" else RAW, RESUME],
                "observation": (
                    "Descriptor bound refusal before metadata reads"
                    if case == "truncated" else
                    OUTCOMES[SCENARIOS[case].error] if all_exits else "FramingShort result with the backing arena untouched"
                ),
            }
            for case in (ALL_CASES if all_exits else CASES)
        },
        "premises": {
            "machine": "The pinned Sail executable and target configuration supply instruction semantics",
            **({"cross_check": "The harness starts with a tagged data root at zero and the privileged code root. "
                               "Replay covers exact bounds and the harness permission shapes."} if all_exits else {}),
            **({"flow": "Sequential scalar instructions fall through. Sentry setup is uninterrupted. "
                         "Returns follow saved continuations, with no trap or asynchronous transfers. "
                         "Argument projections obey the 36-bit address bound."} if all_exits else {}),
            "caller": ("Caller replay assumes the harness data and code roots, exact capability operations "
                       "and uninterrupted execution from startup through the guard." if all_exits else
                       "The development caller constructs the aligned capability arguments and initializes the fixtures"),
            "linkage": "The development image links the fixture caller, guard and checked packet lowering",
        },
    }


def assembly(case: str, *, fault: GuardFault | None = None) -> str:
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
    for name, reg, base, size, mask in ARGUMENTS:
        fields = fault if fault is not None and fault.register == reg else GuardFault(reg)
        bound = TRUNCATED if name == "packet_descriptor" and case == "truncated" else size
        if fields.length is not None:
            bound = fields.length
        permission = mask if fields.permission is None else fields.permission
        offset = base + fields.base_delta
        lines.extend((f"cincoffsetimm c{reg}, csp, {offset}", f"li t0, {bound}", f"csetbounds c{reg}, c{reg}, t0",
                      f"li t0, {permission}", f"candperm c{reg}, c{reg}, t0"))
        if fields.tag == 0:
            lines.append(f"addi x{reg}, x0, 0")
        elif fields.sealed:
            lines.extend((f"la c{reg}, {GUARD}", f"csealentry c{reg}, c{reg}"))
        elif fields.cursor_delta:
            lines.append(f"cincoffsetimm c{reg}, c{reg}, {fields.cursor_delta}")
    lines.extend((f"la c14, {GUARD}", "csealentry c14, c14", "cjalr cra, c14, 0", f"{RESUME}:"))
    if case == "truncated" or fault is not None:
        lines.extend((f"li t0, {REFUSAL}", "bne a0, t0, __holdfast_packet_test_fail"))
    else:
        success_test = "bnez" if scenario.error else "beqz"
        lines.extend((f"lw t0, {RESULT_OFFSET}(csp)", f"{success_test} t0, __holdfast_packet_test_fail",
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


def _guard_steps(
    symbols: dict[str, tuple[str, int]], frame: int, *, fault: GuardFault | None = None,
) -> Iterator[tuple[int, int, tuple[str, ...]]]:
    """Expected instruction words and scalar effects for the retained caller layout."""
    guard, bound_check, refused, raw = (symbols[name][1] for name in (GUARD, PACKET_BOUND_CHECK, REFUSE, RAW))
    t0, t1, t2, t3, a0 = (dialect.REGISTERS[name] for name in ("t0", "t1", "t2", "t3", "a0"))
    pc = guard

    def step(mnemonic: str, operands: list[int], value: int | None = None) -> tuple[int, int, tuple[str, ...]]:
        nonlocal pc
        effects = () if value is None else (f"X {operands[0]} 0 {value:016X}",)
        expected = pc, dialect.encode(mnemonic, operands, pc), effects
        pc += 4
        return expected

    previous_end = None
    for name, reg, offset, size, permission in ARGUMENTS:
        fields = fault if fault is not None and fault.register == reg else GuardFault(reg)
        base = frame + offset + fields.base_delta
        cursor = base + fields.cursor_delta
        length = size if fields.length is None else fields.length
        mask = permission if fields.permission is None else fields.permission
        yield step("cgettag", [t0, reg], fields.tag)
        yield step("beq", [t0, 0, refused])
        if not fields.tag:
            break
        yield step("cgetsealed", [t0, reg], fields.sealed)
        yield step("bne", [t0, 0, refused])
        if fields.sealed:
            break
        yield step("cgetbase", [t1, reg], base)
        yield step("cgetaddr", [t0, reg], cursor)
        yield step("bne", [t0, t1, refused])
        if cursor != base:
            break
        yield step("andi", [t0, t1, 7], base & 7)
        yield step("bne", [t0, 0, refused])
        if base & 7:
            break
        yield step("cgetlen", [t0, reg], length)
        yield step("addiw", [t2, 0, size], size)
        if name == "packet_descriptor" and pc != bound_check:
            raise ValueError(f"packet guard bound check expected at {pc:#x}, got {bound_check:#x}")
        yield step("bne", [t0, t2, refused])
        if length != size:
            break
        yield step("cgetperm", [t0, reg], mask)
        yield step("addiw", [t2, 0, permission], permission)
        yield step("bne", [t0, t2, refused])
        if mask != permission:
            break
        if previous_end is not None:
            yield step("bltu", [t1, t3, refused])
            if base < previous_end:
                break
        previous_end = base + size
        yield step("addi", [t3, t1, size], previous_end)
    else:
        yield step("cjal", [0, raw])
        if pc != refused:
            raise ValueError(f"packet guard end {pc:#x} disagrees with refusal label {refused:#x}")
    pc = refused
    yield step("addiw", [a0, 0, REFUSAL], REFUSAL)
    yield step("cjalr", [0, 1, 0])


def verify_guard_elf(elf_bytes: bytes, symbols: dict[str, tuple[str, int]]) -> None:
    """Verify the exact CHERI-RISC-V guard and refusal instructions in the linked ELF."""
    text = first_slice._linked_text(elf_bytes)
    text_base = cd.asm.TEXT_BASE
    text_end = text_base + len(text)
    required = (GUARD, PACKET_BOUND_CHECK, REFUSE, RAW, RESUME)
    missing = [name for name in required if name not in symbols]
    if missing:
        raise ValueError(f"packet guard ELF is missing symbols: {', '.join(missing)}")
    for name in required:
        section, address = symbols[name]
        if section != ".text" or address % 4 or not text_base <= address < text_end:
            raise ValueError(f"packet guard symbol {name} is outside aligned executable text")
    guard, bound_check, refused, raw, resume = (symbols[name][1] for name in required)
    if not resume < guard < bound_check < refused or not refused + 8 <= raw < text_end:
        raise ValueError("packet guard symbols have invalid layout order")

    for word_pc, want, _ in _guard_steps(symbols, 0):
        actual, = struct.unpack_from("<I", text, word_pc - text_base)
        if actual != want:
            raise ValueError(
                f"packet guard ELF instruction mismatch at {word_pc:#x}: expected {want:#010x}, got {actual:#010x}"
            )


def _framing_access(
    frame: int, caller: dict[int, int], result: dict[int, int], address: int, data: bytes, kind: str, tag: str,
) -> None:
    """Check accesses to the four caller objects during a framing refusal."""
    end = address + len(data)
    if end <= frame or address >= frame + PACKET_OFFSET + packet_entry.SPAN_OBJECT_BYTES:
        return
    if address < frame + RESULT_OFFSET:
        raise ValueError("packet framing refusal touched the backing arena")
    if tag != "0":
        raise ValueError("packet protected entry accessed a tagged scalar field")
    if address < frame + DESTINATION_OFFSET:
        if end > frame + RESULT_OFFSET + packet_entry.RESULT_BYTES:
            raise ValueError("packet protected result access crosses the initialized fields")
        if kind == "W":
            result.update(enumerate(data, address))
        elif packet_entry._read_memory_bytes(result, address, len(data)) != data:
            raise ValueError("packet protected result read disagrees with the last store")
        return
    if kind == "W":
        raise ValueError("packet framing refusal wrote an input descriptor")
    offset = PACKET_OFFSET if address >= frame + PACKET_OFFSET else DESTINATION_OFFSET
    if end > frame + offset + packet_entry.SPAN_LAYOUT.size:
        raise ValueError("packet protected descriptor read crosses the initialized fields")
    if packet_entry._read_memory_bytes(caller, address, len(data)) != data:
        raise ValueError("packet protected descriptor read disagrees with the caller")


def observe(case: str, records: list[str], symbols: dict[str, tuple[str, int]],
            *, history: packet_history.Trace | None = None) -> dict[str, object]:
    """Check the fresh caller initialization and memory-free guard-to-entry interval."""
    guard, refused, body, resume = (symbols[name][1] for name in (GUARD, REFUSE, RAW, RESUME))
    truncated = case == "truncated"
    expected = refused if truncated else body
    scenario = SCENARIOS["short" if truncated else case]
    if history is None and case not in CASES:
        raise ValueError("packet protocol and success exits require the complete history check")
    expected_length = TRUNCATED if truncated else packet_entry.SPAN_OBJECT_BYTES
    call_word = dialect.encode("cjalr", [1, 14, 0], resume - 4)
    return_word = dialect.encode("cjalr", [0, 1, 0], 0)
    boundary = []
    guard_steps: Iterator[tuple[int, int, tuple[str, ...]]] = iter(())
    registers: dict[int, tuple[int, int]] = {}
    caller_writes: dict[int, int] = {}
    result_writes: dict[int, int] = {}
    frame = None
    result_start = None
    refusal_result = None
    sentry = None
    sentry_used = None
    previous_pc = previous_word = None
    active: packet_entry.ActiveCall | None = None
    peak = FRAME
    stack = (range(symbols["__holdfast_stack"][1], symbols["__holdfast_stack_top"][1])
             if history is not None else range(0))
    observation: dict[str, object] = {}
    for instruction, effects in packet_entry._instructions(records):
        _, pc_text, word_text = instruction.split()
        pc, word = int(pc_text, 16), int(word_text, 16)
        if pc in (guard, refused, body, resume):
            boundary.append(pc)
        in_guard = boundary in ([guard], [guard, refused])
        if pc == guard:
            tag, bits = registers.get(14, (0, 0))
            sentry = registers.get(1, (0, 0))
            if ((previous_pc, previous_word) != (resume - 4, call_word) or tag != 1
                    or bits & packet_entry.CURSOR_MASK != guard or sentry[0] != 1
                    or sentry[1] & packet_entry.CURSOR_MASK != resume):
                raise ValueError("packet protected caller did not enter through the recorded capability call")
            tag, cap = registers.get(2, (0, 0))
            if tag != 1:
                raise ValueError("packet protected caller stack is missing")
            frame = cap & packet_entry.CURSOR_MASK
            if frame % 8 or frame + PACKET_OFFSET + packet_entry.SPAN_OBJECT_BYTES > packet_entry.CURSOR_MASK + 1:
                raise ValueError("packet protected caller frame leaves the aligned address range")
            guard_steps = (step for step in _guard_steps(symbols, frame, fault=TRUNCATED_PACKET if truncated else None)
                           if truncated or step[0] < refused)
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
            if history is not None:
                if len(stack) != cd.STACK_BYTES or frame != stack.stop - FRAME:
                    raise ValueError("packet protected caller frame differs from the linked development stack")
                history.select_objects(frame, PACKET_OFFSET + packet_entry.SPAN_OBJECT_BYTES)
        if pc == body and history is not None and boundary == [guard, body]:
            active = packet_entry.ActiveCall.begin(scenario, registers, caller_writes, stack, range(resume, resume + 4))
        if pc == resume:
            if previous_word != return_word or sentry is None or sentry_used != sentry or registers.get(1) != sentry:
                raise ValueError("packet protected entry did not return through the original link capability")
            if truncated:
                refusal_result = registers.get(10)
            elif active is not None:
                observation = active.finish(caller_writes, registers, sentry_used, ())
                active = None
        if in_guard:
            if any(effect.startswith(("R ", "W ")) for effect in effects):
                raise ValueError("packet protected guard touched memory")
            step = next(guard_steps, None)
            if step is None or step[:2] != (pc, word):
                raise ValueError(f"packet protected guard instruction path changed at {pc:#x}")
            if tuple(effects) != step[2]:
                raise ValueError(f"packet protected guard scalar effects disagree at {pc:#x}")
            if history is not None:
                history.guard_step(word, effects)
        if history is not None and (not boundary or active is not None):
            history.check_transfers(word, effects, registers)
        stack_before = registers.get(2)
        sentry_used = registers.get(1)
        previous_pc, previous_word = pc, word
        for effect in effects:
            parts = effect.split()
            kind = parts[0]
            if kind == "T":
                raise ValueError("packet protected entry trapped")
            if kind == "X":
                reg, tag, bits = int(parts[1]), int(parts[2]), int(parts[3], 16)
                registers[reg] = (tag, bits)
            if kind not in {"R", "W"}:
                continue
            address, size = int(parts[1], 16), int(parts[2])
            data = bytes.fromhex(parts[4])[::-1]
            if not 0 < size <= 8 or len(data) != size:
                raise ValueError("packet protected entry memory event width changed")
            if not boundary and kind == "W":
                if history is not None:
                    history.caller_store(address, data, parts[3])
                for at, value in enumerate(data, address):
                    if parts[3] == "0":
                        caller_writes[at] = value
                    else:
                        caller_writes.pop(at, None)
            if boundary == [guard, body] and frame is not None:
                if active is None:
                    _framing_access(frame, caller_writes, result_writes, address, data, kind, parts[3])
                else:
                    active.record_access(kind, word, address, data, parts[3], caller_writes)
                    if kind == "W":
                        caller_writes.update(enumerate(data, address))
                    if history is not None and address >= frame:
                        if kind == "W" and address + size > frame + DESTINATION_OFFSET:
                            raise ValueError("packet protected validator wrote an input descriptor")
                        history.events.extend((kind, at, byte) for at, byte in enumerate(data, address))
        if active is not None and registers.get(2) != stack_before:
            active.move_stack_cursor(registers[2])
            peak = max(peak, FRAME + active.frame.stop - active.frame_cursor)
            if peak > packet_flow.FRAME_LIMIT:
                raise ValueError(f"packet stack cursor exceeds the frame bound at {pc:#x}")
    if boundary != [guard, expected, resume]:
        raise ValueError("packet protected entry, branch and return sequence changed")
    if next(guard_steps, None) is not None:
        raise ValueError("packet protected guard instruction path changed")
    if truncated:
        if refusal_result != (0, REFUSAL):
            raise ValueError("packet protected entry returned the wrong refusal")
        outcome = "descriptor-refused"
    elif history is not None:
        if not observation:
            raise ValueError("packet protected validator did not return a checked observation")
        outcome = OUTCOMES[scenario.error]
    else:
        if result_start is None or len(result_writes) != packet_entry.RESULT_BYTES:
            raise ValueError("packet validator did not freshly write FramingShort and all result fields")
        if packet_entry._read_memory_bytes(result_writes, result_start, packet_entry.RESULT_BYTES) != scenario.result_bytes():
            raise ValueError("packet FramingShort result fields disagree with the invalidated destination view")
        outcome = "FramingShort"
    return {**({"validator": observation} if observation else {}),
            **({"observed_peak_frame_bytes": peak} if history is not None else {}),
            "guard_pc": guard, "body_pc": body if expected == body else None, "resume_pc": resume,
            "refusal_pc": refused if expected == refused else None,
            "guard_memory_events": 0, "result_address": result_start, "outcome": outcome,
            "packet_capability_length": expected_length}


def _tools(ccomp: Path) -> dict[str, dict[str, str]]:
    selected = env.load()
    compiler = env.resolve_ccomp(ccomp)
    if compiler is None or env.target_findings():
        raise ValueError("packet protected entry requires the contained compiler and Sail target")
    simulator, profile = selected.simulator.resolve(), selected.profile.resolve()
    return {name: {"path": str(path), "sha256": file_sha256(path)}
            for name, path in (("ccomp", compiler), ("simulator", simulator), ("configuration", profile))}


def _compile(root: Path, directory: Path, compiler: str, source: bytes,
             processes: list[dict[str, object]]) -> tuple[cd.CompilationResult, str]:
    with holdfast_parser.cached_build(root) as parser:
        parsed = holdfast_parser.parse_source(parser, source, surface=True)
    generated = first_slice.lower_protected_component(source, parsed)
    component = directory / "packet_component.c"
    component.write_text(generated, encoding="utf-8", newline="\n")
    compiled = cd.compile_c([compiler, env.typed_ccomp_flag(), "-dclight"], component, directory / "compiler",
                            observations=processes)
    if compiled.stream is None:
        raise ValueError(f"packet protected component compilation failed: {compiled.output}")
    return compiled, compiled.stream


def _history_image(
    case: str, component: str,
) -> tuple[str, bytes, dict[str, tuple[str, int]], dict[str, object]]:
    """Link and inspect the exact executable used for a history witness."""
    from toolchain import packet_entry_audit

    local, exports = packet_entry_audit.localize_component_exports(component)
    stream = f".globl {GUARD}\n" + assembly(case) + local
    linked, labels = packet_entry_audit.assemble_protected_bytes(stream, case)
    binding = packet_entry_audit.audit_raw_entry_exclusion(linked)
    if binding["guard_pc"] != labels[GUARD][1] or binding["raw_pc"] != labels[RAW][1]:
        raise ValueError("packet history entry bindings disagree with the assembled code")
    return stream, linked, labels, {
        "entry_binding": binding, "localized_exports": list(exports),
        "scalar_words": packet_entry_audit.check_scalar_profile(
            linked, allowed_rows=packet_entry_audit.SCALAR_COMPILER_ROWS,
        ),
    }


def _execution_audit(
    text: memoryview, records: list[str], labels: dict[str, tuple[str, int]],
) -> dict[str, object]:
    census: dict[str, object] = {}
    visits: list[int] = []
    counts = packet_machine.cross_check(text, records, labels, INSTRUCTION_LIMIT, guard=labels[GUARD][1],
                                        census=census, coverage=visits)
    return {"replayed_instructions": counts, "retirements_by_word": visits, "guard_data_authority": census}


def simulate(
    elf_path: Path, linked: bytes, labels: dict[str, tuple[str, int]], files: dict[str, dict[str, str]],
    *, compare: bool,
) -> tuple[list[str], dict[str, object], dict[str, object]]:
    case = elf_path.stem
    simulator, profile = files["simulator"]["path"], Path(files["configuration"]["path"])
    processes: list[dict[str, object]] = []
    cd.run_image([simulator], profile, elf_path, elf_path.parent, inst_limit=INSTRUCTION_LIMIT, observations=processes)
    if len(processes) != 1:
        raise ValueError("packet protected entry run produced no simulator transcript")
    log = elf_path.with_suffix(".sail.log")
    code = processes[0].get("returncode")
    if not isinstance(code, int):
        raise TypeError("packet protected entry simulator exit is missing")
    if elf_path.read_bytes() != linked:
        raise ValueError("packet history image changed during simulation")
    text = first_slice._linked_text(linked)
    # After transcript syntax, compare in retirement order. A later wrong
    # word or terminal failure cannot mask an earlier effect discrepancy.
    verdict, htif, records = first_slice.validate_simulator_transcript(
        log.read_text(encoding="utf-8"), code, text=None if compare else text,
    )
    try:
        audit = _execution_audit(text, records, labels) if compare else {}
    except packet_machine.DisagreementError as error:
        fault = elf_path.with_suffix(".disagreement.json")
        publish_report(fault, {"case": case, "elf_sha256": sha256_bytes(linked), "log_sha256": file_sha256(log),
                               "producers": files, "mismatch": error.report})
        raise ValueError(f"{case}: {error}. See {fault}") from error
    if (verdict, htif) != ("pass", 0):
        raise ValueError(f"packet protected entry case {case} failed: {verdict}, {htif}")
    return records, processes[0], audit


def _proof(
    root: Path, directory: Path, images: dict[str, packet_flow.Projection], histories: dict[str, packet_history.Trace],
    cases: dict[str, dict[str, object]], retirements: dict[str, list[str]],
) -> dict[str, object]:
    linked, flow_refs = packet_flow.render(images)
    flow_units = packet_flow._units(root, linked)
    units, refs = packet_caller_words.replay_units(root, directory, flow_units, histories, cases)
    visits = {case: cast("list[int]", record["retirements_by_word"]) for case, record in cases.items()}
    execution, steps = packet_execution.units(root, directory, retirements, visits)
    proof = packet_history.replay(root, directory, histories, caller=([*units, *execution], [*flow_refs, *refs, *steps]))
    proof["linked_control_flow"] = packet_flow.evidence(directory, images, flow_units, flow_refs)
    return proof


def qualify(root: Path, ccomp: Path, *, all_exits: bool = False) -> dict[str, object]:
    """Retain the compiler subjects and finite compiled development runs."""
    files = _tools(ccomp)
    directory = Path(tempfile.mkdtemp(prefix="protected-entry-", dir=first_slice._work_root(root)))
    prepared = root / first_slice.EXAMPLE
    revision = first_slice._revision(root)
    closure = json_digest(corpus.committed_source_closure(root, revision)) if all_exits else None
    source = prepared.read_bytes()
    compile_processes: list[dict[str, object]] = []
    compiled, component_stream = _compile(root, directory, files["ccomp"]["path"], source, compile_processes)
    component = directory / "packet_component.c"
    results: dict[str, dict[str, object]] = {}
    elf_digests = {}
    histories: dict[str, packet_history.Trace] = {}
    retirements: dict[str, list[str]] = {}
    images: dict[str, packet_flow.Projection] = {}
    for case in (ALL_CASES if all_exits else CASES):
        elf_path = directory / f"{case}.elf"
        labels: dict[str, tuple[str, int]] = {}
        audit: dict[str, object] = {}
        if all_exits:
            stream, linked, labels, audit = _history_image(case, component_stream)
            images[case] = packet_flow.project(linked)
            elf_path.write_bytes(linked)
        else:
            stream = assembly(case) + component_stream
            refusals, _ = cd.assemble(stream, case, elf_path, labels=labels)
            if refusals:
                raise ValueError(f"packet protected entry assembly refused: {refusals}")
            linked = elf_path.read_bytes()
        asm_path = directory / f"{case}.s"
        asm_path.write_text(stream, encoding="utf-8", newline="\n")
        verify_guard_elf(linked, labels)
        records, process, replay = simulate(elf_path, linked, labels, files, compare=all_exits)
        elf_digests[case] = sha256_bytes(linked)
        history = None
        if all_exits:
            audit.update(replay)
            retirements[case] = records
            images[case] = packet_flow.with_grants(images[case], records, labels["__holdfast_stack_top"][1])
            history = histories[case] = packet_history.Trace()
        results[case] = {**observe(case, records, labels, history=history), **audit,
                         "symbols": {label: labels[label][1] for label in CASE_SYMBOLS},
                         "assembly_sha256": file_sha256(asm_path),
                         "elf_sha256": elf_digests[case], "log_sha256": file_sha256(elf_path.with_suffix(".sail.log")),
                         "normalized_trace_digest": commit_trace.digest(records), "process": process}
    proof = _proof(root, directory, images, histories, results, retirements) if all_exits else None
    for file in files.values():
        if file_sha256(Path(file["path"])) != file["sha256"]:
            raise ValueError("packet protected entry producer changed during replay")
    if first_slice._revision(root) != revision or prepared.read_bytes() != source:
        raise ValueError("packet protected entry source changed during replay")
    report: dict[str, object] = {
        "scope": HISTORY_SCOPE if all_exits else REPORT_SCOPE,
        "execution_scope": _execution_scope(elf_digests, validation="simulator-observed", all_exits=all_exits),
        "producer_revision": revision,
        "source_sha256": first_slice._sha256(source),
        "component_sha256": file_sha256(component),
        "preprocessed_sha256": compiled.preprocessed.sha256,
        "component_assembly_sha256": compiled.stream_sha256,
        "directory": str(directory), "producers": files,
        "compiler_processes": compile_processes, "cases": results,
    }
    if proof is not None:
        if json_digest(corpus.committed_source_closure(root, revision)) != closure:
            raise ValueError("packet history source closure changed during replay")
        report.update(rocq=proof, deployed_claims_closed=False, source_closure_sha256=closure)
    publish_report(directory / "report.json", report)
    return report


def _read_subject(directory: Path, name: str, expected_sha256: object) -> bytes:
    path = packet_bundle.subject(directory, name)
    with path.open("rb") as stream:
        raw = read_bounded(stream, SUBJECT_BYTES)
    if len(raw) > SUBJECT_BYTES:
        raise ValueError(f"protected-entry subject exceeds its byte bound: {name}")
    if sha256_bytes(raw) != expected_sha256:
        raise ValueError(f"protected-entry subject has a changed SHA-256: {name}")
    return raw


def _compiler_logs(report: dict[str, object]) -> Iterator[tuple[str, dict[str, object]]]:
    producer = Path(cast("str", report["directory"]))
    compiler_dir = producer / "compiler"
    ccomp = cast("dict[str, dict[str, str]]", report["producers"])["ccomp"]["path"]
    stages = (
        ("preprocess", producer, ["-E", "packet_component.c", "-o", str(compiler_dir / "packet_component.i")]),
        ("compile", compiler_dir, ["-S", "packet_component.i", "-o", "packet_component.s"]),
    )
    processes = report.get("compiler_processes")
    if not isinstance(processes, list) or len(processes) != len(stages):
        raise ValueError("protected-entry compiler process coverage is incomplete")
    for process, (stage, cwd, args) in zip(processes, stages, strict=True):
        log = f"compiler/packet_component.{stage}.log"
        if (not isinstance(process, dict) or process.get("command") != [ccomp, env.typed_ccomp_flag(), "-dclight", *args]
                or process.get("cwd") != str(cwd) or process.get("log") != str(producer / log)
                or type(process.get("returncode")) is not int or process["returncode"] != 0):
            raise ValueError(f"protected-entry {stage} compiler process subject or verdict changed")
        yield log, cast("dict[str, object]", process)


def _replay_case(
    case: str, record: dict[str, object], directory: Path, producer_directory: Path,
    component_assembly: str, simulator: str, profile: str, *, history: packet_history.Trace | None = None,
    images: dict[str, packet_flow.Projection] | None = None,
    retirements: dict[str, list[str]] | None = None,
) -> str:
    audit: dict[str, object] = {}
    if history is not None:
        stream, regenerated, labels, audit = _history_image(case, component_assembly)
    else:
        stream = assembly(case) + component_assembly
        try:
            refused, regenerated, symbol_items, _ = cd.assemble_bytes_cached(stream, case, section_limit=SUBJECT_BYTES)
        except (ValueError, ArithmeticError, RecursionError) as error:
            raise ValueError(f"protected-entry {case} assembly is malformed: {error}") from error
        if refused:
            raise ValueError(f"protected-entry {case} assembly refused: {refused[0].detail or refused[0].name}")
        labels = dict(symbol_items)
    if _read_subject(directory, f"{case}.s", record.get("assembly_sha256")) != stream.encode("utf-8"):
        raise ValueError(f"protected-entry {case} assembly differs from the caller and compiler stream")
    linked = _read_subject(directory, f"{case}.elf", record.get("elf_sha256"))
    if regenerated != linked:
        raise ValueError(f"protected-entry {case} ELF differs from the retained assembly")
    verify_guard_elf(linked, labels)
    if images is not None:
        images[case] = packet_flow.project(linked)

    log = _read_subject(directory, f"{case}.sail.log", record.get("log_sha256"))
    process = record.get("process")
    command = [simulator, "--config", profile, "--trace-commit", "--inst-limit", str(INSTRUCTION_LIMIT),
               "--terminal-log", str(producer_directory / f"{case}.term"), str(producer_directory / f"{case}.elf")]
    if (not isinstance(process, dict) or process.get("command") != command
            or process.get("log") != str(producer_directory / f"{case}.sail.log")
            or process.get("log_sha256") != record.get("log_sha256")
            or type(process.get("returncode")) is not int or process["returncode"] != 0):
        raise ValueError(f"protected-entry {case} simulator process subject or verdict changed")
    first_slice._read_retained_stdout(process, raw=log)
    text = first_slice._linked_text(linked)
    verdict, code, records = first_slice.validate_simulator_transcript(log.decode("utf-8"), process["returncode"], text=text)
    if (verdict, code) != ("pass", 0) or sum(row.startswith("I ") for row in records) > INSTRUCTION_LIMIT:
        raise ValueError(f"protected-entry {case} simulator verdict or retirement bound changed")
    tohost = labels["tohost"][1]
    writes = []
    for instruction, effects in packet_entry._instructions(records):
        for row in effects:
            parts = row.split()
            if parts[0] == "W" and int(parts[1], 16) == tohost:
                writes.append((instruction, int(parts[2]), int(parts[3]), int(parts[4], 16)))
    store_pc = labels["__holdfast_halt"][1] - 4
    store = dialect.encode("sd", [5, 0, 31], store_pc)
    if writes != [(f"I {store_pc:016X} {store:08X}", 8, 0, 1)]:
        raise ValueError(f"protected-entry {case} trace lacks its unique successful HTIF store")
    if history is not None:
        audit.update(_execution_audit(text, records, labels))
        if retirements is not None:
            retirements[case] = records
        if images is not None:
            images[case] = packet_flow.with_grants(images[case], records, labels["__holdfast_stack_top"][1])

    expected = {
        **observe(case, records, labels, history=history),
        **audit,
        "symbols": {label: labels[label][1] for label in CASE_SYMBOLS},
        "normalized_trace_digest": commit_trace.digest(records),
    }
    if canonical_bytes({key: record[key] for key in expected if key in record}) != canonical_bytes(expected):
        raise ValueError(f"protected-entry {case} observation differs from the retained trace")
    return sha256_bytes(linked)


@dataclass(frozen=True)
class _HistoryReview:
    root: Path
    work: Path
    closure: str
    compiled: cd.CompilationResult


def verify_histories(root: Path, ccomp: Path, report_path: Path) -> dict[str, object]:
    """Reconstruct the compiled inputs and proof from the original Sail records."""
    revision = first_slice._revision(root)
    closure = json_digest(corpus.committed_source_closure(root, revision))
    files = _tools(ccomp)
    source = (root / first_slice.EXAMPLE).read_bytes()
    with tempfile.TemporaryDirectory(prefix="protected-review-", dir=first_slice._work_root(root)) as temp:
        work = Path(temp)
        compiled, _ = _compile(root, work, files["ccomp"]["path"], source, [])
        bound = bind_report(
            report_path, revision=revision, source_sha256=sha256_bytes(source),
            component_sha256=file_sha256(work / "packet_component.c"),
            tool_identities={**files, "profile": files["configuration"]},
            review=_HistoryReview(root, work, closure, compiled),
        )
    if (_tools(ccomp) != files or first_slice._revision(root) != revision
            or json_digest(corpus.committed_source_closure(root, revision)) != closure):
        raise ValueError("packet history sources or tools changed during verification")
    return {**bound.identity, "execution_scope": bound.scope, "rocq_verified": True, "deployed_claims_closed": False}


def bind_report(
    report_path: Path,
    *,
    revision: str,
    source_sha256: str,
    component_sha256: str,
    tool_identities: Mapping[str, dict[str, str] | None],
    review: _HistoryReview | None = None,
) -> BoundReport:
    """Bind the protected-entry report and replay its retained development traces."""
    report_path = report_path.resolve(strict=True)
    if not report_path.is_file():
        raise ValueError(f"protected-entry report is not a regular file: {report_path}")
    with report_path.open("rb") as stream:
        raw = read_bounded(stream, first_slice.RECEIPT_BYTES)
    if len(raw) > first_slice.RECEIPT_BYTES:
        raise ValueError("protected-entry report exceeds its size bound")
    try:
        report = json.loads(raw, object_pairs_hook=unique_object)
    except (ValueError, RecursionError) as error:
        raise ValueError(f"protected-entry report is malformed: {error}") from error
    full = review is not None
    if not isinstance(report, dict) or report.get("scope") != (HISTORY_SCOPE if full else REPORT_SCOPE):
        raise ValueError("expected a compiled development protected-entry report")
    if review is not None and (
        report.get("deployed_claims_closed") is not False
        or report.get("source_closure_sha256") != review.closure
        or report.get("preprocessed_sha256") != review.compiled.preprocessed.sha256
        or report.get("component_assembly_sha256") != review.compiled.stream_sha256
    ):
        raise ValueError("packet history source closure, compiler outputs or claim status changed")
    if report.get("producer_revision") != revision:
        raise ValueError("protected-entry report producer revision differs from the packet replay")
    if report.get("source_sha256") != source_sha256:
        raise ValueError("protected-entry report source differs from the committed packet validator")
    if report.get("component_sha256") != component_sha256:
        raise ValueError("protected-entry packet_component.c differs from the checked packet lowering")
    ccomp, simulator, profile = (tool_identities.get(tool) for tool in ("ccomp", "simulator", "profile"))
    expected_tools = {"ccomp": ccomp, "simulator": simulator, "configuration": profile}
    if ccomp is None or simulator is None or profile is None or report.get("producers") != expected_tools:
        raise ValueError("protected-entry report tool identities differ from the packet replay")

    cases = report.get("cases")
    required = ALL_CASES if full else CASES
    if not isinstance(cases, dict) or set(cases) != set(required):
        raise ValueError("incomplete protected packet history" if full else
                         "protected-entry report requires short, overlap and truncated cases")
    producer_directory = report.get("directory")
    if not isinstance(producer_directory, str) or not Path(producer_directory).is_absolute():
        raise ValueError("protected-entry report lacks its original producer directory")
    directory = report_path.parent
    _read_subject(directory, "packet_component.c", component_sha256)
    _read_subject(directory, "compiler/packet_component.i", report.get("preprocessed_sha256"))
    component_assembly = _read_subject(directory, "compiler/packet_component.s",
                                       report.get("component_assembly_sha256")).decode("utf-8")
    for log_name, process in _compiler_logs(report):
        raw_log = _read_subject(directory, log_name, process.get("log_sha256"))
        first_slice._read_retained_stdout(process, raw=raw_log)
    elf_digests = {}
    histories: dict[str, packet_history.Trace] = {}
    retirements: dict[str, list[str]] = {}
    images: dict[str, packet_flow.Projection] = {}
    for case in required:
        record = cases[case]
        if not isinstance(record, dict):
            raise TypeError(f"protected-entry case {case} is malformed")
        history = None
        if full:
            history = histories[case] = packet_history.Trace()
        elf_digests[case] = _replay_case(
            case, cast("dict[str, object]", record), directory, Path(producer_directory),
            component_assembly, simulator["path"], profile["path"], history=history,
            images=images if full else None, retirements=retirements if full else None,
        )
    if ((full or "execution_scope" in report)
            and report.get("execution_scope") != _execution_scope(elf_digests, validation="simulator-observed", all_exits=full)):
        raise ValueError("protected-entry execution scope differs from the linked case inventory")
    if review is not None:
        proof = _proof(review.root, review.work, images, histories, cast("dict[str, dict[str, object]]", cases), retirements)
        for name in (*packet_history.GENERATED_UNITS, packet_flow.GENERATED, packet_caller_words.GENERATED,
                     packet_execution.GENERATED, packet_execution.STORED):
            _read_subject(directory, name, file_sha256(review.work / name))
        if canonical_bytes(report.get("rocq")) != canonical_bytes(proof):
            raise ValueError("protected-entry proof or assumption inventory differs from the reconstructed histories")
    with report_path.open("rb") as stream:
        if read_bounded(stream, first_slice.RECEIPT_BYTES) != raw:
            raise ValueError("protected-entry report changed during binding")
    return BoundReport(
        identity={"report": str(report_path), "report_sha256": sha256_bytes(raw)},
        scope=_execution_scope(elf_digests, validation="retained-trace-replay", all_exits=full),
    )


def export_bundle(bound: BoundReport, directory: Path) -> None:
    path = Path(bound.identity["report"])
    raw, report = packet_bundle.read_report(path, first_slice.RECEIPT_BYTES, bound.identity["report_sha256"])
    files = {"packet_component.c": report["component_sha256"],
             "compiler/packet_component.i": report["preprocessed_sha256"],
             "compiler/packet_component.s": report["component_assembly_sha256"]}
    for log_name, process in _compiler_logs(report):
        files[log_name] = process["log_sha256"]
    cases = cast("dict[str, dict[str, object]]", report["cases"])
    for case in CASES:
        for extension, key in (("s", "assembly_sha256"), ("elf", "elf_sha256"), ("sail.log", "log_sha256")):
            files[f"{case}.{extension}"] = cases[case][key]
    packet_bundle.copy_files(path.parent, files, directory, max_entries=len(files), max_bytes=len(files) * SUBJECT_BYTES)
    (directory / "report.json").write_bytes(raw)
