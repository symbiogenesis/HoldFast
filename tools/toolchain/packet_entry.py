# SPDX-License-Identifier: Apache-2.0
"""Read finite packet-call observations from the compiled Sail commit trace."""

import struct
from collections.abc import Iterator
from dataclasses import asdict, dataclass, field
from itertools import pairwise

from toolchain import dialect
from toolchain.compiler_diff import STACK_BYTES

ENTRY = "PrepareAndValidatePacket"
ARENA_BYTES = 136
CURSOR_MASK = (1 << 36) - 1
SPAN_LAYOUT = struct.Struct("<QQQIII")
FRAMING_FIELD_OFFSETS = range(8, 24)  # The scalar descriptor's base and length fields.
OUTCOME_LAYOUT = struct.Struct("<IIQ")
RESULT_BYTES = OUTCOME_LAYOUT.size + SPAN_LAYOUT.size
SCALAR_OBJECT_ALIGNMENT = struct.calcsize("<Q")
SPAN_OBJECT_BYTES = SPAN_LAYOUT.size + (-SPAN_LAYOUT.size % SCALAR_OBJECT_ALIGNMENT)
RESULT_OBJECT_BYTES = OUTCOME_LAYOUT.size + SPAN_OBJECT_BYTES
RETURN_WORD = dialect.encode("cjalr", [0, 1, 0], 0)
SPILL_LOAD = dialect.TABLE["lc"]
SPILL_STORE = dialect.TABLE["sc"]
SPILL_BYTES = 8
SCALAR_LOAD = {dialect.TABLE[name].word: width for name, width in (
    ("lb", 1), ("lbu", 1), ("lh", 2), ("lhu", 2), ("lw", 4), ("lwu", 4), ("ld", 8),
)}
SCALAR_STORE = {dialect.TABLE[name].word: width for name, width in (
    ("sb", 1), ("sh", 2), ("sw", 4), ("sd", 8),
)}
SCALAR_MEMORY_MASK = dialect.TABLE["lb"].mask


@dataclass(frozen=True)
class PacketScenario:
    name: str
    packet: str
    before: str
    after: str
    error: int
    copied: int = 0
    packet_offset: int = 128
    read_bytes: int = 4

    def result_bytes(self) -> bytes:
        """All initialized result fields in the [caller layout](../rocq/packet_span_layout.v#ResultField)."""
        ok = int(self.error == 0)
        start = 68 if ok else 64
        extent = self.copied if ok else len(bytes.fromhex(self.before))
        return OUTCOME_LAYOUT.pack(ok, self.error, self.copied) + SPAN_LAYOUT.pack(start, start, extent, ok, ok, 0)


SCENARIOS = (
    PacketScenario("empty", "56005a0100000000", "0000000000000000c300", "56005a0100000000c300", 0),
    PacketScenario("full", "56041e0110203040", "0000000000000000", "56041e0110203040", 0, 4, read_bytes=8),
    PacketScenario("partial", "56026b011122dead", "aaaaaaaaaaaaaaaaaaaa", "56026b0111220000aaaa", 0, 2, read_bytes=6),
    PacketScenario("short", "000000", "0000000000000000", "0000000000000000", 1, read_bytes=0),
    PacketScenario("bad-magic", "00023a01aacc0000", "0000000000000000", "0000000000000000", 2),
    PacketScenario("oversized", "56055f0110203040", "0000000000000000", "0000000000000000", 3),
    PacketScenario("checksum", "5604ff0110203040", "77777777777777777777", "00000000000000007777", 4, read_bytes=8),
    PacketScenario("overlap", "56041e0110203040", "a300000056041e01", "a300000056041e01", 1,
                   packet_offset=68, read_bytes=0),
    PacketScenario("bad-flags-and-oversized", "5605000011223344", "a5a5a5a5a5a5a5a5a5a5", "0000000000000000a5a5", 2),
)

# The other four controls alter caller expectations only. Their callee observations still agree.
CONTROL_EXPECTATIONS = {
    0: (9, ()), 4: (1, ("view.cursor",)), 6: (2, ("view.cursor",)), 7: (2, ()),
    10: (3, ("view.perm_write",)), 12: (3, ()), 16: (7, ()), 17: (7, ()),
}


def _require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(f"packet entry observation: {detail}")


def _read_memory_bytes(memory: dict[int, int], start: int, size: int) -> bytes:
    try:
        return bytes(memory[at] for at in range(start, start + size))
    except KeyError as error:
        raise ValueError(f"packet entry observation: byte at {error.args[0]:#x} lacks a recorded write") from error


@dataclass(frozen=True)
class SpanDescriptor:
    cursor: int
    base: int
    length: int
    tag: int
    perm_read: int
    perm_write: int

    @classmethod
    def read(cls, memory: dict[int, int], address: int) -> SpanDescriptor:
        return cls(*SPAN_LAYOUT.unpack(_read_memory_bytes(memory, address, SPAN_LAYOUT.size)))


@dataclass
class ActiveCall:
    scenario: PacketScenario
    return_pc: int
    return_sentry: tuple[int, int]
    stack_capability: tuple[int, int]
    frame: range
    frame_cursor: int
    writable_arguments: tuple[range, ...]
    arena: int
    result_address: int
    dst_address: int
    pkt_address: int
    dst: SpanDescriptor
    pkt: SpanDescriptor
    unread_framing_addresses: set[int]
    reads: set[int] = field(default_factory=set)
    writes: set[int] = field(default_factory=set)
    result_stores: set[int] = field(default_factory=set)
    frame_stores: set[int] = field(default_factory=set)
    tagged_spills: set[int] = field(default_factory=set)

    @classmethod
    def begin(cls, scenario: PacketScenario, registers: dict[int, tuple[int, int]], memory: dict[int, int],
              stack: range, text: range) -> ActiveCall:
        def cursor(reg: int) -> int:
            tag, bits = registers.get(reg, (0, 0))
            _require(tag == 1, f"missing tagged argument or return register c{reg}")
            return bits & CURSOR_MASK

        return_pc = cursor(1)
        _require(return_pc in text and return_pc % 4 == 0, "return register leaves executable text")
        stack_pointer = cursor(2)
        _require(stack.start <= stack_pointer <= stack.stop, "stack pointer leaves development stack")
        arena, result_address, dst_address, pkt_address = map(cursor, (10, 11, 12, 13))
        for name, address in (("result", result_address), ("destination descriptor", dst_address),
                              ("packet descriptor", pkt_address)):
            _require(address % SCALAR_OBJECT_ALIGNMENT == 0, f"{name} is misaligned at entry: {address:#x}")
        extents = sorted(((arena, ARENA_BYTES), (result_address, RESULT_OBJECT_BYTES),
                          (dst_address, SPAN_OBJECT_BYTES), (pkt_address, SPAN_OBJECT_BYTES)))
        for start, size in extents:
            _require(stack_pointer <= start and start + size <= stack.stop, "argument leaves caller stack frame")
        for (start, size), (following, _) in pairwise(extents):
            _require(start + size <= following, "arena, descriptor or result storage aliases another argument")

        dst, pkt = SpanDescriptor.read(memory, dst_address), SpanDescriptor.read(memory, pkt_address)
        before, packet = bytes.fromhex(scenario.before), bytes.fromhex(scenario.packet)
        _require(dst == SpanDescriptor(64, 64, len(before), 1, 1, 1), f"{scenario.name}: changed destination descriptor")
        packet_offset = scenario.packet_offset
        _require(pkt == SpanDescriptor(packet_offset, packet_offset, len(packet), 1, 1, 1),
                 f"{scenario.name}: changed input descriptor")
        _require(_read_memory_bytes(memory, arena + dst.cursor, dst.length) == before
                 and _read_memory_bytes(memory, arena + pkt.cursor, pkt.length) == packet,
                 f"{scenario.name}: changed entry bytes")
        unread_framing_addresses = {
            address + offset for address in (dst_address, pkt_address) for offset in FRAMING_FIELD_OFFSETS
        }
        frame = range(stack.start, stack_pointer)
        writable_arguments = (range(arena, arena + ARENA_BYTES), range(result_address, result_address + RESULT_BYTES),
                              range(dst_address, dst_address + SPAN_LAYOUT.size))
        return cls(scenario, return_pc, registers[1], registers[2], frame, stack_pointer, writable_arguments,
                   arena, result_address, dst_address, pkt_address, dst, pkt, unread_framing_addresses)

    def record_access(self, kind: str, word: int, start: int, data: bytes, tag: str, memory: dict[int, int]) -> None:
        end = start + len(data)
        in_frame = self.frame.start <= start and end <= self.frame.stop
        in_writable_argument = any(extent.start <= start and end <= extent.stop for extent in self.writable_arguments)
        pkt_end = self.pkt_address + SPAN_LAYOUT.size
        in_packet = self.pkt_address <= start and end <= pkt_end
        arena_offsets = range(max(start, self.arena) - self.arena, min(end, self.arena + ARENA_BYTES) - self.arena)
        result_offsets = range(max(start, self.result_address) - self.result_address,
                               min(end, self.result_address + RESULT_BYTES) - self.result_address)
        _require(not arena_offsets or not self.unread_framing_addresses,
                 f"{self.scenario.name}: backing access precedes framing metadata reads")
        if kind == "R":
            _require(in_frame or in_writable_argument or in_packet,
                     f"{self.scenario.name}: read outside the callee frame and arguments at {start:#x}")
        else:
            _require(end <= self.pkt_address or start >= pkt_end,
                     f"{self.scenario.name}: write to shared packet descriptor at {start:#x}")
            _require(in_frame or in_writable_argument,
                     f"{self.scenario.name}: write outside the callee frame and writable arguments at {start:#x}")
        if in_frame:
            self.record_frame_access(kind, word, start, end, tag)
        else:
            _require(tag == "0", f"{self.scenario.name}: tagged scalar argument access at {start:#x}")
        if kind == "R":
            _require(self.result_stores.issuperset(result_offsets),
                     f"{self.scenario.name}: read of uninitialized result bytes at {start:#x}")
            _require(data == _read_memory_bytes(memory, start, len(data)),
                     f"{self.scenario.name}: read at {start:#x} contradicts recorded bytes")
            self.reads.update(arena_offsets)
            self.unread_framing_addresses.difference_update(range(start, end))
        else:
            self.writes.update(arena_offsets)
            self.result_stores.update(result_offsets)

    def record_frame_access(self, kind: str, word: int, start: int, end: int, tag: str) -> None:
        case = self.scenario.name
        _require(start >= self.frame_cursor, f"{case}: callee frame access below the current stack cursor at {start:#x}")
        spill = start % SPILL_BYTES == 0 and end - start == SPILL_BYTES
        if kind == "R":
            _require(self.frame_stores.issuperset(range(start, end)),
                     f"{case}: read of uninitialized callee frame bytes at {start:#x}")
            capability_load = dialect.matches_encoding(SPILL_LOAD, word)
            expected_tag = capability_load and start in self.tagged_spills
            _require((not capability_load or spill) and (tag == "1") == expected_tag,
                     f"{case}: callee frame reload tag disagrees with the last store at {start:#x}")
            return
        if tag == "1":
            _require(spill and dialect.matches_encoding(SPILL_STORE, word),
                     f"{case}: tagged callee frame write has no capability spill at {start:#x}")
            self.tagged_spills.add(start)
        else:
            first = start - start % SPILL_BYTES
            self.tagged_spills.difference_update(range(first, end, SPILL_BYTES))
        self.frame_stores.update(range(start, end))

    def move_stack_cursor(self, capability: tuple[int, int]) -> None:
        tag, bits = capability
        cursor = bits & CURSOR_MASK
        _require(tag == 1 and self.frame.start <= cursor <= self.frame.stop,
                 f"{self.scenario.name}: callee stack cursor leaves the call frame")
        if cursor > self.frame_cursor:
            self.frame_stores.difference_update(range(self.frame_cursor, cursor))
            first_slot = self.frame_cursor - self.frame_cursor % SPILL_BYTES
            self.tagged_spills.difference_update(range(first_slot, cursor, SPILL_BYTES))
        self.frame_cursor = cursor

    def finish(self, memory: dict[int, int], registers: dict[int, tuple[int, int]],
               sentry_used: tuple[int, int] | None, expected_mismatches: tuple[str, ...]) -> dict[str, object]:
        case = self.scenario
        _require(sentry_used is not None, f"{case.name}: caller resumed without the ABI return instruction")
        _require(sentry_used == registers.get(1) == self.return_sentry,
                 f"{case.name}: return sentry was not restored")
        _require(registers.get(2) == self.stack_capability, f"{case.name}: stack capability was not restored")
        _require(len(self.result_stores) == RESULT_BYTES, f"{case.name}: result fields were incomplete")
        ok, error, copied = OUTCOME_LAYOUT.unpack(_read_memory_bytes(memory, self.result_address, OUTCOME_LAYOUT.size))
        view = SpanDescriptor.read(memory, self.result_address + OUTCOME_LAYOUT.size)
        _require((ok, error, copied) == (int(case.error == 0), case.error, case.copied),
                 f"{case.name}: changed validator outcome")
        _require(SpanDescriptor.read(memory, self.dst_address) == self.dst
                 and SpanDescriptor.read(memory, self.pkt_address) == self.pkt,
                 f"{case.name}: descriptor restoration failed")
        after = _read_memory_bytes(memory, self.arena + self.dst.cursor, self.dst.length).hex()
        _require(after == case.after
                 and _read_memory_bytes(memory, self.arena + self.pkt.cursor, self.pkt.length).hex() == case.packet,
                 f"{case.name}: changed post-state bytes")
        expected_reads = range(self.pkt.cursor, self.pkt.cursor + case.read_bytes)
        expected_writes = range(self.dst.cursor, self.dst.cursor + (0 if case.error == 1 else 8))
        _require(self.reads == set(expected_reads), f"{case.name}: backing read footprint differs from expected")
        _require(self.writes == set(expected_writes), f"{case.name}: backing write footprint differs from expected")
        if case.error:
            expected_view = SpanDescriptor(self.dst.cursor, self.dst.base, self.dst.length, 0, 0, 0)
        else:
            start = self.dst.cursor + 4
            expected_view = SpanDescriptor(start, start, case.copied, 1, 1, 0)
        mismatches = tuple(f"view.{name}" for name, value in asdict(expected_view).items() if getattr(view, name) != value)
        _require(mismatches == expected_mismatches, f"{case.name}: changed view mismatches {mismatches}")
        if "view.cursor" in mismatches:
            _require(view.cursor == self.pkt.cursor + 4, f"{case.name}: control did not redirect to input payload")
        if "view.perm_write" in mismatches:
            _require(view.perm_write == 1, f"{case.name}: control did not enable write permission")
        return {"case": case.name, "resume_pc": self.return_pc, "input": case.packet,
                "before": case.before, "after": after, "error": error, "copied": copied,
                "view": asdict(view), "backing_reads": sorted(self.reads), "backing_writes": sorted(self.writes),
                "mismatches": list(mismatches)}


def _instructions(records: list[str]) -> Iterator[tuple[str, list[str]]]:
    start = 0
    for index, record in enumerate(records):
        if index and record.startswith("I "):
            yield records[start], records[start + 1:index]
            start = index
    if records:
        yield records[start], records[start + 1:]


def _store_immediate(word: int) -> int:
    return ((word >> 25) << 5) | ((word >> 7) & 0x1F)


def _check_memory_address(word: int, immediate: int, event: list[str], registers: dict[int, tuple[int, int]],
                          *, access: str, alignment: int = 1) -> None:
    base = (word >> 15) & 0x1F
    tag, bits = registers.get(base, (0, 0)) if base else (0, 0)
    offset = immediate - (1 << 12) if immediate & (1 << 11) else immediate
    address = (bits & CURSOR_MASK) + offset
    _require(tag == 1, f"{access} access requires a tagged base register c{base}")
    _require(int(event[1], 16) == address and address % alignment == 0,
             f"{access} access disagrees with encoded address {offset:+d}(c{base})")


def _check_scalar_access(word: int, effects: list[list[str]], registers: dict[int, tuple[int, int]]) -> None:
    opcode = word & SCALAR_MEMORY_MASK
    if opcode in SCALAR_LOAD:
        width = SCALAR_LOAD[opcode]
        destination = (word >> 7) & 0x1F
        _require(len(effects) == (2 if destination else 1) and effects[0][0] == "R" and int(effects[0][2]) == width,
                 f"scalar load must record one {width}-byte read and the encoded destination write, if any")
        read = effects[0]
        _check_memory_address(word, word >> 20, read, registers, access="scalar")
        if destination:
            write = effects[1]
            value = int(read[4], 16)
            bits = width * 8
            # The high funct3 bit distinguishes zero-extending loads.
            if not (word & (1 << 14)) and value & (1 << (bits - 1)):
                value -= 1 << bits
            _require(write[0] == "X" and int(write[1]) == destination and write[2] == "0"
                     and int(write[3], 16) == value % (1 << 64),
                     f"scalar load disagrees with destination register x{destination}")
    elif opcode in SCALAR_STORE:
        width = SCALAR_STORE[opcode]
        source = (word >> 20) & 0x1F
        _require(len(effects) == 1 and effects[0][0] == "W" and int(effects[0][2]) == width,
                 f"scalar store must record one {width}-byte write")
        store = effects[0]
        _check_memory_address(word, _store_immediate(word), store, registers, access="scalar")
        source_value = (0, 0) if source == 0 else registers.get(source)
        _require(source_value is not None and int(store[4], 16) == source_value[1] % (1 << (width * 8)),
                 f"scalar store disagrees with source register x{source}")


def _check_capability_transfer(word: int, effects: list[list[str]], registers: dict[int, tuple[int, int]]) -> None:
    if dialect.matches_encoding(SPILL_STORE, word):
        source = (word >> 20) & 0x1F
        _require(len(effects) == 1 and effects[0][0] == "W" and int(effects[0][2]) == SPILL_BYTES,
                 f"capability store from c{source} must record one eight-byte write")
        store = effects[0]
        _check_memory_address(word, _store_immediate(word), store, registers, access="capability", alignment=SPILL_BYTES)
        source_value = (0, 0) if source == 0 else registers.get(source)
        _require((int(store[3]), int(store[4], 16)) == source_value,
                 f"capability store disagrees with source register c{source}")
    elif dialect.matches_encoding(SPILL_LOAD, word):
        destination = (word >> 7) & 0x1F
        _require(len(effects) == 2 and effects[0][0] == "R" and int(effects[0][2]) == SPILL_BYTES
                 and effects[1][0] == "X" and int(effects[1][1]) == destination,
                 f"capability load into c{destination} must record one eight-byte read and one destination write")
        load, write = effects
        _check_memory_address(word, word >> 20, load, registers, access="capability", alignment=SPILL_BYTES)
        _require((int(load[3]), int(load[4], 16)) == (int(write[2]), int(write[3], 16)),
                 f"capability load disagrees with destination register c{destination}")


def observe(records: list[str], symbols: dict[str, tuple[str, int]], text: range, control: int) -> dict[str, object]:
    """Read validated trace records using symbols from the byte-identical regenerated image."""
    section, entry = symbols.get(ENTRY, ("", 0))
    stack_section, stack_start = symbols.get("__holdfast_stack", ("", 0))
    top_section, stack_end = symbols.get("__holdfast_stack_top", ("", 0))
    _require(section == ".text" and entry in text and entry % 4 == 0, "missing executable validator symbol")
    _require(stack_section == top_section == ".data" and stack_end - stack_start == STACK_BYTES,
             "missing bounded development stack")
    stack = range(stack_start, stack_end)
    count, final_mismatches = CONTROL_EXPECTATIONS[control]
    registers: dict[int, tuple[int, int]] = {}
    memory: dict[int, int] = {}
    calls: list[dict[str, object]] = []
    active: ActiveCall | None = None
    sentry_used = None
    for instruction, records_at_pc in _instructions(records):
        _, pc_text, word_text = instruction.split()
        pc, word = int(pc_text, 16), int(word_text, 16)
        if active is not None and pc == active.return_pc:
            expected = final_mismatches if len(calls) + 1 == count else ()
            calls.append(active.finish(memory, registers, sentry_used, expected))
            active = None
        if pc == entry:
            _require(active is None and len(calls) < count, "unexpected validator entry")
            active = ActiveCall.begin(SCENARIOS[len(calls)], registers, memory, stack, text)
        sentry_used = registers.get(1) if word == RETURN_WORD else None
        effects = [record.split() for record in records_at_pc]
        stack_before = registers.get(2)
        if active is not None:
            _check_capability_transfer(word, effects, registers)
            _check_scalar_access(word, effects, registers)
        for parts in effects:
            kind = parts[0]
            if kind == "X":
                registers[int(parts[1])] = (int(parts[2]), int(parts[3], 16))
            elif kind in {"R", "W"}:
                start, size = int(parts[1], 16), int(parts[2])
                _require(0 < size <= 8 and start + size <= (1 << 64), "invalid memory event extent")
                data = bytes.fromhex(parts[4])[::-1]
                _require(len(data) == size, "memory event extent differs from its value")
                if active is not None:
                    active.record_access(kind, word, start, data, parts[3], memory)
                if kind == "W" and start < stack.stop and stack.start < start + size:
                    for at in range(max(start, stack.start), min(start + size, stack.stop)):
                        memory[at] = data[at - start]
            elif kind == "T":
                raise ValueError("packet entry observation: unexpected trap")
        if active is not None and registers[2] != stack_before:
            active.move_stack_cursor(registers[2])
    _require(active is None and len(calls) == count, "incomplete validator calls")
    return {"scope": "compiled-development-scalar-descriptor", "entry_pc": entry, "calls": calls}
