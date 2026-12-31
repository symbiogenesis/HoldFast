# SPDX-License-Identifier: Apache-2.0
"""Independently execute the finite [packet histories](../README.md#protected-packet-histories).

Predict the next PC and all effects, including all 64 capability bits, from
linked instructions and prior state. The harness starts with a tagged data
root at zero and privileged code authority. Replay covers exact bounds,
cursors in range or one past the end, two sentry types and the harness's
permission masks.
[Machine qualification](../../docs/extensions/unified-source-contract.md#machine-model)
also requires rounding, traps and other configurations.
"""

import struct
from collections import Counter
from dataclasses import dataclass, field, replace

from toolchain import asm, packet_entry

_MASK = (1 << 64) - 1
_CURSOR = (1 << 36) - 1

# The [harness](compiler_diff.py) starts with global stack authority. Masking
# with 0xFFE clears just global. Both forms preserve tagged spills, store-local
# and reload transitivity. Scalar arguments can never carry these rights.
# [Permission shapes](https://github.com/symbiogenesis/FreeHold/blob/53f2ffeb0b3aec5bf98cf03bf62977ac07efd430/model/model/core/cap_common.sail#L88-L153)
_STACK = 0xFE
_DATA_ROOT = _STACK | 1
_DATA_CODES = {0: 0, 2: 1, 6: 2, _STACK: 9, _DATA_ROOT: 25}

# Separate decoding from the assembler's [encoding table](../generated/dialect-table.json).
# Only the forms executed by this harness are supported.
_OPCODES = {0x37: "lui", 0x17: "auipcc", 0x6F: "cjal"}
_FORMS = {
    0x13: "addi", 0x1B: "addiw", 0x3013: "sltiu", 0x4013: "xori", 0x7013: "andi",
    0x63: "beq", 0x1063: "bne", 0x6063: "bltu", 0x7063: "bgeu", 0x67: "cjalr",
    0x105B: "cincoffsetimm", 0x200F: "lc", 0x4023: "sc",
    0x4003: "lbu", 0x2003: "lw", 0x3003: "ld", 0x23: "sb", 0x2023: "sw", 0x3023: "sd",
}
_REGISTERS = {
    0x33: "add", 0x40000033: "sub", 0x3033: "sltu", 0x4033: "xor",
    0x1000005B: "csetbounds", 0x1A00005B: "candperm", 0x2000005B: "csetaddr", 0x2200005B: "cincoffset",
}
_UNARY = {
    0xFE00005B: "cgetperm", 0xFE20005B: "cgetbase", 0xFE30005B: "cgetlen",
    0xFE40005B: "cgettag", 0xFE50005B: "cgetsealed", 0xFEF0005B: "cgetaddr",
    0xFEA0005B: "cmove", 0xFF10005B: "csealentry",
}
_WIDTHS = {"lc": 8, "sc": 8, "lbu": 1, "lw": 4, "ld": 8, "sb": 1, "sw": 4, "sd": 8}


def _decode(word: int) -> str:
    if word == 0x03C4805B:
        return "cspecialrw"
    name = (_OPCODES.get(word & 0x7F) or _FORMS.get(word & 0x707F)
            or _REGISTERS.get(word & 0xFE00707F) or _UNARY.get(word & 0xFFF0707F)
            or {0x1013: "slli", 0x5013: "srli"}.get(word & 0xFC00707F))
    if name is None:
        raise ValueError(f"unsupported word {word:#010x}")
    return name


def _signed(value: int, width: int) -> int:
    sign = 1 << (width - 1)
    return ((value & (2 * sign - 1)) ^ sign) - sign


@dataclass(frozen=True)
class _Cap:
    cursor: int
    kind: str = "data"
    base: int = 0
    top: int = 1 << 36
    permissions: int = _DATA_ROOT

    def bits(self) -> int:
        """Encode exact bounds with the [field layout](https://github.com/symbiogenesis/FreeHold/blob/53f2ffeb0b3aec5bf98cf03bf62977ac07efd430/model/model/core/cap_format.sail#L80-L110)
        and [null transform](https://github.com/symbiogenesis/FreeHold/blob/53f2ffeb0b3aec5bf98cf03bf62977ac07efd430/model/model/core/cap_common.sail#L317-L342).
        """
        if not self.base <= self.cursor <= self.top or self.cursor > _CURSOR:
            raise ValueError("capability cursor outside supported bounds")
        # The normalized length in granules is 64..127. Shorter lengths
        # use byte granules and exponent field zero. Refuse rounding.
        # [Bounds precision](https://github.com/symbiogenesis/FreeHold/blob/53f2ffeb0b3aec5bf98cf03bf62977ac07efd430/docs/hardware/isa-profile.md#41-the-capability-format)
        exponent = max(0, (self.top - self.base).bit_length() - 6)
        shift = max(0, exponent - 1)
        if (self.base | self.top) % (1 << shift):
            raise ValueError("inexact packet capability bounds")
        base = (self.base >> shift) & 255
        top = (self.top >> shift) & 63
        if self.kind == "data":
            if self.permissions not in _DATA_CODES:
                raise ValueError("unsupported packet permission mask")
            permissions = _DATA_CODES[self.permissions]
        else:
            permissions = 29
        # The null representation complements the type and exponent fields.
        edge = {"data": 0, "code": 0, "entry": 1, "link": 2}[self.kind]
        return (permissions << 59 | edge << 55 | (31 - exponent) << 50
                | base << 42 | top << 36 | self.cursor)


@dataclass
class _Run:
    tohost: int
    stack: range
    pc: int = asm.TEXT_BASE
    registers: dict[int, int | _Cap] = field(default_factory=lambda: {0: 0, 1: _Cap(0)})
    memory: dict[int, int] = field(default_factory=dict)
    spills: dict[int, _Cap] = field(default_factory=dict)
    continuations: list[_Cap] = field(default_factory=list)
    counts: Counter[str] = field(default_factory=Counter)
    exited: bool = False

    def scalar(self, reg: int) -> int:
        value = self.registers.get(reg)
        if not isinstance(value, int):
            raise TypeError(f"expected initialized scalar x{reg}")
        return value

    def cap(self, reg: int) -> _Cap:
        value = self.registers.get(reg)
        if not isinstance(value, _Cap):
            raise TypeError(f"expected initialized tagged c{reg}")
        return value

    def transfer(self, op: str, source: _Cap, offset: int, reg: int) -> tuple[list[str], int | _Cap | None]:
        width = _WIDTHS[op]
        store = op.startswith("s")
        address = source.cursor + offset
        if (source.kind != "data" or address % width or not source.base <= address <= source.top - width
                or not source.permissions & (4 if store else 2)):
            raise ValueError(f"{op} outside aligned data authority at {address:#x}")
        if op in {"lc", "sc"} and source.permissions not in {_STACK, _DATA_ROOT}:
            raise ValueError(f"{op} requires tagged stack transfer authority")
        if address == self.tohost:
            if op != "sd" or self.scalar(reg) != 1:
                raise ValueError("expected successful HTIF store")
            self.exited = True
        elif not self.stack.start <= address <= self.stack.stop - width:
            raise ValueError("access outside the harness data objects")
        result = None
        if store:
            if op == "sc":
                self.spills[address] = self.cap(reg)
                value = self.spills[address].bits()
            else:
                self.spills.pop(address & ~7, None)
                value = self.scalar(reg) % (1 << (8 * width))
            self.memory.update(enumerate(value.to_bytes(width, "little"), address))
        else:
            try:
                value = int.from_bytes(bytes(self.memory[address + i] for i in range(width)), "little")
            except KeyError as error:
                raise ValueError("load before initialization") from error
            if op == "lc":
                if address not in self.spills:
                    raise ValueError("reload without tagged spill")
                result = self.spills[address]
            else:
                result = _signed(value, 32) if op == "lw" else value
        tag = int(op in {"lc", "sc"})
        event = f"{'W' if store else 'R'} {address:016X} {width} {tag} {value:0{width * 2}X}"
        return [event], result

    def advance(self, word: int) -> list[str]:
        op = _decode(word)
        self.counts[op] += 1
        rd, left, right = (word >> 7) & 31, (word >> 15) & 31, (word >> 20) & 31
        immediate = _signed(word >> 20, 12)
        pc = self.pc
        self.pc += 4
        expected: list[str] = []
        result: int | _Cap | None = None
        if op in _WIDTHS:
            offset = _signed((word >> 25) << 5 | rd, 12) if op.startswith("s") else immediate
            expected, result = self.transfer(op, self.cap(left), offset, right)
        elif op in {"beq", "bne", "bltu", "bgeu"}:
            x, y = self.scalar(left), self.scalar(right)
            if {"beq": x == y, "bne": x != y, "bltu": x < y, "bgeu": x >= y}[op]:
                delta = (word >> 31) << 12 | (rd & 1) << 11 | (word >> 25 & 63) << 5 | (rd & 30)
                self.pc = pc + _signed(delta, 13)
        elif op in {"cjal", "cjalr"}:
            if rd:
                if rd != 1:
                    raise ValueError("call must save its return link in cra")
                result = _Cap(pc + 4, "link")
                self.continuations.append(result)
            if op == "cjal":
                delta = ((word >> 31) << 20 | (word & 0xFF000) | (word >> 20 & 1) << 11
                         | (word >> 21 & 0x3FF) << 1)
                self.pc = pc + _signed(delta, 21)
            else:
                target = self.cap(left)
                if immediate or target.kind != ("entry" if rd else "link"):
                    raise ValueError("indirect transfer lacks the expected sentry")
                if not rd and (left != 1 or not self.continuations or target != self.continuations.pop()):
                    raise ValueError("return does not match the innermost saved continuation")
                self.pc = target.cursor
        elif op == "lui":
            result = _signed(word & 0xFFFFF000, 32)
        elif op == "auipcc":
            result = _Cap(pc + _signed(word & 0xFFFFF000, 32), "code")
        elif op == "cspecialrw":
            expected = [f"S 28 1 {self.cap(9).bits():016X}"]
        elif op == "cgettag" and isinstance(self.registers.get(left), int):
            result = 0
        elif op.startswith("c"):
            cap = self.cap(left)
            if op == "cmove":
                result = cap
            elif op == "csealentry" and cap.kind == "code":
                result = replace(cap, kind="entry")
            elif op in {"cincoffsetimm", "cincoffset"} and cap.kind in {"code", "data"}:
                increment = immediate if op == "cincoffsetimm" else _signed(self.scalar(right), 64)
                result = replace(cap, cursor=cap.cursor + increment)
            elif op in {"cgettag", "cgetsealed"} and cap.kind in {"entry", "link"}:
                result = 1
            elif cap.kind != "data":
                raise ValueError("expected data capability")
            elif op == "csetaddr":
                result = replace(cap, cursor=self.scalar(right))
            elif op == "csetbounds":
                top = cap.cursor + self.scalar(right)
                if cap.cursor < cap.base or top > cap.top:
                    raise ValueError("bounds widened")
                result = replace(cap, base=cap.cursor, top=top)
            elif op == "candperm":
                result = replace(cap, permissions=cap.permissions & self.scalar(right))
            elif op.startswith("cget"):
                result = {"cgetaddr": cap.cursor, "cgetbase": cap.base, "cgetlen": cap.top - cap.base,
                          "cgettag": 1, "cgetsealed": 0, "cgetperm": cap.permissions}[op]
            else:
                raise ValueError("invalid capability operation")
        else:
            x = self.scalar(left)
            if op in {"add", "sub", "sltu", "xor"}:
                y = self.scalar(right)
                result = {"add": x + y, "sub": x - y, "sltu": int(x < y), "xor": x ^ y}[op]
            else:
                shift = immediate & 63
                result = {"addi": x + immediate, "addiw": _signed(x + immediate, 32),
                          "xori": x ^ immediate, "andi": x & immediate, "sltiu": int(x < (immediate & _MASK)),
                          "slli": x << shift, "srli": x >> shift}[op]
        if result is not None and rd:
            if isinstance(result, int):
                result &= _MASK
                expected.append(f"X {rd} 0 {result:016X}")
            else:
                expected.append(f"X {rd} 1 {result.bits():016X}")
            self.registers[rd] = result
        return expected

    def step(self, word: int, effects: list[str]) -> None:
        expected = self.advance(word)
        if expected != effects:
            op = _decode(word)
            raise ValueError(f"{op} expected {expected}, got {effects}")


def data_authority(run: _Run) -> dict[str, object]:
    """Identify harness grants that would violate [separation](../rocq/packet_publication.v#separated)
    if an external context retained them at guard entry. Compare full object
    extents, including padding, against bounds regardless of cursor position.
    """
    frame = run.cap(2).cursor
    extents = (
        ("arena", packet_entry.ARENA_BYTES),
        ("result", packet_entry.RESULT_OBJECT_BYTES),
        ("destination_descriptor", packet_entry.SPAN_OBJECT_BYTES),
        ("packet_descriptor", packet_entry.SPAN_OBJECT_BYTES),
    )
    objects = {}
    for name, width in extents:
        objects[name] = range(frame, frame + width)
        frame += width

    def inspect(cap: _Cap) -> dict[str, object]:
        overlaps = [name for name, extent in objects.items()
                    if max(cap.base, extent.start) < min(cap.top, extent.stop)]
        return {
            "base": cap.base, "top": cap.top, "cursor": cap.cursor, "permissions": cap.permissions,
            "bits": f"{cap.bits():016x}", "overlaps": overlaps,
        }

    registers = {f"c{index}": inspect(cap) for index, cap in sorted(run.registers.items())
                 if isinstance(cap, _Cap) and cap.kind == "data"}
    spills = {f"{address:#x}": inspect(cap) for address, cap in sorted(run.spills.items()) if cap.kind == "data"}
    return {
        "guard_pc": run.pc,
        "registers": registers,
        "spills": spills,
        "overlapping_registers": sum(bool(item["overlaps"]) for item in registers.values()),
        "overlapping_spills": sum(bool(item["overlaps"]) for item in spills.values()),
        "other_overlapping_registers": [reg for reg, item in registers.items()
                                        if reg not in {"c10", "c11", "c12", "c13"} and item["overlaps"]],
    }


class DisagreementError(ValueError):
    """First unmatched retirement, with the pre-state of the model and both observations."""

    def __init__(self, reason: str, run: _Run, text: memoryview, limit: int,
                 actual: str | None, effects: list[str]) -> None:
        index = run.counts.total()
        pc = run.pc
        super().__init__(f"packet retirement {index} at {pc:#x}: {reason}")

        def describe(value: int | _Cap) -> dict[str, object]:
            if isinstance(value, int):
                return {"tag": 0, "bits": f"{value:016X}"}
            return {"tag": 1, "bits": f"{value.bits():016X}", "kind": value.kind}

        self.report: dict[str, object] = {
            "index": index, "reason": reason, "pc": pc, "stopped": run.exited,
            "registers": {str(r): describe(v) for r, v in run.registers.items()},
            "memory": {f"{a:#x}": byte for a, byte in run.memory.items()},
            "spills": {f"{a:#x}": describe(v) for a, v in run.spills.items()},
            "continuations": [link.cursor for link in run.continuations],
            "observed": actual, "observed_effects": effects,
            "expected": None, "expected_effects": None,
        }
        offset = pc - asm.TEXT_BASE
        if run.exited or index >= limit or offset % 4 or not 0 <= offset <= len(text) - 4:
            return
        word, = struct.unpack_from("<I", text, offset)
        self.report["expected"] = f"I {pc:016X} {word:08X}"
        try:
            self.report["expected_effects"] = run.advance(word)
        except (TypeError, ValueError) as error:
            self.report["unsupported"] = str(error)


def cross_check(
    text: memoryview, records: list[str], symbols: dict[str, tuple[str, int]], limit: int,
    *, guard: int | None = None, census: dict[str, object] | None = None,
    coverage: list[int] | None = None,
) -> dict[str, int]:
    """Compare a [validated transcript](first_slice.py#validate_simulator_transcript) up to the HTIF store."""
    if (census is None) != (guard is None) or (census is not None and len(census) != 0):
        raise ValueError("packet guard census needs a guard address and an empty output")
    if len(text) % 4 or (coverage is not None and len(coverage) != 0):
        raise ValueError("packet coverage needs complete words and an empty output")
    counts = [0] * (len(text) // 4)
    snapshot = None
    stack = range(symbols["__holdfast_stack"][1], symbols["__holdfast_stack_top"][1])
    run = _Run(symbols["tohost"][1], stack)
    prefix: list[int] = []

    def failure(reason: str, row: str | None, changes: list[str]) -> DisagreementError:
        # Rebuild only on failure. The failed step may have already changed registers,
        # overwritten bytes or popped a continuation. Replay from linked words alone.
        before = _Run(run.tohost, stack)
        for matched in prefix:
            before.advance(matched)
        return DisagreementError(reason, before, text, limit, row, changes)

    for index, (instruction, effects) in enumerate(packet_entry._instructions(records)):
        pc = run.pc
        offset = pc - asm.TEXT_BASE
        if run.exited or index >= limit or offset % 4 or not 0 <= offset <= len(text) - 4:
            raise failure("unexpected packet retirement", instruction, effects)
        word, = struct.unpack_from("<I", text, offset)
        if instruction != f"I {pc:016X} {word:08X}":
            raise failure(f"expected PC {pc:#x} and word {word:#010x}", instruction, effects)
        if pc == guard and snapshot is not None:
            raise failure("multiple packet guard entries", instruction, effects)
        try:
            if pc == guard:
                snapshot = data_authority(run)
            run.step(word, effects)
        except (TypeError, ValueError) as error:
            raise failure(str(error), instruction, effects) from error
        prefix.append(word)
        counts[offset // 4] += 1
    if not run.exited or run.pc != symbols["__holdfast_halt"][1]:
        raise failure("packet execution ended before the HTIF store", None, [])
    if run.continuations:
        raise failure("HTIF store with pending packet continuations", None, [])
    if census is not None:
        if snapshot is None:
            raise ValueError("packet guard entry missing from execution")
        census.update(snapshot)
    if coverage is not None:
        coverage.extend(counts)
    return dict(run.counts)
