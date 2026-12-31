# SPDX-License-Identifier: Apache-2.0
"""Independent controls for [protected entry branches](../rocq/packet_guard_matrix.v)."""

import struct

from tests.harness import Case, ensure, raises
from tests.test_holdfast_packet_flow import _assembly
from toolchain import (
    asm,
    first_slice,
    packet_entry_audit,
    packet_flow,
    packet_guard_matrix,
    packet_machine,
)
from toolchain import packet_protected as entry

# Conditional instructions in each block, relative to the first guard word.
_SITES = (1, 3, 6, 8, 11, 14, 17, 19, 22, 24, 27, 30, 31, 34, 36, 39, 41, 44, 47, 48, 51, 53, 56, 58, 61, 64, 65)


def _run(text: memoryview, labels: dict[str, tuple[str, int]]) -> list[str]:
    stack = range(labels["__holdfast_stack"][1], labels["__holdfast_stack_top"][1])
    run = packet_machine._Run(labels["tohost"][1], stack)
    records = []
    while not run.exited:
        ensure(run.counts.total() < entry.INSTRUCTION_LIMIT, "refusal did not terminate")
        word, = struct.unpack_from("<I", text, run.pc - asm.TEXT_BASE)
        records.append(f"I {run.pc:016X} {word:08X}")
        records.extend(run.advance(word))
    return records


def _branches() -> None:
    names = set()
    for site, (name, fault) in zip(_SITES, packet_guard_matrix.probes(), strict=True):
        names.add(name)
        stream = f".globl {entry.GUARD}\n" + entry.assembly("short", fault=fault) + _assembly()
        elf, labels = packet_entry_audit.assemble_protected_bytes(stream, name)
        image = packet_flow.project(elf)
        ensure(tuple(packet_guard_matrix._sites(image)) == _SITES, "caller changed the guard layout")
        records = _run(first_slice._linked_text(elf), labels)
        result = packet_entry_audit.verify_guard_fault(name, fault, records, labels)
        ensure(result["guard_steps_executed"] == site + 1 and result["return_code"] == 1,
               f"{name}: wrong exit or first rejected field")
        address = image.guard + site * 4
        at = next(i for i, row in enumerate(records) if row.startswith(f"I {address:016X} "))
        ensure(records[at + 1].startswith(f"I {labels[entry.REFUSE][1]:016X} "), "wrong branch target")
        with raises(ValueError, msg="accepted a memory access on the refusal path"):
            packet_entry_audit.verify_guard_fault(
                name, fault, [*records[:at + 1], "R 0000000080008100 1 0 00", *records[at + 1:]], labels,
            )
        wrong = entry.GuardFault(10, tag=0) if site != 1 else entry.GuardFault(10, sealed=1)
        with raises(ValueError, msg="attributed the correct return code to another field"):
            packet_entry_audit.verify_guard_fault(name, wrong, records, labels)
    ensure(len(names) == len(_SITES), "duplicate caller overwrote a branch witness")


def cases() -> list[Case]:
    return [Case("packet callers refuse at each of the 27 distinct conditional sites", _branches)]
