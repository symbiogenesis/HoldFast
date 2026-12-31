# SPDX-License-Identifier: Apache-2.0
"""Controls for [independent packet execution](../toolchain/packet_machine.py)."""

from tests.harness import Case, ensure, raises
from toolchain import asm, dialect, first_slice, packet_machine

_SOURCE = """
.text
_start:
    cmove c4, c1
    lui x3, 0x40004
    slli x3, x3, 1
    csetaddr c4, c4, x3
    cincoffsetimm c6, c4, 8
    addi x7, x0, 16
    csetbounds c6, c6, x7
    cgetlen x8, c6
    sc c4, 0(c6)
    lc c4, 0(c6)
    addiw x9, x0, -1
    sw x9, 8(c6)
    lw x10, 8(c6)
    addi x5, x10, 2
    bltu x5, x10, call_target
    addi x5, x0, 0
call_target:
    cjal c1, body
    sd x5, 0(c4)
__holdfast_halt:
    cjal c0, __holdfast_halt
body:
    cjalr c0, c1, 0
.data
tohost:
    .dword 0
__holdfast_stack:
    .space 16
__holdfast_stack_top:
"""

_EFFECTS = {
    0: ["X 4 1 C800000000000000"],
    1: ["X 3 0 0000000040004000"],
    2: ["X 3 0 0000000080008000"],
    3: ["X 4 1 C800000080008000"],
    4: ["X 6 1 C800000080008008"],
    5: ["X 7 0 0000000000000010"],
    6: ["X 6 1 C87C218080008008"],
    7: ["X 8 0 0000000000000010"],
    8: ["W 0000000080008008 8 1 C800000080008000"],
    9: ["R 0000000080008008 8 1 C800000080008000", "X 4 1 C800000080008000"],
    10: ["X 9 0 FFFFFFFFFFFFFFFF"],
    11: ["W 0000000080008010 4 0 FFFFFFFF"],
    12: ["R 0000000080008010 4 0 FFFFFFFF", "X 10 0 FFFFFFFFFFFFFFFF"],
    13: ["X 5 0 0000000000000001"],
    15: ["X 5 0 0000000000000000"],
    16: ["X 1 1 E900000080000044"],
    17: ["W 0000000080008000 8 0 0000000000000001"],
}
_PATH = (*range(15), 16, 19, 17)


def _fixture(
    source: str = _SOURCE, path: tuple[int, ...] = _PATH, changes: dict[int, list[str]] | None = None,
) -> tuple[memoryview, list[str], dict[str, tuple[str, int]]]:
    sections, symbols, entry = asm.Assembler(source).assemble(record_sites=False)
    text = memoryview(sections[0].data)
    lines = []
    effects = {**_EFFECTS, **(changes or {})}
    for index, slot in enumerate(path):
        word = int.from_bytes(text[4 * slot:4 * slot + 4], "little")
        lines.append(f"I {index} {entry + slot * 4:016X} {word:08X}")
        lines.extend(effects.get(slot, []))
    # Every control must pass the existing exact-word and trace grammar checks.
    _, _, records = first_slice.validate_simulator_transcript("\n".join([*lines, "SUCCESS"]), 0, text=text)
    return text, records, symbols


def _execution() -> None:
    counts = packet_machine.cross_check(*_fixture(), len(_PATH))
    ensure(sum(counts.values()) == len(_PATH) and counts["addi"] == 2 and counts["cjalr"] == 1,
           "coverage must count only the executed path")
    for path, reason in (
        ((*range(17), 19, 17), "expected PC"),
        ((*range(15), 16, 17), "expected PC"),
        (_PATH[:-1], "before the HTIF store"),
        ((*_PATH, 18), "unexpected packet retirement"),
    ):
        with raises(ValueError, msg="accepted wrong control flow") as failure:
            packet_machine.cross_check(*_fixture(path=path), 32)
        ensure(reason in str(failure.exception), str(failure.exception))
    with raises(ValueError, msg="retirement budget ignored"):
        packet_machine.cross_check(*_fixture(), len(_PATH) - 1)


def _first_difference() -> None:
    text, records, labels = _fixture()
    visits: list[int] = []
    packet_machine.cross_check(text, records, labels, 32, coverage=visits)
    ensure(len(visits) == len(text) // 4 and visits == [_PATH.count(i) for i in range(20)],
           "coverage must retain zeroes for dormant instructions")
    for slot, effects in ((8, []), (9, list(reversed(_EFFECTS[9]))), (19, ["T 0 2"])):
        rejected: list[int] = []
        inputs = _fixture(changes={slot: effects, 17: []})
        with raises(packet_machine.DisagreementError, msg="accepted changed ordered effects") as failed:
            packet_machine.cross_check(*inputs, 32, coverage=rejected)
        report = failed.exception.report
        ensure(not rejected and report["pc"] == asm.TEXT_BASE + 4 * slot
               and report["index"] == _PATH.index(slot) and report["observed_effects"] == effects
               and report["expected_effects"] == _EFFECTS.get(slot, []) and report["expected"] == report["observed"],
               "published partial evidence or attributed a later discrepancy")
        if slot == 8:
            ensure(report["memory"] == {} and report["spills"] == {}, "failed store changed its own pre-state")
        elif slot == 9:
            ensure(report["spills"] == {"0x80008008": {"tag": 1, "bits": "C800000080008000", "kind": "data"}},
                   "pre-state omitted the tagged spill")
        else:
            ensure(report["continuations"] == [asm.TEXT_BASE + 17 * 4], "failed return popped the saved link")
    for path, expected, observed in (
        ((*range(17), 19, 17), 16, 15), (_PATH[:-1], 17, None), ((*_PATH, 18), None, 18),
    ):
        with raises(packet_machine.DisagreementError, msg="accepted a control-flow mismatch") as failed:
            packet_machine.cross_check(*_fixture(path=path), 32)
        report = failed.exception.report
        for field, index in (("expected", expected), ("observed", observed)):
            row = report[field]
            ensure(row is None if index is None else
                   isinstance(row, str) and row.startswith(f"I {asm.TEXT_BASE + index * 4:016X} "),
                   f"wrong {field} instruction in control-flow diagnostic")


def _changed_effects() -> None:
    for slot, effects, reason in (
        (0, ["X 4 1 4800000000000000"], "cmove"),
        (4, ["X 6 1 C800000080008010"], "cincoffsetimm"),
        (6, ["X 6 1 C800000080008008"], "csetbounds"),
        (6, ["X 6 1 C87C219080008008"], "csetbounds"),
        (6, ["X 6 1 107C218080008008"], "csetbounds"),
        (7, ["X 8 0 0000000000000020"], "cgetlen"),
        (9, ["R 0000000080008008 8 1 D800000080008000", "X 4 1 D800000080008000"], "lc"),
        (10, ["X 9 0 00000000FFFFFFFF"], "addiw"),
        (12, ["R 0000000080008010 4 0 00000000", "X 10 0 0000000000000000"], "lw"),
        (13, ["X 5 1 0000000000000001"], "addi"),
        (14, ["X 0 0 0000000000000000"], "bltu"),
        (16, ["X 1 1 E900000080000048"], "cjal"),
        (16, ["X 1 1 E880000080000044"], "cjal"),
        (19, ["T 0 2"], "cjalr"),
    ):
        with raises(ValueError, msg="accepted a forged effect") as failure:
            packet_machine.cross_check(*_fixture(changes={slot: effects}), 32)
        ensure(reason in str(failure.exception), str(failure.exception))


def _changed_words() -> None:
    rounded = _SOURCE.replace("addi x7, x0, 16", "addi x7, x0, 129")
    with raises(ValueError, msg="accepted inexact bounds") as failure:
        packet_machine.cross_check(*_fixture(rounded, changes={5: ["X 7 0 0000000000000081"]}), 32)
    ensure("inexact packet capability" in str(failure.exception), str(failure.exception))
    readonly = _SOURCE.replace("cgetlen x8, c6", "candperm c6, c6, x0")
    with raises(ValueError, msg="store via a capability with no permissions") as failure:
        packet_machine.cross_check(*_fixture(readonly, changes={7: ["X 6 1 007C218080008008"]}), 32)
    ensure("outside aligned data authority" in str(failure.exception), str(failure.exception))
    for before, after, reason in (
        ("sw x9, 8(c6)", "sw x9, 16(c6)", "outside aligned data authority"),
        ("sw x9, 8(c6)", "sw x9, 12(c6)", "sw expected"),
        ("lw x10, 8(c6)", "lw x10, 12(c6)", "load before initialization"),
        ("addi x5, x10, 2", "addi x5, x11, 2", "initialized scalar"),
        ("addi x5, x10, 2", "mul x5, x10, x7", "unsupported word"),
        ("cjalr c0, c1, 0", "cjalr c0, c4, 0", "expected sentry"),
        ("bltu x5, x10", "bgeu x5, x10", "expected PC"),
    ):
        with raises(ValueError, msg="accepted changed instruction semantics") as failure:
            packet_machine.cross_check(*_fixture(_SOURCE.replace(before, after)), 32)
        ensure(reason in str(failure.exception), str(failure.exception))


def _links() -> None:
    nested = _SOURCE.replace("body:\n", """body:
    cmove c8, c1
    cjal c1, leaf
    cmove c1, c8
    ret
leaf:
""")
    prefix = (*_PATH[:-2], 19, 20)
    effects = {
        19: ["X 8 1 E900000080000044"], 20: ["X 1 1 E900000080000054"],
        21: ["X 1 1 E900000080000044"],
    }
    counts = packet_machine.cross_check(*_fixture(nested, (*prefix, 23, 21, 22, 17), effects), 32)
    ensure(counts["cjalr"] == 2, "both links must be restored")
    # A real outer link still has the correct tag, type, address and final effect.
    skipped = nested.replace("leaf:\n", "leaf:\n    cmove c1, c8\n")
    with raises(ValueError, msg="skipped inner return") as failure:
        packet_machine.cross_check(*_fixture(skipped, (*prefix, 23, 24, 17), {**effects, 23: effects[21]}), 32)
    ensure("innermost saved continuation" in str(failure.exception), str(failure.exception))
    unfinished = _SOURCE.replace("cjalr c0, c1, 0", "j exit_store").replace("sd x5", "exit_store:\n    sd x5")
    with raises(ValueError, msg="unfinished call at host exit") as failure:
        packet_machine.cross_check(*_fixture(unfinished), 32)
    ensure("pending packet continuations" in str(failure.exception), str(failure.exception))


def _scalar_only() -> None:
    # Keep the exact cursor, spill bytes and tag. Change only the meaning of c6.
    restricted = (_SOURCE.replace("addi x7, x0, 16", "addi x7, x0, 6")
                  .replace("csetbounds c6, c6, x7", "candperm c6, c6, x7")
                  .replace("cgetlen x8, c6", "cgetperm x8, c6"))
    effects = {5: ["X 7 0 0000000000000006"], 6: ["X 6 1 1000000080008008"], 7: ["X 8 0 0000000000000006"]}
    for op, source in (("sc", restricted), ("lc", restricted.replace("sc c4, 0(c6)", "sc c4, 8(c4)"))):
        with raises(ValueError, msg=f"scalar permissions authorized {op}") as failure:
            packet_machine.cross_check(*_fixture(source, changes=effects), 32)
        ensure(f"{op} requires tagged stack" in str(failure.exception), str(failure.exception))


def _guard_kinds() -> None:
    run = packet_machine._Run(0, range(16))
    get_tag = dialect.encode("cgettag", [5, 13], 0)
    get_seal = dialect.encode("cgetsealed", [5, 13], 0)
    one = ["X 5 0 0000000000000001"]
    zero = ["X 5 0 0000000000000000"]
    with raises(TypeError, msg="unknown register treated as scalar"):
        run.step(get_tag, zero)
    for kind in ("entry", "link"):
        cap = packet_machine._Cap(32, kind)
        run.registers[13] = cap
        run.step(get_tag, one)
        run.step(get_seal, one)
        with raises(ValueError, msg="accepted an open capability in place of a sealed argument"):
            run.step(get_seal, zero)
        run.registers[13] = cap.bits()
        run.step(get_tag, zero)
        with raises(ValueError, msg="recovered a tag from scalar bits"):
            run.step(get_tag, one)
    ensure(not run.memory and not run.spills, "guard projections touched memory")


def _guard_census() -> None:
    # Both register aliases and the tagged spill overlap the arena. A
    # scalar write clears the spill tag even if most bytes are unchanged.
    source = _SOURCE.replace("cgetlen x8, c6", "cmove c2, c6")
    text, records, labels = _fixture(source, changes={7: ["X 2 1 C87C218080008008"]})
    census: dict[str, object] = {}
    packet_machine.cross_check(text, records, labels, 32, guard=asm.TEXT_BASE + 9 * 4, census=census)
    ensure(census["other_overlapping_registers"] == ["c1", "c2", "c4", "c6"]
           and census["overlapping_spills"] == 1, "lost a register or tagged spill")
    run = packet_machine._Run(0, range(0x100, 0x900))
    run.registers = {
        2: packet_machine._Cap(0x200, base=0x100, top=0x900),
        4: packet_machine._Cap(0x900),
        8: packet_machine._Cap(0x200, "code"),
        10: packet_machine._Cap(0x200, base=0x200, top=0x288, permissions=6),
        11: packet_machine._Cap(0x288, base=0x288, top=0x2c0, permissions=6),
        12: packet_machine._Cap(0x2c0, base=0x2c0, top=0x2e8, permissions=6),
        13: packet_machine._Cap(0x2e8, base=0x2e8, top=0x308, permissions=2),
        14: packet_machine._Cap(0x210, "entry"),
        15: packet_machine._Cap(0x310, base=0x310, top=0x320),
        16: packet_machine._Cap(0x320, base=0x30f, top=0x320),
        17: 0,
    }
    run.spills = {0x100: run.cap(4), 0x108: packet_machine._Cap(0x200, "link")}
    census = packet_machine.data_authority(run)
    ensure(census["overlapping_registers"] == 7 and census["other_overlapping_registers"] == ["c2", "c4", "c16"],
           "full bounds, touching intervals or final byte of padding misclassified")
    registers = census["registers"]
    ensure(isinstance(registers, dict) and len(registers) == 8
           and registers["c13"]["overlaps"] == ["packet_descriptor"]
           and registers["c4"]["overlaps"] == ["arena", "result", "destination_descriptor", "packet_descriptor"],
           "misclassified code, truncated packet authority or root cursor")
    run.transfer("sb", run.cap(2), -255, 17)
    ensure(census["overlapping_spills"] == 1 and packet_machine.data_authority(run)["spills"] == {},
           "overwritten or non-data spill counted")
    missing: dict[str, object] = {}
    with raises(ValueError, msg="missing guard PC"):
        packet_machine.cross_check(text, records, labels, 32, guard=asm.TEXT_BASE + 18 * 4, census=missing)
    ensure(not missing, "failed check published a census")


def cases() -> list[Case]:
    return [
        Case("packet execution predicts every PC from entry through HTIF", _execution),
        Case("packet replay preserves the first disagreement and its pre-state", _first_difference),
        Case("packet execution refuses altered effects including consistent fake reloads", _changed_effects),
        Case("packet execution refuses incorrect semantics on matching linked words", _changed_words),
        Case("packet returns restore links in call order through host exit", _links),
        Case("packet execution refuses tagged transfers with scalar-only permissions", _scalar_only),
        Case("packet guard distinguishes initialized scalar bits and sealed arguments", _guard_kinds),
        Case("packet guard counts live register and tagged spill bounds, including padding", _guard_census),
    ]
