# SPDX-License-Identifier: Apache-2.0
"""Exercise independent packet-call observations on normalized commit records."""

from tests.harness import Case, ensure, raises
from toolchain import dialect, packet_entry

START = 0x8000_0000
ENTRY = START + 8
RETURN = START + 12
TEXT = range(START, START + 32)
STACK = 0x8000_9000
CALLER_SP = STACK + 0x80
FRAME_SP = CALLER_SP - 32
LINK_BITS = 0xC800_0000_0000_0000 | RETURN
RETURN_INSTRUCTION = f"I {ENTRY + 8:016X} {dialect.encode('cjalr', [0, 1, 0], ENTRY + 8):08X}"
ARENA = STACK + 0x100
OUT = STACK + 0x200
DST = STACK + 0x300
PKT = STACK + 0x400
SYMBOLS = {packet_entry.ENTRY: (".text", ENTRY), "__holdfast_stack": (".data", STACK),
           "__holdfast_stack_top": (".data", STACK + 16384)}


def _stores(address: int, fields: list[tuple[int, bytes]]) -> list[str]:
    return [f"W {address + offset:X} {len(data)} 0 {data[::-1].hex().upper()}" for offset, data in fields]


def _words(*fields: tuple[int, int]) -> list[tuple[int, bytes]]:
    result: list[tuple[int, bytes]] = []
    offset = 0
    for width, value in fields:
        result.append((offset, value.to_bytes(width, "little")))
        offset += width
    return result


def _adjust_stack(previous: int, cursor: int) -> list[str]:
    pc = START + 4
    word = dialect.encode("cincoffsetimm", [2, 2, cursor - previous], pc)
    return [f"I {pc:016X} {word:08X}", f"X 2 1 {0xC800_0000_0000_0000 | cursor:016X}"]


def _trace(*, view_cursor: int = 132, store_result: bool = True, tag: int = 0,
           forbidden_read: bool = False, wrong_output: bool = False,
           header_read: str = "015A0056", descriptor_read: str = "0000000000000080",
           short_read: bool = False, short_write: bool = False, arena: int = ARENA) -> list[str]:
    records = [
        f"I {START:016X} 00000000",
        f"X 1 1 {LINK_BITS:016X}",
        *(f"X {reg} 1 {0xC800_0000_0000_0000 | address:016X}"
          for reg, address in ((2, CALLER_SP), (10, arena), (11, OUT), (12, DST), (13, PKT))),
        *_stores(DST, _words((8, 64), (8, 64), (8, 10), (4, 1), (4, 1), (4, 1))),
        *_stores(PKT, _words((8, 128), (8, 128), (8, 8), (4, 1), (4, 1), (4, 1))),
        *_stores(arena + 64, [(0, bytes(8)), (8, b"\xc3\0")]),
        *_stores(arena + 128, [(0, bytes.fromhex("56005a0100000000"))]),
    ]
    result = _stores(OUT, _words((4, 1), (4, 0), (8, 0), (8, view_cursor), (8, 68),
                                 (8, 0), (4, 1), (4, 1), (4, 0)))
    records.extend(result)  # Prior values cannot cover fields omitted by this call.
    records.append(f"I {ENTRY:016X} 00000000")
    records.extend(_adjust_stack(CALLER_SP, FRAME_SP))
    records.append(f"I {ENTRY + 12:016X} 00000000")
    records.extend(_stores(CALLER_SP - 8, _words((8, 0))))
    records.extend(f"R {address:X} 8 0 {value:016X}" for address, value in (
        (DST + 16, 10), (PKT + 16, 8), (DST + 8, 64), (PKT + 8, 128),
    ))
    records.append(f"R {PKT:X} 8 0 {descriptor_read}")
    if short_read:
        records.extend((f"R {arena + 128:X} 2 0 {header_read[4:]}", f"R {arena + 130:X} 1 0 {header_read[2:4]}"))
    else:
        records.append(f"R {arena + 128:X} 4 0 {header_read}")
    after = bytes.fromhex("55005a0100000000" if wrong_output else "56005a0100000000")
    written = [(0, after[:4]), (4, after[4:6]), (6, after[6:7])] if short_write else [(0, after)]
    records.extend(_stores(arena + 64, written))
    if forbidden_read:
        records.append(f"R {arena + 132:X} 1 0 00")
    if store_result:
        records.extend(result)
    if tag:
        records.append(f"W {OUT + 16:X} 8 1 {view_cursor:016X}")
    records.extend(_adjust_stack(FRAME_SP, CALLER_SP))
    records.append(RETURN_INSTRUCTION)
    records.append(f"I {RETURN:016X} 00000000")
    return records


def _boundary() -> None:
    report = packet_entry.observe(_trace(), SYMBOLS, TEXT, 4)
    ensure(report["calls"] == [
        {"case": "empty", "resume_pc": RETURN, "input": "56005a0100000000",
         "before": "0000000000000000c300", "after": "56005a0100000000c300", "error": 0, "copied": 0,
         "view": {"cursor": 132, "base": 68, "length": 0, "tag": 1, "perm_read": 1, "perm_write": 0},
         "backing_reads": list(range(128, 132)), "backing_writes": list(range(64, 72)),
         "mismatches": ["view.cursor"]},
    ], "expected altered cursor must be observable before the first caller instruction")

    for records, detail in (
        (_trace(view_cursor=68), "changed view mismatches"),
        (_trace(view_cursor=131), "did not redirect"),
        (_trace(store_result=False), "result fields were incomplete"),
        (_trace(tag=1), "tagged scalar argument access"),
        (_trace(forbidden_read=True), "backing read footprint"),
        (_trace(short_read=True), "backing read footprint"),
        (_trace(short_write=True), "backing write footprint"),
        (_trace(header_read="015A0055"), f"read at {ARENA + 128:#x} contradicts recorded bytes"),
        (_trace(descriptor_read="0000000000000040"), f"read at {PKT:#x} contradicts recorded bytes"),
        (_trace(wrong_output=True), "post-state bytes"),
        (_trace()[:-1], "incomplete validator calls"),
    ):
        with raises(ValueError, msg=f"accepted a trace with {detail}") as failure:
            packet_entry.observe(records, SYMBOLS, TEXT, 4)
        ensure(detail in str(failure.exception), f"refused for unrelated reason, expected {detail}")


def _ordered_framing() -> None:
    records = _trace()
    first_metadata_read = records.index(f"I {ENTRY:016X} 00000000") + 1
    pkt_base = f"R {PKT + 8:X} 8 0 {128:016X}"
    for early_access in (f"R {ARENA + 128:X} 4 0 015A0056", f"W {ARENA + 64:X} 1 0 00"):
        premature = [*records[:first_metadata_read], early_access, *records[first_metadata_read:]]
        with raises(ValueError, msg="early backing access passed with otherwise complete footprints") as failure:
            packet_entry.observe(premature, SYMBOLS, TEXT, 4)
        ensure("backing access precedes framing metadata reads" in str(failure.exception), str(failure.exception))

    missing_base = [record for record in records if record != pkt_base]
    with raises(ValueError, msg="backing access passed without a packet base read") as failure:
        packet_entry.observe(missing_base, SYMBOLS, TEXT, 4)
    ensure("backing access precedes framing metadata reads" in str(failure.exception), str(failure.exception))

    split_base = [f"R {PKT + 8:X} 4 0 00000080", f"R {PKT + 12:X} 4 0 00000000"]
    base_read = records.index(pkt_base)
    split = [*records[:base_read], *split_base, *records[base_read + 1:]]
    ensure(packet_entry.observe(split, SYMBOLS, TEXT, 4) == packet_entry.observe(records, SYMBOLS, TEXT, 4),
           "two narrower reads cover the same framing field")


def _entry_objects() -> None:
    original = _trace()
    for register, address, name in ((11, OUT, "result"), (12, DST, "destination descriptor"),
                                    (13, PKT, "packet descriptor")):
        records = original.copy()
        index = records.index(f"X {register} 1 {0xC800_0000_0000_0000 | address:016X}")
        records[index] = f"X {register} 1 {0xC800_0000_0000_0000 | (address + 1):016X}"
        with raises(ValueError, msg=f"call accepted a misaligned {name}") as failure:
            packet_entry.observe(records, SYMBOLS, TEXT, 4)
        ensure(f"{name} is misaligned at entry" in str(failure.exception), str(failure.exception))

    packet_argument = f"X 13 1 {0xC800_0000_0000_0000 | PKT:016X}"
    for replacement, detail in (
        (f"X 13 0 {0xC800_0000_0000_0000 | PKT:016X}", "missing tagged argument or return register c13"),
        (f"X 13 1 {0xC800_0000_0000_0000 | DST:016X}", "storage aliases another argument"),
    ):
        records = [replacement if record == packet_argument else record for record in original]
        with raises(ValueError, msg=f"call accepted an invalid entry: {detail}") as failure:
            packet_entry.observe(records, SYMBOLS, TEXT, 4)
        ensure(detail in str(failure.exception), str(failure.exception))

    unwritten = f"W {PKT + 16:X} 8 0 {8:016X}"
    with raises(ValueError, msg="call accepted an uninitialized packet length") as failure:
        packet_entry.observe([record for record in original if record != unwritten], SYMBOLS, TEXT, 4)
    ensure(f"byte at {PKT + 16:#x} lacks a recorded write" in str(failure.exception), str(failure.exception))

    expected = packet_entry.observe(original, SYMBOLS, TEXT, 4)
    for address, field_bytes, object_bytes in ((OUT, 52, 56), (DST, 36, 40), (PKT, 36, 40)):
        adjacent = _trace(arena=address + object_bytes)
        ensure(packet_entry.observe(adjacent, SYMBOLS, TEXT, 4) == expected,
               "the arena may start immediately after a scalar object")
        with raises(ValueError, msg="the arena may not start in scalar object padding") as failure:
            packet_entry.observe(_trace(arena=address + field_bytes), SYMBOLS, TEXT, 4)
        ensure("storage aliases another argument" in str(failure.exception), str(failure.exception))


def _shared_descriptor() -> None:
    records = _trace()
    restore = _stores(PKT, _words((8, 64))) + _stores(PKT, _words((8, 128)))
    with raises(ValueError, msg="a transient write to the shared packet descriptor passed") as failure:
        packet_entry.observe([*records[:-2], *restore, *records[-2:]], SYMBOLS, TEXT, 4)
    ensure("write to shared packet descriptor" in str(failure.exception), str(failure.exception))


def _caller_frame() -> None:
    records = _trace()
    for change, detail in (
        (_stores(CALLER_SP, _words((8, 0))), "write outside the callee frame and writable arguments"),
        (_stores(CALLER_SP - 4, _words((8, 0))), "write outside the callee frame and writable arguments"),
        (_stores(STACK - 8, _words((8, 0))), "write outside the callee frame and writable arguments"),
        ([f"R {CALLER_SP:X} 8 0 {0:016X}"], "read outside the callee frame and arguments"),
        ([f"R {CALLER_SP - 4:X} 8 0 {0:016X}"], "read outside the callee frame and arguments"),
        ([f"R {STACK - 8:X} 8 0 {0:016X}"], "read outside the callee frame and arguments"),
        ([f"X 2 1 {0xC900_0000_0000_0000 | CALLER_SP:016X}"], "stack capability was not restored"),
    ):
        with raises(ValueError, msg=f"call passed with {detail}") as failure:
            packet_entry.observe([*records[:-2], *change, *records[-2:]], SYMBOLS, TEXT, 4)
        ensure(detail in str(failure.exception), str(failure.exception))


def _scalar_argument_access() -> None:
    records = _trace()
    result_read = f"R {OUT:X} 4 0 00000001"
    allowed = [*records[:-2], result_read, *records[-2:]]
    ensure(packet_entry.observe(allowed, SYMBOLS, TEXT, 4)
           == packet_entry.observe(records, SYMBOLS, TEXT, 4),
           "initialized scalar results can be read")

    active_start = records.index(f"I {ENTRY:016X} 00000000") + 1
    for index, change, detail in (
        (active_start, result_read, "read of uninitialized result bytes"),
        (-2, f"R {OUT:X} 4 0 00000000", "contradicts recorded bytes"),
        (-2, f"R {PKT:X} 8 1 {128:016X}", "tagged scalar argument access"),
        (-2, f"W {DST:X} 8 1 {64:016X}", "tagged scalar argument access"),
        (-2, f"W {ARENA + 64:X} 8 1 00000000015A0056", "tagged scalar argument access"),
    ):
        with raises(ValueError, msg=f"call passed with {detail}") as failure:
            packet_entry.observe([*records[:index], change, *records[index:]], SYMBOLS, TEXT, 4)
        ensure(detail in str(failure.exception), str(failure.exception))


def _scalar_instruction_access() -> None:
    records = _trace()
    pc = ENTRY + 16
    load = f"I {pc:016X} {dialect.encode('ld', [5, 8, 13], pc):08X}"
    read = f"R {PKT + 8:X} 8 0 {128:016X}"
    loaded = f"X 5 0 {128:016X}"
    # The negative offset selects a byte in the result from the one-past cursor.
    result_end = f"X 7 1 {0xC800_0000_0000_0000 | (OUT + packet_entry.RESULT_BYTES):016X}"
    records[1:1] = [f"X 6 0 {PKT:016X}", result_end]
    store = f"I {pc:016X} {dialect.encode('sb', [0, -1, 7], pc):08X}"
    written = f"W {OUT + packet_entry.RESULT_BYTES - 1:X} 1 0 00"

    def with_effects(*effects: str) -> list[str]:
        return [*records[:-4], *effects, *records[-4:]]

    ensure(packet_entry.observe(with_effects(load, read, loaded, store, written), SYMBOLS, TEXT, 4)
           == packet_entry.observe(records, SYMBOLS, TEXT, 4), "scalar accesses agree with their encoded operands")
    untagged = f"I {pc:016X} {dialect.encode('ld', [5, 8, 6], pc):08X}"
    signed = f"I {pc:016X} {dialect.encode('lb', [5, 16, 11], pc):08X}"
    unsigned = f"I {pc:016X} {dialect.encode('lbu', [5, 16, 11], pc):08X}"
    discarded = f"I {pc:016X} {dialect.encode('lb', [0, 16, 11], pc):08X}"
    high_byte = f"R {OUT + 16:X} 1 0 84"
    sign_extended = "X 5 0 FFFFFFFFFFFFFF84"
    zero_extended = "X 5 0 0000000000000084"
    low_byte = f"W {OUT + 16:X} 1 0 84"
    store_byte = f"I {pc:016X} {dialect.encode('sb', [5, 16, 11], pc):08X}"
    ensure(packet_entry.observe(with_effects(signed, high_byte, sign_extended, store_byte, low_byte,
                                            unsigned, high_byte, zero_extended, discarded, high_byte), SYMBOLS, TEXT, 4)
           == packet_entry.observe(records, SYMBOLS, TEXT, 4),
           "narrow loads extend the read value and stores keep the low bits, including when a load discards its result")
    for effects, detail in (
        ((load, f"R {PKT:X} 8 0 {128:016X}", loaded), "scalar access disagrees with encoded address +8(c13)"),
        ((load, f"R {PKT + 8:X} 4 0 {128:08X}", loaded), "scalar load must record one 8-byte read"),
        ((load, loaded), "scalar load must record one 8-byte read"),
        ((load, read), "scalar load must record one 8-byte read"),
        ((untagged, read, loaded), "scalar access requires a tagged base register c6"),
        ((load, read, f"X 6 0 {128:016X}"), "scalar load disagrees with destination register x5"),
        ((load, read, f"X 5 1 {128:016X}"), "scalar load disagrees with destination register x5"),
        ((signed, high_byte, zero_extended), "scalar load disagrees with destination register x5"),
        ((unsigned, high_byte, sign_extended), "scalar load disagrees with destination register x5"),
        ((discarded, high_byte, f"X 0 0 {128:016X}"), "scalar load must record one 1-byte read"),
        ((store, f"W {OUT + packet_entry.RESULT_BYTES - 2:X} 1 0 00"),
         "scalar access disagrees with encoded address -1(c7)"),
        ((store, f"R {OUT + packet_entry.RESULT_BYTES - 1:X} 1 0 00"), "scalar store must record one 1-byte write"),
        ((store, f"W {OUT + packet_entry.RESULT_BYTES - 1:X} 1 0 01", store, written),
         "scalar store disagrees with source register x0"),
    ):
        with raises(ValueError, msg=f"call passed with {detail}") as failure:
            packet_entry.observe(with_effects(*effects), SYMBOLS, TEXT, 4)
        ensure(detail in str(failure.exception), str(failure.exception))


def _callee_frame_spills() -> None:
    records = _trace()
    entry = records.index(f"I {ENTRY:016X} 00000000")
    slot = CALLER_SP - 16
    bits = 0xC800_0000_0000_0000 | FRAME_SP
    store = f"I {ENTRY + 12:016X} {dialect.encode('sc', [2, 16, 2], ENTRY + 12):08X}"
    load = f"I {ENTRY + 16:016X} {dialect.encode('lc', [5, 16, 2], ENTRY + 16):08X}"
    wrong_base = f"I {ENTRY + 16:016X} {dialect.encode('lc', [5, 16, 6], ENTRY + 16):08X}"
    wrong_offset = f"I {ENTRY + 16:016X} {dialect.encode('lc', [5, 24, 2], ENTRY + 16):08X}"
    store_byte = f"I {ENTRY + 20:016X} {dialect.encode('sb', [2, 16, 2], ENTRY + 20):08X}"
    store_word = f"I {ENTRY + 20:016X} {dialect.encode('sd', [2, 16, 2], ENTRY + 20):08X}"
    spill = f"W {slot:X} 8 1 {bits:016X}"
    reload = f"R {slot:X} 8 1 {bits:016X}"
    cleared_reload = f"R {slot:X} 8 0 {bits:016X}"
    tagged_register = f"X 5 1 {bits:016X}"
    untagged_register = f"X 5 0 {bits:016X}"
    same_byte_store = f"W {slot:X} 1 0 {bits & 0xFF:02X}"
    for effects in ((store, spill, load, reload, tagged_register),
                    (store, spill, store_byte, same_byte_store, load, cleared_reload, untagged_register)):
        ensure(packet_entry.observe([*records[:-4], *effects, *records[-4:]], SYMBOLS, TEXT, 4)
               == packet_entry.observe(records, SYMBOLS, TEXT, 4), "a spill must recover its last bytes and tag")

    for effects, detail in (
        ((load, reload, tagged_register), "read of uninitialized callee frame bytes"),
        ((store, spill, load, f"R {slot:X} 8 1 {bits ^ 1:016X}", f"X 5 1 {bits ^ 1:016X}"),
         "contradicts recorded bytes"),
        ((store, spill, load, cleared_reload, untagged_register),
         "callee frame reload tag disagrees with the last store"),
        ((store, spill, store_byte, same_byte_store, load, reload, tagged_register),
         "callee frame reload tag disagrees with the last store"),
        ((store_word, spill), "tagged callee frame write has no capability spill"),
        ((store, f"W {slot:X} 8 1 {bits ^ 1:016X}"), "capability store disagrees with source register c2"),
        ((store, f"W {slot:X} 8 0 {bits:016X}"), "capability store disagrees with source register c2"),
        ((store, f"W {slot + 8:X} 8 1 {bits:016X}"), "capability access disagrees with encoded address +16(c2)"),
        ((store,), "capability store from c2 must record one eight-byte write"),
        ((store, spill, wrong_offset, reload, tagged_register),
         "capability access disagrees with encoded address +24(c2)"),
        ((store, spill, wrong_base, reload, tagged_register), "capability access requires a tagged base register c6"),
        ((store, spill, load, reload), "capability load into c5 must record"),
        ((store, spill, load, reload, f"X 6 1 {bits:016X}"), "capability load into c5 must record"),
        ((store, spill, load, reload, untagged_register), "capability load disagrees with destination register c5"),
        ((store, spill, load, reload, f"X 5 1 {bits ^ 1:016X}"),
         "capability load disagrees with destination register c5"),
    ):
        with raises(ValueError, msg=f"call passed with {detail}") as failure:
            packet_entry.observe([*records[:entry], store, spill, *records[entry:-4], *effects, *records[-4:]],
                                 SYMBOLS, TEXT, 4)
        ensure(detail in str(failure.exception), str(failure.exception))


def _frame_lifetime() -> None:
    records = _trace()
    inner_sp = FRAME_SP - 16
    allocate = _adjust_stack(FRAME_SP, inner_sp)
    release = _adjust_stack(inner_sp, FRAME_SP)
    pc = ENTRY + 12
    bits = 0xC800_0000_0000_0000 | inner_sp
    store = [f"I {pc:016X} {dialect.encode('sc', [2, 0, 2], pc):08X}", f"W {inner_sp:X} 8 1 {bits:016X}"]
    load = [f"I {pc:016X} {dialect.encode('lc', [5, 0, 2], pc):08X}", f"R {inner_sp:X} 8 1 {bits:016X}",
            f"X 5 1 {bits:016X}"]
    nested = [*allocate, *store, *release, *allocate]
    fresh = [*records[:-4], *nested, *store, *load, *release, *records[-4:]]
    ensure(packet_entry.observe(fresh, SYMBOLS, TEXT, 4) == packet_entry.observe(records, SYMBOLS, TEXT, 4),
           "reused frame storage can be initialized by its new allocation")

    for effects, detail in (
        ([f"W {inner_sp:X} 1 0 00"], "callee frame access below the current stack cursor"),
        ([f"R {inner_sp:X} 1 0 00"], "callee frame access below the current stack cursor"),
        ([*nested, *load, *release], "read of uninitialized callee frame bytes"),
        (_adjust_stack(FRAME_SP, CALLER_SP + 16), "callee stack cursor leaves the call frame"),
    ):
        with raises(ValueError, msg=f"call passed with {detail}") as failure:
            packet_entry.observe([*records[:-4], *effects, *records[-4:]], SYMBOLS, TEXT, 4)
        ensure(detail in str(failure.exception), str(failure.exception))


def _return_sentry() -> None:
    records = _trace()
    lost_tag = f"X 1 0 {LINK_BITS:016X}"
    changed_bits = f"X 1 1 {LINK_BITS ^ (1 << 56):016X}"
    restored = f"X 1 1 {LINK_BITS:016X}"
    other_register = dialect.encode("cjalr", [0, 5, 0], ENTRY + 8)
    other_jump = f"I {ENTRY + 8:016X} {other_register:08X}"

    ensure(packet_entry.observe([*records[:-2], lost_tag, restored, *records[-2:]], SYMBOLS, TEXT, 4)
           == packet_entry.observe(records, SYMBOLS, TEXT, 4), "the original sentry can be restored before return")
    for trace, detail in (
        ([*records[:-2], lost_tag, *records[-2:]], "return sentry was not restored"),
        ([*records[:-2], changed_bits, *records[-2:]], "return sentry was not restored"),
        ([*records[:-2], changed_bits, records[-2], restored, records[-1]], "return sentry was not restored"),
        ([*records[:-2], other_jump, records[-1]], "caller resumed without the ABI return instruction"),
    ):
        with raises(ValueError, msg=f"call passed with {detail}") as failure:
            packet_entry.observe(trace, SYMBOLS, TEXT, 4)
        ensure(detail in str(failure.exception), str(failure.exception))


def cases() -> list[Case]:
    return [Case("validator-return-proves-neither-htif-success-nor-a-caller-assertion", _boundary),
            Case("observed-framing-reads-precede-backing-access", _ordered_framing),
            Case("validator-entry-objects-are-aligned-tagged-disjoint-and-initialized", _entry_objects),
            Case("validator-never-writes-the-shared-packet-descriptor", _shared_descriptor),
            Case("validator-preserves-the-caller-frame-and-stack-capability", _caller_frame),
            Case("validator-keeps-scalar-arguments-untagged-and-initializes-results-before-reading",
                 _scalar_argument_access),
            Case("validator-binds-scalar-accesses-to-instruction-widths-and-addresses", _scalar_instruction_access),
            Case("validator-initializes-callee-frame-and-reloads-spill-bytes-and-tags", _callee_frame_spills),
            Case("validator-confines-accesses-and-initialization-to-live-stack-frames", _frame_lifetime),
            Case("validator-resumes-the-caller-through-the-original-sentry", _return_sentry)]
