# SPDX-License-Identifier: Apache-2.0
"""Independent byte-level controls for the protected validator history."""

import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packet_protected import (
    BASE,
    CALL,
    DESTINATION,
    FRAME,
    PACKET,
    RAW,
    RESULT,
    RESUME,
    SYMBOLS,
    _retired,
    _trace,
)
from toolchain import compiler_diff as cd
from toolchain import (
    dialect,
    packet_entry,
    packet_entry_audit,
    packet_history,
    packet_protected,
    rocq_cache,
)

_TOP = FRAME + packet_protected.FRAME
_LABELS = {**SYMBOLS, "__holdfast_stack": (".data", _TOP - cd.STACK_BYTES),
           "__holdfast_stack_top": (".data", _TOP)}


def _stores(address: int, data: bytes) -> list[str]:
    rows = []
    for at, byte in enumerate(data, address):
        rows.extend((_retired(BASE, dialect.encode("addi", [5, 0, byte], BASE)), f"X 5 0 {byte:016X}",
                     _retired(BASE, dialect.encode("sb", [5, at - FRAME, 2], BASE)), f"W {at:X} 1 0 {byte:02X}"))
    return rows


def _reads(address: int, data: bytes) -> list[str]:
    rows = []
    for at, byte in enumerate(data, address):
        rows.extend((_retired(BASE, dialect.encode("lbu", [5, at - FRAME, 2], BASE)),
                     f"R {at:X} 1 0 {byte:02X}", f"X 5 0 {byte:016X}"))
    return rows


def _history(case: str) -> list[str]:
    scenario = packet_protected.SCENARIOS["short" if case == "truncated" else case]
    before, pkt = bytes.fromhex(scenario.before), bytes.fromhex(scenario.packet)
    offset = scenario.packet_offset
    dst_fields = packet_entry.SPAN_LAYOUT.pack(64, 64, len(before), 1, 1, 1)
    pkt_fields = packet_entry.SPAN_LAYOUT.pack(offset, offset, len(pkt), 1, 1, 1)
    records = _trace(case)
    call = records.index(_retired(CALL, dialect.encode("cjalr", [1, 14, 0], CALL)))
    rows = [*records[:7], *_stores(FRAME + 64, before), *_stores(FRAME + offset, pkt),
            *_stores(DESTINATION, dst_fields), *_stores(PACKET, pkt_fields)]
    if case == "truncated":
        return rows + records[call:]
    rows.extend(records[call:records.index(_retired(RAW)) + 1])
    if scenario.error != 1:
        rows.extend(_reads(DESTINATION + 8, dst_fields[8:24]))
        rows.extend(_reads(PACKET + 8, pkt_fields[8:24]))
        rows.extend(_stores(FRAME + 64, bytes(8)))
        rows.extend(_reads(FRAME + offset, pkt[:scenario.read_bytes]))
    if scenario.error == 0:
        rows.extend(_stores(FRAME + 64, pkt[:4 + scenario.copied]))
        rows.extend(_stores(RESULT, scenario.result_bytes()[:-4] + b"\x01\0\0\0"))
        rows.extend(_stores(RESULT + 48, bytes(4)))
    else:
        rows.extend(_stores(RESULT, scenario.result_bytes()))
    return [*rows, _retired(RAW + 4, packet_entry.RETURN_WORD), _retired(RESUME)]


def _all_exits() -> None:
    traces = {}
    outcomes = set()
    for case in packet_protected.ALL_CASES:
        trace = traces[case] = packet_history.Trace()
        report = packet_protected.observe(case, _history(case), _LABELS, history=trace)
        outcomes.add(report["outcome"])
        ensure(trace.arguments[:6] == [1, 0, FRAME, FRAME, 136, 6], "wrong guard input order")
        if case == "truncated":
            ensure(len(trace.arguments) == 23 and trace.arguments[-1] == 32 and not trace.return_stores,
                   "truncated descriptor must refuse before the permission read")
            continue
        ensure(trace.arguments[-6:] == [1, 0, PACKET, PACKET, 40, 2], "packet bound and load permission")
        if report["outcome"] == "Accepted":
            ensure([v for a, v in trace.return_stores if a == RESULT + 48] == [1, 0], "cleared write bit lost")
    ensure(outcomes == {*packet_protected.OUTCOMES, "descriptor-refused"}, "incomplete exit coverage")
    ensure([v for a, v in traces["overlap"].caller if a == FRAME + 68] == [86, 86], "overlap stores merged")
    ensure([v for a, v in traces["full"].return_stores if a == FRAME + 64] == [0, 86], "scrub store lost")
    generated, refs = packet_history.render(traces)
    ensure(len(refs) == 42 and all(f"Theorem {ref} :".encode() in generated for ref in refs), "audit inventory")
    ensure("result_alias_exposed" in refs, "missing transient permission control")
    review, expected = packet_history._review(traces)
    ensure(len(expected) == 41 and expected[:4] == [
        "PacketHistoryReview.reviewed_history", "PacketPublicationReview.reviewed_isolation",
        "PacketContextReview.reviewed_callbacks", "PacketContextReview.reviewed_reentry",
    ], "review inventory")
    for case in packet_protected.ALL_CASES:
        name = case.replace("-", "_")
        ensure(f"ReviewedPacket.reviewed_{name}" in expected and
               f":= ObservedPacket.observed_{name}.".encode() in review, f"missing reviewed binding for {name}")
        if case != "truncated":
            ensure(f"ReviewedPacket.reviewed_isolation_{name}" in expected and
                   f":= ObservedPacket.isolated_{name}.".encode() in review, f"missing isolation for {name}")
            ensure(f"ReviewedPacket.reviewed_callbacks_{name}" in expected and
                   f":= ObservedPacket.callbacks_{name}.".encode() in review, f"missing callbacks for {name}")
            ensure(f"ReviewedPacket.reviewed_footprint_{name}" in expected and
                   f":= ObservedPacket.footprint_{name}.".encode() in review, f"missing footprint for {name}")
    ensure(b"args_full" not in review and b"input_full" not in review and b"events_full" not in review,
           "expected subject must be reconstructed independently of the proof's local definitions")
    ensure(packet_history._stores([(1, None), (1, 9)]) == "[(1, Some 9);\n   (1, None)]", "store chronology")
    traces["full"].events.append(("unknown", 0, 0))
    with raises(ValueError, msg="unknown access interpreted as a store"):
        packet_history.render(traces)
    traces["full"].events.pop()
    traces["full"].arguments.pop()
    with raises(ValueError, msg="missing capability projection"):
        packet_history.render(traces)
    del traces["full"]
    with raises(ValueError, msg="missing success case"):
        packet_history.render(traces)
    with raises(ValueError, msg="silently reduced review inventory"):
        packet_history._review(traces)


def _corruption() -> None:
    original = _history("full")
    start = original.index(_retired(RAW)) + 1
    first_byte = original.index(f"W {FRAME + 64:X} 1 0 00", start)
    before_return = len(original) - 2
    for index, extra, message in (
        (start, _reads(FRAME + 128, b"\x56"), "precedes framing"),
        (start, _reads(RESULT, b"\x01"), "uninitialized result"),
        (start, _stores(PACKET, b"\x80"), "shared packet descriptor"),
        (start, _stores(DESTINATION, b"\x40"), "wrote an input descriptor"),
        (start, [f"W {RESULT:X} 1 0 01"], "no corresponding transfer"),
        (before_return, _stores(RESULT + 48, b"\x01"), "changed view"),
        (before_return, _stores(FRAME + 64, b"\0"), "changed post-state"),
    ):
        with raises(ValueError, msg="accepted invalid protected access") as failure:
            packet_protected.observe("full", [*original[:index], *extra, *original[index:]],
                                     _LABELS, history=packet_history.Trace())
        ensure(message in str(failure.exception), str(failure.exception))
    original[first_byte] = f"W {FRAME + 64:X} 1 0 FF"
    with raises(ValueError, msg="changed intermediate store") as failure:
        packet_protected.observe("full", original, _LABELS, history=packet_history.Trace())
    ensure("source register" in str(failure.exception), "must compare an overwritten store to its source")


def _linked_history() -> None:
    component = packet_entry_audit.raw_stub_assembly(export_raw_entry=True)
    stream, linked, labels, audit = packet_protected._history_image("full", component)
    ensure(audit["localized_exports"] == [packet_protected.RAW], "unexpected localized entry")
    ensure(audit["entry_binding"] == packet_entry_audit.audit_raw_entry_exclusion(linked), "stale binding")
    profile = packet_entry_audit.SCALAR_COMPILER_ROWS
    ensure(audit["scalar_words"] == packet_entry_audit.check_scalar_profile(linked, allowed_rows=profile),
           "partial scalar check")
    exposed, _ = packet_entry_audit.assemble_protected_bytes(f".globl {packet_protected.RAW}\n" + stream, "exposed")
    with raises(ValueError, msg="exported raw entry") as failure:
        packet_entry_audit.audit_raw_entry_exclusion(exposed)
    ensure("raw_entry_exported" in str(failure.exception), str(failure.exception))
    changed, pc = packet_entry_audit.patch_cold_branch_word(linked, labels)
    with raises(ValueError, msg="out-of-profile untaken instruction") as failure:
        packet_entry_audit.check_scalar_profile(changed, allowed_rows=profile)
    ensure(f"{pc:#x}" in str(failure.exception), "missing cold branch location")


def _traces() -> dict[str, packet_history.Trace]:
    traces = {name: packet_history.Trace() for name in packet_protected.ALL_CASES}
    for name, trace in traces.items():
        packet_protected.observe(name, _history(name), _LABELS, history=trace)
    return traces


def _kernel() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-test-packet-history-") as work:
        traces = _traces()
        proof = packet_history.replay(TOOLS.parent, Path(work), traces)
        ensure(proof["rocq_verified"] is True and proof["axioms"] == [], "history proof introduced assumptions")
        ensure(isinstance(proof["theorems"], list) and len(proof["theorems"]) == 126
               and "PacketFootprint.frame_reads" in proof["theorems"], "incomplete theorem audit")
        ensure((Path(work) / "ReviewedPacket.v").read_bytes() == packet_history._review(traces)[0],
               "missing or changed retained statement check")


def _statement_refusals() -> None:
    traces = _traces()
    generated, exports = packet_history.render(traces)
    review, _ = packet_history._review(traces)
    units = packet_history._proof_units(TOOLS.parent, generated, review)
    sources = dict(units)
    history = sources["packet_history.v"]
    weakened = history.replace(b"H.authority args dst pkt result", b"True").replace(
        b"rights) authority).", b"rights) I).")
    ensure(weakened != history, "authority control no longer changes the producer")
    with tempfile.TemporaryDirectory(prefix="holdfast-test-packet-review-") as work:
        directory = Path(work)
        rocq_cache.materialize_units(directory, units[:list(sources).index("packet_history.v")])

        def compile_producer(name: str, content: bytes) -> None:
            result = rocq_cache.compile_cached_unit(directory, name, content)
            ensure(result.returncode == 0, f"control must typecheck before review: {result.stderr}")

        def refuse(name: str, symbol: str) -> None:
            result = rocq_cache.compile_cached_unit(directory, name, sources[name])
            ensure(result.returncode != 0 and symbol in result.stderr,
                   f"expected rejection of {symbol} by {name}: {result.stderr}")

        compile_producer("packet_history.v", weakened)
        refuse("packet_history_review.v", "observed_sound")
        compile_producer("packet_history.v", history)
        compile_producer("packet_history_review.v", sources["packet_history_review.v"])
        compile_producer("packet_publication.v", sources["packet_publication.v"])
        compile_producer("packet_publication_review.v", sources["packet_publication_review.v"])
        compile_producer("packet_context.v", sources["packet_context.v"])
        compile_producer("packet_context_roots.v", sources["packet_context_roots.v"])
        compile_producer("packet_reentry.v", sources["packet_reentry.v"])
        compile_producer("packet_context_review.v", sources["packet_context_review.v"])
        switcher = sources["packet_switcher.v"]
        no_spills = switcher.replace(b"Theorem indistinguishable stack s t",
                                     b"Theorem indistinguishable stack s t (empty : tags s = [] /\\ tags t = [])")
        ensure(no_spills != switcher, "weakened statement must require empty tag stores")
        compile_producer("packet_switcher.v", no_spills)
        refuse("packet_switcher_review.v", "indistinguishable")
        compile_producer("packet_switcher.v", switcher)
        compile_producer("packet_switcher_review.v", sources["packet_switcher_review.v"])
        compile_producer("packet_footprint.v", sources["packet_footprint.v"])
        # Replay the histories once. Each control then changes a single exported proof.
        compile_producer("HistoryProofs.v", generated)

        def publish(symbol: str = "", replacement: str = "") -> None:
            declarations = ["From Stdlib Require Import NArith.NArith.", "Require HistoryProofs."]
            declarations.extend(f"Definition {name} := HistoryProofs.{name}." for name in exports if name != symbol)
            compile_producer("ObservedPacket.v", ("\n".join([*declarations, replacement, ""])).encode())

        publish()
        compile_producer("ReviewedPacket.v", review)
        for symbol, replacement in (
            ("observed_full", ""),
            ("observed_full", "Definition observed_full : True := I."),
            ("observed_full", "Definition observed_full := observed_empty."),
            ("observed_truncated", "Definition observed_truncated := HistoryProofs.observed_truncated 0%N."),
            ("isolated_full", "Definition isolated_full := isolated_empty."),
            ("callbacks_full", "Definition callbacks_full := callbacks_checksum."),
            ("footprint_full", "Definition footprint_full := footprint_empty."),
        ):
            publish(symbol, replacement)
            refuse("ReviewedPacket.v", symbol)


def cases() -> list[Case]:
    return [
        Case("protected validator projects all guard inputs and ordered writes", _all_exits),
        Case("protected validator rejects changed memory events before proof replay", _corruption),
        Case("protected history localizes the raw entry and checks untaken code", _linked_history),
        Case("Rocq reconstructs the protected histories and refuses altered events", _kernel, lane="toolchain"),
        Case("independent packet statements refuse weaker and substituted proofs", _statement_refusals, lane="toolchain"),
    ]
