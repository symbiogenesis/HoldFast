# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25ay represented sequence, Slots<T, capacity>, bounded iteration, and relocation laws."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, runtime_ownership, solver_ledger, sync_lowering

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _host_catalog_and_preamble_check() -> None:
    for key in (
        "type:Slots",
        "Slots.AllocVacant",
        "Slots.Read",
        "Slots.Push",
        "Slots.Disjoint",
        "Slots.CopyRepresentation",
        "Slots.TransferType",
        "IBoundedIterable.Step",
        "open.lifts",
    ):
        ensure(key in runtime_ownership.OWNERSHIP_REPRESENTATIONS, f"missing ownership representation law for {key}")
    ensure("#include" not in runtime_ownership.RUNTIME_OWNERSHIP_C_PREAMBLE, "ownership C preamble must stay freestanding")
    rocq_text = runtime_ownership.RUNTIME_OWNERSHIP_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    ensure(not solver_ledger.ledger(rocq_text), "runtime_ownership.v must declare zero axioms")


def _rocq_runtime_ownership_proofs() -> None:
    rocq_source = runtime_ownership.RUNTIME_OWNERSHIP_V.read_bytes()
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("runtime_ownership.v", rocq_source)],
        audit_imports=("runtime_ownership",),
        theorem_refs=[f"RuntimeOwnership.{name}" for name in runtime_ownership.RUNTIME_OWNERSHIP_THEOREMS],
        module_name="RuntimeOwnership",
        audit_filename="AuditRuntimeOwnership.v",
        prefix="holdfast-runtime-ownership-test-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _capacity_invariance_and_negative_control() -> None:
    small_src = runtime_ownership._capacity_fixture("4usize")
    large_src = runtime_ownership._capacity_fixture("1_000_000_000usize")
    with parser.cached_build(ROOT) as compiled:
        small_parsed = parser.parse_source(compiled, small_src, surface=True)
        large_parsed = parser.parse_source(compiled, large_src, surface=True)
    _, small_state = elaborate._checked_elaboration(small_src, small_parsed)
    _, large_state = elaborate._checked_elaboration(large_src, large_parsed)
    runtime_ownership.check_capacity_structure(small_state, large_state)

    mismatched = [decl.replace("ensures_0", "ensures_1") for decl in large_state.output]
    ensure(mismatched != large_state.output, "capacity fixture should include ensures_0")
    large_state.output = mismatched
    with raises(ValueError, msg="capacity check must reject structural proof mismatch") as raised:
        runtime_ownership.check_capacity_structure(small_state, large_state)
    ensure("proof structure" in str(raised.exception), f"unexpected mismatch message: {raised.exception}")


def _slot_receipt_symbols() -> None:
    source = b"""module SlotSpecializations;
public record Pair(byte A, byte B);
public byte ByteClient() {
    var src = Slots.AllocVacant<byte, 4>(0usize);
    var dst = Slots.AllocVacant<byte, 4>(4usize);
    src.Push(71u8);
    CopyRepresentation(src, ref dst, 1usize);
    TransferType<byte>(ref src, ref dst, 1usize);
    return dst.Read(0usize);
}
public Pair First(in Slots<Pair, 4> pairs)
    requires pairs.CanRead && 0usize < pairs.LiveCount
{
    return pairs[0usize];
}
"""
    with parser.cached_build(ROOT) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)
    unit = sync_lowering.lower_module(source, tree)
    rows = unit.receipt["operation_receipts"]
    if not isinstance(rows, list):
        raise TypeError("missing operation receipts")
    expected = (
        ("Slots.AllocVacant", "u8_init_out"),
        ("Slots.AllocVacant", "u8_init_out"),
        ("Slots.Push", "u8_push"),
        ("Slots.CopyRepresentation", "u8_copy_representation"),
        ("Slots.TransferType", "u8_transfer_type"),
        ("Slots.Read", "u8_read"),
        ("Slots.Read", "Pair_read_out"),
    )
    actual = [row for row in rows if row["holdfast_op"].startswith("Slots.")]
    lines = unit.c_source.splitlines()
    for (op, suffix), row in zip(expected, actual, strict=True):
        symbol = f"holdfast_slots_{suffix}"
        statement = "\n".join(lines[row["c_start_line"] - 1:row["c_end_line"]])
        ensure(row["holdfast_op"] == op and row["c_symbol"] == symbol and symbol + "(" in statement
               and row["rocq_theorem"] == runtime_ownership.OWNERSHIP_REPRESENTATIONS[op].rocq_theorem,
               f"incorrect slot receipt for {statement}: {row}")


def _lowered_extent_decisions() -> None:
    source = b"""module ExtentDecisions;
public bool Words(in Slots<u32, 2> a, in Slots<u32, 4> b) { return Slots.Disjoint(a, b); }
public bool Bytes(in Slots<byte, 2> a, in Slots<byte, 4> b) { return Slots.Disjoint(a, b); }
public bool Empty(in Slots<byte, 0> a, in Slots<byte, 4> b) { return Slots.Disjoint(a, b); }
public bool Spans(in Span<byte> a, in Span<byte> b) { return a.Disjoint(b); }
"""
    with parser.cached_build(ROOT) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, tree)
    lowered = sync_lowering.lower_module(source, tree, checked=checked)
    receipts = lowered.receipt["operation_receipts"]
    if not isinstance(receipts, list):
        raise TypeError("missing operation receipts")
    expected_symbols = {
        "Words": "holdfast_slots_u32_disjoint",
        "Bytes": "holdfast_slots_u8_disjoint",
        "Empty": "holdfast_slots_u8_disjoint",
    }
    observed = {
        row["declaration"]: row["c_symbol"] for row in receipts
        if row["rocq_theorem"] == "RuntimeOwnership.slots_disjoint_test_exact"
    }
    ensure(observed == expected_symbols, f"unexpected slot disjointness receipts: {observed}")
    # Exercise only the descriptor predicate, including a last slot at usize.Max.
    bases = (0, 1, 2, 3, 4, 2**64 - 5, 2**64 - 4, 2**64 - 3, 2**64 - 2, 2**64 - 1)
    driver = """
#include <stdio.h>
int main(void) {
    const unsigned long bases[] = {BASES};
    for (unsigned int i = 0; i < sizeof(bases) / sizeof(*bases); ++i) {
        for (unsigned int j = 0; j < sizeof(bases) / sizeof(*bases); ++j) {
            unsigned long a = bases[i], b = bases[j];
            struct holdfast_slots_u32 w1 = holdfast_slots_u32_init(a, 2, 0, 0);
            struct holdfast_slots_u32 w2 = holdfast_slots_u32_init(b, 4, 0, 0);
            struct holdfast_slots_u8 b1 = holdfast_slots_u8_init(a, 2, 0, 0);
            struct holdfast_slots_u8 b2 = holdfast_slots_u8_init(b, 4, 0, 0);
            struct holdfast_slots_u8 empty = holdfast_slots_u8_init(a, 0, 0, 0);
            struct holdfast_span_byte s1 = {a, a, 2, 1, 1, 0}, s2 = {b, b, 4, 1, 1, 0};
            int span = Spans(0, &s1, &s2);
            s1.length = 0;
            printf("%d %d %d %d %d %d\\n", Words(&w1, &w2), Bytes(&b1, &b2), Empty(&empty, &b2),
                   span, Spans(0, &s1, &s2), Spans(0, &s2, &s1));
        }
    }
    return 0;
}
""".replace("BASES", ", ".join(f"{base}UL" for base in bases))
    expected = []
    for a in bases:
        for b in bases:
            disjoint = int(set(range(a, a + 2)).isdisjoint(range(b, b + 4)))
            expected.append(f"{disjoint} {disjoint} 1 {disjoint} 1 1")
    result = sync_lowering.verify_lowered_c(lowered, driver)
    ensure(result["stdout"] == "\n".join(expected) + "\n", "lowered disjointness differs from slot membership")


def _qualify_ownership_and_faults() -> None:
    report = runtime_ownership.qualify_ownership(ROOT, verify_rocq=True)
    ensure(report["accepted"] is True, f"ownership qualification failed: {report}")
    ensure(report["rocq_verified"] is True, "expected rocq_verified=True")
    ensure(report["axioms"] == [], f"unexpected axioms: {report['axioms']}")
    gate = report["capacity_invariance_gate"]
    ensure(isinstance(gate, dict) and gate.get("rocq_verified") is True, f"capacity gate failed: {gate!r}")
    fault_controls = report["fault_controls"]
    ensure(
        isinstance(fault_controls, dict)
        and set(fault_controls) == {"transfer_without_copy", "oob_slot_write", "unvacated_source"},
        f"missing ownership fault controls: {fault_controls!r}",
    )


def cases() -> list[Case]:
    return [
        Case("ownership representation catalog, freestanding preamble, and Rocq profile", _host_catalog_and_preamble_check),
        Case("Rocq RuntimeOwnership proofs under minimal CIC and rocqchk", _rocq_runtime_ownership_proofs, lane="toolchain"),
        Case("lowered slot and span disjointness across empty, touching and top extents", _lowered_extent_decisions, lane="toolchain"),
        Case("slot operation receipts name the emitted scalar and record specializations", _slot_receipt_symbols, lane="toolchain"),
        Case("Q25ay Slots capacity-invariance structural check and mismatch refusal", _capacity_invariance_and_negative_control, lane="toolchain"),
        Case("Q25ay Slots relocation pair, capacity gate, C11 oracle, and fault controls", _qualify_ownership_and_faults, lane="toolchain"),
    ]
