# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25ay represented sequence, Slots<T, capacity>, bounded iteration, and relocation laws."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, runtime_ownership, solver_ledger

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
        Case("Q25ay Slots capacity-invariance structural check and mismatch refusal", _capacity_invariance_and_negative_control, lane="toolchain"),
        Case("Q25ay Slots relocation pair, capacity gate, C11 oracle, and fault controls", _qualify_ownership_and_faults, lane="toolchain"),
    ]
