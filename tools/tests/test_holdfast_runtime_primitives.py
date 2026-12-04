# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25aw represented scalar, UTF-8, TextBuilder<cap>, IFormat, and WordCount laws."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, runtime_primitives, solver_ledger

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _host_catalog_and_preamble_check() -> None:
    for spec in runtime_primitives.INT_WIDTHS:
        ensure(f"type:{spec.name}" in runtime_primitives.PRIMITIVE_REPRESENTATIONS, f"missing width {spec.name}")
        for op in (
            "CheckedAdd",
            "CheckedSub",
            "CheckedMul",
            "CheckedNeg",
            "CheckedDiv",
            "CheckedRem",
            "CheckedShiftLeft",
            "CheckedShiftRight",
            "WrappingAdd",
            "WrappingSub",
            "WrappingMul",
            "WrappingNeg",
            "WrappingShiftLeft",
            "SaturatingAdd",
            "SaturatingSub",
            "SaturatingMul",
            "SaturatingNeg",
        ):
            key = f"{spec.name}.{op}"
            ensure(key in runtime_primitives.PRIMITIVE_REPRESENTATIONS, f"missing representation law for {key}")
    for key in (
        "type:bool",
        "type:char",
        "type:Unit",
        "type:byte",
        "char.TryFrom(u32)",
        "utf8.Valid",
        "TextBuilder.Empty",
        "TextBuilder.Write",
        "IFormat<u8>",
        "IFormat<i32>",
        "IFormat<usize>",
        "IFormat<bool>",
    ):
        ensure(key in runtime_primitives.PRIMITIVE_REPRESENTATIONS, f"missing representation law for {key}")
    ensure("#include" not in runtime_primitives.RUNTIME_PRIMITIVES_C_PREAMBLE, "C preamble must stay freestanding")
    rocq_text = runtime_primitives.RUNTIME_PRIMITIVES_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    ensure(not solver_ledger.ledger(rocq_text), "runtime_primitives.v must declare zero axioms")


def _rocq_runtime_primitives_proofs() -> None:
    rocq_source = runtime_primitives.RUNTIME_PRIMITIVES_V.read_bytes()
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("runtime_primitives.v", rocq_source)],
        audit_imports=("runtime_primitives",),
        theorem_refs=[f"RuntimePrimitives.{name}" for name in runtime_primitives.RUNTIME_PRIMITIVE_THEOREMS],
        module_name="RuntimePrimitives",
        audit_filename="AuditRuntimePrimitives.v",
        prefix="holdfast-runtime-primitives-test-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _qualify_primitives_and_faults() -> None:
    report = runtime_primitives.qualify_primitives(ROOT, verify_rocq=True)
    ensure(report["accepted"] is True, f"primitives qualification failed: {report}")
    ensure(report["rocq_verified"] is True, "expected rocq_verified=True")
    ensure(report["axioms"] == [], f"unexpected axioms: {report['axioms']}")
    ensure(report["word_count_verified"] is True, "WordCount verification failed")
    fault_controls = report["fault_controls"]
    ensure(
        isinstance(fault_controls, dict)
        and set(fault_controls) == {
            "min_div_minus_one", "shift_bound_guard", "tb_no_rollback", "tb_skip_utf8_validation", "format_wrong_digit",
        },
        f"missing fault controls: {fault_controls!r}",
    )


def cases() -> list[Case]:
    return [
        Case("primitive representation catalog, freestanding preamble, and Rocq profile", _host_catalog_and_preamble_check),
        Case("Rocq RuntimePrimitives proofs under minimal CIC and rocqchk", _rocq_runtime_primitives_proofs, lane="toolchain"),
        Case("Q25aw C11 boundary oracle, WordCount, and fault-injection controls", _qualify_primitives_and_faults, lane="toolchain"),
    ]
