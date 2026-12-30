# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25aw represented scalar, UTF-8, TextBuilder<cap>, IFormat, and WordCount laws."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, runtime_primitives, solver_ledger, utf8_scan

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


def _utf8_tables() -> None:
    scan = utf8_scan.tables()
    words, joins = scan.representatives, scan.joins
    ensure(len(words) == len(joins) == 56 and len(set(scan.byte_ids)) == 12, "UTF-8 summary closure")

    def summarize(data: bytes, state: int = 0) -> int:
        if not data:
            return state
        return summarize(data[1:], joins[state][scan.byte_ids[data[0]]])

    for i, word in enumerate(words):
        ensure(summarize(word) == i and joins[0][i] == joins[i][0] == i, "invalid representative or identity")
        for byte in range(256):
            data = word + bytes((byte,))
            ensure(scan.final[summarize(data)] == runtime_primitives._oracle_utf8_valid(data), "strict decoder mismatch")
        for j, suffix in enumerate(words):
            pair = joins[i][j]
            ensure(pair == summarize(word + suffix), "summary composition reversed")
            ensure(scan.final[pair] == runtime_primitives._oracle_utf8_valid(word + suffix), "joined decoder mismatch")
            for k in range(len(words)):
                if joins[pair][k] != joins[i][joins[j][k]]:
                    raise AssertionError(f"non-associative summary IDs {i}, {j}, {k}")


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
    scan = report["utf8_scan"]
    ensure(isinstance(scan, dict) and scan["summaries"] == 56 and scan["table_bytes"] == 3448,
           f"unexpected UTF-8 table footprint: {scan}")
    fault_controls = report["fault_controls"]
    ensure(
        isinstance(fault_controls, dict)
        and set(fault_controls) == {
            "min_div_minus_one", "shift_bound_guard", "tb_no_rollback", "tb_skip_utf8_validation", "format_wrong_digit",
            "utf8_reverse_join",
        },
        f"missing fault controls: {fault_controls!r}",
    )


def cases() -> list[Case]:
    return [
        Case("primitive representation catalog, freestanding preamble, and Rocq profile", _host_catalog_and_preamble_check),
        Case("UTF-8 summary closure, strict decoding, identities and associativity", _utf8_tables),
        Case("Rocq RuntimePrimitives proofs under minimal CIC and rocqchk", _rocq_runtime_primitives_proofs, lane="toolchain"),
        Case("Q25aw C11 boundary oracle, WordCount, and fault-injection controls", _qualify_primitives_and_faults, lane="toolchain"),
    ]
