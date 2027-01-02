# SPDX-License-Identifier: Apache-2.0
"""Replay the paired sort model and check the emitted C with an independent oracle."""

from __future__ import annotations

from dataclasses import replace

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger, sync_lowering

INDEPENDENT_CASES = True


def _check_model() -> None:
    source = (TOOLS / "rocq" / "paired_sort.v").read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(source), "paired sort model introduced axioms")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("paired_sort.v", source.encode("utf-8"))],
        audit_imports=("paired_sort",),
        theorem_refs=(
            "PairedSortModel.sort_three_ordered",
            "PairedSortModel.sort_three_permutation",
            "PairedSortModel.sort_rows_contract",
            "PairedSortModel.sort_rows_stable",
            "PairedSortModel.same_order",
            "PairedSortModel.sorted_keys_do_not_imply_pair_permutation",
        ),
        module_name="PairedSortModel",
        prefix="holdfast-paired-sort-model-",
    )
    ensure(not axioms, f"paired sort model has kernel assumptions: {axioms}")


def _check_native_sort() -> None:
    root = TOOLS.parent
    source = (root / "stdlib/sequences/byte-sequences/PairedSort.hf").read_bytes()
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    ensure(not solver_ledger.ledger(checked.gallina), "paired sort source admitted an obligation")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("PairedSort.v", checked.gallina.encode("utf-8"))],
        audit_imports=("PairedSort",),
        theorem_refs=(
            "HoldFast_Sequences_PairedSort.holdfast_d0_SwapPairs_ensures_0",
            "HoldFast_Sequences_PairedSort.holdfast_d0_SwapPairs_ensures_1",
            "HoldFast_Sequences_PairedSort.holdfast_d0_SwapPairs_ensures_2",
            "HoldFast_Sequences_PairedSort.holdfast_d0_SwapPairs_ensures_3",
            "HoldFast_Sequences_PairedSort.holdfast_d30_Sort_ensures_0",
            "HoldFast_Sequences_PairedSort.holdfast_d30_Sort_ensures_1",
            "HoldFast_Sequences_PairedSort.holdfast_d30_Sort_ensures_2",
            "HoldFast_Sequences_PairedSort.holdfast_d30_Sort_ensures_3",
            "HoldFast_Sequences_PairedSort.holdfast_d30_Sort_ensures_4",
        ),
        module_name="HoldFast_Sequences_PairedSort",
        prefix="holdfast-paired-sort-source-",
    )
    ensure(not axioms, f"paired sort source has kernel assumptions: {axioms}")

    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver = (TOOLS / "tests" / "fixtures" / "paired_sort.c").read_text(encoding="utf-8")
    result = sync_lowering.verify_lowered_c(lowered, driver)
    ensure(result["stdout"] == "18225 paired sort cases\n", f"unexpected native paired sort report: {result}")

    payload_swap = (
        "    holdfast_span_write(backing, payloads, 0UL, rightPayload);\n"
        "    holdfast_span_write(backing, payloads, 1UL, leftPayload);"
    )
    ensure(lowered.c_source.count(payload_swap) == 1, "expected exactly one emitted payload swap")
    key_only_c = lowered.c_source.replace(payload_swap, "    (void)rightPayload;\n    (void)leftPayload;")
    with raises(RuntimeError) as failure:
        sync_lowering.verify_lowered_c(replace(lowered, c_source=key_only_c), driver)
    ensure("C11 execution exited 5 at -O0" in str(failure.exception),
           f"key-only sort must pass the order check and fail the pair check: {failure.exception}")


def cases() -> list[Case]:
    return [
        Case("Rocq paired sort order and duplicate multiplicity laws", _check_model, lane="toolchain"),
        Case("paired sort checked source and native order, pair, refusal, and frame cases",
             _check_native_sort, lane="toolchain"),
    ]
