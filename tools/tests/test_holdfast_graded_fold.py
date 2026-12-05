# SPDX-License-Identifier: Apache-2.0
"""Replay observed captured and local demand through a strict natural fold."""

from functools import partial

from tests.harness import Case
from tests.test_holdfast_graded import _replay

_AUDITED = (
    "evaluate_steps_accounted",
    "evaluate_fold_captures",
    "checked_fold_sound",
    "checked_fold_accepts_shorter_depth",
    "execute_fold_preserves_argument",
    "execute_fold_preserves_failure",
    "zero_depth_runs_base_once",
    "unused_accumulator_keeps_all_iterations",
    "repeated_accumulator_reuses_the_previous_value",
    "rejects_hidden_second_accumulator_read",
    "checks_exact_and_bounded_captures",
    "rejects_a_captured_name_as_a_step_binder",
)
_CORE_AUDITED = (
    "evaluate_embedded_index",
    "fold_step_preserves_locations",
    "core_fix_agrees_with_counted_fold",
    "core_fix_returns_counted_value_with_repeated_accumulator",
    "erased_fix_agrees_with_counted_fold",
)


def cases() -> list[Case]:
    return [
        Case("graded call-by-value bounded fold and usage replay",
             partial(_replay, "graded_cbv_fold", "GradedCbvFold", _AUDITED,
                     ("graded_pure", "graded_domains", "graded_cbv")),
             lane="toolchain"),
        Case("graded core natural recursion agrees with the observed fold",
             partial(_replay, "graded_core_cbv_fold", "GradedCoreCbvFold", _CORE_AUDITED,
                     ("graded_pure", "graded_domains", "graded_cbv", "graded_cbv_fold", "graded_core",
                      "graded_core_source", "graded_core_meta_base", "graded_core_meta_subst_helpers",
                      "graded_core_meta_irrelevance", "graded_core_erasure")),
             lane="toolchain"),
    ]
