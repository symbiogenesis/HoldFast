# SPDX-License-Identifier: Apache-2.0
"""Replay the opaque loan interface theorems and distinguishing examples."""

from functools import partial

from tests.harness import Case
from tests.test_holdfast_graded import _replay


def cases() -> list[Case]:
    return [
        Case(
            "opaque loan restoration accepts exactly the universally safe scripts",
            partial(
                _replay,
                "loan_restoration_interface",
                "LoanRestorationInterface",
                (
                    "summary_script_exact",
                    "summary_requirements_bounded",
                    "visible_origins_release_the_other_place",
                    "hidden_origins_block_both_places_until_close",
                    "visible_nesting_has_a_close_order",
                    "hidden_nesting_has_no_safe_first_close",
                    "cannot_close_the_same_handle_twice",
                ),
            ),
            lane="toolchain",
        ),
        Case(
            "source event budgets determine the downward closure of loan routes",
            partial(
                _replay,
                "loan_trace_interface",
                "LoanTraceInterface",
                (
                    "tight_budget_correct",
                    "budgets_characterize_downward_closure",
                    "swaps_and_aliases_agree_on_marginals",
                    "swaps_and_aliases_differ_on_joint_budget",
                ),
            ),
            lane="toolchain",
        ),
        Case(
            "loan route summaries compose across aliased actual inputs",
            partial(
                _replay,
                "loan_route_composition",
                "LoanRouteComposition",
                (
                    "composed_support_exact",
                    "independence_matters",
                    "singleton_bounds_agree",
                    "merged_backing_distinguishes",
                ),
            ),
            lane="toolchain",
        ),
        Case(
            "independent route and spending summaries require exponentially many cases",
            partial(
                _replay,
                "loan_route_rectangles",
                "LoanRouteRectangles",
                (
                    "route_closed_exact",
                    "complementary_lane_rectangle_lower_bound",
                    "complementary_lane_rectangle_bound_attained",
                ),
            ),
            lane="toolchain",
        ),
    ]
