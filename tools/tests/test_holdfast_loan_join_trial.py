# SPDX-License-Identifier: Apache-2.0
"""Check that guarded joins preserve pathwise conflicts and restorations."""

from typing import cast

from tests.harness import Case, ensure, raises
from toolchain.loan_join_trial import _compact, _fixture, compare_correlated_joins
from toolchain.loans import AnalysisRefusalError

INDEPENDENT_CASES = True


def _correlated_route_projection() -> None:
    report = compare_correlated_joins(5)
    cases = cast("dict[str, dict[str, object]]", report["workloads"])
    disjoint, conflict = cases["disjoint"], cases["conflict"]
    ensure(disjoint["verdict"] == "no-conflict" and disjoint["conflict_paths"] == 0,
           "incompatible grants combined across the join")
    ensure(conflict["verdict"] == "conflict" and conflict["conflict_paths"] == 16,
           "an overlapping owner write must conflict in exactly one arm of the final branch")
    for case in cases.values():
        baseline = cast("dict[str, int]", case["baseline"])
        guarded = cast("dict[str, int]", case["guarded"])
        ensure(case["path_projections_checked"] == 32 and case["restorations_per_path"] == 10,
               "the trial omitted a path or a restoration")
        ensure(baseline["peak_join_states"] == 32 and guarded["witness_decision_nodes"] == 10,
               "independent branch choices should share their decision nodes")
        ensure(guarded["witness_bytes"] < baseline["witness_bytes"], "guarded witness grew on this fixture")
    witness = cast("dict[str, object]", conflict["conflict"])
    ensure(
        witness["branch_choices"] == [{"node": "choose_4", "taken": "no"}]
        and witness["origin_node"] == "grant_4_no_0"
        and witness["conflict_node"] == "probe_4"
        and witness["live_use_node"] == "use_primary_4"
        and witness["restoration"] == {
            "node": "use_primary_4", "loan": "grant_4_no_0", "parent": "board",
            "place": {"owner": "board", "fields": ("left_4",)}, "status": "unresolved",
        },
        "the conflict witness lost its branch, grant, live use or restoration place",
    )


def _bounded_shadow_refusal() -> None:
    owner, graph = _fixture(2, False)
    with raises(AnalysisRefusalError, msg="the guarded solver must refuse when its work runs out") as failure:
        _compact(owner, graph, 1)
    ensure("work budget exhausted" in str(failure.exception), "wrong guarded exhaustion diagnostic")
    with raises(ValueError, msg="the trial must bound graph size and baseline enumeration"):
        compare_correlated_joins(9)


def cases() -> list[Case]:
    return [
        Case("guarded routes preserve branch-correlated conflicts and restorations", _correlated_route_projection),
        Case("guarded loan join refuses exhausted analysis", _bounded_shadow_refusal),
    ]
