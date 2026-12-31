# SPDX-License-Identifier: Apache-2.0
"""Audit exact least helper footprints for resolved substitutions."""

from functools import partial

from tests.harness import Case
from tests.test_holdfast_graded import _replay


def cases() -> list[Case]:
    return [
        Case(
            "least helper footprints, callback substitution, restored writes and both bound decisions",
            partial(
                _replay, "helper_saturation", "HelperAudit",
                ("terminates", "exact", "least", "restored", "decision", "controls"),
                ("loan_semantics", "loan_saturation", "release_effects"),
            ),
            lane="toolchain",
        ),
    ]
