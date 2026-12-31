# SPDX-License-Identifier: Apache-2.0
"""Replay both directions of natural demand checking."""

from functools import partial

from tests.harness import Case
from tests.test_holdfast_graded import _replay


def cases() -> list[Case]:
    return [
        Case(
            "complete dependent computation and type rows, exact and bounded allowances",
            partial(
                _replay, "graded_reconstruction", "GradeAudit",
                ("telescope", "reconstruction", "exact", "bounded", "rejection", "later_type_only"),
                ("graded_pure",),
            ),
            lane="toolchain",
        ),
        Case(
            "modal rows, branch equivalence, bounded tensor slack and rejection",
            partial(
                _replay, "graded_modal_reconstruction", "ModalAudit",
                ("exact", "bounded", "rejection", "least", "unique_rows", "controls", "indexed_slack"),
                ("graded_pure", "graded_domains", "graded_modal", "graded_reconstruction"),
            ),
            lane="toolchain",
        ),
    ]
