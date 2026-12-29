# SPDX-License-Identifier: Apache-2.0
"""Replay ordered child collection and release barriers."""

from tests.harness import TOOLS, Case, ensure
from toolchain import handler_certificate


def _scope() -> None:
    proof = handler_certificate.audit(
        TOOLS.parent, ("handler_async_laws", "handler_scope"),
        tuple(f"HandlerScope.{name}" for name in (
            "at_index", "every_ticket", "tail_cost", "release", "withheld", "mixed",
        )),
        "Require Import handler_scope.\n", "",
    )
    ensure(proof["rocqchk_axioms"] == [], f"unexpected assumptions {proof}")


def cases() -> list[Case]:
    return [
        Case("failure latches, ordered child collection and quiescent release", _scope, lane="toolchain"),
    ]
