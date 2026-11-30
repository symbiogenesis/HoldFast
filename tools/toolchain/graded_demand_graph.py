# SPDX-License-Identifier: Apache-2.0
"""Sparse natural demand replay over direct stable capture rows."""

from collections.abc import Mapping, Sequence


def transitive_demand(
    captures: Sequence[Mapping[int, int]],
    demand: Mapping[int, int],
) -> dict[int, int]:
    """Propagate each demand to its captures in reverse declaration order.

    Each row maps earlier binding indices to their direct natural demand.
    The result includes the seed demand and the contributions of every path.
    """
    for binder, row in enumerate(captures):
        if any(not 0 <= captured < binder or weight < 0 for captured, weight in row.items()):
            raise ValueError("capture row must have natural weights and refer to earlier bindings")
    if any(not 0 <= binder < len(captures) or uses < 0 for binder, uses in demand.items()):
        raise ValueError("demand must have natural weights and refer to known bindings")

    totals = {binder: uses for binder, uses in demand.items() if uses}
    for binder in reversed(range(len(captures))):
        uses = totals.get(binder, 0)
        if uses:
            for captured, weight in captures[binder].items():
                if weight:
                    totals[captured] = totals.get(captured, 0) + uses * weight
    return totals
