# SPDX-License-Identifier: Apache-2.0
"""Sparse natural demand replay over direct stable capture rows."""

from collections.abc import Mapping, Sequence


def transitive_demand(
    captures: Sequence[Mapping[int, int]],
    demand: Mapping[int, int],
    *,
    allowances: Mapping[int, int] | None = None,
) -> dict[int, int]:
    """Propagate each demand to its captures in reverse declaration order.

    Each row maps earlier binding indices to their direct natural demand.
    The result includes the seed demand and the contributions of every path.
    Where provided, the checked let allowance scales the initializer row.
    """
    for binder, row in enumerate(captures):
        if any(not 0 <= captured < binder or weight < 0 for captured, weight in row.items()):
            raise ValueError("capture row must have natural weights and refer to earlier bindings")
    if any(not 0 <= binder < len(captures) or uses < 0 for binder, uses in demand.items()):
        raise ValueError("demand must have natural weights and refer to known bindings")
    if allowances is not None and any(
        not 0 <= binder < len(captures) or limit < 0 for binder, limit in allowances.items()
    ):
        raise ValueError("allowances must have natural weights and refer to known bindings")

    totals = {binder: uses for binder, uses in demand.items() if uses}
    for binder in reversed(range(len(captures))):
        uses = totals.get(binder, 0)
        scale = uses if allowances is None else allowances.get(binder, uses)
        if scale < uses:
            raise ValueError("capture demand exceeds the let allowance")
        if scale:
            for captured, weight in captures[binder].items():
                if weight:
                    totals[captured] = totals.get(captured, 0) + scale * weight
    return totals
