# SPDX-License-Identifier: Apache-2.0
"""Run bounded projection and origin comparisons from the borrowing literature."""

from collections import deque
from dataclasses import dataclass

from toolchain import loans, regions


@dataclass(frozen=True)
class _Projection:
    """A field word with zero or more repetitions of one field at a fixed position."""

    fields: tuple[str, ...]
    repeat: int | None = None

    def overlaps(self, write: tuple[str, ...]) -> bool:
        # Each derivative is a set of residual word positions. A repeated field
        # has a self-transition and can also be skipped by an epsilon edge.
        def epsilon(states: set[int]) -> set[int]:
            if self.repeat is not None and self.repeat in states:
                return states | {self.repeat + 1}
            return states

        positions = epsilon({0})
        for field in write:
            if len(self.fields) in positions:
                return True
            positions = epsilon({
                index if index == self.repeat else index + 1
                for index in positions
                if index < len(self.fields) and self.fields[index] == field
            })
        return bool(positions)


def _field_conflict(borrow: tuple[str, ...], write: tuple[str, ...]) -> bool:
    def prefixes(path: tuple[str, ...]) -> set[tuple[str, ...]]:
        return {path[:index] for index in range(1, len(path) + 1)}

    owner = loans.Owner("root", fields=tuple(sorted(prefixes(borrow) | prefixes(write))))
    graph = loans.Graph("grant", (
        loans.Node("grant", loans.Borrow(loans.Loan("view", "root", loans.Place("root", borrow))), ("write",)),
        loans.Node("write", loans.Access(loans.Place("root", write), "write"), ("use",)),
        loans.Node("use", loans.Use("view"), ("exit",)),
        loans.Node("exit", loans.Return()),
    ))
    return any(issue.node == "write" for path in loans.analyze((owner,), graph).paths for issue in path.issues)


def _compare_projections() -> dict[str, object]:
    word = _Projection(("tree", "next", "payload"), repeat=1)
    rows = []
    for write, expected in (
        (("tree",), True),
        (("tree", "next", "next", "payload"), True),
        (("tree", "next", "payload", "child"), True),
        (("tree", "next", "tag"), False),
        (("metadata",), False),
    ):
        proposed = word.overlaps(write)
        # The comparison enumerates the shortest sufficient depths for each
        # concrete write. The repeat can affect overlap only along that write.
        depth = len(write) + 1
        baseline = any(
            _field_conflict(("tree", *("next",) * repeats, "payload"), write)
            for repeats in range(depth + 1)
        )
        if proposed != baseline or baseline != expected:
            raise ValueError(f"field projection disagreement for {write!r}")
        rows.append({"write": write, "overlap": proposed, "unrolled_depth": depth})
    return {"projection": "tree.next*.payload", "cases": rows}


def _compare_origin_case(*, use_after_write: bool) -> dict[str, object]:
    successors = {
        "grant": ("copy",),
        "copy": ("choose",),
        "choose": ("overwrite", "unchanged"),
        "overwrite": ("use" if use_after_write else "exit",),
        "unchanged": ("use",),
        "use": ("exit",),
        "exit": (),
    }
    seed = regions.OriginLoan("grant", "source", "view")
    transfer = regions.SubsetEdge("copy", "source", "alias")
    solution = regions.RegionSolver(
        "grant", successors,
        origins=(regions.Origin("source"), regions.Origin("alias")),
        origin_loans=(seed,), subset_edges=(transfer,), origin_uses={"use": ("alias",)},
        invalidations={"overwrite": ("view",)},
    ).solve()

    # A forward may-state retains stale aliases until a use. Carry their
    # invalidating point so we can compare it with the eager diagnostic.
    incoming: dict[str, set[tuple[str, str, str | None]]] = {"grant": set()}
    pending = deque(["grant"])
    invalidators: set[str] = set()
    transfers = 0
    while pending:
        point = pending.popleft()
        transfers += 1
        state = incoming[point].copy()
        if point == seed.point:
            state.add((seed.origin, seed.loan, None))
        if point == transfer.point:
            state.update((transfer.to_origin, loan, cause) for origin, loan, cause in tuple(state)
                         if origin == transfer.from_origin)
        if point == "overwrite":
            state = {(origin, loan, point if loan == "view" else cause) for origin, loan, cause in state}
        if point == "use":
            invalidators.update(cause for origin, _, cause in state if origin == "alias" and cause is not None)
        for target in successors[point]:
            joined = incoming.get(target, set()) | state
            if joined != incoming.get(target):
                incoming[target] = joined
                pending.append(target)

    eager = {conflict.witness.conflict_point for conflict in solution.conflicts}
    expected = {"overwrite"} if use_after_write else set()
    if invalidators != eager or eager != expected:
        raise ValueError("forward invalidation and region liveness disagree on the invalidating access")
    return {"use_after_write": use_after_write, "invalidating_points": sorted(eager), "forward_transfers": transfers}


def compare() -> dict[str, object]:
    return {
        "endpoint": "diagnostic-comparison",
        "projection_derivatives": _compare_projections(),
        "lazy_forward_origins": [_compare_origin_case(use_after_write=choice) for choice in (False, True)],
    }
