# SPDX-License-Identifier: Apache-2.0
"""Replay the forward loan table of a RegionSolution against fixed graph inputs."""

from collections.abc import Iterable
from pathlib import Path

from toolchain import regions, rocq_cache

_UNITS = ("loan_semantics.v", "loan_saturation.v", "loan_saturation_exit.v")


def _list(values: Iterable[str]) -> str:
    return "[" + "; ".join(values) + "]"


def region_graph(solver: regions.RegionSolver, solution: regions.RegionSolution) -> str:
    """Encode point identities and all reported rows, including unforeseen loans.

    The final subset and origin-liveness tables are fixed inputs. They are
    separate analyses from the forward loan pass checked here. Region names
    never appear as Gallina syntax.
    """
    points = dict.fromkeys(solver._collect_points())
    points.setdefault(solver.entry, None)
    if set(solution._origin_loans) - points.keys():
        raise ValueError("the region solution contains points outside the graph")
    ids = {pt: i for i, pt in enumerate(points)}
    origins: dict[str, int] = {}
    loans: dict[str, int] = {}

    def origin(name: str) -> int:
        return origins.setdefault(name, len(origins))

    def loan(name: str) -> int:
        return loans.setdefault(name, len(loans))

    nodes = _list(
        f"Build_cfg_node {p} INop {_list(str(ids[s]) for s in solver.successors.get(pt, ()))}"
        for pt, p in ids.items()
    )
    exits = _list(str(p) for pt, p in ids.items() if not solver.successors.get(pt, ()))
    issues = _list(f"({ids[i.point]},{origin(i.origin)},{loan(i.loan)})" for i in solver.origin_loans)
    subsets = _list(
        f"({p},{origin(a)},{origin(b)})"
        for pt, p in ids.items() for a, b in sorted(solution.subset_at(pt))
    )
    live = _list(
        f"({p},{origin(o)})" for pt, p in ids.items() for o in sorted(solution.live_origins_at(pt))
    )
    kills = _list(f"({p},{loan(lid)})" for pt, p in ids.items() for lid in sorted(solver.kills.get(pt, ())))
    contains = _list(
        f"({p},{origin(o)},{loan(lid)})"
        for pt, p in ids.items()
        for o in sorted(solution._origin_loans.get(pt, {}))
        for lid in sorted(solution.loans_in_origin_at(pt, o))
    )
    return (
        f"{{| cfg_entry := {ids[solver.entry]}; cfg_nodes := {nodes}; cfg_exits := {exits};\n"
        f"   cfg_issues := {issues}; cfg_subsets := {subsets}; cfg_live := {live};\n"
        f"   cfg_kills := {kills}; cfg_contains := {contains} |}}"
    )


def verify_region_loans(solver: regions.RegionSolver, solution: regions.RegionSolution) -> None:
    """Validate this run's exact forward loan table with the Rocq kernel."""
    graph = region_graph(solver, solution)
    proof = f"""From Stdlib Require Import List.
Require Import loan_semantics loan_saturation_exit.
Import ListNotations LoanSemantics.
Definition graph := {graph}.
Theorem exact_rows : forall p o l, In (p,o,l) (cfg_contains graph) <-> LoanExit.flow graph p o l.
Proof. apply (proj1 (LoanExitAudit.validation graph)). vm_compute. reflexivity. Qed.
"""
    root = Path(__file__).resolve().parents[1] / "rocq"
    rocq_cache.verify_gallina_units(
        [*((name, (root / name).read_bytes()) for name in _UNITS), ("RegionRows.v", proof.encode("utf-8"))],
        audit_imports=("RegionRows",),
        theorem_refs=("RegionRows.exact_rows",),
        module_name="RegionRows",
    )
