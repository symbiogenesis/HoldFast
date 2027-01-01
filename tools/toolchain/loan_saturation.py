# SPDX-License-Identifier: Apache-2.0
"""Check region solver answers against the raw control-flow facts in Rocq."""

from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

from toolchain import regions, rocq_cache

SUPPORT_FILES = ("loan_semantics.v", "loan_saturation.v", "loan_saturation_exit.v", "loan_region_review.v")


def _list(values: Iterable[str]) -> str:
    return "[" + "; ".join(values) + "]"


@dataclass(frozen=True)
class _Rows:
    graph: str
    inputs: str
    active: str
    errors: str
    outlives: str
    escapes: str
    answers: str


def _encode(solver: regions.RegionSolver, solution: regions.RegionSolution) -> _Rows:
    """Encode point identities and all reported rows, including unforeseen loans.

    Number inputs before answers. No region name appears as Gallina syntax.
    """
    ids = {pt: i for i, pt in enumerate(solver._collect_points())}
    for table in (solution._origin_loans, solution._live_origins, solution._live_loans, solution._subsets):
        if table.keys() != ids.keys():
            raise ValueError("the region solution and graph have different points")
    groups = {
        "loan-conflict": solution.conflicts,
        "outlives-error": solution.outlives_errors,
        "hrtb-escape": solution.hrtb_escapes,
    }
    if any(d.kind not in groups for d in solution.diagnostics) or any(
        group != tuple(d for d in solution.diagnostics if d.kind == kind) for kind, group in groups.items()
    ):
        raise ValueError("inconsistent region diagnostics")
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
    base = {(ids[e.point], origin(e.from_origin), origin(e.to_origin)) for e in solver.subset_edges}
    declared = _list(f"({origin(a)},{origin(b)})" for a, b in sorted(solver.declared_outlives))
    constraints = _list(f"({p},{a},{b})" for p, a, b in sorted(base))
    uses = _list(f"({p},{origin(o)})" for pt, p in ids.items() for o in sorted(solver.origin_uses.get(pt, ())))
    params = _list(str(origin(o)) for o, decl in sorted(solver.origins.items()) if decl.kind == "param")
    local = _list(str(origin(o)) for o, decl in sorted(solver.origins.items()) if decl.kind == "local")
    fresh = _list(str(origin(o)) for o, decl in sorted(solver.origins.items()) if decl.kind == "hrtb")
    outside = _list(
        f"({p},{origin(o)})" for o, decl in sorted(solver.origins.items())
        if decl.kind == "hrtb" and decl.scope is not None for pt, p in ids.items() if pt not in decl.scope
    )
    inv = _list(f"({p},{loan(lid)})" for pt, p in ids.items() for lid in sorted(solver.invalidations.get(pt, ())))
    kills = _list(f"({p},{loan(lid)})" for pt, p in ids.items() for lid in sorted(solver.kills.get(pt, ())))
    subsets = _list(
        f"({p},{origin(a)},{origin(b)})"
        for pt, p in ids.items() for a, b in sorted(solution.subset_at(pt))
    )
    live = _list(
        f"({p},{origin(o)})" for pt, p in ids.items() for o in sorted(solution.live_origins_at(pt))
    )
    contains = _list(
        f"({p},{origin(o)},{loan(lid)})"
        for pt, p in ids.items()
        for o in sorted(solution._origin_loans.get(pt, {}))
        for lid in sorted(solution.loans_in_origin_at(pt, o))
    )
    actual = _list(f"({p},{loan(lid)})" for pt, p in ids.items() for lid in sorted(solution.live_loans_at(pt)))
    errors: list[str] = []
    for diagnostic in solution.conflicts:
        point = diagnostic.witness.conflict_point
        if point not in ids or diagnostic.loan is None:
            raise ValueError("invalid conflict point or loan")
        errors.append(f"({ids[point]},{loan(diagnostic.loan)})")
    graph = (
        f"{{| cfg_entry := {ids.get(solver.entry, len(ids))}; cfg_nodes := {nodes}; cfg_exits := {exits};\n"
        f"   cfg_issues := {issues}; cfg_subsets := {subsets}; cfg_live := {live};\n"
        f"   cfg_kills := {kills}; cfg_contains := {contains} |}}"
    )

    def endpoints(group: tuple[regions.RegionDiagnostic, ...]) -> str:
        rows: list[str] = []
        for diagnostic in group:
            point = diagnostic.witness.conflict_point
            chain = diagnostic.witness.origin_chain
            if point not in ids or not chain or chain[0] != diagnostic.origin:
                raise ValueError("invalid region diagnostic endpoint")
            rows.append(f"({ids[point]},{origin(chain[-1])},{origin(chain[0])})")
        return _list(rows)

    inputs = f"Region.Inputs {constraints} {declared} {uses} {params} {local} {inv} {fresh} {outside}"
    names = sorted(solver.origins)
    answers = _list(
        f"({p},{origin(s)},{origin(d)})" for pt, p in ids.items()
        for s in names for d in names if solution.can_outlive(s, d, pt)
    )
    return _Rows(graph, inputs, actual, _list(errors),
                 endpoints(solution.outlives_errors), endpoints(solution.hrtb_escapes), answers)


def region_graph(solver: regions.RegionSolver, solution: regions.RegionSolution) -> str:
    """Encode the forward loan graph and the claimed liveness and subset rows."""
    return _encode(solver, solution).graph


def verify_region_loans(solver: regions.RegionSolver, solution: regions.RegionSolution) -> None:
    """Check the region tables and the conflict and escape endpoints consumed by the analyzer."""
    rows = _encode(solver, solution)
    proof = f"""From Stdlib Require Import List.
Require Import loan_semantics loan_region_review.
Import ListNotations LoanSemantics.
Definition graph := {rows.graph}.
Definition facts := {rows.inputs}.
Definition active : list (nat * nat) := {rows.active}.
Definition errors : list (nat * nat) := {rows.errors}.
Definition bad : list (nat * nat * nat) := {rows.outlives}.
Definition leaks : list (nat * nat * nat) := {rows.escapes}.
Definition answers : list (nat * nat * nat) := {rows.answers}.
Theorem exact_rows :
  (forall p o, origin_live_at graph p o <-> Region.live graph facts p o) /\\
  (forall p a b, subset_at graph p a b <-> Region.relation graph facts (p,a,b)) /\\
  (forall p o l, In (p,o,l) (cfg_contains graph) <-> Region.carries graph facts p o l) /\\
  (forall p l, In (p,l) active <-> Region.active graph facts p l) /\\
  (forall p l, In (p,l) errors <-> Region.conflict graph facts p l).
Proof. apply (proj1 (Region.validation graph facts active errors)). vm_compute. reflexivity. Qed.
Theorem exact_diagnostics :
  (forall p d s, In (p,d,s) bad <-> RegionDiagnostics.undeclared graph facts p d s) /\\
  (forall p d s, In (p,d,s) leaks <-> RegionDiagnostics.escape graph facts p d s).
Proof. apply (proj1 (RegionDiagnostics.validation graph facts bad leaks)). vm_compute. reflexivity. Qed.
Theorem exact_answers : forall p s d,
  In (p,s,d) answers <-> RegionQueries.permits graph facts p s d.
Proof.
  apply (proj1 (RegionQueries.queries graph facts bad leaks answers
    (proj1 (proj2 exact_rows)) (proj1 exact_diagnostics) (proj2 exact_diagnostics))).
  vm_compute. reflexivity.
Qed.
"""
    root = Path(__file__).resolve().parents[1] / "rocq"
    rocq_cache.verify_gallina_units(
        [*((name, (root / name).read_bytes()) for name in SUPPORT_FILES), ("RegionRows.v", proof.encode("utf-8"))],
        audit_imports=("RegionRows",),
        theorem_refs=("RegionRows.exact_rows", "RegionRows.exact_diagnostics", "RegionRows.exact_answers"),
        module_name="RegionRows",
    )
