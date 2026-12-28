# SPDX-License-Identifier: Apache-2.0
"""Derive [checkpoint distances](../../docs/extensions/handlers-async.md#checkpoint-progress).

Every PC is a possible point of delivery. Expanded helper and loop edges
therefore affect both the worst-case path and the rank certificate.
"""

from dataclasses import dataclass
from pathlib import Path

from toolchain import handler_certificate as cert
from toolchain.handler_laws import BoundSpec, compute_bounds

_DECISIONS = {"Checkpoint", "AwaitReady", "AwaitPending", "Exit"}
_OPERATIONS = _DECISIONS | {"Work", "Masked", "Wait"}
_SUFFIXES = {"delivery", "children", "collect", "cleanup", "quiesce", "publish",
             "remaining", "unstarted", "normal", "terminal"}


@dataclass(frozen=True)
class _Site:
    op: str
    cost: int
    edges: tuple[int, ...]


def _site(value: object, index: int, count: int) -> _Site:
    where = f"PC {index}"
    row = cert.fields(value, {"op", "cost", "next"}, where)
    op = row["op"]
    if not isinstance(op, str) or op not in _OPERATIONS:
        raise ValueError(f"{where} unknown operation {op!r}")
    if row["cost"] is None:
        raise ValueError(f"{where} {op} lacks a finite elapsed-time bound")
    cost = cert.natural(row["cost"], f"{where} cost")
    edges = tuple(cert.natural(pc, f"{where} edge", count - 1) for pc in cert.sequence(row["next"], where))
    if (op == "Exit") != (not edges) or len(set(edges)) != len(edges):
        raise ValueError(f"{where} requires distinct successors and only Exit may stop")
    return _Site(op, cost, edges)


def _distances(sites: list[_Site]) -> tuple[list[int], list[int], list[int]]:
    if not sites:
        raise ValueError("missing entry PC")
    seen: set[int] = set()
    queue = [0]
    while queue:
        pc = queue.pop()
        if pc not in seen:
            seen.add(pc)
            queue.extend(sites[pc].edges)
    if len(seen) != len(sites):
        raise ValueError(f"unreachable PCs {sorted(set(range(len(sites))) - seen)}")
    rank = [0] * len(sites)
    distance = [-1] * len(sites)
    paths: list[list[int]] = [[] for _ in sites]
    stack: list[int] = []

    def visit(pc: int) -> None:
        if distance[pc] >= 0:
            return
        if pc in stack:
            cycle = [*stack[stack.index(pc):], pc]
            raise ValueError(f"cycle bypasses cancellation decision at PCs {cycle}")
        stack.append(pc)
        site = sites[pc]
        cost = site.cost
        paths[pc] = [pc]
        if site.op not in _DECISIONS:
            for target in site.edges:
                visit(target)
            rank[pc] = 1 + max(rank[t] for t in site.edges)
            slowest = max(site.edges, key=distance.__getitem__)
            cost += distance[slowest]
            paths[pc].extend(paths[slowest])
        distance[pc] = cert.natural(cost, f"PC {pc} distance", 4096)
        stack.pop()

    for pc in range(len(sites)):
        visit(pc)
    return rank, distance, paths[max(range(len(sites)), key=distance.__getitem__)]


def _vector(values: tuple[int, ...]) -> str:
    return "[" + "; ".join(map(str, values)) + "]"


def derive(raw: object) -> tuple[dict[str, object], str]:
    spec = cert.fields(raw, {"graph", "bounds"}, "progress specification")
    rows = cert.sequence(spec["graph"], "graph")
    sites = [_site(row, i, len(rows)) for i, row in enumerate(rows)]
    ranks, distances, path = _distances(sites)
    bounds = cert.fields(spec["bounds"], _SUFFIXES, "task bounds")
    b = {k: cert.natural(v, k, 4096) for k, v in bounds.items() if k != "children"}
    children = tuple(cert.natural(v, "child") for v in cert.sequence(bounds["children"], "children"))
    checkpoint = max(distances)
    task = BoundSpec(b["delivery"], checkpoint, children, b["collect"], b["cleanup"], b["quiesce"],
                     b["publish"], b["remaining"], b["unstarted"], b["normal"], b["terminal"])
    result = compute_bounds(task)
    if b["terminal"] < result.b_terminal_min:
        raise ValueError(f"terminal bound below {result.b_terminal_min}, checkpoint path {path}")
    nodes = ";\n  ".join(
        f"site {site.op} {site.cost} {_vector(site.edges)} {ranks[i]} {distances[i]}"
        for i, site in enumerate(sites)
    )
    source = f"""(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
Require Import handler_async_laws handler_progress.
Import ListNotations HandlerAsyncLaws HandlerProgress.
Definition graph := [{nodes}].
Definition task := mkBoundSpec {b['delivery']} {checkpoint} {_vector(children)}
  {b['collect']} {b['cleanup']} {b['quiesce']} {b['publish']}
  {b['remaining']} {b['unstarted']} {b['normal']}.
Theorem certificate : checked graph (b_checkpoint task) = true.
Proof. reflexivity. Qed.
Theorem worst_case : exists s, In s graph /\\ Segment graph s (b_checkpoint task).
Proof.
  pose (s := nth {path[0]} graph (site Exit 0 [] 0 0)).
  assert (M : In s graph) by (apply nth_In; cbv; repeat constructor).
  exists s. split; [exact M|].
  exact (proj2 (all_schedules_stop _ _ certificate s M)).
Qed.
Definition schedules := all_schedules_stop _ _ certificate.
Definition terminal := cancellation_paths _ _ {b['terminal']} certificate
  (proj1 (Nat.leb_le (b_terminal_min task) {b['terminal']}) eq_refl).
"""
    return {
        "checkpoint": checkpoint, "decision": result.b_decide, "tail": result.b_tail,
        "terminal_min": result.b_terminal_min, "distances": distances, "ranks": ranks,
        "worst_path": path,
    }, source


def qualify(root: Path, path: Path) -> dict[str, object]:
    raw, digest = cert.read(path)
    report, source = derive(raw)
    proof = cert.audit(
        root, ("handler_async_laws", "handler_progress"),
        ("HandlerProgress.segment_bound", "HandlerWitness.certificate", "HandlerWitness.worst_case",
         "HandlerWitness.schedules", "HandlerWitness.terminal"),
        source, digest,
    )
    return report | proof
