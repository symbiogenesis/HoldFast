# SPDX-License-Identifier: Apache-2.0
"""Compare guarded loan routes with diagnostic path enumeration.

The shadow trial uses a generated acyclic graph of exclusive field grants.
[Diagnostic graph and evidence boundary](../../docs/language/loan-analysis.md#input-and-composition)
"""

import json
import tracemalloc
from collections.abc import Callable
from dataclasses import asdict, dataclass
from functools import partial
from time import perf_counter_ns

from toolchain.loans import (
    Access,
    AnalysisMetrics,
    Borrow,
    Graph,
    Issue,
    Limits,
    Loan,
    Move,
    Node,
    Nop,
    Owner,
    Place,
    Restoration,
    Return,
    Use,
    _Budget,
    _overlap,
    _transfer_demand_backward,
    analyze,
)

_FALSE = 0
_TRUE = 1
_WORK = 20_000_000
_MAX_CHOICES = 8

type _RouteMap = dict[str, dict[Loan, int]]
type _Fact = Issue | Restoration


@dataclass(frozen=True)
class _Decision:
    choice: int
    no: int
    yes: int


class _Diagram:
    """One reduced ordered decision diagram shared by all guarded facts."""

    def __init__(self, budget: _Budget) -> None:
        self.budget = budget
        self.nodes: dict[int, _Decision] = {}
        self.unique: dict[_Decision, int] = {}
        self.products: dict[tuple[int, int, int], int] = {}

    def node(self, choice: int, no: int, yes: int) -> int:
        if no == yes:
            return no
        decision = _Decision(choice, no, yes)
        if decision not in self.unique:
            index = len(self.nodes) + 2
            self.unique[decision] = index
            self.nodes[index] = decision
        return self.unique[decision]

    def select(self, guard: int, yes: int, no: int) -> int:
        self.budget.spend()
        if guard == _TRUE:
            return yes
        if guard == _FALSE:
            return no
        if yes == no:
            return yes
        key = (guard, yes, no)
        result = self.products.get(key)
        if result is None:
            choice = min(self.nodes[root].choice for root in key if root in self.nodes)
            low = self.select(*(self.edge(root, choice, False) for root in key))
            high = self.select(*(self.edge(root, choice, True) for root in key))
            result = self.node(choice, low, high)
            self.products[key] = result
        return result

    def edge(self, root: int, choice: int, yes: bool) -> int:
        node = self.nodes.get(root)
        if node is None or node.choice != choice:
            return root
        return node.yes if yes else node.no

    def union(self, left: int, right: int) -> int:
        return self.select(left, _TRUE, right)

    def intersection(self, left: int, right: int) -> int:
        return self.select(left, right, _FALSE)

    def evaluates(self, root: int, choices: tuple[bool, ...]) -> bool:
        while root in self.nodes:
            node = self.nodes[root]
            root = node.yes if choices[node.choice] else node.no
        return root == _TRUE

    def witness(self, root: int) -> tuple[tuple[int, bool], ...]:
        selected = []
        while root in self.nodes:
            node = self.nodes[root]
            yes = node.no == _FALSE
            selected.append((node.choice, yes))
            root = node.yes if yes else node.no
        if root != _TRUE:
            raise ValueError("no branch assignment witnesses this guarded fact")
        return tuple(selected)

    def used_nodes(self, roots: tuple[int, ...]) -> dict[int, _Decision]:
        used: dict[int, _Decision] = {}
        pending = list(roots)
        while pending:
            root = pending.pop()
            if root in self.nodes and root not in used:
                node = self.nodes[root]
                used[root] = node
                pending.extend((node.no, node.yes))
        return dict(sorted(used.items()))


@dataclass
class _State:
    reach: int
    routes: _RouteMap


@dataclass(frozen=True)
class _Shadow:
    diagram: _Diagram
    facts: dict[_Fact, int]
    work: int


def _fixture(choices: int, conflict: bool) -> tuple[Owner, Graph]:
    fields = tuple((f"{side}_{choice}",) for choice in range(choices)
                   for side in ("left", "right", "frame"))
    owner = Owner("board", fields=fields)
    nodes = []
    for choice in range(choices):
        following = f"choose_{choice + 1}" if choice + 1 < choices else "use_mirror_0"
        nodes.append(Node(f"choose_{choice}", successors=(f"grant_{choice}_no_0", f"grant_{choice}_yes_0")))
        for arm, sides in (("no", ("left", "right")), ("yes", ("right", "left"))):
            for at, (role, side) in enumerate(zip(("primary", "mirror"), sides, strict=True)):
                grant = f"grant_{choice}_{arm}_{at}"
                move = f"move_{choice}_{arm}_{at}"
                loan = Loan(grant, owner.name, Place(owner.name, (f"{side}_{choice}",)), "exclusive")
                after_move = f"grant_{choice}_{arm}_1" if at == 0 else following
                nodes.extend((
                    Node(grant, Borrow(loan), (move,)),
                    Node(move, Move(grant, f"{role}_{choice}"), (after_move,)),
                ))
    for choice in range(choices):
        following = f"use_mirror_{choice + 1}" if choice + 1 < choices else "finish"
        field = f"left_{choice}" if conflict and choice == choices - 1 else f"frame_{choice}"
        nodes.extend((
            Node(f"use_mirror_{choice}", Use(f"mirror_{choice}"), (f"probe_{choice}",)),
            Node(f"probe_{choice}", Access(Place(owner.name, (field,)), "write"), (f"use_primary_{choice}",)),
            Node(f"use_primary_{choice}", Use(f"primary_{choice}"), (following,)),
        ))
    nodes.append(Node("finish", Return("done")))
    return owner, Graph("choose_0", tuple(nodes))


def _merge_edge(
    diagram: _Diagram, target: _State, state: _State, guard: int, demanded: frozenset[str],
) -> None:
    target.reach = diagram.union(target.reach, diagram.intersection(state.reach, guard))
    for handle, routes in state.routes.items():
        if handle in demanded:
            target_routes = target.routes.setdefault(handle, {})
            for loan, present in routes.items():
                selected = diagram.intersection(present, guard)
                if selected != _FALSE:
                    target_routes[loan] = diagram.union(target_routes.get(loan, _FALSE), selected)


def _compact(owner: Owner, graph: Graph, work_limit: int) -> _Shadow:
    budget = _Budget(work_limit)
    diagram = _Diagram(budget)
    demanded: dict[str, frozenset[str]] = {}
    demand_after: dict[str, frozenset[str]] = {}
    for node in reversed(graph.nodes):
        budget.spend()
        demand_after[node.name] = frozenset().union(*(demanded[name] for name in node.successors))
        demanded[node.name] = _transfer_demand_backward(node, demand_after[node.name])
    inputs = {graph.entry: _State(_TRUE, {})}
    fields = {owner.name: frozenset(owner.fields)}
    facts: dict[_Fact, int] = {}
    uses = {node.event.name: node.name for node in graph.nodes if isinstance(node.event, Use)}
    choice = 0

    def record(fact: _Fact, guard: int) -> None:
        facts[fact] = diagram.union(facts.get(fact, _FALSE), guard)

    def conflicts(node: str, live: _RouteMap, place: Place, guard: int, via: Loan | None = None) -> None:
        for handle, routes in live.items():
            for loan, route_guard in routes.items():
                budget.spend()
                if loan == via or _overlap(place, loan.place, fields) == "no":
                    continue
                conflicting = diagram.intersection(guard, route_guard)
                if conflicting != _FALSE:
                    kind = "suspended-parent" if via is None else "conflicting-access"
                    record(Issue(node, kind, (loan.name,), loan.name, node, uses[handle], uses[handle]), conflicting)

    for node in graph.nodes:
        budget.spend()
        state = inputs.pop(node.name)
        match node.event:
            case Borrow(loan):
                conflicts(node.name, state.routes, loan.place, state.reach)
                state.routes[loan.name] = {loan: state.reach}
            case Move(source, target):
                state.routes[target] = state.routes.pop(source)
            case Access(place, "write", None, "stable"):
                conflicts(node.name, state.routes, place, state.reach)
            case Use(name):
                for loan, guard in state.routes[name].items():
                    conflicts(node.name, state.routes, loan.place, guard, loan)
                if name not in demand_after[node.name]:
                    for loan, guard in state.routes.pop(name).items():
                        record(Restoration(node.name, loan.name, loan.parent, loan.place), guard)
            case Return("done", (), None):
                if state.routes:
                    raise ValueError("guarded join fixture returned with live grants")
            case Nop():
                pass
            case _:
                raise ValueError("unsupported event in guarded join fixture")
        for handle in state.routes:
            if handle not in demand_after[node.name]:
                raise ValueError("guarded join fixture grants must end at a Use event")
        guards = (_TRUE,) * len(node.successors)
        if len(node.successors) == 2:
            guards = (diagram.node(choice, _TRUE, _FALSE), diagram.node(choice, _FALSE, _TRUE))
            choice += 1
        for successor, guard in zip(node.successors, guards, strict=True):
            target = inputs.setdefault(successor, _State(_FALSE, {}))
            _merge_edge(diagram, target, state, guard, demanded[successor])
    return _Shadow(diagram, facts, work_limit - budget.remaining)


def _bytes(value: object) -> int:
    return len(json.dumps(value, separators=(",", ":"), sort_keys=True).encode())


def _measure[T](operation: Callable[[], T]) -> tuple[T, dict[str, int]]:
    started = perf_counter_ns()
    value = operation()
    elapsed = perf_counter_ns() - started
    if tracemalloc.is_tracing():
        return value, {"time_ns": elapsed}
    tracemalloc.start()
    try:
        operation()
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    return value, {"time_ns": elapsed, "peak_python_bytes": peak}


def compare_correlated_joins(choices: int) -> dict[str, object]:
    """Run matching fixtures with and without a conditional owner write conflict."""
    if not 1 <= choices <= _MAX_CHOICES:
        raise ValueError(f"choose between 1 and {_MAX_CHOICES} branch choices")
    workloads: dict[str, object] = {}
    for conflict in (False, True):
        owner, graph = _fixture(choices, conflict)
        metrics: list[AnalysisMetrics] = []
        limits = Limits(paths=2 ** choices, work=_WORK)
        baseline, baseline_cost = _measure(partial(analyze, (owner,), graph, limits, on_metrics=metrics.append))
        shadow, shadow_cost = _measure(partial(_compact, owner, graph, _WORK))
        by_choices: dict[tuple[bool, ...], tuple[Issue | Restoration, ...]] = {}
        witness: Issue | None = None
        conflict_paths = 0
        for path in baseline.paths:
            row = tuple(f"grant_{choice}_yes_0" in path.nodes for choice in range(choices))
            facts: tuple[_Fact, ...] = (*path.issues, *path.restorations)
            projected = {fact for fact, root in shadow.facts.items() if shadow.diagram.evaluates(root, row)}
            if path.outcome != "done" or path.returned_loans or path.retained_loans or projected != set(facts):
                raise ValueError(f"guarded join disagrees with baseline on {row}")
            if row in by_choices or len(path.restorations) != 2 * choices:
                raise ValueError(f"baseline did not retain exact grants on {row}")
            by_choices[row] = facts
            if path.issues:
                [witness] = path.issues
                if not conflict or row[-1] or witness.kind != "suspended-parent":
                    raise ValueError(f"unexpected conflict on {row}")
                conflict_paths += 1
            elif conflict and not row[-1]:
                raise ValueError(f"missing branch-dependent conflict on {row}")
        if len(by_choices) != 2 ** choices:
            raise ValueError("fixture did not visit all independent branch assignments")
        # Full rows are re-expanded only for this differential check. Both
        # witness sizes encode the same issue and restoration facts.
        nodes = shadow.diagram.used_nodes(tuple(shadow.facts.values()))
        plain_witness = [(row, [asdict(fact) for fact in facts]) for row, facts in by_choices.items()]
        compact_witness = {
            "nodes": {key: asdict(node) for key, node in nodes.items()},
            "facts": [(asdict(fact), guard) for fact, guard in shadow.facts.items()],
        }
        case = {
            "cfg_nodes": len(graph.nodes),
            "verdict": "conflict" if witness else "no-conflict",
            "path_projections_checked": len(by_choices),
            "conflict_paths": conflict_paths,
            "restorations_per_path": 2 * choices,
            "baseline": {
                **asdict(metrics[0]),
                **baseline_cost,
                "witness_bytes": _bytes(plain_witness),
            },
            "guarded": {
                **shadow_cost,
                "work": shadow.work,
                "visited_nodes": len(graph.nodes),
                "allocated_decision_nodes": len(shadow.diagram.nodes),
                "witness_decision_nodes": len(nodes),
                "witness_bytes": _bytes(compact_witness),
            },
        }
        if witness is not None:
            [route] = [fact for fact in shadow.facts
                       if isinstance(fact, Restoration) and fact.loan in witness.resources]
            case["conflict"] = {
                **asdict(witness),
                "branch_choices": [
                    {"node": f"choose_{index}", "taken": "yes" if yes else "no"}
                    for index, yes in shadow.diagram.witness(shadow.facts[witness])
                ],
                "restoration": asdict(route),
            }
        workloads["conflict" if conflict else "disjoint"] = case
    return {"endpoint": "loan-graph-diagnostic", "choices": choices, "workloads": workloads}
