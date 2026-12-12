# SPDX-License-Identifier: Apache-2.0
"""Compare loan disclosure certificates with a permutation-cover oracle."""

from dataclasses import replace
from functools import partial
from itertools import combinations, permutations, product

from tests.harness import Case, ensure, raises
from tests.test_holdfast_graded import _replay
from toolchain.loan_disclosure import (
    MAX_ROUTES,
    Disclosure,
    replay,
    ring_batch_tag,
    ring_close_order,
    synthesize,
)

type Edges = tuple[tuple[str, str], ...]
type Routes = dict[str, Edges]


def _accepts(order: tuple[str, ...], edges: Edges) -> bool:
    return all(order.index(child) < order.index(parent) for child, parent in edges)


def _check_assigned_orders(handles: tuple[str, ...], routes: Routes, answer: Disclosure) -> None:
    ensure(set(answer.tags) == set(routes), "a route was lost or invented")
    for name, edges in routes.items():
        order = answer.schedules[answer.tags[name]]
        ensure(sorted(order) == sorted(handles), f"incomplete close order on {name}")
        ensure(_accepts(order, edges), f"parent closed before its child on {name}")


def _exhaustive_small_routes() -> None:
    handles = ("a", "b", "c")
    orders = tuple(permutations(handles))
    possible_edges = tuple((left, right) for left in handles for right in handles if left != right)
    admissible: dict[Edges, frozenset[int]] = {}
    for size in range(len(possible_edges) + 1):
        for edges in combinations(possible_edges, size):
            legal = frozenset(i for i, order in enumerate(orders) if _accepts(order, edges))
            if legal:
                admissible[edges] = legal
    ensure(len(admissible) == 25, "expected all 25 labeled DAGs, including transitive edges")
    candidate_covers = [frozenset(c) for size in range(1, 4) for c in combinations(range(len(orders)), size)]
    checked = 0
    for count in range(1, 4):
        for family in combinations(admissible, count):
            routes = {str(i): edges for i, edges in enumerate(family)}
            legal_by_name = {name: admissible[edges] for name, edges in routes.items()}
            minimum = next(len(c) for c in candidate_covers if all(c & legal for legal in legal_by_name.values()))
            answer = synthesize(handles, routes)
            ensure(len(answer.schedules) == minimum, f"non-minimal result for {routes}")
            _check_assigned_orders(handles, routes, answer)

            minimal_bad: set[frozenset[str]] = set()
            for size in range(2, count + 1):
                for group in combinations(routes, size):
                    common = frozenset.intersection(*(legal_by_name[name] for name in group))
                    if not common and not any(bad.issubset(group) for bad in minimal_bad):
                        minimal_bad.add(frozenset(group))
            reported_bad = {frozenset(group) for group in answer.obstructions}
            ensure(reported_bad == minimal_bad, f"incorrect minimal obstructions for {routes}")
            replay(handles, routes, answer)
            checked += 1
    ensure(checked == 2625, "incomplete small-family census")


def _fano_obstructions() -> None:
    names = tuple(str(i) for i in range(7))
    lines = tuple((names[i], names[(i + 1) % 7], names[(i + 3) % 7]) for i in range(7))
    handles = tuple(f"h{i}_{j}" for i in range(7) for j in range(3))
    by_name: dict[str, list[tuple[str, str]]] = {name: [] for name in names}
    for i, line in enumerate(lines):
        for j, name in enumerate(line):
            by_name[name].append((handles[3 * i + j], handles[3 * i + (j + 1) % 3]))
    routes = {name: tuple(edges) for name, edges in by_name.items()}
    for edges in routes.values():
        ensure(len({endpoint for edge in edges for endpoint in edge}) == 6, "route must be a three-edge matching")
    for bits in product(range(2), repeat=len(names)):
        colors = dict(zip(names, bits, strict=True))
        ensure(any(len({colors[v] for v in line}) == 1 for line in lines), "the Fano plane admitted two tags")
    answer = synthesize(handles, routes)
    ensure(len(answer.schedules) == 3, "Fano restoration needs exactly three public outcomes")
    ensure({frozenset(group) for group in answer.obstructions} == {frozenset(line) for line in lines},
           "pairwise checks miss all seven obstructions")
    _check_assigned_orders(handles, routes, answer)
    replay(handles, routes, answer)


def _mutated_certificates() -> None:
    handles = ("a", "b", "c")
    routes: Routes = {"x": (("a", "b"),), "y": (("b", "c"),), "z": (("c", "a"),)}
    good = synthesize(handles, routes)
    replay(handles, routes, good)
    unsafe_orders = list(good.schedules)
    unsafe_orders[good.tags["x"]] = ("b", "a", "c")
    mutations = (
        replace(good, schedules=tuple(unsafe_orders)),
        replace(good, schedules=(("a", "a", "c"), *good.schedules[1:])),
        replace(good, tags={"x": 0, "y": 0}),
        replace(good, tags={**good.tags, "x": -1}),
        replace(good, tags={"x": 0, "y": 1, "z": 2}, schedules=(handles, ("b", "c", "a"), ("c", "a", "b"))),
        replace(good, obstructions=()),
        replace(good, obstructions=(("x", "y"),)),
    )
    for mutation in mutations:
        with raises(ValueError, msg=f"accepted forged disclosure {mutation}"):
            replay(handles, routes, mutation)

    compatible = {"x": routes["x"], "y": routes["y"]}
    shared = synthesize(handles, compatible)
    with raises(ValueError, msg="accepted an obstruction despite a common schedule"):
        replay(handles, compatible, replace(shared, obstructions=(("x", "y"),)))
    with raises(ValueError, msg="accepted a shared schedule with a reversed dependency"):
        replay(handles, compatible, replace(shared, schedules=(("c", "a", "b"),)))


def _two_edge_reduction() -> None:
    originals = ("a", "b", "c", "d")
    for triples in (
        (("a", "b", "c"), ("c", "b", "d")),
        (("a", "b", "c"), ("b", "a", "c")),
    ):
        has_order = any(
            all((order.index(a) < order.index(b)) == (order.index(b) < order.index(c)) for a, b, c in triples)
            for order in permutations(originals)
        )
        handles = list(originals)
        routes: Routes = {}
        for i, (a, b, c) in enumerate(triples):
            p, q = f"p{i}", f"q{i}"
            handles.extend((p, q))
            for j, (x, y) in enumerate(((a, b), (b, c))):
                routes[f"{i}_{j}_up"] = ((x, y), (p, q))
                routes[f"{i}_{j}_down"] = ((y, x), (q, p))
        answer = synthesize(tuple(handles), routes)
        ensure((len(answer.schedules) == 2) == has_order, f"wrong two-edge threshold for {triples}")
        _check_assigned_orders(tuple(handles), routes, answer)
        replay(tuple(handles), routes, answer)


def _batch_against_explicit_routes() -> None:
    handles = tuple(f"{ring}:{position}" for ring in range(2) for position in range(3))
    routes: Routes = {}
    for children in product(range(3), repeat=2):
        edges = tuple((f"{i}:{c}", f"{i}:{(c + 1) % 3}") for i, c in enumerate(children))
        routes[str(children)] = edges
        cut = ring_batch_tag(3, children)
        order = tuple(f"{i}:{p}" for i in range(2) for p in ring_close_order(3, cut))
        ensure(_accepts(order, edges), "the specialized decoder closed a parent early")
    ensure(len(synthesize(handles, routes).schedules) == 3, "general solver disagrees on the nine-route product")
    wide = 1 << 100
    ensure(ring_batch_tag(wide, (0, 1, 2)) == 3, "the final candidate must be available")
    ensure(ring_batch_tag(wide, (wide - 1, 0, 0)) == 1, "large and repeated positions hid the first free cut")
    for children in product(range(6), repeat=3):
        labels = tuple(min(child, 3) for child in children)
        cut = ring_batch_tag(6, labels)
        ensure(cut not in children and cut == ring_batch_tag(6, children), "capping local labels changed the cut")
    for width, invalid in ((3, ()), (2, (0, 1)), (2, (2,)), (2, (-1,))):
        with raises(ValueError, msg="accepted an out-of-domain ring batch"):
            ring_batch_tag(width, invalid)


def _interface_domain() -> None:
    empty = synthesize((), {"empty": ()})
    ensure(empty.schedules == ((),), "empty inventory on a feasible return requires one empty script")
    replay((), {"empty": ()}, empty)
    invalid: tuple[tuple[tuple[str, ...], Routes], ...] = (
        ((), {}), (("x", "x"), {"r": ()}), (("x",), {"r": (("absent", "x"),)}),
        (("x", "y"), {"cyclic": (("x", "y"), ("y", "x"))}),
        ((), {str(i): () for i in range(MAX_ROUTES + 1)}),
    )
    for handles, routes in invalid:
        with raises(ValueError, msg="published a result outside the finite model or search limit"):
            synthesize(handles, routes)


def cases() -> list[Case]:
    return [
        Case("minimum disclosure agrees with permutation cover on every small route family", _exhaustive_small_routes),
        Case("three tags suffice for seven pairwise compatible hidden routes", _fano_obstructions),
        Case("disclosure replay rejects unsafe, nonoptimal and forged certificates", _mutated_certificates),
        Case("two-edge matching routes preserve satisfiable and unsatisfiable betweenness", _two_edge_reduction),
        Case("joint ring decoder agrees with explicit independent routes", _batch_against_explicit_routes),
        Case("disclosure synthesis checks the public inventory and private feasibility", _interface_domain),
        Case("ranked outcomes are exact for complete operational cleanup", partial(
            _replay, "loan_disclosure", "LoanDisclosure",
            ("complete_cleanup_exact", "tagged_cleanup_exact", "ranked_tag_schedules_exact",
             "missing_prerequisite_prevents_completion"), ("loan_restoration_interface",),
        ), lane="toolchain"),
        Case("infeasible cleanup has a witness bounded by the public inventory", partial(
            _replay, "loan_disclosure_obstruction", "LoanDisclosureObstruction",
            ("bounded_cleanup_obstruction", "three_cycle_pairs_replay", "three_cycle_has_no_common_cleanup"),
            ("loan_restoration_interface", "loan_disclosure"),
        ), lane="toolchain"),
        Case("matching routes realize finite hypergraph obstructions", partial(
            _replay, "loan_disclosure_cycles", "LoanDisclosureCycles",
            ("pooled_schedule_iff_no_whole_edge", "single_route_arcs_form_matching", "single_route_has_no_self_arc"),
        ), lane="toolchain"),
        Case("one-bit disclosure has a sharp threshold at two disjoint edges per route", partial(
            _replay, "loan_disclosure_betweenness", "LoanDisclosureBetweenness",
            ("one_edge_two_orders", "gadget_has_two_disjoint_edges", "two_order_matching_reduction"),
        ), lane="toolchain"),
        Case("joint ring batches have exact minimum tag counts", partial(
            _replay, "loan_disclosure_batch", "LoanDisclosureBatch",
            ("encode_fresh", "diagonal_table_covers", "small_table_fails", "joint_tag_alphabet_exact",
             "capped_labels_suffice", "optimal_table_needs_distinct_labels"),
            ("loan_disclosure_cycles",),
        ), lane="toolchain"),
        Case("postencoding optimal local cleanup tags is injective", partial(
            _replay, "loan_disclosure_factorization", "LoanDisclosureFactorization",
            ("minimum_alphabet_separates", "project_joint_cleanup", "postencoding_injective_on_realizable_tuples"),
            ("loan_restoration_interface", "loan_disclosure"),
        ), lane="toolchain"),
    ]
