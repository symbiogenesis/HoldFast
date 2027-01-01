# SPDX-License-Identifier: Apache-2.0
"""Check production region answers independently of their fixed-point implementation."""

from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import loan_saturation, loans, parser, regions


def _refuses(solver: regions.RegionSolver, solution: regions.RegionSolution) -> None:
    with raises(RuntimeError) as refused:
        loan_saturation.verify_region_loans(solver, solution)
    ensure("Unable to unify" in str(refused.exception), str(refused.exception))


def _region_tables() -> None:
    solver = regions.RegionSolver(
        successors={"entry": ("write", "exit"), "write": ("exit",), "exit": ()},
        origins=(regions.Origin("r"), regions.Origin("tmp"), regions.Origin("result", "param")),
        origin_loans=(regions.OriginLoan("entry", "r", "view"),),
        subset_edges=(
            regions.SubsetEdge("write", "r", "tmp"),
            regions.SubsetEdge("write", "tmp", "result"),
        ),
        origin_uses={"exit": ("r",)},
        invalidations={"write": ("view",)},
    )
    solved = solver.solve()
    ensure("r" not in solved.live_origins_at("entry") and "r" in solved.live_origins_at("write"),
           "the definition should block backward flow only on its own entry")
    ensure(("r", "result") in solved.subset_at("exit") and ("r", "tmp") not in solved.subset_at("exit"),
           "the transitive subset must survive the loss of the intermediate origin")
    ensure(len(solved.conflicts) == 1, "a live invalidation should conflict")
    loan_saturation.verify_region_loans(solver, solved)
    solver.invalidations.clear()
    _refuses(solver, solved)
    solved = solver.solve()
    solved._live_loans["write"] = frozenset()
    _refuses(solver, solved)
    solved = solver.solve()
    solved._subsets["exit"] = frozenset()
    _refuses(solver, solved)
    solved = solver.solve()
    solver.origin_uses.clear()
    _refuses(solver, solved)


def _circulation() -> None:
    solver = regions.RegionSolver(successors={"entry": ("back",), "back": ("entry",)})
    solved = solver.solve()
    # Both counterfeit tables are closed under propagation around the loop.
    for name in ("entry", "back"):
        solved._live_origins[name] = frozenset({"a", "b"})
    _refuses(solver, solved)
    solver.add_origin_use("entry", "a")
    solver.add_origin_use("entry", "b")
    solved = solver.solve()
    for name in ("entry", "back"):
        solved._subsets[name] = frozenset({("a", "b")})
    _refuses(solver, solved)


def _region_graph() -> None:
    owners = (loans.Owner("map", borrowed=True, origin="a", mode="exclusive"),)
    slot = loans.Place("map")
    graph = loans.Graph(
        "entry",
        (
            loans.Node("entry", loans.Borrow(loans.Loan("val", "map", slot, "exclusive", origin="a")),
                       ("found", "missing")),
            loans.Node("found", loans.Return("Found", ("val",), origin="a")),
            loans.Node("missing", loans.Access(slot, "write"), ("end",)),
            loans.Node("end", loans.Return("Missing")),
        ),
        return_origin="a",
    )
    raw = loans.analyze(owners, graph)
    ensure(len(raw.paths) == 2 and not any(path.issues for path in raw.paths), "conditional loan fixture")
    ensure(loans.analyze(owners, graph, replay_regions=True) == raw, "region validation changed the report")
    solve = regions.RegionSolver.solve

    def omit(solver: regions.RegionSolver) -> regions.RegionSolution:
        result = solve(solver)
        result._live_origins["found"] = frozenset()
        return result

    with patch.object(regions.RegionSolver, "solve", omit), raises(RuntimeError) as refused:
        loans.analyze(owners, graph, replay_regions=True)
    ensure("Unable to unify" in str(refused.exception), str(refused.exception))


def _rebound() -> regions.RegionSolver:
    return regions.RegionSolver(
        successors={"entry": ("save",), "save": ("new",), "new": ("restore",), "restore": ("ret",)},
        origins=(regions.Origin("fresh", "hrtb"), regions.Origin("a"), regions.Origin("b"),
                 regions.Origin("outer", "param")),
        origin_loans=(regions.OriginLoan("new", "a", "local"),),
        subset_edges=(
            regions.SubsetEdge("entry", "fresh", "a"),
            regions.SubsetEdge("save", "a", "b"),
            regions.SubsetEdge("restore", "b", "a"),
            regions.SubsetEdge("ret", "a", "outer"),
        ),
    )


def _revisit() -> None:
    solved = _rebound().solve()
    ensure("a" not in solved.live_origins_at("new"), "the first lifetime must end before the restore")
    ensure(len(solved.hrtb_escapes) == 1 and solved.hrtb_escapes[0].witness.origin_chain ==
           ("fresh", "a", "b", "a", "outer"), "rebinding the same local hid an escaping origin")


def _diagnostics() -> None:
    solver = _rebound()
    solved = solver.solve()
    loan_saturation.verify_region_loans(solver, solved)
    solved.hrtb_escapes = ()
    solved.diagnostics = ()
    _refuses(solver, solved)
    solver = regions.RegionSolver(
        origins=(regions.Origin("a", "param"), regions.Origin("b", "param"),
                 regions.Origin("c", "param"), regions.Origin("h", "hrtb", frozenset())),
        declared_outlives=(("a", "b"), ("b", "c")),
        subset_edges=(regions.SubsetEdge("entry", "c", "a"),),
        origin_uses={"entry": ("h",)},
    )
    solved = solver.solve()
    ensure(len(solved.outlives_errors) == 3 and len(solved.hrtb_escapes) == 1,
           "the reverse direction and the out-of-scope use must fail")
    loan_saturation.verify_region_loans(solver, solved)
    with patch.object(regions.RegionSolution, "can_outlive", return_value=True):
        _refuses(solver, solved)
    solver.add_declared_outlives("c", "a")
    _refuses(solver, solved)


def _parsed() -> None:
    source = (TOOLS / "tests/fixtures/exclusive-conditional-return.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)
    name = "PickFirstOrMutate"
    lowered = loans.lower_function(tree, name)
    ensure(lowered.graph.return_origin == "'a" and any(
        isinstance(node.event, loans.Borrow) for node in lowered.graph.nodes
    ), "the source projection dropped the region or borrow")
    report = loans.analyze_function(tree, name, replay_regions=True)
    ensure(len(report.paths) == 2 and report == loans.analyze_function(tree, name),
           "region replay must cover both branches of the source return")


def cases() -> list[Case]:
    return [
        Case("check both arms of a parsed conditional return", _parsed, lane="toolchain"),
        Case("a rebound local still carries a saved higher-ranked origin", _revisit),
        Case("higher-ranked and parameter diagnostic endpoints replay", _diagnostics, lane="toolchain"),
        Case("region answers depend on uses, live endpoints and invalidations", _region_tables, lane="toolchain"),
        Case("cyclic liveness and subset tables need supporting facts", _circulation, lane="toolchain"),
        Case("the analyzer validates the region solution it consumes", _region_graph, lane="toolchain"),
    ]
