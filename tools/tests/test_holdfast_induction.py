# SPDX-License-Identifier: Apache-2.0
"""Strong natural induction with scoped decrease proofs and kernel replay."""

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from tests.test_holdfast_elaborate import (
    _NAT,
    Form,
    _assert,
    _binary,
    _block_stmts,
    _call,
    _contract,
    _Fixture,
    _if_stmt,
    _natural,
    _refuses,
    _tuple,
    _variable,
)
from toolchain import assurance_presets, elaborate, packages, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError


def _guarded(step: Form, *, reverse: bool = False) -> _Fixture:
    fixture = _Fixture("Guarded")
    n, zero, one = _variable("n"), _natural(0), _natural(1)
    goal = _binary("==", zero, zero)
    recursive = _block_stmts(_assert(goal, by=_call("CountDown", step)))
    base = _block_stmts(_assert(goal))
    then_branch, else_branch = (base, recursive) if reverse else (recursive, base)
    fixture.theorem("CountDown", (("n", _NAT),), goal, _if_stmt(_binary("<=", one, n), then_branch, else_branch),
                    contracts=(_contract("decreases", n),))
    return fixture


def _decrease() -> None:
    n = _variable("n")
    circular = _Fixture("Circular")
    impossible = _binary("==", n, _binary("+", n, _natural(1)))
    circular.theorem("Bad", (("n", _NAT),), impossible, _assert(impossible, by=_variable("Bad")))
    _refuses(circular, "type", "must be a direct call")
    step = _call("Nat.SaturatingSub", n, _natural(1))
    gallina = elaborate.elaborate(*_guarded(step).response()).gallina
    ensure("holdfast_affine_ltb_refute" in gallina and not solver_ledger.ledger(gallina),
           "recursive call lost its checked strict bound")
    for invalid in (n, _call("Succ", n)):
        _refuses(_guarded(invalid), "type", "strictly decreases")
    _refuses(_guarded(step, reverse=True), "type", "strictly decreases")


def _replay() -> None:
    source = (TOOLS.parent / "stdlib/math/arithmetic/TriangularNumbers.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        for old, new, reason in (
            (b"decreases left + right", b"", "structurally smaller"),
            (b"decreases left + right", b"decreases left", "strictly decreases"),
            (b"SumToAddition(right, k)", b"SumToAddition(right, Succ(k))", "strictly decreases"),
            (b"SumToClosedForm(k)", b"SumToClosedForm(n)", "strictly decreases"),
            (b"n * (n + 1)", b"n * (n + 2)", "does not establish"),
        ):
            ensure(old in source, f"missing induction mutation: {old!r}")
            with raises(HoldFastError) as failure:
                check(source.replace(old, new))
            error = failure.exception
            ensure(error.kind == "type" and reason in error.message and error.line > 0,
                   f"wrong refusal after {old!r} became {new!r}: {error}")

    module = elaborate.gallina_module_name("Math.TriangularNumbers")
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, "induction used a solver assumption")
    checks = f"""Import {module}.
Example triangle : forall n, 2 * holdfast_d0_SumTo n = n * (n + 1) := holdfast_d1_SumToClosedForm.
Example split : forall a b, holdfast_d0_SumTo (a + b) = holdfast_d0_SumTo a + holdfast_d0_SumTo b + a * b :=
    holdfast_d2_SumToAddition.
Print Assumptions triangle.
Print Assumptions split.
"""
    rocq_cache.replay_gallina("Induction", gallina, checks, expected_reports=2, audit_module=module, entries=entries)


def _client() -> None:
    source = (TOOLS.parent / "stdlib/math/arithmetic/TriangularNumbers.hf").read_bytes()
    client = b"""module Triangles;
import Math.TriangularNumbers;
public lemma DoubleTriangle(Nat n)
    ensures TriangularNumbers.SumTo(n + n) == TriangularNumbers.SumTo(n) + TriangularNumbers.SumTo(n) + n * n
proof by TriangularNumbers.SumToAddition(n, n);
"""
    guard = _guarded(_call("Nat.SaturatingSub", _variable("n"), _natural(1))).response()[0] + b"""
public lemma Stride(Nat step, Nat n)
    requires 0 < step
    decreases n
    ensures 0 < step
proof {
    if (step <= n) {
        let smaller = Stride(step, n - step);
        assert 0 < step by smaller;
    } else {
        assert 0 < step;
    }
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        def parse(program: bytes) -> object:
            return parser.parse_source(compiled, program, surface=True)

        imported = elaborate.elaborate_package([(src, parse(src)) for src in (source, client)])["Triangles"].gallina
        guarded = elaborate.elaborate(guard, parse(guard)).gallina
        missing = guard.replace(b"requires 0 < step", b"requires 0 <= step")
        with raises(HoldFastError) as failure:
            elaborate.elaborate(missing, parse(missing))
        ensure("strictly decreases" in failure.exception.message, "a zero stride must fail at the recursive call")
    batch = rocq_cache.BatchChecker()
    for name, module, gallina in (
        ("Triangles", "HoldFastPackage_" + b"Triangles".hex(), imported),
        ("Guarded", elaborate.gallina_module_name("Guarded"), guarded),
    ):
        entries = solver_ledger.ledger(gallina)
        exports = solver_ledger.math_exports(gallina)
        ensure(bool(exports) and not entries, f"missing assumption-free proofs in {name}")
        checks = "".join(f"Print Assumptions {module}.{export}.\n" for export in exports)
        rocq_cache.replay_gallina(name, gallina, checks, expected_reports=len(exports),
                                  audit_module=module, entries=entries, batch=batch)
    batch.verify_all()


def _nested(size: int, *, grow: bool = False) -> _Fixture:
    fixture = _Fixture("Nested")
    names = ("a", "b", "c", "d", "e")[:size]
    measures = [_variable(name) for name in names]
    step = list(measures)
    if grow:
        step[0] = _call("Succ", measures[0])
    one = _natural(1)
    step[-1] = _call("Nat.SaturatingSub", measures[-1], one)
    goal = _binary("==", measures[0], measures[0])
    descend = _block_stmts(_assert(goal, by=_call("Descend", *step)))
    fixture.theorem("Descend", tuple((name, _NAT) for name in names), goal,
                    _if_stmt(_binary("<=", one, measures[-1]), descend, _block_stmts(_assert(goal))),
                    contracts=(_contract("decreases", _tuple(*measures)),))
    return fixture


def _order() -> None:
    for size in (2, 3, 4):
        gallina = elaborate.elaborate(*_nested(size).response()).gallina
        ensure(gallina.count("{struct ") >= size and not solver_ledger.ledger(gallina),
               "each coordinate needs an induction hypothesis")
        _refuses(_nested(size, grow=True), "type", "strictly decreases")
    _refuses(_nested(5), "limit", "at most four")


def _row_walk() -> None:
    source = (TOOLS.parent / "examples/proofs/RowWalk.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        for old, new, reason in (
            (b"(rows, cells)", b"(cells, rows)", "strictly decreases"),
            (b"(rows, cells)", b"rows + cells", "strictly decreases"),
            (b"Remaining(rows, c, width)", b"Remaining(rows, Succ(c), width)", "strictly decreases"),
            (b"Remaining(r, width, width)", b"Remaining(Succ(r), width, width)", "strictly decreases"),
            (b"(rows, cells)", b"(rows, true)", ""),
            (b"decreases rows", b"decreases (rows, width)", "structural parameter"),
            (b"rows * width + cells", b"rows * width + cells + 1", ""),
        ):
            ensure(old in source, f"missing cursor mutation {old!r}")
            with raises(HoldFastError, msg=f"accepted {new!r}") as failure:
                check(source.replace(old, new))
            error = failure.exception
            ensure(error.kind == "type" and error.line > 0 and reason in error.message, str(error))

    module = elaborate.gallina_module_name("RowWalk")
    checks = f"""Import {module}.
Example count_cells : forall r c w, holdfast_d0_FullRows r w + c = r * w + c :=
    holdfast_d1_Remaining.
Print Assumptions count_cells.
"""
    batch = rocq_cache.BatchChecker()
    rocq_cache.replay_gallina("RowWalk", gallina, checks, expected_reports=1, audit_module=module, batch=batch)
    for size in (3, 4):
        nested = elaborate.elaborate(*_nested(size).response()).gallina
        name = elaborate.gallina_module_name("Nested")
        rocq_cache.replay_gallina(f"Nested{size}", nested, f"Print Assumptions {name}.holdfast_d0_Descend.",
                                  expected_reports=1, audit_module=name, batch=batch)
    batch.verify_all()


def _raster() -> None:
    root = TOOLS.parent
    with temporary_directory() as directory:
        lock = directory / "raster.lock"
        packages.lock_package(root, root, "raster", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            root, root, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"linked induction replay failed: {report.violations}")
        checked = {(claim.module, claim.declaration) for claim in report.claims
                   if claim.establishing_outcome == "kernel-proof"}
        ensure(checked == {("Math.GridTraversal", "CellCount"), ("Raster.Scan", "Fits")}, str(checked))
    provider = (root / "stdlib/math/grid-traversal/GridTraversal.hf").read_bytes()
    client = (root / "examples/library-clients/raster/Scan.hf").read_bytes()
    with parser.cached_build(root) as compiled:
        def parse(program: bytes) -> object:
            return parser.parse_source(compiled, program, surface=True)

        for old, new in ((b"clipped <= width", b"clipped <= width + 1"),
                         (b"pixels(i, width)", b"pixels(i, width + 1)")):
            changed = client.replace(old, new)
            with raises(HoldFastError, msg=f"accepted {new!r}") as failure:
                elaborate.elaborate_package([(provider, parse(provider)), (changed, parse(changed))])
            ensure(failure.exception.kind == "type" and failure.exception.line > 0, str(failure.exception))


def cases() -> list[Case]:
    return [
        Case("strict decrease respects the selected guard", _decrease),
        Case("induction over a sum and swapped parameters", _replay, lane="toolchain"),
        Case("imported induction theorem and guarded recursion", _client, lane="toolchain"),
        Case("lexicographic prefix and depth controls", _order),
        Case("nested induction with an unbounded reset and strict descent", _row_walk, lane="toolchain"),
        Case("locked raster client of a quantified traversal law", _raster, lane="toolchain"),
    ]
