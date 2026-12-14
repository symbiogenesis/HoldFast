# SPDX-License-Identifier: Apache-2.0
"""Strong natural induction with scoped decrease proofs and kernel replay."""

from tests.harness import TOOLS, Case, ensure, raises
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
    _variable,
)
from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError


def _guarded(step: Form, *, reverse: bool = False) -> _Fixture:
    fixture = _Fixture("Guarded")
    n, zero, one = _variable("n"), _natural(0), _natural(1)
    goal = _binary("==", zero, zero)
    recursive = _block_stmts(_assert(goal, by=_call("CountDown", step)))
    base = _block_stmts(_assert(goal))
    yes, no = (base, recursive) if reverse else (recursive, base)
    fixture.theorem("CountDown", (("n", _NAT),), goal, _if_stmt(_binary("<=", one, n), yes, no),
                    contracts=(_contract("decreases", n),))
    return fixture


def _decrease() -> None:
    n = _variable("n")
    step = _call("Nat.SaturatingSub", n, _natural(1))
    gallina = elaborate.elaborate(*_guarded(step).response()).gallina
    ensure("holdfast_affine_ltb_refute" in gallina and not solver_ledger.ledger(gallina),
           "recursive call lost its checked strict bound")
    for invalid in (n, _call("Succ", n)):
        _refuses(_guarded(invalid), "type", "strictly decreases")
    _refuses(_guarded(step, reverse=True), "type", "strictly decreases")


def _replay() -> None:
    source = (TOOLS.parent / "examples/induction.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        for old, new, reason in (
            (b"decreases left + right", b"", "structurally smaller"),
            (b"decreases left + right", b"decreases left", "strictly decreases"),
            (b"SplitTriangle(right, k)", b"SplitTriangle(right, Succ(k))", "strictly decreases"),
            (b"Triangle(k)", b"Triangle(n)", "strictly decreases"),
            (b"n * (n + 1)", b"n * (n + 2)", "does not establish"),
        ):
            ensure(old in source, f"missing induction mutation: {old!r}")
            with raises(HoldFastError) as failure:
                check(source.replace(old, new))
            error = failure.exception
            ensure(error.kind == "type" and reason in error.message and error.line > 0,
                   f"wrong refusal after {old!r} became {new!r}: {error}")

    module = elaborate.gallina_module_name("Induction")
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, "induction used a solver assumption")
    checks = f"""Import {module}.
Example triangle : forall n, 2 * holdfast_d0_SumTo n = n * (n + 1) := holdfast_d1_Triangle.
Example split : forall a b, holdfast_d0_SumTo (a + b) = holdfast_d0_SumTo a + holdfast_d0_SumTo b + a * b :=
    holdfast_d2_SplitTriangle.
Print Assumptions triangle.
Print Assumptions split.
"""
    rocq_cache.replay_gallina("Induction", gallina, checks, expected_reports=2, audit_module=module, entries=entries)


def _client() -> None:
    source = (TOOLS.parent / "examples/induction.hf").read_bytes()
    client = b"""module Triangles;
import Induction;
public lemma DoubleTriangle(Nat n)
    ensures Induction.SumTo(n + n) == Induction.SumTo(n) + Induction.SumTo(n) + n * n
proof by Induction.SplitTriangle(n, n);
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


def cases() -> list[Case]:
    return [
        Case("strict decrease respects the selected guard", _decrease),
        Case("induction over a sum and swapped parameters", _replay, lane="toolchain"),
        Case("imported induction theorem and guarded recursion", _client, lane="toolchain"),
    ]
