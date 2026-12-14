# SPDX-License-Identifier: Apache-2.0
"""Natural subtraction must distinguish reduction from proved equalities."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.elaborate import _Elaborator
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import _NAT, _app, _apps, _constant, _term


def _conversion() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b"module Conversion;"))
    n = elab.fresh(_NAT)
    zero = _term("nat", value=0)
    successor = _app(_constant("Succ"), n)
    base = _apps(_constant("-"), n, zero)
    peeled = _apps(_constant("-"), successor, _term("nat", value=1))
    ensure(not elab.convertible(base, n), "a symbolic subtraction lost its match on the minuend")
    ensure(elab.whnf(peeled) == base, "peeling successors skipped the remaining symbolic subtraction")
    ensure(elab.whnf(_apps(_constant("-"), successor, zero)) == successor, "visible successor did not reduce")


def _subtraction_replay() -> None:
    source = b"""module Subtraction;
public theorem Predecessor(Nat n)
    ensures Succ(n) - 1 == n
proof { assert Succ(n) - 1 == n; }
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        with raises(HoldFastError) as failure:
            check(b"""module Transport;
public definition Vec<Nat, n> Bad(Nat n, Vec<Nat, (n - 0)> items) => items;
""")
        ensure(failure.exception.kind == "type" and "definitionally equal" in failure.exception.message,
               f"wrong refusal for a missing dependent transport: {failure.exception}")
    module = elaborate.gallina_module_name("Subtraction")
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, "subtraction proof used a solver assumption")
    rocq_cache.replay_gallina(
        "Subtraction", gallina,
        f"Example checked : forall n, S n - 1 = n := {module}.holdfast_d0_Predecessor.\nPrint Assumptions checked.\n",
        expected_reports=1, audit_module=module, entries=entries,
    )


def cases() -> list[Case]:
    return [
        Case("symbolic subtraction stops on an unknown minuend", _conversion),
        Case("predecessor proof and dependent refusal", _subtraction_replay, lane="toolchain"),
    ]
