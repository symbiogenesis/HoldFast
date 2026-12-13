# SPDX-License-Identifier: Apache-2.0
"""Check that type indices under zero-grade promotion stay in scope."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache
from toolchain.ast import HoldFastError

_SOURCE = b"""// SPDX-License-Identifier: Apache-2.0
module GradedDependencies;

record Box<T, grade q : NatExact>(T Value @ q);

definition Vec<Nat, (Box<Nat, 0>(n).Value)> Keep(
    Nat n @ NatExact(0, 0),
    Nat unused @ NatExact(0, 0),
    Vec<Nat, (Box<Nat, 0>(n).Value)> values @ NatExact(1, 0)
) => values;

definition Vec<Nat, (Box<Nat, 0>(m).Value)> Relay(
    Nat m @ NatExact(0, 0),
    Vec<Nat, (Box<Nat, 0>(m).Value)> items @ NatExact(1, 0)
) => Keep(m, 7, items);

definition Fn(Vec<Nat, (Box<Nat, 0>(n).Value)> xs @ NatExact(1)) ->
    Vec<Nat, (Box<Nat, 0>(n).Value)> Local(Nat n @ NatExact(0, 0)) =>
    let Nat k @ NatExact(0) = n in
    (Vec<Nat, (Box<Nat, 0>(k).Value)> data @ NatExact(1)) => data;
"""


def _zero_promotion(domain: bytes) -> None:
    source = _SOURCE.replace(b"NatExact", domain)
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    optimized, compiler = elaborate._checked_elaboration(source, parsed, enable_zero_type_use_skip=True)
    ordinary, _ = elaborate._checked_elaboration(source, parsed, enable_zero_type_use_skip=False)
    ensure(optimized.gallina == ordinary.gallina, "substitution skipping changed a dependent type")
    ensure(compiler.zero_type_use_decl_binders["Keep"] == (1, 2),
           f"unexpected skippable parameters {compiler.zero_type_use_decl_binders}")
    ensure("erased_dead=1" in optimized.gallina, "a vector index was erased or an unused parameter survived")
    rocq_cache.replay_gallina(
        "GradedDependenciesReplay", optimized.gallina,
        r"""Import HoldFast_GradedDependencies.
Theorem retain_index : forall n (items : holdfast_Vec nat n),
  holdfast_erased_Keep n items = items /\
  holdfast_erased_Relay n items = items /\
  holdfast_erased_Local n items = items.
Proof. intros. repeat split; reflexivity. Qed.
Print Assumptions retain_index.
""", expected_reports=1,
    )


def _escaping_pattern() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for form, ty, pattern in (
            ("Box", "Box<Nat, 0>", "Box(n)"),
            ("pair", "(Nat, Nat)", "(n, other)"),
            ("record", "Record", "Record(n, other, z)"),
        ):
            source = f"""module EscapingIndex;
record Box<T, grade q : NatExact>(T Value @ q);
record Record(Nat First, Nat Second, Nat Third);
definition Nat Escape({ty} input @ NatExact(1)) =>
    let f @ NatExact(0) = match (input) {{
        {pattern} => (Vec<Nat, (Box<Nat, 0>(n).Value)> values @ NatExact(1)) => values,
    }} in 0;
""".encode()
            parsed = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg=f"escaped {form} binder in inferred result") as caught:
                elaborate.elaborate(source, parsed)
            ensure(caught.exception.kind == "grade" and f"dependent {form} elimination" in caught.exception.message,
                   f"wrong dependent {form} diagnostic: {caught.exception}")


def cases() -> list[Case]:
    return [
        Case("exact zero-grade promotions preserve dependent indices", lambda: _zero_promotion(b"NatExact"), lane="toolchain"),
        Case("bounded zero-grade promotions preserve dependent indices", lambda: _zero_promotion(b"NatBound"), lane="toolchain"),
        Case("zero-grade promotions cannot leak pattern binders", _escaping_pattern, lane="toolchain"),
    ]
