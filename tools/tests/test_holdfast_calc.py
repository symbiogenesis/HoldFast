# SPDX-License-Identifier: Apache-2.0
"""Check calculation links, fact scope, source correspondence and kernel replay."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.elaborate_holes import OpenGoalsError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import Node


def _protocol() -> None:
    source = b"calc { x; <= y; <= z by h; }"

    def variable(index: int) -> Node:
        span = [index, index + 1]
        return {"kind": "name", "span": span, "name": {"span": span, "text": chr(source[index])}}

    first: Node = {"kind": "calc_step", "span": [10, 15], "operator": {"text": "<=", "span": [10, 12]},
                   "value": variable(13), "by": None}
    last: Node = {"kind": "calc_step", "span": [16, 26], "operator": {"text": "<=", "span": [16, 18]},
                  "value": variable(19), "by": variable(24)}

    def check(program: bytes, *steps: Node) -> None:
        block = {"kind": "calc", "span": [0, len(program)], "start": variable(7), "steps": list(steps)}
        _SurfaceSyntaxDecoder(program).visit(block, (0, len(program)), in_proof=True)

    check(source, first, last)
    for invalid in ((), (last,), (last, first), (first, {**last, "by": None}),
                    (first, {**last, "kind": "assert"}), (first, {**last, "operator": first["operator"]})):
        with raises(HoldFastError) as error:
            check(source, *invalid)
        ensure(error.exception.kind == "protocol", f"malformed calculation reached elaboration: {error.exception}")
    for spelling in ("!=", ">="):
        changed = source[:16] + spelling.encode() + source[18:]
        with raises(HoldFastError) as error:
            check(changed, first, {**last, "operator": {"text": spelling, "span": [16, 18]}})
        ensure(error.exception.kind == "protocol", f"invalid relation reached elaboration: {error.exception}")


def _replay() -> None:
    source = b"""module Calculations;
public lemma Join<T>(T a, T b, T c)
    requires a == b requires b == c
    ensures a == c
proof { calc { a; == b; == c; } }

public lemma Bridge(Nat a, Nat b) requires a == b ensures a == b proof {}
public lemma Nested(Nat a, Nat b, Nat c, Nat d)
    requires a == b requires b == c requires c == d
    ensures a == d
proof {
    let ab = Bridge(a, b);
    assert a == d by {
        calc {
            a;
            == c by (ab, Bridge(b, c));
            == d by { calc { c; == d; } }
        }
    }
}

public lemma Weak(Nat a, Nat b, Nat c)
    requires a <= b requires b <= c
    ensures a <= c
proof { calc { a; <= b; <= c; } }

public Nat Inline(Nat a)
{
    proof { calc { a; == a + 0; == a; } }
    return a;
}

public lemma Literals(u32 n)
    requires 1 <= n
    ensures 0 < n
proof { calc { 0; < 1; <= n; } }
"""
    for domain in ("Nat", "u32", "i32", "char"):
        source += f"""
public lemma Up{domain}({domain} a, {domain} b, {domain} c, {domain} d, {domain} e)
    requires a == b requires b <= c requires c < d requires d < e
    ensures a < e
proof {{ calc {{ a; == b; <= c; < d; < e; }} }}

public lemma Down{domain}({domain} a, {domain} b, {domain} c, {domain} d, {domain} e)
    requires a > b requires b > c requires c >= d requires d == e
    ensures a > e
proof {{ calc {{ a; > b; > c; >= d; == e; }} }}
""".encode()
    with parser.cached_build(TOOLS.parent) as compiled:
        syntax = parser.parse_source(compiled, source, surface=True)
        gallina = elaborate.elaborate(source, syntax).gallina
    entries = solver_ledger.ledger(gallina)
    exports = solver_ledger.math_exports(gallina)
    ensure(not entries, "calculation used a solver assumption")
    ensure(sum("_assert_" in name for name in exports) == 3, "expected two inline steps and their composition")
    ensure(sum("_assert_" not in name for name in exports) == source.count(b"public "),
           f"calculation replay lost a declaration: {exports}")
    module = elaborate.gallina_module_name("Calculations")
    checks = "".join(f"Print Assumptions {module}.{name}.\n" for name in exports)
    rocq_cache.replay_gallina("Calculations", gallina, checks, expected_reports=len(exports),
                              audit_module=module, entries=entries)


def _refusals() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for statement in (
            "calc { a; == b; == a; }",
            "calc { a; == a by 42; }",
            "calc { a; == a by {} }",
            "calc { a; == true; == a; }",
            "calc { a; == a by witness(a); }",
        ):
            source = f"module Bad; lemma L(Nat a, Nat b) ensures a == a proof {{\n{statement}\n}}".encode()
            syntax = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg=f"accepted bad link in {statement}") as error:
                elaborate.elaborate(source, syntax)
            ensure(error.exception.kind == "type" and error.exception.line == 2,
                   f"wrong link diagnostic for {statement}: {error.exception}")
        bare = b"module Bad; Nat F(Nat n) { calc { n; == n; } return n; }"
        syntax = parser.parse_source(compiled, bare, surface=True)
        with raises(HoldFastError, msg="calculation accepted as an executable statement") as error:
            elaborate.elaborate(bare, syntax)
        ensure(error.exception.kind == "type" and "proof" in error.exception.message, str(error.exception))
        weak = (b"module Bad; lemma L(Nat a, Nat b, Nat c) requires a <= b requires b <= c "
                b"ensures a < c proof { calc { a; <= b; <= c; } }")
        syntax = parser.parse_source(compiled, weak, surface=True)
        with raises(HoldFastError, msg="nonstrict links proved a strict conclusion") as error:
            elaborate.elaborate(weak, syntax)
        ensure(error.exception.kind == "type", str(error.exception))


def _scope() -> None:
    source = b"""module Open;
lemma Scope(Nat a, Nat b, Nat c) ensures a == c proof {
    calc { a; == b by ?left; == c by ?right; }
    assert a == c by ?after;
    assert a == b;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        syntax = parser.parse_source(compiled, source, surface=True)
        with raises(OpenGoalsError) as error:
            elaborate.elaborate(source, syntax)
    goals = error.exception.goals
    ensure([(goal.name, goal.expected) for goal in goals] == [
        ("?left", "Eq(Nat, a, b)"), ("?right", "Eq(Nat, b, c)"), ("?after", "Eq(Nat, a, c)")],
        f"named justifications lost the adjacent goal: {goals}")
    ensure("hypothesis Eq(Nat, a, b)" in goals[1].context, "later step lost the preceding link")
    context = goals[-1].context
    ensure("hypothesis Eq(Nat, a, c)" in context and "Eq(Nat, a, b)" not in context
           and "Eq(Nat, b, c)" not in context, f"calculation exported the wrong facts: {context}")
    stopped = error.exception.stopped
    ensure(stopped is not None and stopped.kind == "type" and stopped.line == 5,
           f"intermediate link escaped its calculation: {stopped}")


def cases() -> list[Case]:
    return [
        Case("calculation syntax must account for each source step", _protocol),
        Case("equality and monotone calculations replay without assumptions", _replay, lane="toolchain"),
        Case("calculation failures cannot be bypassed by the endpoint", _refusals, lane="toolchain"),
        Case("named goals and facts respect calculation scope", _scope, lane="toolchain"),
    ]
