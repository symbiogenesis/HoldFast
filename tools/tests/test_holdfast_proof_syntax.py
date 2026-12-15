# SPDX-License-Identifier: Apache-2.0
"""Exercise concise proof and mathematical definition syntax without trusting sugar."""

import copy
import hashlib
import tempfile
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, elaboration_check, graded_source, mathematical_authoring, parser
from toolchain.ast import HoldFastError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import Node

ROOT = TOOLS.parent
SOURCE = b"""// caf\xc3\xa9: exact byte spans
module ConciseProof;
public definition Nat Twice(Nat x)
{
    let Nat doubled = x + x;
    let (
        a,
        b,
    ) = (doubled, 1,);
    return a + b;
}
public lemma Reflexive(Nat n)
    ensures n == n
    proof { assert n == n; }
public lemma Forward(Nat n)
    ensures n == n
    proof by Reflexive(n);
public lemma HasTwo()
    ensures exists (Nat n) => n == 2
    proof { assert exists (Nat n) => n == 2 by witness(2); }
public lemma HasThree()
    ensures exists (Nat n) => n == 3
    proof by witness(3);
public lemma HasPredecessor()
    ensures exists (Nat n) when n is Succ(previous) => previous == 2
    proof by witness(3);
public lemma HasSmallThree()
    ensures exists (Nat n) when n < 4 => n == 3
    proof by witness(3);
public lemma Vacuous()
    ensures forall (Nat n) when false => n == 42
    proof { assert n == 42; }
public lemma BoundedRead(in Span<byte> items)
    requires items.CanRead
    ensures forall (usize i) when i < items.Length => items[i] == items[i]
    proof { assert items[i] == items[i]; }
public lemma LogicalGuard<P : Prop>(P evidence)
    ensures exists (Nat n) when P => P
    proof by witness(0);
public lemma TwiceCheck()
    ensures Twice(7) == 15
    proof { assert Twice(7) == 15; }
public definition (Nat, bool,) Pair(Nat n) => (n, true,);
"""


def _source_and_semantics() -> None:
    with parser.cached_build(ROOT) as compiled:
        syntax = parser.parse_source(compiled, SOURCE, surface=True)
        tree = _SurfaceSyntaxDecoder(SOURCE).decode(syntax)
        definition, base, forward, has_two, has_three, *_ = cast("list[Node]", tree["declarations"])
        body = cast("Node", definition["value"])
        ensure(body["kind"] == "block", "definition lost authored block")
        statements = cast("list[Node]", body["statements"])
        ensure([step["kind"] for step in statements] == ["let", "let_pattern", "return"],
               "definition did not retain its statement roles")
        ensure(cast("Node", base["body"])["kind"] == "block", "block proof changed")
        direct = cast("Node", forward["body"])
        ensure(direct["kind"] == "proof_by" and cast("Node", direct["value"])["kind"] == "call",
               "direct proof did not preserve the evidence role")
        block_steps = cast("list[Node]", cast("Node", has_two["body"])["statements"])
        witness = cast("Node", block_steps[0]["by"])
        ensure(witness["kind"] == "witness", "explicit witness confused with ordinary function call")
        start, end = cast("list[int]", witness["span"])
        ensure(SOURCE[start:end] == b"witness(2)", "witness lost its original UTF-8 byte span")
        ensure(cast("Node", cast("Node", has_three["body"])["value"])["kind"] == "witness",
               "proof-by witness was not distinguished from a proof term")

        elaborated = elaborate.elaborate(SOURCE, syntax)
        alternate = SOURCE.replace(b"(Nat, bool,)", b"(Nat, bool)").replace(b"(n, true,)", b"(n, true)").replace(
            b"{\n    let Nat doubled = x + x;\n    let (\n        a,\n        b,\n    ) = (doubled, 1,);\n    return a + b;\n}",
            b"=> let Nat doubled = x + x in let (a, b) = (doubled, 1) in a + b;",
        ).replace(b"proof by Reflexive(n);", b"proof { assert n == n by Reflexive(n); }").replace(
            b"by witness(2);", b"by 2;",
        ).replace(
            b"ensures exists (Nat n) when n < 4 => n == 3\n    proof by witness(3);",
            b"ensures exists (Nat n) when n < 4 => n == 3\n"
            b"    proof { assert exists (Nat n) when n < 4 => n == 3 by 3; }",
        )
        plain = elaborate.elaborate(alternate, parser.parse_source(compiled, alternate, surface=True))
        ensure(elaborated.gallina.replace(hashlib.sha256(SOURCE).hexdigest(), "") ==
               plain.gallina.replace(hashlib.sha256(alternate).hexdigest(), ""),
               "definition block, proof-by or witness introduction changed the emitted term")

        formatted, _, _ = mathematical_authoring.format_checked(compiled, SOURCE)
        ensure(b"proof by Reflexive(n);" in formatted and b"by witness(2);" in formatted
               and b"let (\n        a,\n        b,\n    ) = (doubled, 1,);" in formatted and b"return a + b;" in formatted,
               "formatter rewrote authored proof or definition syntax")
        ensure(mathematical_authoring.format_checked(compiled, formatted)[0] == formatted,
               "formatting the new forms was not idempotent")

        forged = copy.deepcopy(syntax)
        bad_tree = cast("Node", cast("object", forged["ast"]))
        bad_declarations = cast("list[Node]", bad_tree["declarations"])
        bad_proof = cast("Node", bad_declarations[2]["body"])
        bad_proof["kind"] = "witness"
        with raises(HoldFastError, msg="decoder accepted a forged proof body"):
            _SurfaceSyntaxDecoder(SOURCE).decode(forged)

        ordinary_name = (
            b"module Names; lemma witness(Nat n) ensures n == n proof { assert n == n; } "
            b"lemma Forward(Nat n) ensures n == n proof by (witness(n)); "
            b"definition Nat Value(Nat witness) => witness;"
        )
        ordinary_syntax = parser.parse_source(compiled, ordinary_name, surface=True)
        elaborate.elaborate(ordinary_name, ordinary_syntax)
        ordinary_tree = cast("Node", cast("object", copy.deepcopy(ordinary_syntax)["ast"]))
        grouped_proof = cast("Node", cast("list[Node]", ordinary_tree["declarations"])[1]["body"])
        group = cast("Node", grouped_proof["value"])
        call = cast("Node", group["value"])
        argument = cast("list[Node]", call["arguments"])[0]
        group["value"] = {"kind": "witness", "span": call["span"], "value": argument["value"]}
        with raises(HoldFastError, msg="decoder accepted witness syntax outside its direct proof role"):
            _SurfaceSyntaxDecoder(ordinary_name).decode({**ordinary_syntax, "ast": ordinary_tree})

        for text in (
            "definition (Nat, Nat,,) F() => (1, 2);",
            "definition Nat F() => let (x, y,,) = (1, 2) in x;",
            "definition Nat F() => let (x, y) = (1, 2,,) in x;",
            "Unit F() { effect (none,,) { return; } }",
            "Unit F() { effect (,) { return; } }",
            "definition Nat F() { var x = 1; return x; }",
            "definition Nat F() { let x = 1; x = 2; return x; }",
            "definition Nat F() { let x = 1; }",
            "definition Nat F() { return; }",
            "definition Nat F() { return 1; let x = 2; }",
            "lemma Bad() ensures 0 == 0 ensures 1 == 1 proof by witness(0);",
            "lemma Bad() ensures exists (Nat x) => x == 0 proof by witness();",
            "lemma Bad() ensures exists (Nat x) => x == 0 proof by witness(0, 1);",
            "lemma Bad() ensures exists (Nat x) => x == 0 proof by witness(value: 0);",
        ):
            with raises(HoldFastError, msg=f"parser accepted malformed concise form: {text}") as failure:
                parser.parse_source(compiled, ("module Bad; " + text).encode(), surface=True)
            ensure(failure.exception.kind == "syntax", f"unexpected diagnostic for {text}")

        for text in (
            "definition Nat Bad() { let flag = false; return flag; }",
            "lemma Bad() ensures exists (Nat x) => x == 2 proof by witness(3);",
            "lemma Bad() ensures exists (Nat x) => x == 2 proof by witness(true);",
            "lemma Bad() ensures exists (Nat n) when n is Succ(p) => p == 0 proof by witness(0);",
            "lemma Bad() ensures exists (Nat n) when n < 2 => n == 3 proof by witness(3);",
            "lemma Bad() ensures exists (Nat n) when n is Succ(p) || true => p == 0 proof by witness(1);",
            "lemma Bad(in Span<byte> s) requires s.CanRead "
            "ensures forall (usize i) when i <= s.Length => s[i] == s[i] proof { assert s[i] == s[i]; }",
            "lemma Bad() ensures 0 == 0 proof by witness(0);",
            "lemma Base() ensures 0 == 0 proof { assert 0 == 0; } "
            "lemma Bad() ensures 0 == 1 proof by Base();",
        ):
            source = ("module Bad; " + text).encode()
            parsed = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg=f"elaborator accepted invalid concise form: {text}"):
                elaborate.elaborate(source, parsed)


def _kernel_replay() -> None:
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "concise.hf"
        path.write_bytes(SOURCE)
        receipt = elaboration_check.check_arithmetic(ROOT, path)
        ensure(receipt["status"] == "kernel-checked"
               and receipt["source_sha256"] == hashlib.sha256(SOURCE).hexdigest(),
               "concise mathematical forms failed exact-source kernel replay")


def _graded_replay() -> None:
    source = (
        b"module GradedBlock; definition Nat Repeat(Nat n @ NatExact(4)) "
        b"{ let Nat local @ NatExact(2) = n + n; return local + local; }"
    )
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "graded.hf"
        expanded = source.replace(b"{ let", b"=> let").replace(b"; return", b" in").replace(b"; }", b";")
        certificates: list[str] = []
        for form in (source, expanded):
            path.write_bytes(form)
            receipt = graded_source.check(ROOT, path, "Repeat")
            binders = cast("list[dict[str, object]]", receipt["binders"])
            ensure(binders[0]["computation"] == 4, "graded definition block changed binder demand")
            certificates.append(cast("str", receipt["gallina"]).replace(hashlib.sha256(form).hexdigest(), ""))
        ensure(certificates[0] == certificates[1], "definition block changed the graded proof")
        path.write_bytes(source.replace(b"NatExact(4)", b"NatExact(3)"))
        with raises(HoldFastError, msg="graded definition block admitted a false use allowance"):
            graded_source.check(ROOT, path, "Repeat")


def _empty_proof() -> None:
    source = b"""module Compact;
public lemma Bound(Nat x, Nat limit)
    requires x < limit
    ensures x + 1 <= limit
proof {}
public theorem Reflexive()
    ensures forall (Nat n) => n == n
proof { /* no intermediate facts */ }
"""
    explicit = source.replace(b"proof {}", b"proof { assert x + 1 <= limit; }").replace(
        b"/* no intermediate facts */", b"assert forall (Nat n) => n == n;",
    )
    with parser.cached_build(ROOT) as compiled:
        syntax = parser.parse_source(compiled, source, surface=True)
        expanded = parser.parse_source(compiled, explicit, surface=True)
        concise = elaborate.elaborate(source, syntax)
        plain = elaborate.elaborate(explicit, expanded)
        ensure(concise.gallina.replace(hashlib.sha256(source).hexdigest(), "") ==
               plain.gallina.replace(hashlib.sha256(explicit).hexdigest(), ""),
               "empty proof changed the emitted proof term")
        tree = _SurfaceSyntaxDecoder(source).decode(syntax)
        for declaration in cast("list[Node]", tree["declarations"]):
            body = cast("Node", declaration["body"])
            ensure(body["kind"] == "block" and body["statements"] == [], "empty proof lost its authored syntax")
        formatted, _, _ = mathematical_authoring.format_checked(compiled, source.replace(b"proof {}", b"proof\n{\n}"))
        ensure(formatted.count(b"proof {}") == 1 and b"assert" not in formatted
               and b"/* no intermediate facts */" in formatted, "formatter changed an empty proof or its comment")
        nested = b"module Nested; Unit F() { proof {} }"
        ensure(b"proof\n    {\n    }" in mathematical_authoring.format_syntax(compiled, nested),
               "formatter treated an inline proof as a declaration")

        forged = cast("Node", cast("object", expanded["ast"]))
        first = cast("list[Node]", forged["declarations"])[0]
        cast("Node", first["body"])["statements"] = []
        with raises(HoldFastError, msg="decoder silently dropped an explicit proof step"):
            _SurfaceSyntaxDecoder(explicit).decode(expanded)

        false_claim = source.replace(b"x + 1 <=", b"x + 2 <=")
        parsed = parser.parse_source(compiled, false_claim, surface=True)
        with raises(HoldFastError, msg="empty proof established a false bound") as failure:
            elaborate.elaborate(false_claim, parsed)
        error = failure.exception
        ensure((error.kind, error.line, error.column) == ("type", 4, 5),
               f"expected the failed proof to point at the ensures clause: {error}")

        for text in (
            "lemma Missing() ensures 0 == 0;",
            "theorem Multiple() ensures 0 == 0 ensures 1 == 1 proof {}",
            "lemma Nested() ensures 0 == 0 proof { assert 0 == 0 by {} }",
            "lemma Unfinished() ensures 0 == ?value proof {}",
            "theorem NoPremise(Nat n) ensures n / n == 1 proof {}",
        ):
            bad = ("module Bad; " + text).encode()
            parsed = parser.parse_source(compiled, bad, surface=True)
            with raises(HoldFastError, msg=f"elaborator accepted invalid proof: {text}"):
                elaborate.elaborate(bad, parsed)


def cases() -> list[Case]:
    return [
        Case("empty declaration proof checks its sole postcondition", _empty_proof, lane="toolchain"),
        Case("concise definition and proof syntax, exact-source roles and refusals", _source_and_semantics, lane="toolchain"),
        Case("concise proof and immutable definition kernel replay", _kernel_replay, lane="toolchain", slow=True),
        Case("graded definition block preserves checked demand", _graded_replay, lane="toolchain", slow=True),
    ]
