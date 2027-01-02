# SPDX-License-Identifier: Apache-2.0
"""Located contract sugar and exact snapshot/equality replay controls."""

import copy
import re
from functools import partial
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, mathematical_authoring, parser, rocq_cache
from toolchain.ast import HoldFastError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder, syntax_nodes
from toolchain.elaborate_types import Node

ROOT = TOOLS.parent

_SOURCE = b"""module Preserve;

public record Triple(u32 First, u32 Second, u32 Third);

public Unit SetLast(ref Triple triple, u32 value)
    ~> writes(triple)
    ensures unchanged(triple.First, triple.Second,)
{
    triple.Third = value;
}
"""


def _equivalence(*, batch: rocq_cache.BatchChecker) -> None:
    explicit = _SOURCE.replace(b"unchanged(triple.First, triple.Second,)",
                               b"triple.First == old(triple.First) && triple.Second == old(triple.Second)")
    with parser.cached_build(ROOT) as compiled:
        tree = parser.parse_source(compiled, _SOURCE, surface=True)
        snapshot = copy.deepcopy(tree)
        raw = cast("Node", cast("object", tree["ast"]))
        clause = next(node for node in syntax_nodes(raw) if node["kind"] == "unchanged")
        values = cast("list[Node]", clause["values"])
        ensure([_SOURCE[slice(*cast("list[int]", item["span"]))] for item in values]
               == [b"triple.First", b"triple.Second"], "unchanged argument spans lost authored expressions")
        accepted = elaborate.elaborate(_SOURCE, tree)
        ensure(tree == snapshot, "elaboration mutated the authenticated syntax")
        spelled = elaborate.elaborate(explicit, parser.parse_source(compiled, explicit, surface=True))
        ensure(accepted.gallina.split("\n", 2)[2] == spelled.gallina.split("\n", 2)[2],
               "unchanged did not check as explicit entry-to-exit equality conjunction")
        formatted = mathematical_authoring.format_syntax(compiled, _SOURCE)
        ensure(b"ensures unchanged(triple.First, triple.Second,)" in formatted,
               "formatter changed unchanged grammar or spelling")
        ensure(mathematical_authoring.format_syntax(compiled, formatted) == formatted,
               "unchanged formatting is not idempotent")

        for corrupt in ([], values[::-1], values[:1]):
            bad = copy.deepcopy(tree)
            bad_clause = next(node for node in syntax_nodes(cast("Node", cast("object", bad["ast"]))) if node["kind"] == "unchanged")
            bad_clause["values"] = corrupt
            with raises(HoldFastError, msg="forged unchanged argument list accepted") as raised:
                _SurfaceSyntaxDecoder(_SOURCE).decode(bad)
            ensure(raised.exception.kind == "protocol", "forged unchanged argument list lost source-binding refusal")

    exports = re.findall(r"\b(?:Definition|Theorem|Lemma) (holdfast_\w+_SetLast_ensures_0)\b", accepted.gallina)
    ensure(len(exports) == 1, f"expected one authored postcondition, got {exports}")
    module = elaborate.gallina_module_name("Preserve")
    rocq_cache.replay_gallina("Preserve", accepted.gallina,
                             f"Print Assumptions {module}.{exports[0]}.\n", expected_reports=1,
                             audit_module=module, batch=batch, prefix="holdfast-unchanged-")


def _refusals() -> None:
    sources = [
        b"module M; public Unit F(ref Nat x) ensures unchanged() {}",
        b"module M; public Unit F(ref Nat x) ensures unchanged(field: x) {}",
    ]
    semantic = [
        (b"module M; public Unit F(ref Nat x) requires unchanged(x) {}", "unchanged"),
        (b"module M; public bool F(Nat x) => unchanged(x);", "unchanged"),
        (b"module M; public Unit F(ref Nat x) ensures unchanged(x) && true { return (); }", "unchanged"),
        (b"module M; public Unit F(ref Nat x) ensures unchanged(x) { x += 1; }", "assertion could not be established"),
        (b"module M; public Unit F(out Nat x) ensures unchanged(x) { x = 0; }", "out"),
        (b"module M; public Nat F(Nat x) ensures unchanged(result) => x;", "result"),
    ]
    with parser.cached_build(ROOT) as compiled:
        for source in sources:
            with raises(HoldFastError, msg=f"invalid unchanged syntax accepted: {source!r}"):
                parser.parse_source(compiled, source, surface=True)
        for source, message in semantic:
            parsed = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg=f"invalid unchanged postcondition accepted: {source!r}") as raised:
                elaborate.elaborate(source, parsed)
            ensure(message in raised.exception.message, f"unexpected unchanged refusal: {raised.exception}")

        # A parameter called old does not replace the built-in snapshot used by the sugar.
        shadowed = b"module M; public Unit F(Nat old, ref Nat x) ensures unchanged(x) { return (); }"
        elaborate.elaborate(shadowed, parser.parse_source(compiled, shadowed, surface=True))

        contextual = b"""module M;
public Nat Keep(Nat unchanged) => unchanged;
public bool unchanged(Nat x) => x == x;
public Nat Context(Nat x) ensures (unchanged(x)) => x;
"""
        elaborate.elaborate(contextual, parser.parse_source(compiled, contextual, surface=True))
        # Existing authored patterns use unchanged as an ordinary binder.
        word_count = (ROOT / "examples/systems/WordCount.hf").read_bytes()
        elaborate.elaborate(word_count, parser.parse_source(compiled, word_count, surface=True))


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("unchanged source equivalence and Rocq replay", partial(_equivalence, batch=batch), lane="toolchain"),
        Case("unchanged placement, source scope and changed-value refusals", _refusals, lane="toolchain"),
        Case("kernel check unchanged postconditions with rocqchk", batch.verify_all, lane="toolchain"),
    ]
