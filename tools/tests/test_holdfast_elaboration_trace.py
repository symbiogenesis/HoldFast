# SPDX-License-Identifier: Apache-2.0
"""Source-bound unfolding observations and scoped term-sharing controls."""

from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    elaborate,
    elaboration_benchmark,
    elaboration_conversion_trial,
    elaboration_trace,
    parser,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import _NAT, _apps, _constant, _Term, _term
from toolchain.hashing import sha256_bytes


def _sharing() -> None:
    shared = _term("var", value=1)
    duplicate = _term("var", value=1)
    different = _term("var", value=2)
    root = _term("pair", _term("pair", shared, duplicate), _term("pair", shared, different))
    measured = elaboration_trace._term_sharing((root,), node_limit=20)
    ensure(measured == {"tree_nodes": 7, "identity_nodes": 6, "structural_nodes": 5, "tree_nodes_capped": False},
           "sharing conflated distinct free variables or double-counted shared nodes")
    ensure(elaboration_trace._term_sharing((root,), node_limit=3) is None, "term sharing exceeded its node budget")
    ensure(elaboration_benchmark._dag_probe(8) == {"tree_nodes": 511, "identity_nodes": 9, "structural_nodes": 9,
                                                    "tree_nodes_capped": False}, "shared tower measurement grew as a tree")
    ensure(elaboration_benchmark._dag_probe(64) == {"tree_nodes": elaboration_trace.MAX_EXPANDED_NODES,
                                                    "identity_nodes": 65, "structural_nodes": 65,
                                                    "tree_nodes_capped": True}, "tree size cap was not explicit")


def _recursive_reference_sharing() -> None:
    elaborator = elaborate._Elaborator(_SurfaceSyntaxDecoder(b""))
    term = _term("var", value=1)
    for _ in range(8):
        term = _term("pair", term, term)
    elaborator.work = 511
    with patch.object(elaborator, "resolve", wraps=elaborator.resolve) as resolve:
        ensure(not elaborator._has_unapplied_rec_var(term, 2), "unrelated binder appeared recursive")
        ensure(resolve.call_count == 9, "shared terms were checked more than once")
    ensure(elaborator.work == 0, "shared traversal changed its logical work charge")
    elaborator.work = 510
    with raises(HoldFastError, msg="shared terms bypassed the elaborator work budget") as raised:
        elaborator._has_unapplied_rec_var(term, 2)
    ensure(raised.exception.kind == "limit" and elaborator.work == -1,
           "shared traversal changed its budget refusal")


def _weak_head_work_charge() -> None:
    elaborator = elaborate._Elaborator(_SurfaceSyntaxDecoder(b""))
    value = _term("bool", value=1)
    meta = elaborator.meta(_term("const", value="bool"), {})
    elaborator.unify(meta, value)
    for term, cost in ((value, 2), (meta, 3)):
        for work in range(cost):
            elaborator.work = work
            with raises(HoldFastError, msg="weak-head reduction bypassed the work budget") as raised:
                elaborator.whnf(term)
            ensure(raised.exception.kind == "limit" and elaborator.work == -1,
                   "weak-head reduction changed its budget refusal")
        elaborator.work = cost
        ensure(elaborator.whnf(term) is value and elaborator.work == 0,
               "weak-head reduction changed its value or work charge")


def _limits() -> None:
    tracer = elaboration_trace.Recorder(max_rows=1, max_definitions=1)
    tracer.start({"kind": "definition", "span": [10, 20], "name": {"text": "First"}})
    tracer.unfold("kept")
    tracer.unfold("omitted")
    tracer.unfold("kept")
    tracer.finish()
    tracer.start({"kind": "definition", "span": [21, 32], "name": {"text": "Second"}})
    tracer.unfold("kept")
    tracer.finish()
    result = tracer.document()
    [first] = cast("list[dict[str, object]]", result["declarations"])
    ensure(first["unfolded_definitions"] == {"kept": 2}, "truncation corrupted retained counts")
    ensure(result["complete"] is False and result["dropped_declarations"] == 1
           and result["dropped_unfoldings"] == 2, "trace concealed which observations were dropped")


def _lazy_trial() -> None:
    results = elaboration_conversion_trial.trials(8)
    ensure([row["expected"] for row in results] == ["equal", "equal", "unequal", "unequal"],
           "conversion trial lost an independent outcome")
    for row in results:
        lazy = cast("dict[str, object]", row["lazy"])
        ensure(lazy["outcome"] == row["expected"], "lazy trial changed conversion on a closed term")
    stalled = elaboration_conversion_trial._Comparison({}).compare(
        _term("nat", value=0), _term("nat", value=1), budget=1)
    ensure(stalled == {"outcome": "limit", "steps": 1, "unfoldings": 0},
           "trial reported a semantic result before it finished")


def _shadow() -> None:
    checker = elaborate._Elaborator(_SurfaceSyntaxDecoder(b""))
    trace = elaboration_trace.Recorder(shadow=True)
    checker.unfolding_trace = trace
    x = checker.meta(_NAT, {})
    zero, one, two = (_term("nat", value=i) for i in range(3))
    plus = _apps(_constant("+"), x, zero)
    left = _term("pair", _NAT, _NAT, x, plus)
    right = _term("pair", _NAT, _NAT, one, two)
    ensure(not checker._try_unify(left, right) and checker.resolve(x) == x, "rollback leaked a solution")
    ensure(checker._try_unify(x, two) and checker.resolve(x) == two, "lost committed solution")
    ensure(checker.whnf(plus) == two and checker.whnf(plus) == two, "lost the ordinary result")
    ensure(trace.shadow is not None and trace.shadow.memo_hits > 0 and trace.shadow.unifications == 2
           and trace.shadow.rollbacks == 1, "skipped a shadow comparison")
    checker.work = 2
    ensure(checker.whnf(plus) == two and checker.work == 0 and trace.shadow is not None
           and trace.shadow.budget_saves == 1, "audit exhausted a paid lookup's remaining allowance")
    checker.reset_budget()
    checker.whnf_cache[id(plus)] = (plus, one)
    with raises(RuntimeError, msg="blindly used a poisoned weak head"):
        checker.whnf(plus)
    with raises(RuntimeError, msg="stale cache changed speculative acceptance"):
        checker._try_unify(plus, one)
    checker.whnf_cache.clear()

    attempt = elaborate._Elaborator._unification_error

    def leak(branch: elaborate._Elaborator, a: _Term, b: _Term) -> HoldFastError | None:
        failure = attempt(branch, a, b)
        branch.pending_text_builder_capacities.clear()
        branch.output.append("unverified")
        return failure

    with patch.object(elaborate._Elaborator, "_unification_error", leak), raises(RuntimeError):
        checker._try_unify(one, two)
    ensure(not checker.output, "failed fast branch emitted proof text")
    checker.work = 0
    with raises(HoldFastError) as error:
        checker._try_unify(one, two)
    ensure(error.exception.kind == "limit", "exhaustion became an ordinary mismatch")


def _source_bound() -> None:
    source = ("// café\nmodule Trace;\n"
              "definition Nat Identity(Nat value) => value;\n"
              "const Nat Result = Identity(7);\n").encode()
    with parser.cached_build(TOOLS.parent) as compiled:
        syntax = parser.parse_source(compiled, source, surface=True)
        baseline = elaborate.elaborate(source, syntax)
        report = elaboration_trace.report(compiled, source, infer_grades=False, measure_terms=True)
        replayed = elaboration_trace.report(compiled, source, infer_grades=False, measure_terms=True, shadow=True)
        refused = elaboration_trace.report(compiled, source + b"definition Nat Bad() => true;\n",
                                           infer_grades=False, measure_terms=False, shadow=True)
    ensure(replayed["gallina_sha256"] == report["gallina_sha256"] and "shadow" in replayed
           and "shadow" not in report, "opt-in shadow lost the production result")
    ensure(report["accepted"] is True and report["complete"] is True, "trace lost a checked module")
    ensure(report["source_sha256"] == sha256_bytes(source)
           and report["syntax_sha256"] == sha256_bytes(baseline.syntax)
           and report["gallina_sha256"] == sha256_bytes(baseline.gallina.encode()), "trace lost source or output identity")
    [definition, result] = cast("list[dict[str, object]]", report["declarations"])
    ensure(definition["unfolded_definitions"] == {} and result["unfolded_definitions"] == {"holdfast_d0_Identity": 1},
           "definition unfolding was omitted or attributed to its callee")
    [start, end] = cast("list[int]", result["span"])
    ensure(source[start:end] == b"const Nat Result = Identity(7);", "trace span did not select exact source bytes")
    terms = cast("dict[str, object]", definition["term_sharing"])
    ensure(terms["complete"] is True and cast("int", terms["tree_nodes"]) >= cast("int", terms["identity_nodes"]),
           "recording lost emitted terms or reported an impossible graph")
    [_, _, bad] = cast("list[dict[str, object]]", refused["declarations"])
    ensure(refused["accepted"] is False and refused["gallina_sha256"] is None
           and bad["name"] == "Bad" and bad["complete"] is False and refused["complete"] is False,
           "refused declaration was treated as complete or retained a Gallina identity")


def cases() -> list[Case]:
    return [Case("bounded sharing preserves free binder identities", _sharing),
            Case("recursive reference scan shares work without changing its budget", _recursive_reference_sharing),
            Case("weak-head reduction retains exact entry and resolution charges", _weak_head_work_charge),
            Case("unfolding truncation preserves retained counters", _limits),
            Case("isolated lazy conversion returns independently expected outcomes", _lazy_trial),
            Case("shadow isolates speculative unification and checks rollback", _shadow),
            Case("native trace binds source, output, and actual unfolding", _source_bound, lane="toolchain")]
