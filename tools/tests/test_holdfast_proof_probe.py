# SPDX-License-Identifier: Apache-2.0
"""Check read-only [proof probes](../../docs/tooling/agent-proof-playbook.md#trying-a-proof-expression) through MCP."""

import io
import json
import re
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    diagnostic_session,
    elaborate,
    elaborate_proofs,
    parser,
    proof_harness,
)
from toolchain.ast import DiagnosticRule
from toolchain.elaborate_holes import OpenGoalsError
from toolchain.elaborate_types import Node
from toolchain.hashing import sha256_bytes
from toolchain.proof_probe import (
    MAX_CANDIDATES,
    MAX_PREMISES,
    _GoalState,
    _Probe,
    capture_goal,
    checked_premises,
    probe,
    probe_candidates,
    release_goal,
    validate_probe,
)

_SOURCE = """module Probe;
public lemma Identity(Nat n) ensures n == n proof {}
public lemma Four(Nat n) requires n == 4 ensures n == 4 proof {}
public Nat Test(Nat n) {
    /* \U0001f680 */ assert n == n by ?step;
    if (n == 4) { assert n == 4 by ?step; }
    return n;
}
"""
_ROOT = TOOLS.parent


def _probe() -> None:
    data = _SOURCE.encode("utf-8")
    offset = data.index(b"?step")
    arguments = {"source": _SOURCE, "offset": offset, "candidate": "Identity(n)"}
    inputs = (arguments, {**arguments, "candidate": "n"}, {**arguments, "offset": offset + 1})
    requests = [
        {"jsonrpc": "2.0", "id": number, "method": "tools/call",
         "params": {"name": "probe_proof", "arguments": params}}
        for number, params in enumerate(inputs, 1)
    ]
    output = io.StringIO()
    stream = io.StringIO("".join(json.dumps(request) + "\n" for request in requests))
    code = proof_harness.serve_mcp_stdio(stream, output, root=_ROOT)
    reply, nonproof, invalid = [json.loads(line) for line in output.getvalue().splitlines()]
    ensure(code == 0 and reply["result"]["isError"] is False, f"probe protocol failed: {reply}")
    ensure(nonproof["result"]["isError"] is False and nonproof["result"]["structuredContent"]["fits"] is False,
           f"mismatch should be an ordinary observation: {nonproof}")
    ensure(invalid["result"]["isError"] is True and invalid["result"]["structuredContent"]["ok"] is False,
           f"invalid hole offset must signal a tool error: {invalid}")
    first = cast("dict[str, object]", reply["result"]["structuredContent"])
    ensure(first["sourceHash"] == sha256_bytes(data) and first.get("ok") is True, f"wrong probe source: {first}")
    ensure(first["status"] == "unresolved" and first["kernelReplayed"] is False
           and first["offset"] == offset and first["hole"] == "?step", f"invalid observation: {first}")
    with raises(ValueError):
        validate_probe(first, {**arguments, "candidate": "Identity(0)"})
    ensure(first.get("fits") is True and first["expected"] == first["inferred"] == "Eq(Nat, n, n)",
           f"expected a direct proof: {first}")
    with parser.cached_build(_ROOT) as compiled:
        executable = compiled.executable
        mismatch = probe(data, offset, "n", executable)
        ensure(mismatch["fits"] is False and mismatch["inferred"] == "Nat", f"expected a mismatch: {mismatch}")
        second_offset = data.rindex(b"?step")
        second = probe(data, second_offset, "Four(n)", executable)
        ensure(second["fits"] is True and second["expected"] == "Eq(Nat, n, 4)"
               and "branch fact eq_nat(n, 4)" in str(second["context"]), f"wrong branch context: {second}")
        changed = probe(data.replace(b"if (n == 4)", b"if (n == 5)"), second_offset, "Four(n)", executable)
        ensure(changed["fits"] is False and changed["missingPremise"] is not None,
               f"missing precondition omitted: {changed}")
        mismatch = probe(data.replace(b"assert n == 4", b"assert n == 5"), second_offset, "Four(n)", executable)
        ensure(mismatch["fits"] is False and mismatch["missingPremise"] is None,
               f"a proved premise was reported as missing: {mismatch}")
        direct = data.replace(b"?step", b"Identity(n)", 1).replace(b"?step", b"Four(n)")
        wrong = direct.replace(b"assert n == 4", b"assert n == 5")
        missing = direct.replace(b"if (n == 4)", b"if (n == 5)")
        for source, comparison in (
            (wrong, "Expected Eq(Nat, n, 5). Supplied Eq(Nat, n, 4)"),
            (missing, "Expected Eq(Nat, n, 4). Missing premise Eq(Nat, n, 4)"),
        ):
            with raises(HoldFastError) as failure:
                elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
            ensure(failure.exception.kind == "type" and comparison in failure.exception.message,
                   f"wrong proof comparison: {failure.exception}")
        with patch.object(elaborate_proofs, "MAX_ASSERTION_COMPARISON_BYTES", 32), raises(HoldFastError) as bounded:
            elaborate.elaborate(wrong, parser.parse_source(compiled, wrong, surface=True))
        ensure(bounded.exception.message == "assert justification does not establish the asserted proposition",
               f"partial or misleading comparison: {bounded.exception}")
        named = re.sub(rb"\bn\b", b"loanCount", wrong)
        with raises(HoldFastError) as nonresource:
            elaborate.elaborate(named, parser.parse_source(compiled, named, surface=True))
        ensure(nonresource.exception.rule == DiagnosticRule.PROOF_JUSTIFICATION
               and "loanCount" in nonresource.exception.message
               and not diagnostic_session.is_loan_or_resource_error(nonresource.exception),
               f"proof variable misclassified as a loan: {nonresource.exception}")
        snapshot = capture_goal(data.replace(b"if (n == 4)", b"if (n == 5)"), second_offset, executable)
        limit = HoldFastError("limit", 1, 1, "implicit proof budget exhausted")
        with patch.object(elaborate._Elaborator, "_prove_proposition", side_effect=limit):
            results = cast("list[Node]", probe_candidates(snapshot, ["Four(n)"])["results"])
        release_goal(snapshot)
        ensure(results[0]["diagnostic"] == {"kind": "limit", "message": limit.message}
               and results[0]["missingPremise"] is None, f"proof limit misreported: {results}")
        for candidate in ("?another", "Identity(n); assert true by Identity(n)", "Identity(", "x" * 4097):
            with raises(HoldFastError):
                probe(data, offset, candidate, executable)
        with raises(HoldFastError):
            probe(data, offset + 1, "Identity(n)", executable)
        for source in (b"module M; lemma Id(Nat n) ensures n == n proof by ?step;",
                       b"module M; lemma Id(Nat n) ensures n == n proof { calc { n; == n by ?step; } }"):
            tested = probe(source, source.index(b"?step"), "n", executable)
            ensure(tested["inferred"] == "Nat" and tested["fits"] is False, f"wrong site: {tested}")
        tree = parser.parse_source(compiled, data, surface=True)
        with raises(OpenGoalsError) as open_goals:
            elaborate.elaborate(data, tree)
        ensure([goal.expected for goal in open_goals.exception.goals] == ["Eq(Nat, n, n)", "Eq(Nat, n, 4)"],
               "batch checker lost one of the original holes")


def _forks() -> None:
    data = _SOURCE.encode("utf-8")
    offset = data.rindex(b"?step")
    first, wrong = "Four(n)", "n"
    with parser.cached_build(_ROOT) as compiled:
        executable = compiled.executable
        proposals = [first, wrong, "Four(0)", first, "Unknown(n)"]
        expected = [probe(data, offset, candidate, executable) for candidate in proposals]
        snapshot = capture_goal(data, offset, executable)
        with patch.object(_Probe, "declaration", side_effect=AssertionError("repeated prefix elaboration")):
            for candidates, oracle in ((proposals, expected), (proposals[::-1], expected[::-1])):
                response = probe_candidates(snapshot, candidates)
                results = cast("list[dict[str, object]]", response.pop("results"))
                ensure([{**response, **item} for item in results] == oracle,
                       f"fork differs from independently elaborated overlays: {results}")
                results[0]["fits"] = None
            malformed = probe_candidates(snapshot, ["?other", "Four(", "n; assert true by n", first])
            ensure([row["fits"] for row in cast("list[dict[str, object]]", malformed["results"])]
                   == [False, False, False, True], "malformed expressions contaminated sibling branches")
        with raises(HoldFastError):
            probe_candidates(snapshot, ["x" * 4097])
        observe = _Probe.observe
        branches: list[_Probe] = []

        def exhaust_first(checker: _Probe, state: _GoalState, by_node: Node) -> Node:
            if not branches:
                checker.meta(state.goal, state.environment)
                checker.globals.clear()
                checker.whnf_cache.clear()
                checker.work = 0
            else:
                ensure(checker.work > 0 and "Four" in checker.globals
                       and checker.metas is not branches[0].metas and checker.whnf_cache is not branches[0].whnf_cache,
                       "siblings shared mutable inference, declarations or budgets")
            branches.append(checker)
            return observe(checker, state, by_node)

        with patch.object(_Probe, "observe", exhaust_first):
            response = probe_candidates(snapshot, [first, first])
            results = cast("list[Node]", response.pop("results"))
            ensure(results[0]["fits"] is False and cast("Node", results[0]["diagnostic"])["kind"] == "limit"
                   and {**response, **results[1]} == expected[0],
                   "exhausted branch budget contaminated a sibling")
        for invalid in ([], [first] * (MAX_CANDIDATES + 1)):
            with raises(ValueError):
                probe_candidates(snapshot, invalid)
        release_goal(snapshot)
        with raises(ValueError):
            probe_candidates(snapshot, [first])
        for source in (b"module M; lemma Id(Nat n) ensures n == n proof by ?step;",
                       b"module M; lemma Id(Nat n) ensures n == n proof { calc { n; == n by ?step; } }"):
            snapshot = capture_goal(source, source.index(b"?step"), executable)
            response = probe_candidates(snapshot, ["Id(n)", "n", "Id"])
            release_goal(snapshot)
            results = cast("list[dict[str, object]]", response.pop("results"))
            ensure(results[0]["fits"] is False and "recursive call" in str(results[0]["diagnostic"]),
                   "fork allowed a circular self-justification")
            ensure(results[2]["fits"] is False and "direct call" in str(results[2]["diagnostic"]),
                   "fork allowed an implicit self-justification")
            ensure({**response, **results[1]} == probe(source, source.index(b"?step"), "n", executable),
                   "failed recursive call contaminated a sibling")
        induction = (_ROOT / "stdlib/math/arithmetic/TriangularNumbers.hf").read_bytes().replace(b"by SumToClosedForm(k)", b"by ?step")
        offset = induction.index(b"?step")
        snapshot = capture_goal(induction, offset, executable)
        response = probe_candidates(snapshot, ["SumToClosedForm(n)", "SumToClosedForm(k)", "SumToClosedForm"])
        release_goal(snapshot)
        results = cast("list[Node]", response.pop("results"))
        ensure([row["fits"] for row in results] == [False, True, False]
               and {**response, **results[1]} == probe(induction, offset, "SumToClosedForm(k)", executable),
               "proof fork lost a valid decrease or accepted an invalid one")


def _nested_recursion() -> None:
    data = b"module M; lemma Id(Nat n) ensures n == n + 1 proof by ?step;"
    offset = data.index(b"?step")
    conditional = "(if (true) Id else Id)"
    match = "(match (n) { 0 => Id, Succ(k) => Id, })"
    indirect = f"{conditional}(n)"
    candidates = ["Id", conditional, match, f"({conditional}, {match})", indirect, f"{match}(n)",
                  f"if (true) {indirect} else {indirect}"]
    with parser.cached_build(_ROOT) as compiled:
        snapshot = capture_goal(data, offset, compiled.executable)
        response = probe_candidates(snapshot, candidates)
        release_goal(snapshot)
        results = cast("list[Node]", response.pop("results"))
        for candidate, result in zip(candidates, results, strict=True):
            source = data.replace(b"?step", candidate.encode())
            with raises(HoldFastError) as refused:
                elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
            error = refused.exception
            ensure(error.kind == "type" and "must be a direct call" in error.message,
                   f"wrong recursive reference refusal for {candidate}: {error}")
            ensure(result["fits"] is False and result["diagnostic"] == {"kind": error.kind, "message": error.message}
                   and {**response, **result} == probe(data, offset, candidate, compiled.executable),
                   f"probe missed an indirect recursive reference in {candidate}: {result}")


def _pending_cleanup() -> None:
    data = b"""module Cleanup;
public interface IDispose { Unit Dispose(in This v); }
public record H(Nat Id);
public impl H : IDispose { public Unit Dispose(in H v) => (); }
public lemma Identity(Nat n) ensures n == n proof {}
public Nat Test(Nat n) { using let h = H(n); assert n == n by ?step; return n; }
"""
    observe = _Probe.observe

    def check_cleanup(checker: _Probe, state: _GoalState, by_node: Node) -> Node:
        [(name, cleanup)] = checker.active_using_cleanups
        ensure(name == "h" and not checker.local_borrows, "stale cleanup or loan")
        checker.local_borrows["temporary"] = ("in", name, ())
        with raises(HoldFastError) as live:
            cleanup({**state.environment, "temporary": state.environment["n"]}, by_node)
        ensure("borrow 'temporary' is still live" in live.exception.message, "cleanup escaped the fork")
        return observe(checker, state, by_node)

    with parser.cached_build(_ROOT) as compiled:
        snapshot = capture_goal(data, data.index(b"?step"), compiled.executable)
        with patch.object(_Probe, "observe", check_cleanup):
            response = probe_candidates(snapshot, ["Identity(n)", "n"])
        release_goal(snapshot)
        ensure([row["fits"] for row in cast("list[Node]", response["results"])] == [True, False],
               f"unexpected cleanup probe results: {response}")


def _premises() -> None:
    data = _SOURCE.encode("utf-8")
    offset = data.rindex(b"?step")
    with parser.cached_build(_ROOT) as compiled:
        snapshot = capture_goal(data, offset, compiled.executable)
        try:
            full = probe_candidates(snapshot, ["Four(n)"], premises="all")
            rows = cast("list[Node]", full["premises"])
            guards = [row for row in rows if row["proposition"] == "Eq(bool, eq_nat(n, 4), true)"]
            ensure(len(guards) == 1, f"missing branch guard: {rows}")
            guard = guards[0]
            guard_id = cast("str", guard["id"])
            ensure(guard["selected"] is True and guard["provisional"] is False, f"wrong guard: {rows}")
            other = [cast("str", row["id"]) for row in rows if row != guard]
            for selection, fits in (([guard_id], True), ("established", True), (other, False), ([], False)):
                reply = probe_candidates(snapshot, ["Four(n)"], premises=selection)
                validate_probe(reply, {"source": _SOURCE, "offset": offset,
                                       "candidates": ["Four(n)"], "premises": selection})
                [result] = cast("list[Node]", reply["results"])
                ensure(result["fits"] is fits and (result["missingPremise"] is None) is fits,
                       f"guard selection did not isolate its premise: {reply}")
            with raises(HoldFastError):
                probe_candidates(snapshot, ["Four(n)"], premises=["0" * 64])
            ensure(probe_candidates(snapshot, ["Four(n)"], premises="all") == full, "filtered the captured prefix")
        finally:
            release_goal(snapshot)
        for changed, site in ((data + b"\n", offset), (data, data.index(b"?step"))):
            snapshot = capture_goal(changed, site, compiled.executable)
            with raises(HoldFastError):
                probe_candidates(snapshot, ["Four(n)"], premises=[guard_id])
            release_goal(snapshot)
        # An independently known guard still establishes a fact with an earlier open proof.
        repeated = data.replace(b"assert n == n", b"assert n == 4")
        snapshot = capture_goal(repeated, repeated.rindex(b"?step"), compiled.executable)
        reply = probe_candidates(snapshot, ["Four(n)"], premises="established")
        release_goal(snapshot)
        ensure(cast("list[Node]", reply["results"])[0]["fits"] is True
               and [row["selected"] for row in cast("list[Node]", reply["premises"])] == [False, True],
               f"lost an independent guard with the same Boolean projection: {reply}")
        for invalid in (False, None, "unknown", [guard_id, guard_id], ["n"], [False],
                        [f"{i:064x}" for i in range(MAX_PREMISES + 1)]):
            with raises(ValueError):
                checked_premises(invalid)


def _premise_aliases() -> None:
    parameter = b"""module Probe;
public lemma Use(Nat a, Nat b, type[Eq<Nat>(a, b)] h) ensures a == b
proof { assert a == b by ?step; }
"""
    record = b"""module Probe;
public record Slot(Nat Value, Nat Other) invariant Value == 4 invariant Other == 4;
public Nat Need(Nat n) requires n == 4 => n;
public lemma Reflexive(Nat n) ensures true proof {}
public Nat Read(Slot s) { assert true by ?step; return s.Value; }
"""
    with parser.cached_build(_ROOT) as compiled:
        post = parameter.replace(b"Use(Nat", b"Use(ref Nat")
        for source, candidates in ((parameter, ["h", "old(h)"]), (post, ["final(h)"]),
                                   (record, ["Reflexive(Need(s.Value))", "Reflexive(Need(s.Other))"])):
            snapshot = capture_goal(source, source.index(b"?step"), compiled.executable)
            full = probe_candidates(snapshot, candidates, premises="all")
            hidden = probe_candidates(snapshot, candidates, premises=[])
            if source == record:
                [value] = [row for row in cast("list[Node]", full["premises"]) if "Value" in str(row["proposition"])]
                one = probe_candidates(snapshot, candidates, premises=[cast("str", value["id"])])
                ensure([item["fits"] for item in cast("list[Node]", one["results"])] == [True, False],
                       f"record invariants could not be selected separately: {one}")
                limit = HoldFastError("limit", 1, 1, "precondition budget exhausted")
                with patch.object(elaborate._Elaborator, "_prove_bool_precondition", side_effect=limit):
                    exhausted = probe_candidates(snapshot, candidates[:1])
                [refusal] = cast("list[Node]", exhausted["results"])
                ensure(refusal["diagnostic"] == {"kind": "limit", "message": limit.message}
                       and refusal["missingPremise"] is None, f"precondition limit misreported: {refusal}")
            release_goal(snapshot)
            ensure(all(item["fits"] for item in cast("list[Node]", full["results"])),
                   f"missing proof premise: {full}")
            ensure(not any(item["fits"] for item in cast("list[Node]", hidden["results"])),
                   f"hidden premise remained available: {hidden}")


def _provisional() -> None:
    source = _SOURCE.replace("assert n == n by ?step;", "assert n == 4 by ?first; assert n == 4;").replace(
        "if (n == 4) { assert n == 4 by ?step; }", "assert n == 4 by ?step;")
    arguments: Node = {"source": source, "offset": source.encode().index(b"?step"),
                       "candidate": "Four(n)", "premises": "established"}
    unfiltered = {**arguments, "premises": "all"}
    requests = [{"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {
        "name": "probe_proof", "arguments": args}} for i, args in enumerate((arguments, unfiltered), 1)]
    output = io.StringIO()
    proof_harness.serve_mcp_stdio(io.StringIO("".join(json.dumps(r) + "\n" for r in requests)), output, root=_ROOT)
    replies = [json.loads(line)["result"] for line in output.getvalue().splitlines()]
    ensure(all(reply["isError"] is False for reply in replies), f"premise selection failed: {replies}")
    strict, full = [reply["structuredContent"] for reply in replies]
    validate_probe(strict, arguments)
    validate_probe(full, unfiltered)
    ensure(full["fits"] is True and strict["fits"] is False and strict["missingPremise"] is not None,
           f"an earlier hole leaked through proof or contract checking: {replies}")
    [fact] = strict["premises"]
    ensure(fact["provisional"] is True and fact["selected"] is False and fact["id"] == full["premises"][0]["id"],
           f"wrong provisional premise: {fact}")
    for mutation in ({"premiseFilter": "all"}, {"premises": [{**fact, "selected": True}]},
                     {"premises": [{**fact, "proposition": "false"}]}, {"premises": [fact, fact]}):
        with raises(ValueError):
            validate_probe({**strict, **mutation}, arguments)


def _batch_protocol() -> None:
    offset = _SOURCE.encode("utf-8").index(b"?step")
    arguments: Node = {"source": _SOURCE, "offset": offset, "candidates": ["Identity(n)", "n", "Identity("]}
    request = {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {
        "name": "probe_proof", "arguments": arguments}}
    output = io.StringIO()
    proof_harness.serve_mcp_stdio(io.StringIO(json.dumps(request) + "\n"), output, root=_ROOT)
    reply = json.loads(output.getvalue())
    ensure(reply["result"]["isError"] is False, f"batch request failed: {reply}")
    response = cast("dict[str, object]", reply["result"]["structuredContent"])
    validate_probe(response, arguments)
    results = cast("list[dict[str, object]]", response["results"])
    ensure([row["fits"] for row in results] == [True, False, False], f"incorrect batch: {response}")
    for tampered in ({"offset": offset + 1}, {"kernelReplayed": True}, {"status": "accepted"},
                     {"results": results[::-1]}, {"results": results[1:]},
                     {"results": [{**results[0], "accepted": True}, *results[1:]]}):
        with raises(ValueError):
            validate_probe({**response, **tampered}, arguments)
    with raises(ValueError):
        validate_probe(response, {**arguments, "source": _SOURCE.replace("4", "5")})


def cases() -> list[Case]:
    return [
        Case("MCP probes exact proof occurrences without accepting open goals", _probe, lane="toolchain"),
        Case("Snapshot branches match reordered cold probes without rechecking the prefix", _forks, lane="toolchain"),
        Case("Cold and forked probes refuse nested self-references like full declarations", _nested_recursion,
             lane="toolchain"),
        Case("Proof branches retain independent pending cleanup callbacks", _pending_cleanup, lane="toolchain"),
        Case("MCP validates all proof candidates against a single open goal", _batch_protocol, lane="toolchain"),
        Case("Proof filters isolate branch guards and reject stale premise IDs", _premises, lane="toolchain"),
        Case("Hidden premises stay hidden through state lookups and record invariants", _premise_aliases, lane="toolchain"),
        Case("MCP excludes earlier holes and their Boolean projections", _provisional, lane="toolchain"),
    ]
