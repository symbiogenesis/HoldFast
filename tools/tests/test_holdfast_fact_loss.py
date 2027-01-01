# SPDX-License-Identifier: Apache-2.0
"""Check source-bound witnesses for rejected stale facts, including ambiguous histories."""

from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    clause_diagnostics,
    diagnostic_session,
    elaborate,
    loans,
    package_diagnostics,
    packages,
    parser,
)
from toolchain.ast import DiagnosticRule, HoldFastError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.source import SourceSnapshot

type Object = dict[str, object]

_SPAN = """module Bounds;
public byte Packet() {
    /* \U0001f680 */ var s = Span.AllocZeroed(4usize);
    var t = Span.AllocZeroed(4usize);
    t = t.Slice(0usize, 1usize);
    s = s.Slice(0usize, 1usize);
    return s[2usize];
}
""".replace("\n", "\r\n")

_CLEAR = """module Calls;
private byte Clear(ref byte p) ~> writes(p) { p = 0u8; return p; }
public byte Unsafe(ref byte p) ~> writes(p) requires p != 0u8 {
    return Clear(ref p) / p;
}
"""


def _reject(compiled: parser.Build, source: str) -> HoldFastError:
    raw = source.encode()
    parsed = parser.parse_source(compiled, raw, surface=True)
    with raises(HoldFastError, msg=f"accepted stale fact in {source}") as raised:
        elaborate.elaborate(raw, parsed)
    error = raised.exception
    ensure(error.kind == "type", str(error))
    return error


def _expect(error: HoldFastError, source: str, *texts: str) -> None:
    ensure(error.fact_loss is not None, str(error))
    sites = tuple(source.encode()[a:b].decode() for a, b in error.related_spans)
    ensure(sites == texts, f"{sites} != {texts}: {error}")


def _span() -> None:
    first, change = "var s = Span.AllocZeroed(4usize);", "s = s.Slice(0usize, 1usize);"
    with parser.cached_build(TOOLS.parent) as compiled:
        for use in ("s[2usize]", "s[2usize] = 0u8;", "s.Write(2usize, 0u8)"):
            replacement = f"return {use};" if use == "s[2usize]" else use.rstrip(";") + "; return 0u8;"
            source = _SPAN.replace("return s[2usize];", replacement)
            error = _reject(compiled, source)
            _expect(error, source, first, change, use)
            ensure("was 4" in str(error) and "with length 1" in str(error), str(error))
        source = _SPAN.replace("2usize", "5usize")
        ensure(_reject(compiled, source).fact_loss is None, "incorrectly attributed an always-invalid index")
        for store in ("s[0usize] = 1u8;", "s.Write(0usize, 1u8);"):
            source = _SPAN.replace(change, f"{change} {store}")
            _expect(_reject(compiled, source), source, first, change, "s[2usize]")
        both = _SPAN.replace(change, f"var i = 2usize; {change} i = 3usize;").replace("s[2usize]", "s[i]")
        ensure(_reject(compiled, both).fact_loss is None, "combined two earlier versions into a spurious bound")
        repaired = _SPAN.replace("2usize", "0usize").encode()
        elaborate.elaborate(repaired, parser.parse_source(compiled, repaired, surface=True))
        symbolic = """module Index;
public byte Read(in Span<byte> s, ref usize i) requires s.CanRead && i < s.Length {
    i = s.Length;
    return s[i];
}
"""
        _expect(_reject(compiled, symbolic), symbolic, "i < s.Length", "i = s.Length;", "s[i]")


def _numeric() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        error = _reject(compiled, _CLEAR)
        _expect(error, _CLEAR, "p != 0u8", "Clear(ref p)", "Clear(ref p) / p")
        ensure(error.rule == DiagnosticRule.NONZERO_DIVISOR and "Call writes 'p'" in str(error), str(error))
        branch = """module Branch;
public Nat Divide(ref Nat d) {
    if (d == 0) { return 0; }
    d = 0;
    return 1 / d;
}
"""
        _expect(_reject(compiled, branch), branch, "d == 0", "d = 0;", "1 / d")
        for predicate in ("0u8 < p", "p >= 1u8", "p == 7u8"):
            source = _CLEAR.replace("p != 0u8", predicate)
            _expect(_reject(compiled, source), source, predicate, "Clear(ref p)", "Clear(ref p) / p")
        alias = "module M; public u32 F() { var x = 5u32; let r = ref x; r = 0u32; return 4u32 / x; }"
        _expect(_reject(compiled, alias), alias, "var x = 5u32;", "r = 0u32;", "4u32 / x")
        assertion = "module M; public u32 F() { var x = 5u32; assert x == 5u32; x = 6u32; assert x == 5u32; return x; }"
        _expect(_reject(compiled, assertion), assertion, "var x = 5u32;", "x = 6u32;", "assert x == 5u32;")
        reestablished = "module M; public Nat F() { var x = 3; x = 0; x = 2; x = 0; return 6 % x; }"
        _expect(_reject(compiled, reestablished), reestablished, "x = 2;", "x = 0;", "6 % x")
        for requirement in ("", "requires p >= 0u8", "requires p != 0u8 || p == 0u8"):
            unrelated = _CLEAR.replace("requires p != 0u8", requirement)
            ensure(_reject(compiled, unrelated).fact_loss is None, "unsupported nonzero origin was invented")
        repaired = _CLEAR.replace("return Clear(ref p) / p;", "let d = p; return Clear(ref p) / d;").encode()
        elaborate.elaborate(repaired, parser.parse_source(compiled, repaired, surface=True))


def _surfaces() -> None:
    snapshot = SourceSnapshot("untitled:bounds.hf", 7, _SPAN, 3)
    with parser.cached_build(TOOLS.parent) as compiled:
        for source in (_SPAN, _CLEAR):
            snap = SourceSnapshot(snapshot.uri, 7, source, 3)
            item, = clause_diagnostics.lsp_diagnostics(compiled, snap)
            data = cast("Object", item["data"])
            evidence = cast("Object", data["fact_loss"])
            related = cast("list[Object]", item["relatedInformation"])
            ensure(len(related) == 2 and data["proof_authority"] is False, str(item))
            for loc, key in zip(related, ("established", "invalidated"), strict=True):
                start, end = cast("tuple[int, int]", evidence[key])
                ensure(loc["location"] == {"uri": snapshot.uri, "range": {
                    "start": snap.byte_to_lsp_position(start), "end": snap.byte_to_lsp_position(end),
                }}, str(loc))
            report = clause_diagnostics.report(compiled, snap, producer="0" * 64, max_models=128, smt=False, as_sarif=True)
            run, = cast("list[Object]", report["runs"])
            result, = cast("list[Object]", run["results"])
            ensure(len(cast("list[Object]", result["relatedLocations"])) == 2, str(result))
        parsed = parser.parse_source(compiled, snapshot.source, surface=True)
        with raises(HoldFastError, msg="package accepted shortened span") as raised:
            elaborate.elaborate_package([(snapshot.source, parsed)])
        closure = packages.Closure({}, {"Bounds": snapshot.source}, {}, set())
        overlay = package_diagnostics._diagnostic(raised.exception, [], b"lock", closure, {}, {"Bounds": snapshot})
        ensure(overlay is not None, str(raised.exception))
        diagnostic = cast("Object", cast("Object", overlay)["diagnostic"])
        ensure("fact_loss" in cast("Object", diagnostic["data"])
               and len(cast("list[Object]", diagnostic["relatedInformation"])) == 2, str(overlay))
        changed = SourceSnapshot(snapshot.uri, 8, _SPAN.replace("2usize", "0usize"), 4)
        ensure(package_diagnostics._diagnostic(raised.exception, [], b"lock", closure, {}, {"Bounds": changed}) is None,
               "stale package spans were attached to a changed overlay")
        error = _reject(compiled, _SPAN)
        conflict = diagnostic_session.extract_loan_conflict(snapshot.source, error, parsed=parsed)
        ensure(conflict is not None and conflict["conflictSpans"] == list(map(list, error.related_spans)), str(conflict))
        ensure(diagnostic_session.extract_loan_conflict(b" " + snapshot.source, error, parsed=parsed) is None,
               "edited buffer retained stale sites")
    session = diagnostic_session.DiagnosticSession()
    session.update_document(snapshot.source)
    goal, = session.check_current(TOOLS.parent, replay_rocq=False).goals
    ensure(goal.conflict_spans == error.related_spans and goal.span == error.source_span, str(goal))
    session.update_document(snapshot.source.replace(b"2usize", b"0usize"))
    repaired = session.check_current(TOOLS.parent, replay_rocq=False)
    ensure(all(not g.conflict_spans and g.kind != "loan-conflict" for g in repaired.goals), str(repaired))


def _loan() -> None:
    sites: dict[str, Object] = {
        "before": {"kind": "assert", "span": [0, 4]},
        "change": {"kind": "assignment", "span": [5, 10]},
        "use": {"kind": "name", "span": [11, 14]},
    }
    source = "fact write use"
    checker = elaborate._Elaborator(_SurfaceSyntaxDecoder(source.encode()))
    owners = (loans.Owner("buf"),)
    for place, event, reason in (
        (loans.Place("buf"), loans.Access(loans.Place("buf"), "write"), "write of 'buf'"),
        (loans.Place("buf"), loans.Access(loans.Place("buf"), "move"), "move of 'buf'"),
        (loans.Place("buf", ("@i",)), loans.InvalidateSymbol("@i"), "Index 'i'"),
    ):
        graph = loans.Graph("before", (
            loans.Node("before", loans.AssumeRefinement("fits", place), ("change",)),
            loans.Node("change", event, ("use",)),
            loans.Node("use", loans.UseRefinement("fits")),
        ))
        issue, = loans.analyze(owners, graph).paths[0].issues
        lowered = loans.LoweredFunction("F", owners, graph, sites)
        error = checker._format_borrow_conflict_error(issue, lowered, {}, sites["before"])
        _expect(error, source, "fact", "write", "use")
        ensure(reason in str(error) and error.source_span == (11, 14), str(error))
        missing = loans.LoweredFunction("F", owners, graph, {"use": sites["use"]})
        ensure(checker._format_borrow_conflict_error(issue, missing, {}, sites["before"]).fact_loss is None,
               "missing source sites were invented")


def cases() -> list[Case]:
    return [
        Case("explain invalidated loan facts without inventing missing sites", _loan),
        Case("explain shortened spans and stale checked indices", _span, lane="toolchain"),
        Case("explain lost guards, assertions and writebacks", _numeric, lane="toolchain"),
        Case("locate stale facts in sessions, JSON, SARIF and editor ranges", _surfaces, lane="toolchain"),
    ]
