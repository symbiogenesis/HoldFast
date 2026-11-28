# SPDX-License-Identifier: Apache-2.0
"""Parser, protocol, elaborator, ownership, borrow, formatter, and Rocq 9.3.0 replay tests for 'Pattern as name'."""

import contextlib
import subprocess
import tempfile
from functools import partial
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    elaborate,
    loans,
    mathematical_authoring,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_protocol import _Protocol

ROOT = TOOLS.parent


def _replay_gallina(
    module_name: str,
    gallina: str,
    consumers: str,
    expected_reports: int,
    *,
    batch: rocq_cache.BatchChecker | None = None,
) -> None:
    ensure(not solver_ledger.ledger(gallina), f"unexpected solver-trust axioms:\n{gallina}")
    module = elaborate.gallina_module_name(module_name)
    with contextlib.ExitStack() as stack:
        if batch is None:
            directory = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="holdfast-aspat-")))
            stem = module_name
        else:
            directory = batch.work_dir
            stem = batch.unique_stem(module_name)
        target = directory / f"{stem}.v"
        unit_text, used_prelude = rocq_cache.use_cached_prelude(gallina + "\n" + consumers, directory)
        target.write_text(unit_text, encoding="utf-8")
        replay = subprocess.run(
            [*proofenv.rocq_command(), "-q", target.name],
            cwd=directory,
            capture_output=True,
            check=False,
            text=True,
            timeout=180,
        )
        ensure(replay.returncode == 0, f"rocq c failed:\n{replay.stderr}")
        solver_ledger.audit(replay.stdout, expected_reports, module, ())
        if batch is not None:
            if used_prelude:
                batch.register("HoldFastPrelude")
            batch.register(stem)
        else:
            rocq_cache.check_kernel(directory, ["HoldFastPrelude", stem] if used_prelude else [stem])


def _protocol_unit_cases() -> None:
    expr_src = b"match (x) { Some(v) as whole => 1 }"
    _Protocol(expr_src).visit({
        "kind": "match_expression",
        "span": [0, len(expr_src)],
        "value": {"kind": "name", "span": [7, 8], "name": {"text": "x", "span": [7, 8]}},
        "motive": None,
        "cases": [{
            "kind": "expression_case",
            "span": [12, 33],
            "pattern": {
                "kind": "as_pattern",
                "span": [12, 28],
                "pattern": {
                    "kind": "constructor_pattern",
                    "span": [12, 19],
                    "name": {"text": "Some", "span": [12, 16]},
                    "arguments": [{
                        "kind": "binding_pattern",
                        "span": [17, 18],
                        "name": {"text": "v", "span": [17, 18]},
                    }],
                },
                "name": {"text": "whole", "span": [23, 28]},
            },
            "value": {"kind": "nat", "span": [32, 33], "value": "1", "suffix": ""},
        }],
    }, (0, len(expr_src)))

    graded_src = b"match (x) { (a, b) as pair @ q => a }"
    _Protocol(graded_src).visit({
        "kind": "match_expression",
        "span": [0, len(graded_src)],
        "value": {"kind": "name", "span": [7, 8], "name": {"text": "x", "span": [7, 8]}},
        "motive": None,
        "cases": [{
            "kind": "expression_case",
            "span": [12, 35],
            "pattern": {
                "kind": "as_pattern",
                "span": [12, 30],
                "pattern": {
                    "kind": "tuple_pattern",
                    "span": [12, 18],
                    "patterns": [
                        {"kind": "binding_pattern", "span": [13, 14], "name": {"text": "a", "span": [13, 14]}},
                        {"kind": "binding_pattern", "span": [16, 17], "name": {"text": "b", "span": [16, 17]}},
                    ],
                },
                "name": {"text": "pair", "span": [22, 26]},
                "grade": {"kind": "name", "span": [29, 30], "name": {"text": "q", "span": [29, 30]}},
            },
            "value": {"kind": "name", "span": [34, 35], "name": {"text": "a", "span": [34, 35]}},
        }],
    }, (0, len(graded_src)))

    bad_kw_src = b"match (x) { Some(v) to whole => 1 }"
    with raises(HoldFastError, msg="tampered 'as' keyword accepted") as err_kw:
        _Protocol(bad_kw_src).visit({
            "kind": "match_expression",
            "span": [0, len(bad_kw_src)],
            "value": {"kind": "name", "span": [7, 8], "name": {"text": "x", "span": [7, 8]}},
            "motive": None,
            "cases": [{
                "kind": "expression_case",
                "span": [12, 33],
                "pattern": {
                    "kind": "as_pattern",
                    "span": [12, 28],
                    "pattern": {
                        "kind": "constructor_pattern",
                        "span": [12, 19],
                        "name": {"text": "Some", "span": [12, 16]},
                        "arguments": [{
                            "kind": "binding_pattern",
                            "span": [17, 18],
                            "name": {"text": "v", "span": [17, 18]},
                        }],
                    },
                    "name": {"text": "whole", "span": [23, 28]},
                },
                "value": {"kind": "nat", "span": [32, 33], "value": "1", "suffix": ""},
            }],
        }, (0, len(bad_kw_src)))
    ensure(err_kw.exception.kind == "protocol", f"wrong error kind: {err_kw.exception}")

    for label, src, binder_text in (
        ("uppercase-binder", b"match (x) { Some(v) as Whole => 1 }", "Whole"),
        ("wildcard-binder", b"match (x) { Some(v) as _ => 1 }", "_"),
        ("dotted-binder", b"match (x) { Some(v) as M.a => 1 }", "M.a"),
    ):
        pat_end = src.index(b" =>")
        name_start = src.index(binder_text.encode())
        with raises(HoldFastError, msg=f"invalid as_pattern {label} accepted") as raised:
            _Protocol(src).visit({
                "kind": "match_expression",
                "span": [0, len(src)],
                "value": {"kind": "name", "span": [7, 8], "name": {"text": "x", "span": [7, 8]}},
                "motive": None,
                "cases": [{
                    "kind": "expression_case",
                    "span": [12, len(src) - 2],
                    "pattern": {
                        "kind": "as_pattern",
                        "span": [12, pat_end],
                        "pattern": {
                            "kind": "constructor_pattern",
                            "span": [12, 19],
                            "name": {"text": "Some", "span": [12, 16]},
                            "arguments": [{
                                "kind": "binding_pattern",
                                "span": [17, 18],
                                "name": {"text": "v", "span": [17, 18]},
                            }],
                        },
                        "name": {"text": binder_text, "span": [name_start, pat_end]},
                    },
                    "value": {"kind": "nat", "span": [len(src) - 3, len(src) - 2], "value": "1", "suffix": ""},
                }],
            }, (0, len(src)))
        ensure(raised.exception.kind == "protocol", f"{label} wrong error kind: {raised.exception}")


def _parser_and_formatter_and_lint_cases() -> None:
    source = b"""module FormatAsPatterns;

/// Pair record for formatting round-trip.
public record PairBox(Nat Head, Nat Tail);

/// Optional box union for formatting round-trip.
public union OptBox
{
    Boxed(PairBox item);
    Empty();
}

/// Extracts and sums values using nested whole-plus-parts patterns.
public Nat Extract(OptBox box, Nat expected)
{
    let PairBox(h, t) as initPair = PairBox(expected, 1);
    let Boxed(PairBox(a, b) as inner) as whole = box else { return h + t + initPair.Head; }
    if (box is Boxed(p) as matched && matched != Empty)
    {
        return match (box)
        {
            Boxed(PairBox(== expected as tagVal, body) as pkt) when pkt.Tail > 0 =>
                tagVal + body + a + b + inner.Head + pkt.Tail + (if (matched == whole) 1 else 0),
            _ => 0,
        };
    }
    return 0;
}
"""
    with parser.cached_build(ROOT) as compiled:
        formatted, orig_comp, fmt_comp = mathematical_authoring.format_checked(compiled, source)
        ensure(b"PairBox(h, t) as initPair" in formatted, f"formatter altered let as_pattern:\n{formatted.decode()}")
        ensure(
            b"Boxed(PairBox(a, b) as inner) as whole" in formatted,
            f"formatter altered nested let-else as_pattern:\n{formatted.decode()}",
        )
        ensure(
            b"Boxed(PairBox(== expected as tagVal, body) as pkt)" in formatted,
            f"formatter altered combined pin/as_pattern:\n{formatted.decode()}",
        )
        ensure(mathematical_authoring.format_syntax(compiled, formatted) == formatted, "formatting not idempotent")
        ensure(orig_comp.gallina.split("\n", 2)[2] == fmt_comp.gallina.split("\n", 2)[2],
               "formatted Gallina differed from original")

        clean_findings = mathematical_authoring.lint_source(compiled, formatted)
        ensure(
            not any(f.code == "HOLDFAST101" for f in clean_findings),
            f"unexpected HOLDFAST101 on camelCase as_pattern: {clean_findings}",
        )

        snake_source = b"""module LintAsSnake;

/// Record for lint check.
public record Box(Nat Val);

/// Uses snake_case in an as pattern binder.
public Nat Sum(Box b) => match (b)
{
    Box(v) as whole_box => v + whole_box.Val,
};
"""
        snake_findings = mathematical_authoring.lint_source(compiled, snake_source)
        ensure(
            any(f.code == "HOLDFAST101" and "whole_box" in f.message for f in snake_findings),
            f"expected HOLDFAST101 for snake_case as_pattern binder, got {snake_findings}",
        )


def _elaboration_and_rocq_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module AsPatternsReplay;

public union Option<T>
{
    Some(T Value);
    None();
}

public record Packet(Nat Head, Nat Body);

public Nat DecodeResult(Result<Packet, Nat> item, Nat expected)
{
    return match (item)
    {
        Ok(Packet(== expected as h, b) as pkt) as whole when pkt.Head == h =>
            h + b + pkt.Body + (if (whole == Ok(pkt)) expected + 10 else 0),
        Ok(Packet(h, b) as pkt) => h + b + pkt.Head,
        Err(code) as errVal => if (errVal == Err(code)) code else 0,
    };
}

public lemma DecodeResultSound()
    ensures DecodeResult(Ok(Packet(7, 3)), 7) == 30
    ensures DecodeResult(Ok(Packet(5, 3)), 7) == 13
    ensures DecodeResult(Err(9), 7) == 9
    proof
    {
        assert DecodeResult(Ok(Packet(7, 3)), 7) == 30;
        assert DecodeResult(Ok(Packet(5, 3)), 7) == 13;
        assert DecodeResult(Err(9), 7) == 9;
    }

public Nat MatchStmtTuple(Nat x, Nat y)
{
    match ((x, y))
    {
        (0 as z, b) as pair => {
            let (p0, p1) = pair;
            return z + b + p0 + p1;
        },
        (a, b) as pair => {
            let (p0, p1) = pair;
            return a + b + p0 + p1;
        },
    }
}

public lemma MatchStmtTupleSound()
    ensures MatchStmtTuple(0, 5) == 10
    ensures MatchStmtTuple(3, 5) == 16
    proof
    {
        assert MatchStmtTuple(0, 5) == 10;
        assert MatchStmtTuple(3, 5) == 16;
    }

public Result<type (Nat, Nat), Nat> MakePairOk(Nat first, Nat second) => Ok((first, second));

public Nat LetAndElse(Option<Packet> mopt, Nat seed)
{
    let (a, b) as pair = (seed, seed + 1);
    let (p0, p1) = pair;
    let Some(Packet(h, body) as pkt) as wholeOpt = mopt else { return a + b + p0 + p1; }
    let Ok((okTag, okBody) as okPair) = MakePairOk(pkt.Head, body) else { return 0; }
    let (q0, q1) = okPair;
    if (wholeOpt is Some(Packet(v, _) as matchedPkt) as matchedOpt && matchedOpt == Some(matchedPkt))
    {
        return h + body + pkt.Head + okTag + okBody + q0 + q1 + v;
    }
    return 0;
}

public lemma LetAndElseSound()
    ensures LetAndElse(Some(Packet(4, 5)), 1) == 35
    ensures LetAndElse(None, 2) == 10
    proof
    {
        assert LetAndElse(Some(Packet(4, 5)), 1) == 35;
        assert LetAndElse(None, 2) == 10;
    }

public Nat LiteralAndLabeledAs(Option<Packet> opt, u32 code, bool flag, char ch)
{
    let n = match (code)
    {
        42u32 as matchedCode => if (matchedCode == 42u32) 1 else 0,
        _ => 2,
    };
    let b = match (flag)
    {
        true as t => if (t) 10 else 0,
        false => 20,
    };
    let c = match (ch)
    {
        'a' as ca => if (ca == 'a') 100 else 0,
        _ => 200,
    };
    let p = match (opt)
    {
        Some(Packet(Head: h, Body: body) as pkt) => h + body + pkt.Head,
        None => 0,
    };
    return n + b + c + p;
}

public lemma LiteralAndLabeledSound()
    ensures LiteralAndLabeledAs(Some(Packet(3, 4)), 42u32, true, 'a') == 121
    ensures LiteralAndLabeledAs(None, 7u32, false, 'b') == 222
    proof
    {
        assert LiteralAndLabeledAs(Some(Packet(3, 4)), 42u32, true, 'a') == 121;
        assert LiteralAndLabeledAs(None, 7u32, false, 'b') == 222;
    }

public Nat IsPostcondition(Option<Packet> opt)
{
    return match (opt)
    {
        Some(Packet(h, b) as pkt) => pkt.Head + b + h,
        None => 0,
    };
}

public lemma IsPostconditionSound(Nat x, Nat y)
    ensures Some(Packet(x, y)) is Some(Packet(h, b) as pkt) ==> pkt == Packet(x, y)
    ensures IsPostcondition(Some(Packet(x, y))) == Packet(x, y).Head + y + x
    ensures IsPostcondition(None) == 0
    proof
    {
        assert Some(Packet(x, y)) is Some(Packet(h, b) as pkt) ==> pkt == Packet(x, y);
        assert IsPostcondition(Some(Packet(x, y))) == Packet(x, y).Head + y + x;
        assert IsPostcondition(None) == 0;
    }

public record Handle(owned Nat Fd);

public record OwnedPkt(Nat Tag, Handle H);

public definition Nat SpecOwnedAs(OwnedPkt p) =>
    match (p)
    {
        OwnedPkt(tag, Handle(fd) as h) as whole =>
            tag + fd + h.Fd + whole.Tag,
    };

public lemma SpecOwnedAsSound(Nat fd)
    requires fd == 11
    ensures SpecOwnedAs(OwnedPkt(5, Handle(move fd))) == 32
    proof
    {
        assert SpecOwnedAs(OwnedPkt(5, Handle(move fd))) == 32;
    }

public theorem OwnedAsTheorem(Nat t, Nat fd)
    ensures SpecOwnedAs(OwnedPkt(t, Handle(move fd))) == t + fd + fd + t
    ensures match (OwnedPkt(t, Handle(move fd))) { OwnedPkt(tag, Handle(x) as h) as whole => tag + x + h.Fd + whole.Tag } == SpecOwnedAs(OwnedPkt(t, Handle(move fd)))
    proof
    {
        assert SpecOwnedAs(OwnedPkt(t, Handle(move fd))) == t + fd + fd + t;
        assert match (OwnedPkt(t, Handle(move fd))) { OwnedPkt(tag, Handle(x) as h) as whole => tag + x + h.Fd + whole.Tag } == SpecOwnedAs(OwnedPkt(t, Handle(move fd)));
    }

public Nat ReadHandle(in Handle h) => h.Fd;

public Nat ReadPktWhole(in OwnedPkt p) => p.Tag + p.H.Fd;

public Nat SharedInAsMatch(in OwnedPkt p)
{
    return match (p)
    {
        OwnedPkt(tag, h) as pkt => tag + ReadHandle(in h) + ReadPktWhole(in pkt),
    };
}

public Nat SharedInAsLet(in OwnedPkt p)
    ensures result == (p.Tag + p.H.Fd) + (p.Tag + p.H.Fd)
{
    let OwnedPkt(tag, h) as pkt = in p;
    return tag + ReadHandle(in h) + ReadPktWhole(in pkt);
}

public Nat SafeNonMovingAs(owned OwnedPkt p)
{
    match (p)
    {
        OwnedPkt(tag, _) as pkt => {
            return tag + pkt.Tag + pkt.H.Fd;
        },
    }
}

public theorem BorrowAndNonMovingSound(Nat fd)
    requires fd == 9
    ensures match (OwnedPkt(4, Handle(move fd))) { OwnedPkt(tag, Handle(x) as h) as whole => SharedInAsMatch(in whole) + SharedInAsLet(in whole) + SafeNonMovingAs(move whole) } == 69
    proof
    {
        assert match (OwnedPkt(4, Handle(move fd))) { OwnedPkt(tag, Handle(x) as h) as whole => SharedInAsMatch(in whole) + SharedInAsLet(in whole) + SafeNonMovingAs(move whole) } == 69;
    }

public Nat InlineProofOwnedAs(owned OwnedPkt p)
{
    proof
    {
        assert match (p) { OwnedPkt(tag, Handle(fd) as h) as whole => tag + fd + h.Fd + whole.Tag } == match (p) { OwnedPkt(t, Handle(x) as hx) => t + x + hx.Fd + t };
    }
    return p.Tag + p.H.Fd;
}
"""
    with parser.cached_build(ROOT) as compiled:
        res = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))

    mod = elaborate.gallina_module_name("AsPatternsReplay")
    exports = [
        name for name in solver_ledger.math_exports(res.gallina)
        if any(tag in name for tag in ("_ensures_", "OwnedAsTheorem", "BorrowAndNonMovingSound", "SpecOwnedAsSound"))
    ]
    ensure(len(exports) >= 9, f"expected ensures/theorem exports in AsPatternsReplay, got {exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in exports) + "\n"
    _replay_gallina("AsPatternsReplay", res.gallina, consumers, len(exports), batch=batch)


def _elaboration_refusals() -> None:
    prefix = """module AsPatternNeg;
public union Option<T> { Some(T Value); None(); }
public record Packet(Nat Head, Nat Tail);
public record Handle(owned Nat Fd);
public record OwnedPkt(Nat Tag, Handle H);
public Unit ConsumePkt(owned OwnedPkt p) => ();
public Unit ConsumeHandle(owned Handle h) => ();
"""
    cases = (
        ("owned-handle-inner-as-match",
         "public Nat F(owned Handle h) => match (h) { Handle(fd) as whole => fd + whole.Fd };",
         "type"),
        ("owned-pkt-whole-and-part-match",
         "public Nat F(owned OwnedPkt p) => match (p) { OwnedPkt(tag, h) as pkt => tag + pkt.Tag + h.Fd };",
         "type"),
        ("owned-pkt-whole-and-part-let",
         "public Nat F(owned OwnedPkt p) { let OwnedPkt(tag, h) as pkt = move p; return tag + pkt.Tag + h.Fd; }",
         "type"),
        ("owned-option-as-match",
         "public Nat F(owned Option<Handle> opt) => match (opt) { Some(Handle(fd)) as whole => fd, None => 0 };",
         "type"),
        ("owned-option-as-let-else",
         "public Nat F(owned Option<Handle> opt) { let Some(Handle(fd)) as whole = move opt else { return 0; } return fd; }",
         "type"),
        ("owned-pair-as-match",
         "public Nat F(owned Handle h) => match ((h, 1)) { (x, y) as pair => x.Fd + y };",
         "type"),
        ("owned-double-alias-match",
         "public Nat F(owned Handle h) => match (h) { (a as b) => a.Fd + b.Fd };",
         "type"),
        ("generic-option-as-match",
         "public Nat F<T>(Option<T> opt) => match (opt) { Some(v) as whole => 1, None => 0 };",
         "type"),
        ("shared-in-var-pattern-destruct",
         "public Nat F(in OwnedPkt p) { var OwnedPkt(tag, h) as pkt = in p; return tag + pkt.Tag + h.Fd; }",
         "type"),
        ("move-through-in-as-whole",
         "public Unit F(in OwnedPkt p) { match (p) { OwnedPkt(tag, h) as pkt => { return ConsumePkt(move pkt); } } }",
         "type"),
        ("move-through-in-as-part",
         "public Unit F(in OwnedPkt p) { match (p) { OwnedPkt(tag, h) as pkt => { return ConsumeHandle(move h); } } }",
         "type"),
        ("duplicate-as-binder-record",
         "public Nat F(Packet x) => match (x) { Packet(p, _) as p => p };",
         "name"),
        ("duplicate-as-binder-tuple",
         "public Nat F((Nat, Nat) x) => match (x) { (a, b) as a => b };",
         "name"),
        ("unexamined-result-inside-as-tuple",
         "public Nat F((Result<Nat, Nat>, Nat) r) { match (r) { (inner, n) as whole => { return n; }, } }",
         "type"),
    )
    with parser.cached_build(ROOT) as compiled:
        for label, tail, expected_kind in cases:
            bad = (prefix + tail).encode("utf-8")
            with raises(HoldFastError, msg=f"{label} unexpectedly succeeded") as raised:
                elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
            ensure(raised.exception.kind == expected_kind, f"{label} wrong error kind: {raised.exception}")

        # Positive contrast: generic Option<T> as_pattern is allowed on shared `in` borrows and in `definition`.
        good_in = (prefix + "public Nat F<T>(in Option<T> opt) => match (opt) { Some(v) as whole => 1, None => 0 };").encode("utf-8")
        elaborate.elaborate(good_in, parser.parse_source(compiled, good_in, surface=True))
        good_spec = (prefix + "public definition Nat F<T>(Option<T> opt) => match (opt) { Some(v) as whole => 1, None => 0 };").encode("utf-8")
        elaborate.elaborate(good_spec, parser.parse_source(compiled, good_spec, surface=True))


def _cfg_loan_analysis() -> None:
    source = b"""module AsPatternLoans;

public record Handle(owned Nat Fd);
public record OwnedPkt(Nat Tag, Handle H);
public union Option<T> { Some(T Value); None(); }

public Nat SharedInOk(in OwnedPkt p) {
    return match (p) {
        OwnedPkt(tag, h) as pkt => tag + pkt.Tag + h.Fd,
    };
}

public Nat ExaminedResultAs(Result<Nat, Nat> r) {
    return match (r) {
        Ok(v) as whole => v,
        Err(e) => e,
    };
}

public Nat ExaminedTupleResultAs((Result<Nat, Nat>, Nat) r) {
    return match (r) {
        (Ok(v), n) as whole => v + n,
        (Err(e), n) as whole => e + n,
    };
}

public Nat UnexaminedResultWild((Result<Nat, Nat>, Nat) r) {
    match (r) {
        (inner, n) as whole => {
            return n;
        },
    }
}

public Nat LetElseOptionAs(Option<Nat> opt) {
    let Some(v) as matched = opt else { return 0; }
    return v;
}
"""
    with parser.cached_build(ROOT) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)

    shared_rep = loans.analyze_function(tree, "SharedInOk")
    ensure(all(not path.issues for path in shared_rep.paths), f"unexpected loan issues in SharedInOk: {shared_rep.paths}")

    res_rep = loans.analyze_function(tree, "ExaminedResultAs")
    ensure(all(not path.issues for path in res_rep.paths), f"unexpected loan issues in ExaminedResultAs: {res_rep.paths}")

    tuple_res_rep = loans.analyze_function(tree, "ExaminedTupleResultAs")
    ensure(
        all(not path.issues for path in tuple_res_rep.paths),
        f"unexpected loan issues in ExaminedTupleResultAs: {tuple_res_rep.paths}",
    )

    else_rep = loans.analyze_function(tree, "LetElseOptionAs")
    ensure(all(not path.issues for path in else_rep.paths), f"unexpected loan issues in LetElseOptionAs: {else_rep.paths}")


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("as-patterns-protocol-unit", _protocol_unit_cases),
        Case("as-patterns-parser-formatter-lint", _parser_and_formatter_and_lint_cases, lane="toolchain"),
        Case("as-patterns-elaboration-and-rocq-replay", partial(_elaboration_and_rocq_replay, batch=batch), lane="toolchain"),
        Case("as-patterns-elaboration-refusals", _elaboration_refusals, lane="toolchain"),
        Case("as-patterns-cfg-loan-analysis", _cfg_loan_analysis, lane="toolchain"),
        Case("kernel check as patterns with rocqchk", batch.verify_all, lane="toolchain"),
    ]
