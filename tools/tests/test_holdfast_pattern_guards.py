# SPDX-License-Identifier: Apache-2.0
"""Parser, protocol, elaborator, borrow, formatter, and Rocq 9.3.0 replay tests for pin patterns and match guards."""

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
            directory = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="holdfast-patguard-")))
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
    expr_src = b"match (x) { == y when z => 1 }"
    _Protocol(expr_src).visit({
        "kind": "match_expression",
        "span": [0, len(expr_src)],
        "value": {"kind": "name", "span": [7, 8], "name": {"text": "x", "span": [7, 8]}},
        "motive": None,
        "cases": [{
            "kind": "expression_case",
            "span": [12, 28],
            "pattern": {
                "kind": "pin_pattern",
                "span": [12, 16],
                "value": {"kind": "name", "span": [15, 16], "name": {"text": "y", "span": [15, 16]}},
            },
            "guard": {"kind": "name", "span": [22, 23], "name": {"text": "z", "span": [22, 23]}},
            "value": {"kind": "nat", "span": [27, 28], "value": "1", "suffix": ""},
        }],
    }, (0, len(expr_src)))

    stmt_src = b"match (x) { _ when z => return; }"
    _Protocol(stmt_src).visit({
        "kind": "match",
        "span": [0, len(stmt_src)],
        "value": {"kind": "name", "span": [7, 8], "name": {"text": "x", "span": [7, 8]}},
        "motive": None,
        "cases": [{
            "kind": "case",
            "span": [12, 31],
            "pattern": {"kind": "wildcard_pattern", "span": [12, 13]},
            "guard": {"kind": "name", "span": [19, 20], "name": {"text": "z", "span": [19, 20]}},
            "statements": [{"kind": "return", "span": [24, 31], "value": None}],
        }],
    }, (0, len(stmt_src)))

    bad_pin_src = b"match (x) { != y => 1 }"
    with raises(HoldFastError, msg="tampered pin operator accepted") as err_pin:
        _Protocol(bad_pin_src).visit({
            "kind": "match_expression",
            "span": [0, len(bad_pin_src)],
            "value": {"kind": "name", "span": [7, 8], "name": {"text": "x", "span": [7, 8]}},
            "motive": None,
            "cases": [{
                "kind": "expression_case",
                "span": [12, 21],
                "pattern": {
                    "kind": "pin_pattern",
                    "span": [12, 16],
                    "value": {"kind": "name", "span": [15, 16], "name": {"text": "y", "span": [15, 16]}},
                },
                "value": {"kind": "nat", "span": [20, 21], "value": "1", "suffix": ""},
            }],
        }, (0, len(bad_pin_src)))
    ensure(err_pin.exception.kind == "protocol", f"wrong error kind: {err_pin.exception}")

    bad_guard_src = b"match (x) { _ then z => 1 }"
    with raises(HoldFastError, msg="tampered guard keyword accepted") as err_guard:
        _Protocol(bad_guard_src).visit({
            "kind": "match_expression",
            "span": [0, len(bad_guard_src)],
            "value": {"kind": "name", "span": [7, 8], "name": {"text": "x", "span": [7, 8]}},
            "motive": None,
            "cases": [{
                "kind": "expression_case",
                "span": [12, 25],
                "pattern": {"kind": "wildcard_pattern", "span": [12, 13]},
                "guard": {"kind": "name", "span": [19, 20], "name": {"text": "z", "span": [19, 20]}},
                "value": {"kind": "nat", "span": [24, 25], "value": "1", "suffix": ""},
            }],
        }, (0, len(bad_guard_src)))
    ensure(err_guard.exception.kind == "protocol", f"wrong error kind: {err_guard.exception}")


def _parser_and_formatter_cases() -> None:
    source = b"""module FormatPinGuard;

/// Header record for formatting round-trip.
public record Header(Nat Version, Nat Length);

/// Decodes a header using pin patterns and match guards.
public Nat Decode(Header hdr, Nat magic, Nat input)
{
    let decoded = match (hdr)
    {
        Header(== (magic + 1), len) when (len > 0) => len,
        Header(== magic, len) when len > 0 => len + 1,
        _ => 0,
    };
    match (input)
    {
        threshold when threshold == 1 => return decoded + threshold;
        _ => return decoded;
    }
}
"""
    with parser.cached_build(ROOT) as compiled:
        formatted, orig_comp, fmt_comp = mathematical_authoring.format_checked(compiled, source)
        ensure(b"== (magic + 1)" in formatted, f"formatter altered pin parenthesization:\n{formatted.decode()}")
        ensure(b"when (len > 0)" in formatted, f"formatter altered guard parenthesization:\n{formatted.decode()}")
        ensure(b"threshold when threshold == 1" in formatted, f"formatter altered guard arm:\n{formatted.decode()}")
        ensure(mathematical_authoring.format_syntax(compiled, formatted) == formatted, "formatting not idempotent")
        ensure(orig_comp.gallina.split("\n", 2)[2] == fmt_comp.gallina.split("\n", 2)[2],
               "formatted Gallina differed from original")


def _elaboration_and_rocq_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module PinGuardReplay;

public const byte Magic = 0x55u8;
public distinct TagId = u8;

public union Option<T>
{
    Some(T Value);
    None();
}

public record Header(byte Version, TagId Tag, usize Length);

public union Frame
{
    Data(Header Hdr);
    Empty();
}

public usize DecodePacket(Frame frame, byte expectedVersion, TagId expectedTag)
{
    return match (frame)
    {
        Data(Header(== Magic, == expectedTag, len)) when len > 0usize => len,
        Data(Header(ver, _, len)) when ver == expectedVersion && len > 0usize => len,
        _ => 0usize,
    };
}

public lemma DecodePacketSound()
    ensures DecodePacket(Data(Header(Magic, TagId(7u8), 16usize)), 1u8, TagId(7u8)) == 16usize
    ensures DecodePacket(Data(Header(2u8, TagId(9u8), 12usize)), 2u8, TagId(7u8)) == 12usize
    ensures DecodePacket(Data(Header(2u8, TagId(9u8), 0usize)), 2u8, TagId(7u8)) == 0usize
    ensures DecodePacket(Empty, 2u8, TagId(7u8)) == 0usize
    proof
    {
        assert DecodePacket(Data(Header(Magic, TagId(7u8), 16usize)), 1u8, TagId(7u8)) == 16usize;
        assert DecodePacket(Data(Header(2u8, TagId(9u8), 12usize)), 2u8, TagId(7u8)) == 12usize;
        assert DecodePacket(Data(Header(2u8, TagId(9u8), 0usize)), 2u8, TagId(7u8)) == 0usize;
        assert DecodePacket(Empty, 2u8, TagId(7u8)) == 0usize;
    }

public Nat Fallthrough(Nat x, Nat y, Nat expected)
{
    return match ((x, y))
    {
        (== expected, 1) => 10,
        (0, 2) => 20,
        _ => 30,
    };
}

public lemma FallthroughSound()
    ensures Fallthrough(0, 1, 0) == 10
    ensures Fallthrough(0, 2, 0) == 20
    ensures Fallthrough(1, 1, 0) == 30
    proof
    {
        assert Fallthrough(0, 1, 0) == 10;
        assert Fallthrough(0, 2, 0) == 20;
        assert Fallthrough(1, 1, 0) == 30;
    }

public Nat PinScope((Nat, Nat) pair, Nat a)
{
    return match (pair)
    {
        (b, == a) => b,
        _ => 0,
    };
}

public lemma PinScopeSound()
    ensures PinScope((5, 3), 3) == 5
    ensures PinScope((5, 4), 3) == 0
    proof
    {
        assert PinScope((5, 3), 3) == 5;
        assert PinScope((5, 4), 3) == 0;
    }

public Nat PinFacts(Nat tag, Nat expected)
    ensures result == 1
{
    match (tag)
    {
        == expected => {
            assert tag == expected;
            return 1;
        },
        _ => {
            assert (tag == expected) == false;
            return 1;
        },
    }
}

public Nat GuardFacts(Nat ver, Nat expected)
    ensures result == 1
{
    match (ver)
    {
        v when v == expected => {
            assert v == expected;
            return 1;
        },
        v => {
            assert (v == expected) == false;
            return 1;
        },
    }
}

public Unit Adjust(ref Nat total, Nat tag, Nat expected)
    effects writes(total)
    ensures tag == expected ==> total == old(total) + 10
    ensures (tag == expected) == false && tag > 5 ==> total == old(total) + 5
    ensures (tag == expected) == false && (tag > 5) == false ==> total == old(total) + 1
{
    match (tag)
    {
        == expected => { total += 10; },
        v when v > 5 => { total += 5; },
        _ => { total += 1; },
    }
}

public Nat ReturningMatch(Nat tag, Nat expected)
    ensures tag == expected ==> result == 10
    ensures tag != expected ==> result == 20
{
    match (tag)
    {
        == expected => return 10;,
        v when v > 100 => { },
        _ => { },
    }
    return 20;
}

public Nat SignedAndDistinct(i32 signedVal, TagId tid)
    ensures signedVal == -1i32 ==> result == 1
    ensures signedVal != -1i32 && tid == TagId(7u8) ==> result == 2
{
    if (signedVal is == -1i32)
    {
        return 1;
    }
    let == TagId(7u8) = tid else { return 0; }
    return 2;
}

public usize CheckHeader(Option<Header> opt, usize minLen)
{
    if (opt is Some(Header(== Magic, _, len)) && len >= minLen)
    {
        return len;
    }
    let Some(Header(== Magic, _, found)) = opt else { return 0usize; }
    return found;
}

public lemma CheckHeaderSound()
    ensures CheckHeader(Some(Header(Magic, TagId(1u8), 10usize)), 4usize) == 10usize
    ensures CheckHeader(Some(Header(Magic, TagId(1u8), 2usize)), 4usize) == 2usize
    ensures CheckHeader(Some(Header(0x01u8, TagId(1u8), 10usize)), 4usize) == 0usize
    proof
    {
        assert CheckHeader(Some(Header(Magic, TagId(1u8), 10usize)), 4usize) == 10usize;
        assert CheckHeader(Some(Header(Magic, TagId(1u8), 2usize)), 4usize) == 2usize;
        assert CheckHeader(Some(Header(0x01u8, TagId(1u8), 10usize)), 4usize) == 0usize;
    }

public record Indexed(Nat Length, Vec<Nat, Length> Items);

public Vec<Nat, packed.Length> MotiveMatch(Indexed packed, Nat expected)
{
    return match (packed) as whole : Vec<Nat, whole.Length>
    {
        Indexed(== expected, items) when expected > 0 => items,
        Indexed(_, items) => items,
    };
}

public lemma MotiveMatchSound()
    ensures MotiveMatch(Indexed(1, VCons(42, VNil<Nat>())), 1) == VCons(42, VNil<Nat>())
    proof
    {
        assert MotiveMatch(Indexed(1, VCons(42, VNil<Nat>())), 1) == VCons(42, VNil<Nat>());
    }
"""
    with parser.cached_build(ROOT) as compiled:
        res = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))

    mod = elaborate.gallina_module_name("PinGuardReplay")
    exports = [
        name for name in solver_ledger.math_exports(res.gallina)
        if "_ensures_" in name
    ]
    ensure(len(exports) >= 12, f"expected ensures exports in PinGuardReplay, got {exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in exports) + "\n"
    _replay_gallina("PinGuardReplay", res.gallina, consumers, len(exports), batch=batch)


def _elaboration_refusals() -> None:
    prefix = """module PinGuardNeg;
public union Option<T> { Some(T Value); None(); }
public Nat Mutate(ref Nat x) effects writes(x) => x;
"""
    cases = (
        ("non-exhaustive-guarded-last",
         "public Nat F(Option<Nat> x) => match (x) { Some(v) when v > 0 => v, None => 0 };",
         "type"),
        ("non-exhaustive-pins-only",
         "public Nat F(Nat x, Nat a, Nat b) => match (x) { == a => 1, == b => 2 };",
         "type"),
        ("unreachable-after-unguarded-wild-guard",
         "public Nat F(Nat x) => match (x) { _ => 0, n when n > 0 => n };",
         "type"),
        ("unreachable-after-unguarded-wild-pin",
         "public Nat F(Nat x, Nat expected) => match (x) { _ => 0, == expected => 1 };",
         "type"),
        ("non-bool-guard",
         "public Nat F(Nat x) => match (x) { n when 1 => n, _ => 0 };",
         "type"),
        ("mismatched-pin-type",
         "public Nat F(Nat x) => match (x) { == true => 1, _ => 0 };",
         "type"),
        ("ill-typed-guard-in-unreachable-arm",
         "public Nat F(Nat x) => match (x) { _ => 0, n when 1 => n };",
         "type"),
        ("refutable-let-pin",
         "public Nat F(Nat x, Nat expected) { let (== expected, _) = (x, 0); return 0; }",
         "type"),
        ("unbound-sibling-in-pin",
         "public Nat F((Nat, Nat) p) => match (p) { (a, == a) => a, _ => 0 };",
         "name"),
        ("literal-pin-nat",
         "public Nat F(Nat x) => match (x) { == 1 => 1, _ => 0 };",
         "type"),
        ("literal-pin-bool",
         "public Nat F(bool x) => match (x) { == true => 1, _ => 0 };",
         "type"),
        ("literal-pin-unit",
         "public Nat F(Unit x) => match (x) { == () => 1 };",
         "type"),
        ("mutating-pin-expression",
         "public Nat F(Nat x, ref Nat state) effects writes(state) => match (x) { == Mutate(ref state) => 1, _ => 0 };",
         "unsupported"),
        ("mutating-guard-expression",
         "public Nat F(Nat x, ref Nat state) effects writes(state) => match (x) { v when Mutate(ref state) == v => 1, _ => 0 };",
         "unsupported"),
    )
    with parser.cached_build(ROOT) as compiled:
        for label, tail, expected_kind in cases:
            bad = (prefix + tail).encode("utf-8")
            with raises(HoldFastError, msg=f"{label} unexpectedly succeeded") as raised:
                elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
            ensure(raised.exception.kind == expected_kind, f"{label} wrong error kind: {raised.exception}")

        # Contrast: guarded wildcard followed by unguarded wildcard is accepted.
        good = (prefix + "public Nat F(Nat x) => match (x) { n when n > 0 => n, _ => 0 };").encode("utf-8")
        elaborate.elaborate(good, parser.parse_source(compiled, good, surface=True))


def _cfg_loan_analysis() -> None:
    source = b"""module PinGuardLoans;

public Nat ValidRead(owned Nat token, Nat x) {
    let matched = match (x) {
        == token => 1,
        v when v > token => 2,
        _ => 0,
    };
    Consume(move token);
    return matched;
}

public Nat ReadMovedInGuard(owned Nat token, Nat x) {
    Consume(move token);
    return match (x) {
        v when v > token => 1,
        _ => 0,
    };
}

public Nat ReadMovedInPin(owned Nat token, Nat x) {
    Consume(move token);
    return match (x) {
        == token => 1,
        _ => 0,
    };
}
"""
    with parser.cached_build(ROOT) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)

    valid_rep = loans.analyze_function(tree, "ValidRead")
    ensure(all(not path.issues for path in valid_rep.paths), f"unexpected loan issues in ValidRead: {valid_rep.paths}")

    bad_guard = loans.analyze_function(tree, "ReadMovedInGuard")
    ensure(any(any(issue.kind == "use-after-owner-move" for issue in path.issues) for path in bad_guard.paths),
           f"expected use-after-owner-move in ReadMovedInGuard: {bad_guard.paths}")

    bad_pin = loans.analyze_function(tree, "ReadMovedInPin")
    ensure(any(any(issue.kind == "use-after-owner-move" for issue in path.issues) for path in bad_pin.paths),
           f"expected use-after-owner-move in ReadMovedInPin: {bad_pin.paths}")


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("pattern-guards-protocol-unit", _protocol_unit_cases),
        Case("pattern-guards-parser-and-formatter", _parser_and_formatter_cases, lane="toolchain"),
        Case("pattern-guards-elaboration-and-rocq-replay", partial(_elaboration_and_rocq_replay, batch=batch), lane="toolchain"),
        Case("pattern-guards-elaboration-refusals", _elaboration_refusals, lane="toolchain"),
        Case("pattern-guards-cfg-loan-analysis", _cfg_loan_analysis, lane="toolchain"),
        Case("kernel check pattern guards with rocqchk", batch.verify_all, lane="toolchain"),
    ]
