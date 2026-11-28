# SPDX-License-Identifier: Apache-2.0
"""Parser, protocol, elaborator, propagation, borrow, formatter, and Rocq 9.3.0 replay tests for tap pipe (||>)."""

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
            directory = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="holdfast-tappipe-")))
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
    tap_src = b"x ||> Step(ref $)"
    _Protocol(tap_src).visit({
        "kind": "tap_pipe",
        "span": [0, len(tap_src)],
        "left": {"kind": "name", "span": [0, 1], "name": {"text": "x", "span": [0, 1]}},
        "right": {
            "kind": "call",
            "span": [6, len(tap_src)],
            "callee": {"kind": "name", "span": [6, 10], "name": {"text": "Step", "span": [6, 10]}},
            "arguments": [{
                "kind": "argument",
                "span": [11, 16],
                "label": None,
                "value": {
                    "kind": "unary",
                    "span": [11, 16],
                    "operator": {"text": "ref", "span": [11, 14]},
                    "value": {"kind": "pipe_placeholder", "span": [15, 16]},
                },
            }],
        },
    }, (0, len(tap_src)))

    wrong_op = b"x |>  $"
    with raises(HoldFastError, msg="tap_pipe accepted |> operator source bytes") as err_op:
        _Protocol(wrong_op).visit({
            "kind": "tap_pipe",
            "span": [0, len(wrong_op)],
            "left": {"kind": "name", "span": [0, 1], "name": {"text": "x", "span": [0, 1]}},
            "right": {"kind": "pipe_placeholder", "span": [6, 7]},
        }, (0, len(wrong_op)))
    ensure(err_op.exception.kind == "protocol", f"wrong error kind: {err_op.exception}")

    missing_field = b"x ||> $"
    with raises(HoldFastError, msg="tap_pipe accepted missing right field") as err_missing:
        _Protocol(missing_field).visit({
            "kind": "tap_pipe",
            "span": [0, len(missing_field)],
            "left": {"kind": "name", "span": [0, 1], "name": {"text": "x", "span": [0, 1]}},
        }, (0, len(missing_field)))
    ensure(err_missing.exception.kind == "protocol", f"wrong error kind: {err_missing.exception}")


def _parser_formatter_and_lint_cases() -> None:
    pure_src = b"module PureTap; public Nat F(Nat x) => x ||> G($);"
    with parser.cached_build(ROOT) as compiled:
        with raises(HoldFastError, msg="pure parser accepted '||>'") as pure_err:
            parser.parse_source(compiled, pure_src, surface=False)
        ensure(pure_err.exception.kind == "syntax", f"wrong pure error kind: {pure_err.exception}")

        src = b"""module TapFormat;
public record Box(Nat Count);
public Unit Bump(ref Box b, Nat d) effects writes(b)
{
    b.Count += d;
}
public Unit Inspect(in Nat x)
    effects reads(x)
{
    let unused = x;
    return ();
}
public definition Nat Id(Nat x) => x;
public Result<Nat, Nat> TryTap(ref Box b)
{
    ref b ||> OkBump(ref $, 1)?;
    return Ok(b.Count);
}
public Unit OkBump(ref Box b, Nat d) effects writes(b)
{
    b.Count += d;
}
public bool Check(Nat seed)
{
    let built = Box(seed) ||> Bump(ref $, 1) ||> Bump(ref $, 2);
    let bool eqOk = seed ||> Inspect(in $) == Id(seed);
    let gen = Id<Nat> ||> Inspect(in $);
    return eqOk && built.Count > 0 && gen(seed) == seed;
}
"""
        formatted = mathematical_authoring.format_syntax(compiled, src)
        ensure(b"||>" in formatted and b"$" in formatted, "formatter dropped tap_pipe syntax")
        reformatted = mathematical_authoring.format_syntax(compiled, formatted)
        ensure(formatted == reformatted, "formatter output for tap_pipe was not idempotent")


def _elaboration_and_rocq_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module TapPipeReplay;

public record Counter(Nat Count);
public record PairCounters(Counter First, Counter Second);
public record Token(Nat Count);

public Unit Bump(ref Counter c, Nat delta)
    effects writes(c)
    ensures c.Count == old(c.Count) + delta
{
    c.Count += delta;
}

public Unit AddNat(ref Nat n, Nat delta)
    effects writes(n)
    ensures n == old(n) + delta
{
    n += delta;
}

public Unit Inspect(in Nat x)
    effects reads(x)
{
    let unused = x;
    return ();
}

public Unit ClearFirst(ref Counter c)
    effects writes(c)
    ensures c.Count == old(c.Count) + 1
{
    c.Count = c.Count + 1;
}

public Unit RequirePos(in Counter c)
    requires c.Count >= 1
    effects reads(c)
{
    let unused = c.Count;
    return ();
}

public definition Nat ReadCount(Counter c) => c.Count;

public Counter NextCounter(ref Nat ticks)
    effects writes(ticks)
    ensures ticks == old(ticks) + 1
    ensures result.Count == 1
{
    ticks += 1;
    return Counter(1);
}

public Unit BumpToken(ref Token tok, Nat delta)
    effects writes(tok)
    ensures tok.Count == old(tok.Count) + delta
{
    tok.Count += delta;
}

public Nat ConsumeToken(owned Token tok)
    => tok.Count;

public Result<Unit, Nat> TryBump(ref Counter c, Nat delta)
    effects writes(c)
{
    if (delta > 10)
    {
        return Err(delta);
    }
    c.Count += delta;
    return Ok(());
}

public Unit WriteId(ref TextBuilder<32> buf, Nat id)
    effects writes(buf)
{
    Format.Write(ref buf, $"id={id:x4};");
}

public Counter ChainedValueTap()
    => Counter(1) ||> Bump(ref $, 2) ||> Bump(ref $, 3);

public Nat MixedPipeAndTap()
    => Counter(1) ||> Bump(ref $, 2) |> ReadCount($);

public Nat PipeIntoTap()
    => 1 |> Counter($) ||> Bump(ref $, 4) |> ReadCount($);

public Counter FieldTap()
    => Counter(2) ||> AddNat(ref $.Count, 5);

public Nat ReadOnlyTap(Nat x)
    => x ||> Inspect(in $);

public Counter LetRhsTap()
    => Counter(1) ||> (let step = 7 in Bump(ref $, step));

public Counter CondValueTap(bool dbl)
    => if (dbl) (Counter(1) ||> Bump(ref $, 7)) else (Counter(1) ||> Bump(ref $, 2));

public (Nat, Nat) SingleEvalLhs()
{
    var Nat ticks = 0;
    let built = NextCounter(ref ticks) ||> Bump(ref $, 10) ||> Bump(ref $, 5);
    return (ticks, built.Count);
}

public Nat ExplicitRefInPlaceTap()
{
    var Counter c = Counter(2);
    ref c ||> Bump(ref $, 3) ||> Bump(ref $, 4);
    let afterPipe = ref c ||> Bump(ref $, 1) |> ReadCount($);
    return c.Count + afterPipe;
}

public PairCounters DisjointFieldTap()
{
    var PairCounters p = PairCounters(Counter(2), Counter(5));
    ref p.First ||> Bump(ref $, p.Second.Count);
    return p;
}

public Nat OwnedResourceTap(owned Token tok)
    => move tok ||> BumpToken(ref $, 3) ||> BumpToken(ref $, 4) |> ConsumeToken(move $);

public Counter PostconditionTap()
    => Counter(0) ||> ClearFirst(ref $) ||> RequirePos(in $);

public TextBuilder<32> FormatWrapperTap()
    => EmptyBuilder<32>() ||> WriteId(ref $, 7) ||> WriteId(ref $, 9);

public Result<Nat, Nat> PropagateValueTap(Nat a, Nat b)
{
    let c = Counter(0) ||> TryBump(ref $, a)? ||> TryBump(ref $, b)?;
    return Ok(c.Count);
}

public Result<Nat, Nat> PropagateRefTap(Nat a, Nat b)
{
    var Counter c = Counter(1);
    ref c ||> TryBump(ref $, a)? ||> TryBump(ref $, b)?;
    return Ok(c.Count);
}

public lemma TapPipeSound(Nat x)
    ensures ChainedValueTap().Count == 6
    ensures MixedPipeAndTap() == 3
    ensures PipeIntoTap() == 5
    ensures FieldTap().Count == 7
    ensures ReadOnlyTap(x) == x
    ensures LetRhsTap().Count == 8
    ensures CondValueTap(true).Count == 8
    ensures CondValueTap(false).Count == 3
    ensures SingleEvalLhs() == (1, 16)
    ensures ExplicitRefInPlaceTap() == 20
    ensures DisjointFieldTap().First.Count == 7
    ensures (let tok = Token(1) in OwnedResourceTap(move tok)) == 8
    ensures PostconditionTap().Count == 1
    ensures Written(FormatWrapperTap()) == 16
    ensures PropagateValueTap(2, 3) == Ok(5)
    ensures PropagateValueTap(12, 3) == Err(12)
    ensures PropagateValueTap(2, 15) == Err(15)
    ensures PropagateRefTap(2, 3) == Ok(6)
    ensures PropagateRefTap(12, 3) == Err(12)
    ensures PropagateRefTap(2, 15) == Err(15)
    proof
    {
        assert ChainedValueTap().Count == 6;
        assert MixedPipeAndTap() == 3;
        assert PipeIntoTap() == 5;
        assert FieldTap().Count == 7;
        assert ReadOnlyTap(x) == x;
        assert LetRhsTap().Count == 8;
        assert CondValueTap(true).Count == 8;
        assert CondValueTap(false).Count == 3;
        assert SingleEvalLhs() == (1, 16);
        assert ExplicitRefInPlaceTap() == 20;
        assert DisjointFieldTap().First.Count == 7;
        assert (let tok = Token(1) in OwnedResourceTap(move tok)) == 8;
        assert PostconditionTap().Count == 1;
        assert Written(FormatWrapperTap()) == 16;
        assert PropagateValueTap(2, 3) == Ok(5);
        assert PropagateValueTap(12, 3) == Err(12);
        assert PropagateValueTap(2, 15) == Err(15);
        assert PropagateRefTap(2, 3) == Ok(6);
        assert PropagateRefTap(12, 3) == Err(12);
        assert PropagateRefTap(2, 15) == Err(15);
    }
"""
    with parser.cached_build(ROOT) as compiled:
        res = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))

    mod = elaborate.gallina_module_name("TapPipeReplay")
    exports = [
        name for name in solver_ledger.math_exports(res.gallina)
        if "_TapPipeSound" in name
    ]
    ensure(len(exports) >= 18, f"expected TapPipeSound exports, got {exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in exports) + "\n"
    _replay_gallina("TapPipeReplay", res.gallina, consumers, len(exports), batch=batch)


def _elaboration_refusals() -> None:
    prefix = """module TapPipeNeg;
public record Counter(Nat Count);
public record PairCounters(Counter First, Counter Second);
public Unit NoOp() effects(none) { let a = 0; return (); }
public Unit Inspect(in Nat x) effects reads(x) { let a = x; return (); }
public definition Nat Inc(Nat x) => x + 1;
public Unit Bump(ref Counter c, Nat d) effects writes(c) { c.Count += d; }
public Unit PairBump(ref Counter a, ref Counter b) effects writes(a, b) { a.Count += 1; b.Count += 1; }
public Unit ConsumeUnit(owned Counter tok) effects(none) { let a = tok.Count; return (); }
public Unit IgnoreUnit(Counter c) effects(none) { let a = c.Count; return (); }
public Unit PassUnit(Unit u, in Counter c) effects reads(c) { let a = c.Count; return (); }
public Result<Unit, Nat> TryBump(ref Counter c, Nat d) effects writes(c)
{
    if (d > 10) { return Err(d); }
    c.Count += d;
    return Ok(());
}
"""
    cases = (
        ("tap-pipe-without-placeholder", "public Nat F(Nat x) => x ||> NoOp();", "type"),
        ("tap-pipe-nested-does-not-supply-outer", "public Nat F(Nat x) => x ||> (1 ||> Inspect(in $));", "type"),
        ("tap-pipe-non-unit-rhs", "public Nat F(Nat x) => x ||> Inc($);", "type"),
        ("tap-pipe-unexamined-result-rhs", "public Counter F() => Counter(0) ||> TryBump(ref $, 1);", "type"),
        ("tap-pipe-move-dollar", "public Counter F(owned Counter tok) => move tok ||> ConsumeUnit(move $);", "type"),
        ("tap-pipe-overlapping-ref-dollar", "public Counter F() => Counter(0) ||> PairBump(ref $, ref $);", "type"),
        (
            "tap-pipe-ref-on-immutable-lhs",
            "public Counter F() { let Counter imm = Counter(0); ref imm ||> Bump(ref $, 1); return imm; }",
            "type",
        ),
        (
            "tap-pipe-ref-aliases-outer",
            "public Counter F() { var Counter c = Counter(1); ref c ||> Bump(ref $, c.Count); return c; }",
            "type",
        ),
        (
            "tap-pipe-ref-aliases-field",
            "public PairCounters F() { var PairCounters p = PairCounters(Counter(1), Counter(2)); ref p.First ||> Bump(ref $, p.First.Count); return p; }",
            "type",
        ),
        (
            "tap-pipe-inner-regular-pipe-immutable-dollar",
            "public Counter F() => Counter(0) ||> PassUnit(Counter(1) |> Bump(ref $, 1), in $);",
            "type",
        ),
        ("regular-pipe-still-forbids-ref-dollar", "public Unit F() => Counter(0) |> Bump(ref $, 1);", "type"),
        (
            "tap-pipe-conditional-mut-refused",
            "public Counter F(bool dbl) => Counter(1) ||> (if (dbl) Bump(ref $, 7) else Bump(ref $, 2));",
            "unsupported",
        ),
        ("tap-pipe-syntax-missing-rhs", "public Nat F(Nat x) => x ||> ;", "syntax"),
        ("tap-pipe-syntax-missing-lhs", "public Nat F(Nat x) => ||> Inspect(in $);", "syntax"),
    )
    with parser.cached_build(ROOT) as compiled:
        for label, tail, expected_kind in cases:
            bad = (prefix + tail).encode("utf-8")
            with raises(HoldFastError, msg=f"{label} unexpectedly succeeded") as raised:
                elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
            ensure(raised.exception.kind == expected_kind, f"{label} wrong error kind: {raised.exception}")


def _cfg_loan_analysis() -> None:
    source = b"""module TapPipeLoans;

public record Counter(Nat Count);
public Unit Bump(ref Counter c, Nat d) { c.Count += d; }
public Unit Pair(ref Counter a, in Counter b) { a.Count += b.Count; }
public Unit PairExclusive(ref Counter a, ref Counter b) { a.Count += 1; b.Count += 1; }
public Unit ConsumeUnit(owned Counter tok) { let _ = tok.Count; }

public Counter ValidChainedValueTap()
{
    return Counter(0) ||> Bump(ref $, 1) ||> Bump(ref $, 2);
}

public Counter ValidRefTap()
{
    var Counter c = Counter(0);
    ref c ||> Bump(ref $, 1) ||> Bump(ref $, 2);
    return c;
}

public Counter AliasingRefTap()
{
    var Counter c = Counter(0);
    ref c ||> Pair(ref $, in c);
    return c;
}

public Counter OverlappingRefTap()
{
    var Counter c = Counter(0);
    ref c ||> PairExclusive(ref $, ref $);
    return c;
}

public Counter MoveOutOfTap(owned Counter tok)
{
    return move tok ||> ConsumeUnit(move $);
}
"""
    with parser.cached_build(ROOT) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)

    for ok_fn in ("ValidChainedValueTap", "ValidRefTap"):
        rep = loans.analyze_function(tree, ok_fn)
        ensure(all(not path.issues for path in rep.paths), f"unexpected loan issues in {ok_fn}: {rep.paths}")

    alias_rep = loans.analyze_function(tree, "AliasingRefTap")
    ensure(
        any(bool(path.issues) for path in alias_rep.paths),
        f"expected loan conflict in AliasingRefTap: {alias_rep.paths}",
    )

    overlap_rep = loans.analyze_function(tree, "OverlappingRefTap")
    ensure(
        any(bool(path.issues) for path in overlap_rep.paths),
        f"expected overlapping exclusive loan issue in OverlappingRefTap: {overlap_rep.paths}",
    )

    move_rep = loans.analyze_function(tree, "MoveOutOfTap")
    ensure(
        any(any(issue.kind == "use-after-owner-move" for issue in path.issues) for path in move_rep.paths),
        f"expected use-after-owner-move in MoveOutOfTap: {move_rep.paths}",
    )


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("tap-pipe-protocol-unit", _protocol_unit_cases),
        Case("tap-pipe-parser-formatter-lint", _parser_formatter_and_lint_cases, lane="toolchain"),
        Case("tap-pipe-elaboration-and-rocq-replay", partial(_elaboration_and_rocq_replay, batch=batch), lane="toolchain"),
        Case("tap-pipe-elaboration-refusals", _elaboration_refusals, lane="toolchain"),
        Case("tap-pipe-cfg-loan-analysis", _cfg_loan_analysis, lane="toolchain"),
        Case("kernel check tap pipe with rocqchk", batch.verify_all, lane="toolchain"),
    ]
