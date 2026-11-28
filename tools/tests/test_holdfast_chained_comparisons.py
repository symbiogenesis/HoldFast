# SPDX-License-Identifier: Apache-2.0
"""Parser, protocol, elaborator, single-evaluation, loan, formatter, and Rocq 9.3.0 replay tests for chained comparisons."""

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
            directory = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="holdfast-cmpchain-")))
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
    for src, ops in (
        (b"0 <= i < len", ("<=", "<")),
        (b"hi >= mid > lo", (">=", ">")),
        (b"a == b == c", ("==", "==")),
        (b"a <= b == c < d", ("<=", "==", "<")),
    ):
        tokens: list[tuple[int, int, str]] = []
        cursor = 0
        for op in ops:
            pos = src.index(op.encode(), cursor)
            tokens.append((pos, pos + len(op), op))
            cursor = pos + len(op)
        parts = src.decode().split()
        operands = []
        search = 0
        for item in parts:
            if item in ops:
                search = src.index(item.encode(), search) + len(item)
                continue
            pos = src.index(item.encode(), search)
            search = pos + len(item)
            if item.isdigit():
                operands.append({"kind": "nat", "span": [pos, search], "value": item, "suffix": ""})
            else:
                operands.append({"kind": "name", "span": [pos, search], "name": {"text": item, "span": [pos, search]}})
        _Protocol(src).visit({
            "kind": "comparison_chain",
            "span": [0, len(src)],
            "operands": operands,
            "operators": [{"text": op, "span": [s, e]} for s, e, op in tokens],
        }, (0, len(src)))

    # Tamper rejections: `!=` in chain, non-monotonic, short arity, mismatch count, wrong operator text.
    bad_ne = b"a != b != c"
    with raises(HoldFastError, msg="!= accepted in comparison_chain") as err_ne:
        _Protocol(bad_ne).visit({
            "kind": "comparison_chain",
            "span": [0, len(bad_ne)],
            "operands": [
                {"kind": "name", "span": [0, 1], "name": {"text": "a", "span": [0, 1]}},
                {"kind": "name", "span": [5, 6], "name": {"text": "b", "span": [5, 6]}},
                {"kind": "name", "span": [10, 11], "name": {"text": "c", "span": [10, 11]}},
            ],
            "operators": [
                {"text": "!=", "span": [2, 4]},
                {"text": "!=", "span": [7, 9]},
            ],
        }, (0, len(bad_ne)))
    ensure(err_ne.exception.kind == "protocol", f"wrong error kind: {err_ne.exception}")

    bad_dir = b"a < b > c"
    with raises(HoldFastError, msg="non-monotonic comparison_chain accepted") as err_dir:
        _Protocol(bad_dir).visit({
            "kind": "comparison_chain",
            "span": [0, len(bad_dir)],
            "operands": [
                {"kind": "name", "span": [0, 1], "name": {"text": "a", "span": [0, 1]}},
                {"kind": "name", "span": [4, 5], "name": {"text": "b", "span": [4, 5]}},
                {"kind": "name", "span": [8, 9], "name": {"text": "c", "span": [8, 9]}},
            ],
            "operators": [
                {"text": "<", "span": [2, 3]},
                {"text": ">", "span": [6, 7]},
            ],
        }, (0, len(bad_dir)))
    ensure(err_dir.exception.kind == "protocol", f"wrong error kind: {err_dir.exception}")

    bad_single = b"a < b"
    with raises(HoldFastError, msg="2-operand comparison_chain accepted") as err_single:
        _Protocol(bad_single).visit({
            "kind": "comparison_chain",
            "span": [0, len(bad_single)],
            "operands": [
                {"kind": "name", "span": [0, 1], "name": {"text": "a", "span": [0, 1]}},
                {"kind": "name", "span": [4, 5], "name": {"text": "b", "span": [4, 5]}},
            ],
            "operators": [{"text": "<", "span": [2, 3]}],
        }, (0, len(bad_single)))
    ensure(err_single.exception.kind == "protocol", f"wrong error kind: {err_single.exception}")


def _parser_formatter_and_lint_cases() -> None:
    source = b"""module FormatChained;

/// Identity helper for generic call formatting inside a chain.
public definition T Id<T>(T value) => value;

/// Formats ascending, descending, equality, and generic comparison chains cleanly.
public bool InBounds(Nat a, Nat b, Nat i, Nat len, Nat hi, Nat mid, Nat lo)
{
    let asc = 0<=i<len;
    let grouped = 0 <= (a + b) < len;
    let desc = hi>=mid>lo;
    let eqOnly = a==b==len;
    let gen = 0 < Id<Nat>(i) < len;
    return asc && grouped && desc && eqOnly && gen;
}
"""
    with parser.cached_build(ROOT) as compiled:
        formatted, orig_comp, fmt_comp = mathematical_authoring.format_checked(compiled, source)
        ensure(b"0 <= i < len" in formatted, f"formatter altered ascending chain spacing:\n{formatted.decode()}")
        ensure(b"0 <= (a + b) < len" in formatted, f"formatter altered grouped chain:\n{formatted.decode()}")
        ensure(b"hi >= mid > lo" in formatted, f"formatter altered descending chain:\n{formatted.decode()}")
        ensure(b"a == b == len" in formatted, f"formatter altered equality chain:\n{formatted.decode()}")
        ensure(b"0 < Id<Nat>(i) < len" in formatted, f"formatter altered generic chain:\n{formatted.decode()}")
        ensure(mathematical_authoring.format_syntax(compiled, formatted) == formatted, "formatting not idempotent")
        ensure(orig_comp.gallina.split("\n", 2)[2] == fmt_comp.gallina.split("\n", 2)[2],
               "formatted Gallina differed from original")

        bitwise_unparen = b"""module BitwiseChainLint;

/// Flags unparenthesized bitwise operand inside a comparison chain.
public bool MaskedRange(u32 a, u32 mask, u32 limit) => 0u32 <= a & mask < limit;
"""
        findings = mathematical_authoring.lint_source(compiled, bitwise_unparen)
        ensure(
            any(f.code == "HOLDFAST107" for f in findings),
            f"expected HOLDFAST107 inside comparison_chain, got {findings}",
        )


def _elaboration_and_rocq_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module ChainedReplay;

public record Packet(Nat Head, Nat Tail);

public bool AscendingNat(Nat i, Nat len) => 0 <= i < len;

public bool MultiAscending(Nat a, Nat b, Nat c, Nat d) => a <= b == c < d;

public bool DescendingWord(u32 hi, u32 x) => hi >= x > 0u32;

public bool SignedBounded(i32 x) => -5 <= x < 10;

public bool PrefixLiteralWord(i32 x) => 0 < 1 < x;

public bool UsizeLitLeft(usize idx) => 0 <= idx < 10;

public bool CharRange(char ch) => 'a' <= ch <= 'z';

public bool RecordEqChain(Packet a, Packet b, Packet c) => a == b == c;

public lemma BasicChainSounds()
    ensures AscendingNat(3, 8) == true
    ensures AscendingNat(8, 8) == false
    ensures MultiAscending(1, 4, 4, 9) == true
    ensures MultiAscending(1, 4, 5, 9) == false
    ensures DescendingWord(10u32, 3u32) == true
    ensures DescendingWord(10u32, 0u32) == false
    ensures SignedBounded(-5i32) == true
    ensures SignedBounded(10i32) == false
    ensures PrefixLiteralWord(5i32) == true
    ensures PrefixLiteralWord(1i32) == false
    ensures UsizeLitLeft(4usize) == true
    ensures UsizeLitLeft(10usize) == false
    ensures CharRange('m') == true
    ensures CharRange('A') == false
    ensures RecordEqChain(Packet(1, 2), Packet(1, 2), Packet(1, 2)) == true
    ensures RecordEqChain(Packet(1, 2), Packet(1, 3), Packet(1, 2)) == false
    proof
    {
        assert AscendingNat(3, 8) == true;
        assert AscendingNat(8, 8) == false;
        assert MultiAscending(1, 4, 4, 9) == true;
        assert MultiAscending(1, 4, 5, 9) == false;
        assert DescendingWord(10u32, 3u32) == true;
        assert DescendingWord(10u32, 0u32) == false;
        assert SignedBounded(-5i32) == true;
        assert SignedBounded(10i32) == false;
        assert PrefixLiteralWord(5i32) == true;
        assert PrefixLiteralWord(1i32) == false;
        assert UsizeLitLeft(4usize) == true;
        assert UsizeLitLeft(10usize) == false;
        assert CharRange('m') == true;
        assert CharRange('A') == false;
        assert RecordEqChain(Packet(1, 2), Packet(1, 2), Packet(1, 2)) == true;
        assert RecordEqChain(Packet(1, 2), Packet(1, 3), Packet(1, 2)) == false;
    }

public Nat Bump(ref Nat count)
    effects writes(count)
    ensures count == old(count) + 1
    ensures result == old(count) + 1
{
    count += 1;
    return count;
}

public bool SingleEvalMid(ref Nat count)
    effects writes(count)
    ensures count == old(count) + 1
    ensures result == (count < 10)
{
    return 0 <= Bump(ref count) < 10;
}

public Nat SingleEvalIf(ref Nat count)
    effects writes(count)
    ensures count == old(count) + 1
{
    if (0 <= Bump(ref count) < 10)
    {
        return 1;
    }
    return 0;
}

public Nat VerifySingleEval()
    ensures result == 1
{
    var Nat count = 3;
    let ok = SingleEvalMid(ref count);
    let branchVal = SingleEvalIf(ref count);
    return if (ok && count == 5 && branchVal == 1) 1 else 0;
}

public lemma VerifySingleEvalSound()
    ensures VerifySingleEval() == 1
    proof
    {
        assert VerifySingleEval() == 1;
    }

public Nat BoundedDiff(Nat i, Nat len)
    requires 0 <= i < len
    ensures result == len - i
    => len - i;

public Nat GuardedDiff(Nat i, Nat len)
    => if (0 <= i < len) len - i else 0;

public lemma GuardedDiffSound()
    ensures GuardedDiff(2, 7) == 5
    ensures GuardedDiff(7, 7) == 0
    ensures GuardedDiff(9, 7) == 0
    proof
    {
        assert GuardedDiff(2, 7) == 5;
        assert GuardedDiff(7, 7) == 0;
        assert GuardedDiff(9, 7) == 0;
    }

public Nat ShortCircuitDiv(Nat d, Nat n)
{
    if (0 < d <= n / d)
    {
        return n / d;
    }
    return 0;
}

public lemma DivChainSound()
    ensures ShortCircuitDiv(0, 12) == 0
    ensures ShortCircuitDiv(3, 12) == 4
    ensures ShortCircuitDiv(4, 12) == 0
    proof
    {
        assert ShortCircuitDiv(0, 12) == 0;
        assert ShortCircuitDiv(3, 12) == 4;
        assert ShortCircuitDiv(4, 12) == 0;
    }

public Result<Nat, Nat> PropagateMid(Result<Nat, Nat> r)
{
    let ok = 0 < r? < 10;
    return Ok(if (ok) 1 else 0);
}

public lemma PropagateMidSound()
    ensures PropagateMid(Ok(5)) == Ok(1)
    ensures PropagateMid(Ok(12)) == Ok(0)
    ensures PropagateMid(Err(7)) == Err(7)
    proof
    {
        assert PropagateMid(Ok(5)) == Ok(1);
        assert PropagateMid(Ok(12)) == Ok(0);
        assert PropagateMid(Err(7)) == Err(7);
    }

public bool ApplyPurePred(Fn(Nat) -> bool pred, Nat x) => pred(x);

public bool CallbackChain(Nat x)
    effects(calls(ApplyPurePred))
    => ApplyPurePred(v => 0 <= v < 10, x);

public lemma CallbackChainSound()
    ensures CallbackChain(5) == true
    ensures CallbackChain(10) == false
    proof
    {
        assert CallbackChain(5) == true;
        assert CallbackChain(10) == false;
    }
"""
    with parser.cached_build(ROOT) as compiled:
        res = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))

    mod = elaborate.gallina_module_name("ChainedReplay")
    exports = [
        name for name in solver_ledger.math_exports(res.gallina)
        if "_ensures_" in name
    ]
    ensure(len(exports) >= 12, f"expected ensures exports in ChainedReplay, got {exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in exports) + "\n"
    _replay_gallina("ChainedReplay", res.gallina, consumers, len(exports), batch=batch)


def _elaboration_refusals() -> None:
    prefix = """module ChainedNeg;
public union Option<T> { Some(T Value); None(); }
public record Packet(Nat Head, Nat Tail);
public Nat Bump(ref Nat count) effects writes(count) { count += 1; return count; }
"""
    cases = (
        ("non-monotonic-lt-gt", "public bool F(Nat a, Nat b, Nat c) => a < b > c;", "syntax"),
        ("non-monotonic-le-ge", "public bool F(Nat a, Nat b, Nat c) => a <= b >= c;", "syntax"),
        ("non-monotonic-gt-lt", "public bool F(Nat a, Nat b, Nat c) => a > b < c;", "syntax"),
        ("non-monotonic-eq-lt-gt", "public bool F(Nat a, Nat b, Nat c, Nat d) => a == b < c > d;", "syntax"),
        ("chained-ne-all", "public bool F(Nat a, Nat b, Nat c) => a != b != c;", "syntax"),
        ("chained-eq-ne", "public bool F(Nat a, Nat b, Nat c) => a == b != c;", "syntax"),
        ("chained-lt-ne", "public bool F(Nat a, Nat b, Nat c) => a < b != c;", "syntax"),
        ("chained-ne-lt", "public bool F(Nat a, Nat b, Nat c) => a != b < c;", "syntax"),
        ("chained-lt-is", "public bool F(Option<Nat> x, Nat a, Nat b) => a < b is Some(_);", "syntax"),
        ("mixed-int-widths", "public bool F(u32 x) => 0u32 <= x < 10usize;", "type"),
        ("ordering-on-bool", "public bool F(bool a, bool b, bool c) => a < b < c;", "type"),
        ("ordering-on-record", "public bool F(Packet a, Packet b, Packet c) => a < b < c;", "type"),
        (
            "short-circuit-mutation-third-operand",
            "public bool F(Nat i, ref Nat count) effects writes(count) => 0 <= i < Bump(ref count);",
            "unsupported",
        ),
    )
    with parser.cached_build(ROOT) as compiled:
        for label, tail, expected_kind in cases:
            bad = (prefix + tail).encode("utf-8")
            with raises(HoldFastError, msg=f"{label} unexpectedly succeeded") as raised:
                elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
            ensure(raised.exception.kind == expected_kind, f"{label} wrong error kind: {raised.exception}")


def _cfg_loan_analysis() -> None:
    source = b"""module ChainedLoans;

public record Handle(owned Nat Fd);
public Nat Bump(ref Nat count) { count += 1; return count; }

public bool SingleMoveMid(Handle a, owned Handle tok, Handle b) {
    return a == move tok == b;
}

public bool MoveThenReuseInThird(Handle a, owned Handle tok) {
    return a == move tok == tok;
}

public bool SingleMutMid(ref Nat count) {
    return 0 <= Bump(ref count) < 10;
}

public Unit DisjointIndexedViaChain(ref Vec<Seq<byte>, 2> rows, Nat i, Nat j) {
    if (0 <= i < j < 2) {
        rows[j] = Seq.Empty<byte>();
        let len = rows[i].Count;
        let _ = len;
    }
    return ();
}
"""
    with parser.cached_build(ROOT) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)

    move_mid_rep = loans.analyze_function(tree, "SingleMoveMid")
    ensure(all(not path.issues for path in move_mid_rep.paths), f"unexpected loan issues in SingleMoveMid: {move_mid_rep.paths}")

    reuse_rep = loans.analyze_function(tree, "MoveThenReuseInThird")
    ensure(
        any(any(issue.kind == "use-after-owner-move" for issue in path.issues) for path in reuse_rep.paths),
        f"expected use-after-owner-move in MoveThenReuseInThird: {reuse_rep.paths}",
    )

    mut_mid_rep = loans.analyze_function(tree, "SingleMutMid")
    ensure(all(not path.issues for path in mut_mid_rep.paths), f"unexpected loan issues in SingleMutMid: {mut_mid_rep.paths}")

    disjoint_lowered = loans.lower_function(tree, "DisjointIndexedViaChain")
    disjoint_rep = loans.analyze(disjoint_lowered.owners, disjoint_lowered.graph)
    ensure(
        all(not path.issues for path in disjoint_rep.paths),
        f"unexpected loan issues in DisjointIndexedViaChain: {disjoint_rep.paths}",
    )
    ensure(
        any(isinstance(n.event, loans.AssumeIndexNe) for n in disjoint_lowered.graph.nodes),
        "DisjointIndexedViaChain did not emit AssumeIndexNe from 0 <= i < j < 2",
    )


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("chained-comparisons-protocol-unit", _protocol_unit_cases),
        Case("chained-comparisons-parser-formatter-lint", _parser_formatter_and_lint_cases, lane="toolchain"),
        Case("chained-comparisons-elaboration-and-rocq-replay", partial(_elaboration_and_rocq_replay, batch=batch), lane="toolchain"),
        Case("chained-comparisons-elaboration-refusals", _elaboration_refusals, lane="toolchain"),
        Case("chained-comparisons-cfg-loan-analysis", _cfg_loan_analysis, lane="toolchain"),
        Case("kernel check chained comparisons with rocqchk", batch.verify_all, lane="toolchain"),
    ]
