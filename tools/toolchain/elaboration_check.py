# SPDX-License-Identifier: Apache-2.0
"""Retain source, Menhir syntax, Gallina, process logs and input identities for Rocq replay.
[Elaboration contract](../../docs/tooling/elaboration-prototype.md)
"""

import copy
import os
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import cast

from filelock import FileLock

import toolchain as holdfast
from toolchain import (
    HoldFastError,
    env,
    graded_source,
    loan_saturation,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain import (
    elaborate as holdfast_elaborate,
)
from toolchain import (
    parser as holdfast_parser,
)
from toolchain.atomic import publish_report
from toolchain.elaborate_types import _DEFAULT_SPECS, _USIZE32, _USIZE_SPEC
from toolchain.hashing import file_sha256, installed_library_hashes
from toolchain.hashing import sha256_bytes as _sha256

TIMEOUT = 120
EXAMPLES = {
    "authored-example": "examples/proofs/DependentTypes.hf",
    "borrowed-word-count": "examples/systems/WordCount.hf",
    "grid-arithmetic": "stdlib/math/arithmetic/Arithmetic.hf",
    "modular-arithmetic": "stdlib/math/arithmetic/NumberTheory.hf",
    "quantified-prices": "examples/proofs/Quantifiers.hf",
    "measured-induction": "stdlib/math/arithmetic/TriangularNumbers.hf",
    "lexicographic-induction": "examples/proofs/RowWalk.hf",
    "divisibility": "stdlib/math/divisibility/Divisibility.hf",
}


@dataclass(frozen=True)
class Fixture:
    name: str
    source: bytes
    expected: str = "accepted"
    pure: bool = False
    observations: tuple[tuple[str, str], ...] = ()
    word_proofs: bool = False
    word_expectations: tuple[tuple[bytes, str], ...] = ()
    refusal_contains: str = ""
    freeze_expectations: tuple[tuple[str, str], ...] = ()


def fixtures(root: Path) -> tuple[Fixture, ...]:
    """Independent source examples and well-formed semantic negative neighbors."""
    positives = (
        ("generic-slot-prefix-relocation", """module SlotsProof;
public Unit RelocatePrefix<ghost usize M, ghost usize N>(ref Slots<u32, M> dst, ref Slots<u32, N> src, usize count)
    requires Slots.Disjoint(dst, src)
    requires count <= N
    requires count <= M
    requires src.CanWrite
    requires dst.CanRead
    requires LivePrefix(src, count)
    requires VacantSuffix(src, count)
    requires VacantRange(dst, 0usize, M)
    ensures LivePrefix(dst, count)
    ensures VacantSuffix(dst, count)
    ensures VacantRange(src, 0usize, N)
    ensures PrefixModel(dst, count) == old(PrefixModel(src, count))
{
    CopyRepresentation(src, ref dst, count);
    TransferType<u32>(ref src, ref dst, count);
    return ();
}
"""),
        ("short-circuit-propagation", """module ShortCircuitReplay;
public union Option<T> { None; Some(T Value); }
public union Result<T,E> { Ok(T Value); Err(E Error); }
public definition Option<bool> AndOption(bool left, Option<bool> right) => Some(left && right?);
public definition Option<bool> OrOption(bool left, Option<bool> right) => Some(left || right?);
public definition Result<bool,Nat> AndResult(bool left, Result<bool,Nat> right) => Ok(left && right?);
public definition Result<bool,Nat> OrResult(bool left, Result<bool,Nat> right) => Ok(left || right?);
public definition Option<bool> Nested(bool left, Option<bool> right) => Some(left && (false || right?));
public bool Tick(ref Nat count) { count = count + 1; return true; }
public definition Option<bool> Combine(bool first, bool second) => Some(second);
public Option<bool> Sequenced() {
    var count = 0;
    let first = Tick(ref count);
    return Combine(first, count == 1 && None<bool>?);
}
public Option<bool> GuardOnce() {
    var count = 0;
    let observed = Tick(ref count) && Some(true)?;
    return Some(count == 1);
}
public lemma TruthTable()
    ensures AndOption(false, None<bool>) == Some(false)
    ensures OrOption(true, None<bool>) == Some(true)
    ensures AndOption(true, None<bool>) == (None<bool>)
    ensures OrOption(false, None<bool>) == (None<bool>)
    ensures AndResult(false, Err<bool,Nat>(7)) == Ok(false)
    ensures OrResult(true, Err<bool,Nat>(7)) == Ok(true)
    ensures AndResult(true, Err<bool,Nat>(7)) == Err<bool,Nat>(7)
    ensures OrResult(false, Err<bool,Nat>(7)) == Err<bool,Nat>(7)
    ensures Nested(false, None<bool>) == Some(false)
    ensures Nested(true, None<bool>) == (None<bool>)
    ensures Sequenced() == (None<bool>)
    ensures GuardOnce() == Some(true)
    proof {
        assert AndOption(false, None<bool>) == Some(false);
        assert OrOption(true, None<bool>) == Some(true);
        assert AndOption(true, None<bool>) == None<bool>;
        assert OrOption(false, None<bool>) == None<bool>;
        assert AndResult(false, Err<bool,Nat>(7)) == Ok(false);
        assert OrResult(true, Err<bool,Nat>(7)) == Ok(true);
        assert AndResult(true, Err<bool,Nat>(7)) == Err<bool,Nat>(7);
        assert OrResult(false, Err<bool,Nat>(7)) == Err<bool,Nat>(7);
        assert Nested(false, None<bool>) == Some(false);
        assert Nested(true, None<bool>) == None<bool>;
        assert Sequenced() == None<bool>;
        assert GuardOnce() == Some(true);
    }
"""),
        ("symbolic-span-suffix", """module SuffixReplay;
Unit FillPrefix(ref Span<byte> dst, usize count)
    ~> writes(dst)
    requires dst.CanRead && dst.CanWrite && dst.Length >= 6usize
    ensures (forall (usize i) => (i >= 6usize && i < dst.Length && i < old(dst.Length))
             ==> dst[i] == old(dst)[i])
{
    if (count > 4usize) { return; }
    dst.Fill(2usize, count, 9u8);
    return;
}
"""),
        ("conditional-arithmetic-bounds", """module BoundsReplay;
bool Guard(Nat a, Nat b, Nat k) requires a + b <= k => true;
bool WithHeadroom(Nat a, Nat b, Nat k) requires b <= k requires a <= k - b => Guard(a, b, k);
bool Quotient(i8 x, i8 d) requires d >= 2i8 requires x / d <= x => true;
bool Safe(i8 x, i8 d) requires x >= 0i8 requires d >= 2i8 => Quotient(x, d);
"""),
        ("evaluate-unused-and-repeated-arguments-once", """module ArgumentOrder;
Nat ReadAndAdvance(ref Nat cursor) ~> writes(cursor) { cursor = cursor + 1; return cursor; }
definition Nat Ignore(Nat value) => 0;
definition Nat Twice(Nat value) => value + value;
Nat Observe() {
    var cursor = 0;
    let unused = Ignore(ReadAndAdvance(ref cursor));
    assert cursor == 1;
    let doubled = Twice(ReadAndAdvance(ref cursor));
    assert cursor == 2;
    return doubled + cursor;
}
lemma Once() ensures Observe() == 6 proof { assert Observe() == 6; }
"""),
        ("symbolic-accumulator-execution", """module FoldReplay;
public Nat Twice(Nat n) {
    var total = 0;
    foreach (let i in 0..n) { total += 2; }
    return total;
}
lemma TwiceValue() ensures Twice(3) == 6 proof { assert Twice(3) == 6; }
public Nat WhileSum(Nat n) {
    var i = 0;
    var sum = 0;
    while (i < n) invariant i <= n decreases n - i {
        sum += i;
        i += 1;
    }
    return sum;
}
lemma WhileValue() ensures WhileSum(4) == 6 proof { assert WhileSum(4) == 6; }
"""),
        ("fresh-polymorphic-calls", """module GenericReplay;
definition T Identity<T>(T value) => value;
definition Nat Number() => Identity(3);
definition bool Flag() => Identity(true);
definition Nat Explicit() => Identity<Nat>(4);
"""),
        ("generic-values-and-calls", """module GenericApplicationReplay;
definition T Identity<T>(T value) => value;
definition U Apply<T,U>(Fn(T value) -> U function,T value) => function(value);
definition Nat Value() => Apply(Identity<Nat>,7);
definition Nat GroupedValue() => Apply((Identity<Nat>),7);
definition Nat Call() => Identity<Nat>(8);
lemma ValueCorrect() ensures Value() == 7 proof { assert Value() == 7; }
lemma GroupedValueCorrect() ensures GroupedValue() == Value()
    proof { assert GroupedValue() == Value(); }
lemma CallCorrect() ensures Call() == 8 proof { assert Call() == 8; }
"""),
        ("record-entry-invariant-evidence", """module InvariantReplay;
public record Window(u8 Low, u8 High) invariant Ordered: Low <= High {}
public lemma Ordered(Window w) ensures (w.Low <= w.High) == true
    proof { assert (w.Low <= w.High) == true; }
public lemma Closed() ensures (Window(1u8,2u8).Low <= Window(1u8,2u8).High) == true
    proof { assert (Window(1u8,2u8).Low <= Window(1u8,2u8).High) == true by Ordered(Window(1u8,2u8)); }
public bool Observe(Window w) ensures result == true => w.Low <= w.High;
"""),
        ("dependent-vector-lookup", """module VectorReplay;
definition Vec<T,n> Copy<T, ghost Nat n>(Vec<T,n> xs) => xs;
definition T First<T>(Vec<T,1> xs) => xs[0];
definition T Second<T>(Vec<T,2> xs) => xs[1];
definition T SingletonAt<T>(T value) => Seq.Singleton(value)[0];
definition Vec<Nat,2> Two() => VCons(7, VCons(8, VNil<Nat>()));
definition Vec<Nat,0> Empty() => Copy(VNil<Nat>());
definition Nat Lookup() => At(Copy(Two()), FSucc(FZero<0>()));
lemma SecondValue() ensures Second(Two()) == 8 proof { assert Second(Two()) == 8; }
lemma Selected() ensures At(Two(), FSucc(FZero<0>())) == 8 proof { assert At(Two(), FSucc(FZero<0>())) == 8; }
"""),
        ("product-projection-conversion", """module ProductReplay;
definition Nat Left() => (7, true).Item1;
definition bool Right() => (7, true).Item2;
lemma LeftValue() ensures (7, true).Item1 == 7 proof { assert (7, true).Item1 == 7; }
lemma RightValue() ensures (7, true).Item2 == true proof { assert (7, true).Item2 == true; }
"""),
        ("higher-order-inference", """module InferenceReplay;
definition U Apply<T,U>(Fn(T value) -> U f, T x) => f(x);
definition Nat Increment() => Apply(x => x + 1, 2,);
Nat Arrow(Nat value,) => Apply((x) => x + 1, value,);
"""),
        ("closed-callback-instantiation", """module ClosedCallback;
definition Nat Apply(Fn(Nat n) -> Nat f, Nat x) => f(x);
definition Nat Forward(Fn(Nat n) -> Nat g, Nat x) => Apply(g, x);
Nat Caller(Fn(Nat n) -> Nat cb, Nat x) => Apply(cb, x);
Nat Successor(Nat x) => x + 1;
Nat Named(Nat x) => Forward(Successor, x);
public Nat Inline(Nat x) ~> none => Forward(n => n + 2, x);
public Nat Allowed(Fn(Nat n) -> Nat cb, Nat x) ~> calls(cb) => Caller(cb, x);
lemma Value() ensures Named(2) == 3 proof { assert Named(2) == 3; }
"""),
        ("scalar-callback-variance", """module ScalarCallback;
Nat Apply(Fn(Nat x) -> Nat ~> none with { requires x <= 5; ensures result == x; } f)
    ~> none => f(5);
private Nat Identity(Nat x) requires x <= 10 ensures result == x => x;
Nat Use() ~> none => Apply(Identity);
lemma Value() ensures Use() == 5 proof { assert Use() == 5; }
"""),
        ("dependent-type-family", """module FamilyReplay;
definition type[family(n)] Keep(Fn(Nat index) -> Type family, Nat n,
    type[family(n)] value) => value;
definition Nat Use() => Keep((Nat index) => type Nat, 0, 7);
"""),
        ("proof-composition", """module ProofReplay;
definition T Id<T>(T value) => value;
lemma Reflexive<T>(T x) ensures x == x proof {
    assert x == x;
}
lemma Same<T>(T x) ensures x == x proof {
    assert x == x by {
        let step = Id(x);
        assert x == step;
        assert step == x;
    }
}
lemma Step(Nat x) ensures x + 1 == x + 1 proof {
    assert x + 1 == x + 1 by Reflexive(x);
}
definition Eq<T,(x),(y)> KeepProof<T, ghost T x, ghost T y>(Eq<T,(x),(y)> p) => p;
"""),
        ("universal-explicit-equality-proof", """module QuantifierReplay;
lemma Reflexive() ensures forall (Nat value) => value == value proof {
    assert value == value;
}
"""),
        ("definitional-conversion", """module ConversionReplay;
definition Nat Twice(Nat value) => value + value;
lemma Computed() ensures Twice(2) == 4 proof { assert Twice(2) == 4; }
"""),
        ("canonical-unit-and-labeled-generics", """module NamedReplay;
definition T Identity<T>(T value) => value;
definition Unit Empty() => Identity<Unit>(value: ());
definition Nat Value() => Identity(value: 7,);
lemma Same() ensures Identity(value: 7) == 7 proof { assert Identity(value: 7) == 7; }
"""),
        ("declared-dependent-callable-labels", """module CallableReplay;
alias Reader<T> = Fn(Nat count, Vec<T,count> values) -> Vec<T,count>;
definition Reader<Nat> Preserve() => (length, storage) => storage;
definition Vec<Nat,1> Singleton() => VCons(7, VNil<Nat>());
definition Vec<Nat,1> Use() => Preserve()(count: 1, values: Singleton());
definition Vec<Nat,count> Keep(Nat count, Vec<Nat,count> values) => values;
definition Vec<Nat,1> Partial() => Keep(count: 1)(values: Singleton());
definition U Apply<T,U>(Fn(T input) -> U function, T value) => function(input: value);
definition Nat Higher() => Apply(implementation => implementation + 1, value: 41);
"""),
        ("required-static-values-and-dependent-indices", """module StaticReplay;
const Nat Base = 21;
definition Nat Twice(Nat value) => let copy = value in copy + copy;
const Nat Answer = Twice(value: Base);
const bool Accepted = Answer <= 42;
const Unit Nothing = ();
Nat Local() { const Nat Next = Answer + 1; return Next; }
const Nat Count = 1;
definition Vec<Nat,Count> One() => VCons(7, VNil<Nat>());
lemma Correct() ensures Answer == 42 proof { assert Answer == 42; }
"""),
        ("compositional-static-and-runtime-calls", """module StaticCallsReplay;
public const Nat Square(Nat value) ~> none => value * value;
const Nat Limit = Square(4);
Nat Scale(const Nat factor, Nat value) {
    const Nat multiplier = Square(factor);
    return multiplier * value;
}
Nat Forward(const Nat factor, Nat value) => Scale(factor: factor, value: value);
Nat Runtime(Nat value) => Forward(factor: 4, value: value);
Nat RuntimeSquare(Nat value) => Square(value);
lemma Specialized() ensures Runtime(3) == 48 proof { assert Runtime(3) == 48; }
lemma DualPhase() ensures RuntimeSquare(3) == 9 proof { assert RuntimeSquare(3) == 9; }
"""),
        ("static-callable-telescopes-and-lambdas", """module StaticCallableReplay;
alias StaticMap = Fn(const Nat factor, Nat value) -> Nat;
definition StaticMap Build() => (const Nat factor, Nat value) => factor * value;
definition StaticMap Explicit() => Fn(const Nat factor, Nat value) -> Nat => factor * value;
definition Nat Partial(Nat value) => Build()(factor: 4)(value: value);
definition T Select<T>(const Nat index, T value) => value;
definition Nat Generic(Nat value) => Select(index: 0, value: value);
lemma Correct() ensures Partial(3) == 12 proof { assert Partial(3) == 12; }
lemma TypedCorrect() ensures Explicit()(factor: 5, value: 3) == 15 proof { assert Explicit()(factor: 5, value: 3) == 15; }
"""),
        ("nullary-and-explicit-unit-values", """module ArityReplay;
definition Nat Empty() => 7;
definition Nat Explicit(Unit token) => 7;
definition Nat UseEmpty() => Empty();
definition Nat UseExplicit() => Explicit(token: ());
definition Nat UseLambda() => (() => 7)();
definition Fn(Unit published) -> Nat Build() => actual => 7;
definition Nat UseBuilt() => Build()(published: ());
"""),
        ("pattern-matching-and-destructuring", """module PatternReplay;
definition (TRight, TLeft) Swap<TLeft, TRight>((TLeft, TRight) pair) =>
    let (left, right) = pair in (right, left);
definition Nat Predecessor(Nat value) =>
    match (value) {
        0 => 0,
        Succ(previous) => previous,
    };
Nat Classify((bool, Nat) item) {
    let (flag, count) = item;
    match ((flag, count)) {
        (true, 0) => return 1;
        (true, Succ(rest)) => return rest + 2;
        (false, _) => return 0;
    }
}
lemma PredecessorStep(Nat value) ensures Predecessor(Succ(value)) == value proof {
    assert Predecessor(Succ(value)) == value;
}
definition bool Flip(bool flag) =>
    match (flag) {
        true => false,
        false => true,
    };
lemma BoolInvolution(bool flag) ensures Flip(Flip(flag)) == flag proof {
    match (flag) {
        true => assert Flip(Flip(true)) == true;
        false => assert Flip(Flip(false)) == false;
    }
}
lemma PairEta<TLeft, TRight>((TLeft, TRight) pair)
    ensures pair == (pair.Item1, pair.Item2) proof {
    match (pair) as whole : type[Eq(whole, (whole.Item1, whole.Item2))] {
        (left, right) => assert (left, right) == ((left, right).Item1, (left, right).Item2);
    }
}
"""),
        ("sequenced-formatter-hole-effects", """module FormatEffects;
public Nat Tick(ref Nat n) { n += 1; return n; }
public bool Fit() {
    var n = 0;
    let b = TextBuilder<2>.Empty().Write($"{Tick(ref n):x}{Tick(ref n):x}");
    return n == 2 && b.WrittenBytes.At(0) == 49 && b.WrittenBytes.At(1) == 50;
}
public bool Exhausted() {
    var n = 0;
    let initial = TextBuilder<2>.Empty().Write($"A");
    let b = initial.Write($"{Tick(ref n):x}{Tick(ref n):x}");
    return n == 2 && !b.Fits && b.WrittenBytes == initial.WrittenBytes;
}
lemma Observed() ensures Fit() == true ensures Exhausted() == true
    proof { assert Fit() == true; assert Exhausted() == true; }
"""),
        ("raw-strings-and-checked-formatting", '''module CheckedFormattingReplay;
public definition Vec<Nat, 10> HeaderTag() =>
    """
    [demo-hdr]
    """;
public const Nat HeaderBytes = HeaderTag().ByteLength;
public definition Nat Count(Nat count) => count;
public lemma NamedCount() ensures Count(count: 3) == 3 proof { assert Count(count: 3) == 3; }
public definition TextBuilder<5> FormatComparison() =>
    TextBuilder<5>.Empty().Write($"{1u8 /* } : */ & 1u8 == 0u8}");
public lemma ComparisonWritesFalse() ensures FormatComparison().Written == 5
    proof { assert FormatComparison().Written == 5; }
public TextBuilder<36> FormatPacket(Nat id, bool ok) {
    let TextBuilder<36> builder = TextBuilder.Empty();
    let TextBuilder<36> withHeader = builder.Write($"hdr={HeaderTag()} ");
    let TextBuilder<36> complete = withHeader.Write($"id=0x{id:x4} ok={ok}");
    return complete;
}
public TextBuilder<12> OverflowPacket(Nat id) {
    let TextBuilder<12> tiny = TextBuilder.Empty();
    return tiny.Write($"hdr={HeaderTag()} id=0x{id:x4}");
}
public definition TextBuilder<2> Letter() => TextBuilder<2>.Empty().Write($"A");
public definition TextBuilder<2> TooLong() => Letter().Write($"BC");
public definition TextBuilder<2> Accent() => TextBuilder<2>.Empty().Write($"\\u{e9}");
public lemma CheckUtf8()
    ensures Accent().WrittenBytes.At(1) == 169
    ensures ValidUtf8(Accent().WrittenBytes) == true
    ensures ValidUtf8(Seq.Singleton(192)) == false
    proof {
        assert Accent().WrittenBytes.At(1) == 169;
        assert ValidUtf8(Accent().WrittenBytes) == true;
        assert ValidUtf8(Seq.Singleton(192)) == false;
    }
public lemma CheckByteAndRollback()
    ensures Letter().WrittenBytes.At(0) == 65
    ensures TooLong().Fits == false
    ensures TooLong().WrittenBytes == Letter().WrittenBytes
    proof {
        assert Letter().WrittenBytes.At(0) == 65;
        assert TooLong().Fits == false;
        assert TooLong().WrittenBytes == Letter().WrittenBytes;
    }
public lemma DedentedHeaderLength() ensures HeaderBytes == 10 proof { assert HeaderBytes == 10; }
public lemma SmallPacketFits() ensures FormatPacket(42, true).Fits == true
    proof { assert FormatPacket(42, true).Fits; }
public lemma PacketWrites32Bytes() ensures FormatPacket(42, true).Written == 32 proof { assert FormatPacket(42, true).Written == 32; }
public lemma SmallBufferFailsClosed() ensures OverflowPacket(42).Fits == false proof { assert OverflowPacket(42).Fits == false; }
public definition Nat Scale(Nat factor, Nat value) => factor * value;
public TextBuilder<48> FormatComputed(Nat id) {
    let TextBuilder<48> b = TextBuilder.Empty();
    return b.Write($"next=0x{id + 1:x4} scaled=0x{Scale(factor: 2, value: id):x4}");
}
public lemma ComputedWrites25Bytes() ensures FormatComputed(5).Written == 25 proof { assert FormatComputed(5).Written == 25; }
'''),
        ("ergonomic-expressions-patterns-updates-guards-and-properties", """module ErgonomicsReplay;
public record Counter(Nat Value, Nat Limit) {
    public bool AtLimit => this.Value >= this.Limit;
    public Nat Remaining => Nat.SaturatingSub(this.Limit, this.Value);
}
public Nat DefaultStep => 1;
public definition Counter Advance(Counter counter, Nat step) =>
    if (counter.AtLimit) counter
    else counter with { Value = counter.Value + step };
public definition Counter Reconfigure(Counter counter, Nat value, Nat limit) =>
    counter with { Value = value, Limit = limit };
public definition Nat Unpack(Counter counter) =>
    match (counter) {
        Counter(Value: current, Limit: maximum) =>
            if (current <= maximum) maximum - current else 0,
    };
public Nat StepIfPositive(Nat value, Counter counter) {
    let Succ(previous) = value else {
        return counter.Value;
    }
    let Counter(Value: base, Limit: limit) = counter;
    if (previous is Succ(inner)) {
        return base + inner + limit;
    } else {
        return base + limit;
    }
}
public definition Nat ExprIfIs(Nat value) =>
    if (value is Succ(previous)) previous + 10 else 0;
public definition bool HasSuccessor(Nat value) => value is Succ(_);
public TextBuilder<24> FormatCounter(Counter counter) {
    let TextBuilder<24> builder = TextBuilder.Empty();
    return builder.Write($"v=0x{counter.Value:x4} r=0x{counter.Remaining:x4}");
}
public lemma AdvanceStep()
    ensures Advance(Counter(Value: 2, Limit: 5), DefaultStep).Value == 3
    proof { assert Advance(Counter(Value: 2, Limit: 5), DefaultStep).Value == 3; }
public lemma ReconfigureBoth()
    ensures Reconfigure(Counter(Value: 1, Limit: 2), 4, 9).Remaining == 5
    proof { assert Reconfigure(Counter(Value: 1, Limit: 2), 4, 9).Remaining == 5; }
public lemma UnpackMatchesRemaining()
    ensures Unpack(Counter(Value: 2, Limit: 5)) == Counter(Value: 2, Limit: 5).Remaining
    proof { assert Unpack(Counter(Value: 2, Limit: 5)) == Counter(Value: 2, Limit: 5).Remaining; }
public lemma GuardEarlyExit()
    ensures StepIfPositive(0, Counter(Value: 10, Limit: 5)) == 10
    proof { assert StepIfPositive(0, Counter(Value: 10, Limit: 5)) == 10; }
public lemma GuardRefinedBranch()
    ensures StepIfPositive(2, Counter(Value: 10, Limit: 5)) == 15
    proof { assert StepIfPositive(2, Counter(Value: 10, Limit: 5)) == 15; }
public lemma ExprIfIsCheck()
    ensures (ExprIfIs(3) == 12 && HasSuccessor(3) && !HasSuccessor(0)) == true
    proof { assert (ExprIfIs(3) == 12 && HasSuccessor(3) && !HasSuccessor(0)) == true; }
public lemma FormatCounterLength()
    ensures FormatCounter(Counter(Value: 2, Limit: 5)).Written == 17
    proof { assert FormatCounter(Counter(Value: 2, Limit: 5)).Written == 17; }
"""),
        ("tagged-union-declarations-and-elimination", """module UnionReplay;
public union Option<TValue> {
    None;
    Some(TValue Value);
}
public union Status {
    Idle;
    Busy(Nat Step);
    Split(Nat Left, Nat Right);
}
public definition TValue UnwrapOr<TValue>(Option<TValue> item, TValue fallback) =>
    match (item) {
        None => fallback,
        Some(Value: inner) => inner,
    };
public definition Nat MeasureStatus(Status status) =>
    match (status) {
        Idle => 0,
        Busy(Step: current) => current,
        Split(Left: left, Right: right) => left + right,
    };
public Nat UnwrapGuarded(Option<Nat> item, Nat fallback) {
    let Some(Value: current) = item else {
        return fallback;
    }
    return if (item is Some(inner)) current + inner else fallback;
}
public Nat AboveLimit(Option<Nat> item, Nat limit) {
    var answer = 0;
    if (item is Some(n) && n > limit) { answer = n; }
    return answer;
}
public definition Nat AboveBoth(Option<Nat> a, Option<Nat> b) =>
    if (a is Some(x) && (b is Some(y) && x > y)) x + y else 0;
public bool Touch(ref Nat count) { count = 1; return true; }
public Unit UpdateIfPresent(Option<Nat> item, ref Nat count) {
    if (item is Some(n) && Touch(ref count)) { return; } else { return; }
}
public Nat ObserveGuard(Option<Nat> item) {
    var count = 0;
    UpdateIfPresent(item, ref count);
    return count;
}
public lemma ConditionalLoan()
    ensures (ObserveGuard(None) == 0 && ObserveGuard(Some(3)) == 1) == true
    proof { assert (ObserveGuard(None) == 0 && ObserveGuard(Some(3)) == 1) == true; }
public lemma CompoundGuards()
    ensures (AboveLimit(Some(4), 3) == 4 && AboveLimit(Some(3), 3) == 0
        && AboveLimit(None, 0) == 0 && AboveBoth(Some(5), Some(2)) == 7
        && AboveBoth(Some(5), None) == 0) == true
    proof { assert (AboveLimit(Some(4), 3) == 4 && AboveLimit(Some(3), 3) == 0
        && AboveLimit(None, 0) == 0 && AboveBoth(Some(5), Some(2)) == 7
        && AboveBoth(Some(5), None) == 0) == true; }
public lemma UnwrapSome(Nat value, Nat fallback)
    ensures UnwrapOr(Some(Value: value), fallback) == value
    proof { assert UnwrapOr(Some(Value: value), fallback) == value; }
public lemma MeasureSplit()
    ensures MeasureStatus(Split(Left: 3, Right: 4)) == 7
    proof { assert MeasureStatus(Split(Left: 3, Right: 4)) == 7; }
public lemma GuardedSome()
    ensures UnwrapGuarded(Some(5), 0) == 10
    proof { assert UnwrapGuarded(Some(5), 0) == 10; }
public lemma OptionRoundTrip(Option<Nat> item)
    ensures (match (item) {
        None => None<Nat>,
        Some(value) => Some<Nat>(value),
    }) == item
    proof {
        match (item) {
            None =>
                assert (match (None<Nat>) {
                    None => None<Nat>,
                    Some(value) => Some<Nat>(value),
                }) == None<Nat>;
            Some(value) =>
                assert (match (Some<Nat>(value)) {
                    None => None<Nat>,
                    Some(inner) => Some<Nat>(inner),
                }) == Some<Nat>(value);
        }
    }
"""),
        ("structural-recursion-inductive-proofs-dependent-records-existentials-and-propagation", """module Phase2Replay;
public definition Nat AddRec(Nat a, Nat b) decreases a =>
    match (a) {
        0 => b,
        Succ(k) => Succ(AddRec(k, b)),
    };
public Nat DoubleRec(Nat n) decreases n {
    match (n) {
        0 =>
            return 0;
        Succ(k) =>
            return Succ(Succ(DoubleRec(k)));
    }
}
public lemma AddZeroRight(Nat n) ensures n + 0 == n
    proof {
        match (n) {
            0 =>
                assert 0 + 0 == 0;
            Succ(k) =>
                assert Succ(k) + 0 == Succ(k) by AddZeroRight(k);
        }
    }
public lemma AddSuccRight(Nat a, Nat b) ensures a + Succ(b) == Succ(a + b)
    proof {
        match (a) {
            0 =>
                assert 0 + Succ(b) == Succ(0 + b);
            Succ(k) =>
                assert Succ(k) + Succ(b) == Succ(Succ(k) + b) by AddSuccRight(k, b);
        }
    }
public theorem AddComm(Nat a, Nat b) ensures a + b == b + a
    proof {
        match (a) {
            0 =>
                assert 0 + b == b + 0 by AddZeroRight(b);
            Succ(k) =>
                assert Succ(k) + b == b + Succ(k) by {
                    assert Succ(k + b) == Succ(b + k) by AddComm(k, b);
                    assert b + Succ(k) == Succ(b + k) by AddSuccRight(b, k);
                }
        }
    }
public lemma DoubleIsAddSelf(Nat n) ensures DoubleRec(n) == n + n
    proof {
        match (n) {
            0 =>
                assert DoubleRec(0) == 0 + 0;
            Succ(k) =>
                assert DoubleRec(Succ(k)) == Succ(k) + Succ(k) by {
                    assert Succ(Succ(DoubleRec(k))) == Succ(Succ(k + k)) by DoubleIsAddSelf(k);
                    assert k + Succ(k) == Succ(k + k) by AddSuccRight(k, k);
                }
        }
    }
public record BoundedVec<TElement>(Nat Length, Vec<TElement, Length> Items) {
    public Nat Size => this.Length;
}
public record BoundedIndex(Nat Limit, Fin<Limit> Index);
public definition BoundedVec<Nat> SingletonBounded() =>
    BoundedVec(Length: 1, Items: VCons(7, VNil<Nat>()));
public definition Nat BoundedHead(BoundedIndex b, Vec<Nat, b.Limit> values) =>
    At(values, b.Index);
public definition BoundedIndex ResetBounded(BoundedIndex b) =>
    b with { Limit = 1, Index = FZero<0>() };
public definition Nat UnpackBoundedSize<TElement>(BoundedVec<TElement> packed) =>
    match (packed) {
        BoundedVec(Length: n, Items: _) => n,
    };
public lemma SingletonBoundedSize() ensures SingletonBounded().Size == 1
    proof { assert SingletonBounded().Size == 1; }
public lemma UnpackSingletonBounded() ensures UnpackBoundedSize(SingletonBounded()) == 1
    proof { assert UnpackBoundedSize(SingletonBounded()) == 1; }
public lemma ExistsWitness(Nat n) ensures exists (Nat m) => m + 0 == n
    proof {
        assert exists (Nat m) => m + 0 == n by {
            assert n + 0 == n by AddZeroRight(n);
        }
    }
public union Option<TValue> {
    None;
    Some(TValue Value);
}
public union Result<TValue, TError> {
    Err(TError Error);
    Ok(TValue Value);
}
public definition Option<Nat> AddOptions(Option<Nat> left, Option<Nat> right) =>
    Some(left? + right?);
public Result<Nat, bool> AddResults(Result<Nat, bool> left, Result<Nat, bool> right) {
    let a = left?;
    let b = right?;
    return Ok(a + b);
}
public lemma PropagateSome() ensures AddOptions(Some(3), Some(4)) == Some(7)
    proof { assert AddOptions(Some(3), Some(4)) == Some(7); }
public lemma PropagateNone() ensures AddOptions(None<Nat>, Some(4)) == (None<Nat>)
    proof { assert AddOptions(None<Nat>, Some(4)) == None<Nat>; }
public lemma PropagateOk() ensures AddResults(Ok<Nat, bool>(2), Ok<Nat, bool>(5)) == Ok<Nat, bool>(7)
    proof { assert AddResults(Ok<Nat, bool>(2), Ok<Nat, bool>(5)) == Ok<Nat, bool>(7); }
public lemma PropagateErr() ensures AddResults(Err<Nat, bool>(true), Ok<Nat, bool>(5)) == Err<Nat, bool>(true)
    proof { assert AddResults(Err<Nat, bool>(true), Ok<Nat, bool>(5)) == Err<Nat, bool>(true); }
"""),
        ("characters-represented-integers-and-sequences", """module CharIntSeqReplay;
public const char ColonChar = ':';
public const u8 SmallByte = 65u8;
public const u32 WordFromByte = u32.From(SmallByte);
public definition bool IsAsciiUpper(char c) => c >= 'A' && c <= 'Z';
public definition Nat ClassifySep(char c) =>
    match (c) {
        ':' => 1,
        '/' => 2,
        _ => 0,
    };
public definition u32 SafeAdd(u32 a, u32 b)
    requires a <= 1000u32 && b <= 1000u32 =>
    a + b;
public definition u8 WrapByte(u8 x) =>
    HoldFast.Numerics.WrappingAdd(x, 1u8);
public definition Seq<u32> PairSeq() =>
    Seq.Singleton(10u32).Append(Seq.Singleton(20u32));
public lemma CharIntAndSeqProofs()
    ensures IsAsciiUpper(char.From(SmallByte)) == true
    ensures ClassifySep(ColonChar) == 1
    ensures WordFromByte == 65u32
    ensures SafeAdd(30u32, 12u32) == 42u32
    ensures WrapByte(255u8) == 0u8
    ensures PairSeq().Count == 2
    ensures PairSeq()[1] == 20u32
    ensures PairSeq().Contains(10u32) == true
    proof {
        assert IsAsciiUpper(char.From(SmallByte)) == true;
        assert ClassifySep(ColonChar) == 1;
        assert WordFromByte == 65u32;
        assert SafeAdd(30u32, 12u32) == 42u32;
        assert WrapByte(255u8) == 0u8;
        assert PairSeq().Count == 2;
        assert PairSeq()[1] == 20u32;
        assert PairSeq().Contains(10u32) == true;
    }
"""),
        ("fallible-byte-builder-restores-on-error", """module FallibleBuilder;
union BuildFailure { Rejected; }
public Result<byte, BuildFailure> TryStore(ref Span<byte> dst, byte value, bool reject)
    ~> writes(dst)
    requires dst.CanRead && dst.CanWrite && dst.Length >= 1usize
    ensures (result is Err(_)) ==> dst[0] == old(dst[0])
    ensures (result is Ok(_)) ==> dst[0] == value
    ensures (forall (usize i) => (i >= 1 && i < dst.Length && i < old(dst.Length)) ==> dst[i] == old(dst)[i])
{
    let before = dst[0];
    dst[0] = value;
    if (reject) {
        dst[0] = before;
        return Err(Rejected);
    }
    return Ok(value);
}
"""),
        ("mutable-locals-loops-invariants-slots-and-proof", """module LoopsInvariantsSlotsReplay;
public usize SumPrefix(usize limit)
    requires limit <= 6usize
    ensures result == limit
{
    var i = 0usize;
    while (i < limit)
        invariant i <= limit
        decreases limit - i
    {
        i += 1usize;
    }
    return i;
}
public record BoundedRange(u32 Low, u32 High)
    invariant Ordered: Low <= High
{
    public definition u32 Width() => High - Low;
    public BoundedRange AdvanceLow(u32 delta)
        requires delta <= this.Width()
        ensures result.Low == Low + delta
    {
        return this with { Low = Low + delta };
    }
}
public BoundedRange UpdateRange()
    ensures result.Low == 5u32 && result.High == 9u32
{
    var r = BoundedRange(1u32, 3u32);
    open (ref r) lifts Ordered {
        r.Low = 5u32;
        r.High = 9u32;
    }
    return r;
}
public Slots<u32, 4> RelocateFirstSlot(Slots<u32, 4> src, Slots<u32, 4> dst)
    requires src.CanWrite && dst.CanRead
    requires src.LivePrefix(1usize) && dst.VacantRange(0usize, 1usize)
    requires Slots.Disjoint(src, dst)
    ensures result.LivePrefix(1usize)
{
    var s = src;
    var d = dst;
    CopyRepresentation(s, ref d, 1usize);
    TransferType<u32>(ref s, ref d, 1usize);
    return d;
}
public lemma TransitiveEquality(Nat a, Nat b, Nat c)
    requires a == b
    requires b == c
    ensures a == c
    proof {
        assert a == c by {
            assert a == b;
            assert b == c;
        }
    }
"""),
        ("out-initialization-loans-interfaces-and-impls", """module OutInterfacesImplsReplay;
public Unit InitPair(Nat x, out Nat first, out Nat second)
    ensures first == x + 1
    ensures second == x + 2
{
    first = x + 1;
    second = first + 1;
    return;
}
public Unit InitBranch(bool flag, Nat x, out Nat dst)
    ensures dst > x
{
    if (flag) {
        dst = x + 1;
    } else {
        dst = x + 2;
    }
    return;
}
public Nat UseOutInit()
    ensures result == 23
{
    var a = 0;
    var b = 0;
    InitPair(10, out a, out b);
    return a + b;
}
public Nat ReuseBlockOutputs()
    ensures result == 34
{
    var total = 0;
    if (true) {
        InitPair(10, out var a, out var b);
        total = a + b;
    }
    {
        InitPair(3, out var a, out var b);
        total += a + b;
    }
    InitPair(0, out var a, out var b);
    return total + b;
}
public interface ISteppable {
    This Step(in This x);
    lemma StepSelf(This x) ensures This.Step(in x) == This.Step(in x);
}
public impl Nat : ISteppable {
    public definition Nat Step(in Nat x) => x + 1;
    lemma StepSelf(Nat x) ensures Nat.Step(in x) == Nat.Step(in x) proof {
        assert Nat.Step(in x) == Nat.Step(in x);
    }
}
public T StepTwice<T>(T x)
    where T : ISteppable
{
    let once = x.Step();
    return T.Step(in once);
}
public lemma StepTwiceCheck()
    ensures StepTwice(5) == 7
    proof { assert StepTwice(5) == 7; }
"""),
        ("interface-external-labels", """module InterfaceLabels;
public interface IReadable { This Get(This published); }
public impl Nat : IReadable { public definition Nat Get(Nat other) => other; }
public impl bool : IReadable { public definition bool Get(bool published) => published; }
lemma Labels() ensures Nat.Get(published: 3) == 3 ensures bool.Get(published: true) == true
    proof { assert Nat.Get(published: 3) == 3; assert bool.Get(published: true) == true; }
"""),
        ("interface-type-and-arity-resolution", """module InterfaceResolutionReplay;
public interface IUnary { This Advance(This x); }
public interface IBinary { This Advance(This x, This y); }
public impl Nat : IUnary { public definition Nat Advance(Nat x) => x + 1; }
public impl Nat : IBinary { public definition Nat Advance(Nat x, Nat y) => x + y; }
public definition Nat UnaryCall() => Nat.Advance(5);
public definition Nat BinaryCall() => Nat.Advance(5, 3);
public definition Nat Receiver(Nat x) => x.Advance();
public definition Nat ReceiverBinary(Nat x) => x.Advance(3);
public interface IFirst { This Step(This x); }
public interface ISecond { This Step(This x); }
public impl Nat : IFirst { public definition Nat Step(Nat x) => x + 1; }
public impl bool : ISecond { public definition bool Step(bool x) => x; }
public definition Nat Number() => Nat.Step(5);
public record Box<T>(T Value);
public impl<T> Box<T> : IFirst where T : IFirst {
    public definition Box<T> Step(Box<T> x) => Box(T.Step(x.Value));
}
public definition T StepBound<T>(T x) where T : IFirst => T.Step(x);
public definition Nat GenericReceiver() => Box<Nat> /* café */ .Step(Box(5)).Value;
public definition Nat GenericWitness() => StepBound(Box(5)).Value;
public definition bool Flag() => bool.Step(true);
public record Callbacks(Fn(Nat value) -> Nat Invoke);
public definition Nat Apply(Callbacks callbacks) => callbacks.Invoke(5);
public lemma Values()
    ensures UnaryCall() == 6
    ensures BinaryCall() == 8
    ensures Receiver(5) == 6
    ensures ReceiverBinary(5) == 8
    ensures Number() == 6
    ensures GenericReceiver() == Number()
    ensures GenericWitness() == Number()
    ensures Flag() == true
    proof {
        assert UnaryCall() == 6;
        assert BinaryCall() == 8;
        assert Receiver(5) == 6;
        assert ReceiverBinary(5) == 8;
        assert Number() == 6;
        assert GenericReceiver() == Number();
        assert GenericWitness() == Number();
        assert Flag() == true;
    }
"""),
        ("interface-indexed-and-multiple-bounds", """module IndexedInterfaceReplay;
public interface ISucc { This Step(This x); }
public interface IOffset<ghost Nat n> { This Offset(This x); }
public impl Nat : ISucc { public definition Nat Step(Nat x) => x + 1; }
public impl Nat : IOffset<3> { public definition Nat Offset(Nat x) => x + 3; }
public interface IBounded {
    Nat Count(This x, Nat count) requires count <= 5 ensures result == count;
}
public impl Nat : IBounded { public definition Nat Count(Nat x, Nat count) => count; }
public definition Nat BoundedCount<T>(T x, Nat count)
    where T : IBounded
    requires count <= 5
    => T.Count(x, count);
public definition T Advance<T>(T x) where T : ISucc, IOffset<3> => T.Offset(T.Step(x));
public definition U AdvancePair<T, U>(T first, U second)
    where T : ISucc
    where U : IOffset<3>
    => U.Offset(second);
public lemma Values()
    ensures Advance(5) == 9
    ensures AdvancePair(1, 5) == 8
    ensures BoundedCount(1, 5) == 5
    proof {
        assert Advance(5) == 9;
        assert AdvancePair(1, 5) == 8;
        assert BoundedCount(1, 5) == 5;
    }
"""),
        ("source-bound-borrows-disjoint-fields-and-mutation-invalidation", """module SourceBoundBorrowsReplay;
public record Window(u32 Low, u32 High)
    invariant Ordered: Low <= High
{
}
public u32 RestoreAfterLastUse()
    ensures result == 6u32
{
    var x = 5u32;
    let r = in x;
    let snap = r;
    x = snap + 1u32;
    assert snap == 5u32 && x == 6u32;
    return x;
}
public u32 DisjointFieldBorrowAndWrite()
    ensures result == 12u32
{
    var w = Window(2u32, 8u32);
    let low = in w.Low;
    w.High = 10u32;
    return low + w.High;
}
public Window MutateThroughExclusiveFieldBorrows()
    ensures result.Low == 3u32 && result.High == 9u32
{
    var w = Window(1u32, 8u32);
    let low = ref w.Low;
    let high = ref w.High;
    low = 3u32;
    high = 9u32;
    return w;
}
public u32 ReborrowAndMutate()
    ensures result == 9u32
{
    var x = 4u32;
    let r1 = ref x;
    let r2 = ref r1;
    r2 = 9u32;
    return x;
}
"""),
        ("consuming-ownership-general-loans-and-closed-effects", """module ConsumingOwnershipLoansEffectsReplay;
public record Token(Nat Id, Nat Quota);
public record Envelope(owned Token Item, u32 Tag);
public union Ticket {
    Empty;
    Issued(owned Token Item);
}
public Nat ConsumeToken(owned Token tok)
    ~> none
    ensures result == tok.Id + tok.Quota
{
    let moved = move tok;
    return moved.Id + moved.Quota;
}
public Token RebrandToken(owned Token tok, Nat newId)
    ~> none
    ensures result.Id == newId
    ensures result.Quota == tok.Quota
{
    return move tok with { Id = newId };
}
public Nat InspectEnvelopeAndAdjust(in Envelope env, ref u32 counter, in Seq<u32> items)
    ~> reads(env, items), writes(counter)
    requires env.Tag <= 10u32 && counter <= 100u32
    ensures counter == old(counter) + env.Tag
    ensures result == items.Count
{
    counter = counter + env.Tag;
    return items.Count;
}
public u32 HelperEffect(u32 x)
    requires x <= 50u32
{
    return x + 1u32;
}
public u32 CallerWithEffects(in u32 base, Fn(u32) -> u32 cb)
    ~> reads(base), calls(HelperEffect, cb)
    requires base <= 10u32
{
    let stepped = HelperEffect(base);
    return cb(stepped);
}
public Nat RoundTripOwned()
    ensures result == 15
{
    let t0 = Token(3, 5);
    let t1 = RebrandToken(move t0, 10);
    return ConsumeToken(move t1);
}
"""),
    )
    negatives = (
        ("deferred-restoration-at-return",
         "public Unit Touch(ref Nat value) "
         "restores value == old(value) { return (); }", "unsupported"),
        ("unrestored-fallible-write", "Result<byte, Unit> Bad(ref Span<byte> dst, byte value) "
         "~> writes(dst) requires dst.CanRead && dst.CanWrite && dst.Length >= 1usize "
         "ensures (result is Err(_)) ==> dst[0] == old(dst[0]) { dst[0] = value; return Err(()); }", "type"),
        ("format-boolean-byte-limit", 'definition TextBuilder<300> B() => TextBuilder<300>.Empty().Write($"'
         + "{false}" * 52 + '");', "limit"),
        ("format-vector-byte-limit", 'definition Vec<Nat,5> Tag() => "hello"; '
         'definition TextBuilder<300> B() => TextBuilder<300>.Empty().Write($"' + "{Tag()}" * 52 + '");', "limit"),
        ("overlapping-symbolic-suffix",
         "Unit FillPrefix(ref Span<byte> dst, usize count) ~> writes(dst) "
         "requires dst.CanRead && dst.CanWrite && dst.Length >= 6usize requires count <= 4usize "
         "ensures (forall (usize i) => (i >= 5usize && i < dst.Length && i < old(dst.Length)) "
         "==> dst[i] == old(dst)[i]) { dst.Fill(2usize, count, 9u8); }", "type"),
        ("unguarded-natural-headroom", "bool Guard(Nat a, Nat b, Nat k) requires a + b <= k => true; "
         "bool Bad(Nat a, Nat b, Nat k) requires a <= k - b => Guard(a, b, k);", "type"),
        ("saturating-natural-headroom", "bool Guard(Nat a, Nat b, Nat k) requires a + b <= k => true; "
         "bool Bad(Nat a, Nat b, Nat k) requires a <= Nat.SaturatingSub(k, b) => Guard(a, b, k);", "type"),
        ("negative-signed-quotient-bound", "bool Guard(i8 x, i8 d) requires d >= 2i8 requires x / d <= x => true; "
         "bool Bad(i8 x, i8 d) requires d >= 2i8 => Guard(x, d);", "type"),
        ("static-parameter-runtime-input", "Nat F(const Nat value) => value; Nat Wrong(Nat runtime) => F(runtime);", "type"),
        ("static-parameter-ignored-runtime-input", "Nat Ignore(Nat value) => 0; Nat F(const Nat value) => value; "
         "Nat Wrong(Nat runtime) => F(Ignore(runtime));", "type"),
        ("static-parameter-higher-order-runtime-input", "alias F = Fn(const Nat index) -> Nat; "
         "definition Nat Wrong(F function, Nat runtime) => function(runtime);", "type"),
        ("static-callable-requirement-erasure", "alias F = Fn(const Nat index) -> Nat; "
         "definition Fn(Nat index) -> Nat Wrong(F function) => function;", "type"),
        ("runtime-ghost-result", "bool Wrong<ghost bool hidden>() => hidden;", "type"),
        ("runtime-ghost-through-definition", "definition bool Reveal<ghost bool hidden>() => hidden; "
         "bool Wrong<ghost bool x>() => Reveal<x>();", "type"),
        ("spec-constructor-through-definition", "definition Span<byte> Model(usize addr) => "
         "Span.AllocZeroed(addr, 1usize); Span<byte> Wrong(usize addr) => Model(addr);", "type"),
        ("quantified-call-precondition", "Nat Guard(Nat x) requires (exists (Nat k) => k + 1 == 0) => x; "
         "Nat Wrong() => Guard(7);", "type"),
        ("untracked-public-callback-forwarding", "definition Nat Apply(Fn(Nat n) -> Nat f, Nat x) => f(x); "
         "public Nat Caller(Fn(Nat n) -> Nat renamed, Nat x) ~> none => Apply(renamed, x);", "type"),
        ("untracked-named-callback", "definition Nat Apply(Fn(Nat n) -> Nat f, Nat x) => f(x); "
         "public Nat Open(Nat x) => x; Nat Caller() => Apply(Open, 0);", "unsupported"),
        ("returned-callback-invocation", "definition Fn(Nat n) -> Nat Identity(Fn(Nat n) -> Nat f) => f; "
         "Nat Caller(Fn(Nat n) -> Nat cb) => Identity(cb)(3);", "unsupported"),
        ("untracked-public-const-function", "public const Nat Square(Nat x) => x * x; "
         "Nat Caller(Nat x) => Square(x);", "unsupported"),
        ("callback-precondition-erasure", "u8 Inc(u8 x) requires x < 255u8 => x + 1u8; "
         "u8 Apply(Fn(u8 x) -> u8 f, u8 x) ~> calls(f) => f(x); u8 Wrong() => Apply(Inc, 255u8);", "type"),
        ("recursive-call-precondition", "definition u8 Go(Nat n, u8 x) requires x < 255u8 decreases n => "
         "match (n) { 0 => x + 1u8, Succ(k) => Go(k, 255u8) };", "type"),
        ("wrong-call-domain", "definition Nat Identity(Nat x) => x; "
         "definition Nat Wrong() => Identity(true);", "type"),
        ("unequal-vector-index", "definition Vec<Nat,0> Wrong() => VCons(1, VNil<Nat>());", "type"),
        ("out-of-bounds-index", "definition Nat Wrong() => At(VNil<Nat>(), FZero<0>());", "type"),
        ("false-equality-proof", "lemma Wrong() ensures 1 == 2 proof { assert 1 == 2; }", "type"),
        ("false-by-expression", "lemma Same(Nat n) ensures n == n proof { assert n == n; } "
         "lemma Wrong() ensures 1 == 2 proof { assert 1 == 2 by Same(1); }", "type"),
        ("non-proof-by-expression", "lemma Wrong() ensures 1 == 1 proof { assert 1 == 1 by 1; }", "type"),
        ("unrelated-by-block", "lemma Wrong(Nat n) ensures n == n proof { assert n == n by { assert 1 == 1; } }", "type"),
        ("obsolete-refl-combinator", "lemma Wrong() ensures 1 == 1 proof { return Refl(1); }", "name"),
        ("non-proposition", "lemma Wrong() ensures 3 proof { return 3; }", "type"),
        ("unwitnessed-existential-binder", "lemma Wrong() ensures exists (Nat value) => value == value "
         "proof { assert value == value; }", "name"),
        ("existential-invalid-witness", "lemma Wrong() ensures exists (Nat value) => value == 1 "
         "proof { assert exists (Nat value) => value == 1 by 0; }", "type"),
        ("existential-wrong-remainder", "lemma Wrong() ensures exists (Nat q, Nat r) when r < 5 => 17 == 5 * q + r "
         "proof by witness((2, 7));", "type"),
        ("unproved-existential", "lemma Wrong(Nat n) ensures n == 0 proof { "
         "let (k, _) = (exists (Nat x) when x == 0 => n == x); assert n == 0; }", "type"),
        ("universal-outside-guard", "lemma Wrong(Fn(Nat) -> Nat f, Nat n) "
         "requires forall (Nat i) when i < n => f(i) == 0 ensures f(n) == 0 proof { assert f(n) == 0; }", "type"),
        ("induction-equal-measure", "lemma Wrong(Nat n) decreases n + 1 ensures n == 0 "
         "proof { assert n == 0 by Wrong(n); }", "type"),
        ("different-residue", "lemma Wrong(Nat x) ensures (x + 1) % 2 == x % 2 "
         "proof { assert (x + 1) % 2 == x % 2; }", "type"),
        ("recursion-non-decreasing", "definition Nat Bad(Nat n) => Bad(n);", "type"),
        ("recursion-wrong-decreases-parameter",
         "definition Nat Bad(Nat a, Nat b) decreases a => match (b) { 0 => 0, Succ(k) => Bad(a, k) };", "type"),
        ("recursion-non-nat-decreases", "definition Nat Bad(bool flag) decreases flag => 0;", "type"),
        ("recursion-unknown-decreases", "definition Nat Bad(Nat n) decreases missing => 0;", "name"),
        ("recursion-unapplied-self",
         "definition Nat Use(Fn(Nat) -> Nat f) => f(0); "
         "definition Nat Bad(Nat n) => match (n) { 0 => 0, Succ(k) => Use(Bad) };", "type"),
        ("dependent-record-partial-index-update",
         "public record Bounded(Nat Limit, Fin<Limit> Index); "
         "definition Bounded Wrong(Bounded b) => b with { Limit = 5 };", "type"),
        ("propagate-non-union-operand",
         "public union Option<T> { None; Some(T Value); } "
         "Option<Nat> Wrong(Nat n) { return Some(n?); }", "type"),
        ("propagate-incompatible-return",
         "public union Option<T> { None; Some(T Value); } "
         "Nat Wrong(Option<Nat> x) { return x?; }", "type"),
        ("universe-self-typing", "definition Type Wrong() => type Type;", "type"),
        ("unresolved-inference", "definition _ Unknown() => VNil();", "inference"),
        ("unfinished-proof", "lemma Missing() ensures 1 == 1;", "unsupported"),
        ("proof-hole", "definition Nat Hole() => ?proof;", "inference"),
        ("unsupported-contract", "definition Nat Contract() requires true => 0;", "unsupported"),
        ("unbound-value", "definition Nat Wrong() => missing;", "name"),
        ("pattern-conjunction-else-scope", "definition Nat Wrong(Nat a) => "
         "if (a is Succ(n) && n > 0) n else n;", "name"),
        ("pattern-conjunction-next-scope", "Nat Wrong(Nat a) { "
         "if (a is Succ(n) && n > 0) { return n; } return n; }", "name"),
        ("pattern-disjunction-no-binding", "definition bool Wrong(Nat a) => "
         "a is Succ(n) || n > 0;", "name"),
        ("unknown-call-label", "definition Nat Id(Nat value) => value; "
         "definition Nat Wrong() => Id(missing: 1);", "name"),
        ("out-of-order-call-label", "definition Nat Pick(Nat first,Nat second) => first; "
         "definition Nat Wrong() => Pick(second: 1,first: 2);", "name"),
        ("duplicate-call-label", "definition Nat Pick(Nat first,Nat second) => first; "
         "definition Nat Wrong() => Pick(first: 1,first: 2);", "name"),
        ("positional-after-label", "definition Nat Pick(Nat first,Nat second) => first; "
         "definition Nat Wrong() => Pick(first: 1,2);", "name"),
        ("unnamed-callable-label", "definition Nat Use(Fn(Nat) -> Nat function) => function(value: 1);", "name"),
        ("unnamed-builtin-label", "definition Nat Wrong() => Succ(value: 1);", "name"),
        ("implementation-name-not-interface", "definition Fn(Nat published) -> Nat Build() => implementation => implementation; "
         "definition Nat Wrong() => Build()(implementation: 1);", "name"),
        ("labeled-dependent-index-mismatch", "definition Vec<Nat,n> Keep(Nat n,Vec<Nat,n> values) => values; "
         "definition Vec<Nat,0> Wrong() => Keep(n: 1,values: VNil<Nat>());", "type"),
        ("labeled-false-equality", "definition Nat Id(Nat value) => value; "
         "lemma Wrong() ensures Id(value: 1) == 2 proof { assert Id(value: 1) == 2; }", "type"),
        ("unsupported-use-grade", "definition Nat Graded(Nat value @ 1) => value;", "unsupported"),
        ("unsupported-source-loan", "definition Nat Loan(tracked Nat value) => value;", "unsupported"),
        ("constant-runtime-input", "Nat Wrong(Nat runtime) { const Nat value = runtime; return value; }", "type"),
        ("constant-ordinary-let-input", "Nat Wrong() { let runtime = 3; const Nat value = runtime; return value; }", "type"),
        ("constant-ignored-runtime-input", "definition Nat Ignore(Nat unused) => 0; "
         "Nat Wrong(Nat runtime) { const Nat value = Ignore(runtime); return value; }", "type"),
        ("constant-dead-runtime-input", "Nat Wrong(Nat runtime) { "
         "const Nat value = (() => { if(false) { return runtime; } else { return 0; } })(); return value; }", "type"),
        ("constant-ghost-input", "Nat Wrong<ghost Nat index>() { const Nat value = index; return value; }", "type"),
        ("constant-wrong-type", "const Nat Wrong = true;", "type"),
        ("constant-forward-input", "const Nat First = Later; const Nat Later = 3;", "name"),
        ("constant-cyclic-input", "const Nat First = First;", "name"),
        ("constant-noncallable", "const Nat Value = 3; definition Nat Wrong() => Value();", "type"),
        ("constant-false-proof", "const Nat Value = 1; lemma Wrong() ensures Value == 2 proof { assert Value == 2; }", "type"),
        ("omitted-explicit-unit", "definition Nat Id(Unit token) => 1; definition Nat Wrong() => Id();", "type"),
        ("explicit-nullary-unit", "definition Nat Empty() => 1; definition Nat Wrong() => Empty(());", "type"),
        ("empty-lambda-explicit-interface", "definition Fn(Unit token) -> Nat Wrong() => () => 1;", "type"),
        ("explicit-lambda-empty-interface", "definition Fn() -> Nat Wrong() => (Unit token) => 1;", "type"),
        ("nullary-value-explicit-interface", "definition Nat Empty() => 1; "
         "definition Nat Use(Fn(Unit) -> Nat function) => 0; definition Nat Wrong() => Use(Empty);", "type"),
        ("explicit-value-nullary-interface", "definition Nat Explicit(Unit token) => 1; "
         "definition Nat Use(Fn() -> Nat function) => 0; definition Nat Wrong() => Use(Explicit);", "type"),
        ("omitted-unnamed-explicit-unit", "definition Nat Wrong(Fn(Unit) -> Nat function) => function();", "type"),
        ("non-exhaustive-nat-match", "definition Nat Wrong(Nat value) => match (value) { 0 => 0 };", "type"),
        ("non-exhaustive-bool-match", "definition Nat Wrong(bool flag) => match (flag) { true => 1 };", "type"),
        ("duplicate-pattern-binder", "definition Nat Wrong((Nat, Nat) pair) => let (x, x) = pair in x;", "name"),
        ("refutable-local-pattern", "definition Nat Wrong(Nat value) => let Succ(previous) = value in previous;", "type"),
        ("constant-product-growth", f"const Nat Wrong = {10 ** 200} * {10 ** 200};", "limit"),
        ("standalone-interpolated-template", 'definition Vec<Nat, 4> Wrong(Nat id) => $"x={id}";', "type"),
        ("format-write-extra-argument",
         'definition TextBuilder<16> Wrong(TextBuilder<16> b, Nat id) => b.Write(b, $"x={id:x4}");', "type"),
        ("format-write-non-interpolated",
         'definition TextBuilder<16> Wrong(TextBuilder<16> b) => b.Write("""plain""");', "type"),
        ("format-write-unformattable-hole",
         'definition TextBuilder<16> Wrong(TextBuilder<16> b, Unit u) => b.Write($"u={u}");', "type"),
        ("format-write-target-alias-read",
         'definition TextBuilder<16> Wrong(TextBuilder<16> b) => b.Write($"n={b.Written:x4}");', "type"),
        ("format-write-capacity-mismatch",
         'definition TextBuilder<32> Wrong(TextBuilder<16> b) => b.Write($"ok");', "type"),
        ("if-expression-non-bool-condition",
         "definition Nat Wrong(Nat n) => if (n) 1 else 0;", "type"),
        ("if-expression-branch-mismatch",
         "definition Nat Wrong(bool flag) => if (flag) 1 else false;", "type"),
        ("labeled-pattern-unknown-label",
         "public record Pair(Nat Left, Nat Right); "
         "definition Nat Wrong(Pair p) => match (p) { Pair(Missing: x, Right: y) => x };", "name"),
        ("labeled-pattern-out-of-order",
         "public record Pair(Nat Left, Nat Right); "
         "definition Nat Wrong(Pair p) => match (p) { Pair(Right: y, Left: x) => x };", "name"),
        ("labeled-pattern-positional-after-label",
         "public record Pair(Nat Left, Nat Right); "
         "definition Nat Wrong(Pair p) => match (p) { Pair(Left: x, y) => x };", "name"),
        ("labeled-pattern-unnamed-constructor",
         "definition Nat Wrong(Nat n) => match (n) { 0 => 0, Succ(value: k) => k };", "name"),
        ("with-update-non-record",
         "definition Nat Wrong(Nat n) => n with { Value = 1 };", "type"),
        ("with-update-unknown-field",
         "public record Counter(Nat Value); "
         "definition Counter Wrong(Counter c) => c with { Missing = 1 };", "name"),
        ("with-update-out-of-order-fields",
         "public record Pair(Nat Left, Nat Right); "
         "definition Pair Wrong(Pair p) => p with { Right = 1, Left = 2 };", "name"),
        ("with-update-duplicate-field",
         "public record Pair(Nat Left, Nat Right); "
         "definition Pair Wrong(Pair p) => p with { Left = 1, Left = 2 };", "name"),
        ("with-update-field-type-mismatch",
         "public record Counter(Nat Value); "
         "definition Counter Wrong(Counter c) => c with { Value = true };", "type"),
        ("let-else-non-exiting-else",
         "Nat Wrong(Nat n) { let Succ(k) = n else { let unused = 0; } return k; }", "type"),
        ("let-else-else-type-mismatch",
         "Nat Wrong(Nat n) { let Succ(k) = n else { return true; } return k; }", "type"),
        ("let-else-missing-continuation",
         "Nat Wrong(Nat n) { let Succ(k) = n else { return 0; } }", "type"),
        ("property-unknown-member",
         "public record Counter(Nat Value); "
         "definition Nat Wrong(Counter c) => c.Missing;", "name"),
        ("record-duplicate-member",
         "public record Counter(Nat Value) { public Nat Value => 0; }", "name"),
        ("union-non-exhaustive-match",
         "public union Option<T> { None; Some(T Value); } "
         "definition Nat Wrong(Option<Nat> x) => match (x) { None => 0 };", "type"),
        ("union-nullary-constructor-call",
         "public union Option<T> { None; Some(T Value); } "
         "definition Option<Nat> Wrong() => None<Nat>();", "type"),
        ("pattern-uppercase-unknown-constructor",
         "definition Nat Wrong(Nat x) => match (x) { UnknownUpper => 0 };", "name"),
        ("union-refutable-local-let",
         "public union Option<T> { None; Some(T Value); } "
         "definition Nat Wrong(Option<Nat> x) => let Some(v) = x in v;", "type"),
        ("union-duplicate-constructor",
         "public union Bad { Case; Case(Nat Value); }", "name"),
        ("union-pattern-unknown-label",
         "public union Option<T> { None; Some(T Value); } "
         "definition Nat Wrong(Option<Nat> x) => match (x) { None => 0, Some(Missing: v) => v };", "name"),
        ("format-write-target-alias-in-binary-hole",
         'definition TextBuilder<16> Wrong(TextBuilder<16> b) => b.Write($"n={b.Written + 1:x4}");', "type"),
        ("integer-literal-overflow", "public const u8 Wrong = 300u8;", "type"),
        ("integer-unchecked-add-overflow", "public definition u8 Wrong(u8 x) => x + 1u8;", "type"),
        ("integer-narrowing-from", "public definition u8 Wrong(u32 x) => u8.From(x);", "type"),
        ("char-non-exhaustive-match", "public definition Nat Wrong(char c) => match (c) { 'a' => 1 };", "type"),
        ("immutable-let-assignment", "public Nat Wrong() { let x = 1; x = 2; return x; }", "type"),
        ("while-missing-decreases",
         "public usize Wrong() { var i = 0usize; while (i < 2usize) { i += 1usize; } return i; }", "type"),
        ("record-invariant-violation",
         "public record Ordered(u32 Low, u32 High) invariant Valid: Low <= High; "
         "public definition Ordered Wrong() => Ordered(10u32, 2u32);", "type"),
        ("proof-bad-step",
         "public lemma Wrong(Nat a, Nat b, Nat c) requires a == b requires b == c ensures a == c "
         "proof { assert a == c by { assert c == b; } }", "type"),
        ("out-uninitialized-return", "public Unit Wrong(out Nat dst) { return; }", "type"),
        ("out-read-before-init", "public Nat Wrong(out Nat dst) { return dst; }", "type"),
        ("out-old-forbidden",
         "public Unit Wrong(out Nat dst) ensures dst == old(dst) { dst = 1; return; }", "type"),
        ("out-missing-call-modifier",
         "public Unit Init(out Nat dst) { dst = 1; return; } "
         "public Unit Wrong() { var x = 0; Init(x); return; }", "type"),
        *(("out-scope-" + label, "public Unit Init(out Nat x) { x = 7; } "
           f"public Nat Wrong(bool flag) {{ {branch} return value; }}", "name")
          for label, branch in (
              ("nested-block", "{ Init(out var value); }"),
              ("constant-branch", "if (true) { Init(out var value); }"),
              ("then-continuation", "if (flag) { Init(out var value); } else { return 5; }"),
              ("else-continuation", "if (flag) { return 5; } else { Init(out var value); }"),
              ("match-continuation", "match (flag) { true => { Init(out var value); }, false => return 5;, }"),
          )),
        ("interface-blanket-impl",
         "public interface IIdentity { This Id(This x); } "
         "public impl<T> T : IIdentity { public definition T Id(T x) => x; }", "type"),
        ("interface-overlapping-impl",
         "public interface IIdentity { This Id(This x); } "
         "public impl Nat : IIdentity { public definition Nat Id(Nat x) => x; } "
         "public impl Nat : IIdentity { public definition Nat Id(Nat x) => x; }", "type"),
        ("interface-missing-law",
         "public interface ILawful { This Act(This x); lemma SelfEq(This x) ensures This.Act(x) == This.Act(x); } "
         "public impl Nat : ILawful { public definition Nat Act(Nat x) => x; }", "type"),
        ("interface-ambiguous-implementing-type-method",
         "public interface IFirst { This Step(This x); } public interface ISecond { This Step(This x); } "
         "public impl Nat : IFirst { public definition Nat Step(Nat x) => x + 1; } "
         "public impl Nat : ISecond { public definition Nat Step(Nat x) => x + 2; } "
         "public definition Nat Wrong(Nat x) => Nat.Step(x);", "type"),
        ("interface-ambiguous-receiver-method-reordered",
         "public interface ISecond { This Step(This x); } public interface IFirst { This Step(This x); } "
         "public impl Nat : ISecond { public definition Nat Step(Nat x) => x + 2; } "
         "public impl Nat : IFirst { public definition Nat Step(Nat x) => x + 1; } "
         "public definition Nat Wrong(Nat x) => x.Step();", "type"),
        ("interface-bare-method-refused",
         "public interface IFirst { This Step(This x); } "
         "public impl Nat : IFirst { public definition Nat Step(Nat x) => x + 1; } "
         "public definition Nat Wrong(Nat x) => Step(x);", "name"),
        ("interface-qualified-method-refused",
         "public interface IFirst { This Step(This x); } "
         "public impl Nat : IFirst { public definition Nat Step(Nat x) => x + 1; } "
         "public definition Nat Wrong(Nat x) => IFirst<Nat>.Step(x);", "name"),
        ("generic-interface-receiver-without-constraint",
         "public interface IFirst { This Step(This x); } "
         "public impl Nat : IFirst { public definition Nat Step(Nat x) => x + 1; } "
         "public definition T Wrong<T>(T x) => T.Step(x);", "type"),
        ("interface-unsatisfied-constraint",
         "public interface ISteppable { This Step(This x); } "
         "public definition T UseStep<T>(T x) where T : ISteppable => T.Step(x); "
         "public definition bool Wrong() => UseStep(true);", "type"),
        ("interface-constraint-on-wrong-parameter",
         "public interface ISteppable { This Step(This x); } "
         "public definition T Wrong<T, U>(T x) where T : ISteppable<U> => x;", "type"),
        ("interface-copy-of-an-unconstrained-receiver",
         "public interface ISteppable { This Step(This x); } "
         "public T Wrong<T>(T x) where T : ISteppable => x.Step();", "type"),
        ("interface-call-missing-precondition",
         "public interface IBounded { Nat Count(This x, Nat count) requires count <= 5; } "
         "public definition Nat Wrong<T>(T x, Nat n) where T : IBounded => T.Count(x, n);", "type"),
        ("interface-impl-violates-postcondition",
         "public interface IBounded { Nat Count(This x, Nat count) ensures result == count; } "
         "public impl Nat : IBounded { public definition Nat Count(Nat x, Nat count) => count + 1; }", "type"),
        ("borrow-mutate-owner-while-shared-live",
         "public u32 Wrong() { var x = 5u32; let r = in x; x = 6u32; return r; }", "type"),
        ("borrow-read-owner-while-exclusive-live",
         "public u32 Wrong() { var x = 5u32; let r = ref x; let y = x; r = 6u32; return y; }", "type"),
        ("borrow-competing-exclusive-loans",
         "public u32 Wrong() { var x = 5u32; let r1 = ref x; let r2 = ref x; r1 = 6u32; return r2; }", "type"),
        ("borrow-conflicting-same-field-write",
         "public record Pair(u32 Low, u32 High); "
         "public u32 Wrong() { var p = Pair(1u32, 2u32); let low = in p.Low; p.Low = 9u32; return low; }", "type"),
        ("borrow-ref-from-immutable-let",
         "public u32 Wrong() { let x = 5u32; let r = ref x; return r; }", "type"),
        ("borrow-ref-from-shared-in",
         "public u32 Wrong() { var x = 5u32; let s = in x; let r = ref s; return r; }", "type"),
        ("borrow-write-through-shared",
         "public u32 Wrong() { var x = 5u32; let r = in x; r = 6u32; return x; }", "type"),
        ("borrow-local-loan-escape",
         "public in u32 Wrong() { var x = 5u32; let r = in x; return r; }", "type"),
        ("borrow-exclusive-loan-escape",
         "public ref u32 Wrong(ref u32 x) { let r = ref x; return r; }", "type"),
        ("mutation-invalidates-prewrite-fact",
         "public u32 Wrong() { var x = 5u32; assert x == 5u32; x = 6u32; assert x == 5u32; return x; }", "type"),
        ("mutation-invalidates-shortened-span-length",
         "public byte Wrong() { var s = Span.AllocZeroed(4usize); s = s.Slice(0usize, 1usize); return s[2usize]; }", "type"),
        ("owned-missing-call-move",
         "public u32 Consume(owned u32 x) => x; public u32 Wrong() { let a = 5u32; return Consume(a); }", "type"),
        ("move-use-after-owner-move",
         "public u32 Wrong() { let a = 5u32; let b = move a; return a + b; }", "type"),
        ("move-while-shared-loan-live",
         "public u32 Wrong() { var a = 5u32; let r = in a; let b = move a; return r + b; }", "type"),
        ("move-projected-field-unsupported",
         "public record Pair(u32 A, u32 B); public u32 Wrong(Pair p) { return move p.A; }", "type"),
        ("move-through-loan-unsupported",
         "public u32 Wrong() { var a = 5u32; let r = in a; return move r; }", "type"),
        ("move-borrowed-in-parameter",
         "public u32 Wrong(in u32 x) { return move x; }", "type"),
        ("effects-missing-read",
         "public u32 Wrong(in u32 x) ~> none { return x; }", "type"),
        ("effects-missing-write",
         "public Unit Wrong(ref u32 x) ~> none { x = 1u32; return; }", "type"),
        ("effects-missing-call",
         "public u32 Helper(u32 x) { return x; } public u32 Wrong(u32 x) ~> none { return Helper(x); }", "type"),
        ("propagation-earlier-sibling-effect-order",
         "public union Option<T> { None; Some(T Value); } "
         "public bool Tick(ref Nat count) { count = count + 1; return true; } "
         "public definition Option<bool> Combine(bool first, bool second) => Some(second); "
         "public Option<bool> Wrong() { var count = 0; "
         "return Combine(Tick(ref count), count == 1 && None<bool>?); }", "unsupported"),
    )
    pure = Fixture("pure-expression-operators", b"""module PureExpressions;
public Nat Difference(Nat left, Nat right) {
    if (right <= left) { return left - right; } else { return 0; }
}
public bool Negate(bool value) => !value;
public bool Both(bool left, bool right) => left && right;
public bool Either(bool left, bool right) => left || right;
public bool DifferentNat(Nat left, Nat right) => left != right;
public bool DifferentBool(bool left, bool right) => left != right;
public bool Less(Nat left, Nat right) => left < right;
public bool Greater(Nat left, Nat right) => left > right;
public bool AtLeast(Nat left, Nat right) => left >= right;
public bool Repeated(bool value) => !!value;
public Nat Mixed() => 2 + 3 * 4 - 5;
public Nat LeftAssociative() => 10 - 3 - 2;
public bool Precedence() => !false || false && false;
public const Nat Saturated = Nat.SaturatingSub(2, 5);
public const bool Static = !false && 2 < 3 || false;
""", pure=True, observations=(
        ("f_Difference 2 5", "0"), ("f_Difference 8 3", "5"),
        ("f_Negate true", "false"), ("f_Negate false", "true"),
        ("f_Both true false", "false"), ("f_Both true true", "true"),
        ("f_Either false true", "true"), ("f_Either false false", "false"),
        ("f_DifferentNat 2 3", "true"), ("f_DifferentNat 3 3", "false"),
        ("f_DifferentBool true false", "true"), ("f_DifferentBool false false", "false"),
        ("f_Less 2 3", "true"), ("f_Less 3 3", "false"),
        ("f_Greater 3 2", "true"), ("f_Greater 2 3", "false"),
        ("f_AtLeast 3 3", "true"), ("f_AtLeast 2 3", "false"),
        ("f_Repeated true", "true"), ("f_Mixed", "9"),
        ("f_LeftAssociative", "5"), ("f_Precedence", "true"),
        ("c_Saturated", "0"), ("c_Static", "true")))
    division = Fixture("pure-division-remainder", b"""module PureDivision;
public Nat Quotient(Nat dividend, Nat divisor) {
    if (divisor != 0) { return dividend / divisor; } else { return 99; }
}
public Nat Remainder(Nat dividend, Nat divisor) {
    if (divisor == 0) { return 99; } else { return dividend % divisor; }
}
public Nat Mixed() => 2 + 19 % 6 * 3;
public Nat LeftAssociative() => 30 / 4 % 3;
public Nat Grouped() => 20 / (3 * 2);
public Nat DivThenMul() => 20 / 3 * 2;
public Nat ModThenMul() => 20 % 6 * 2;
public Nat StaticDivisor(const Nat divisor, Nat value) {
    const Nat offset = 17 % (divisor + 1);
    return value / (divisor + 1) + offset;
}
public Nat Specialized(Nat value) => StaticDivisor(divisor: 4, value: value);
public const Nat StaticQuotient = 17 / 5;
public const Nat StaticRemainder = 17 % 5;
""", pure=True, observations=(
        ("f_Quotient 17 5", "3"), ("f_Remainder 17 5", "2"),
        ("f_Quotient 5 8", "0"), ("f_Remainder 5 8", "5"),
        ("f_Quotient 5 5", "1"), ("f_Remainder 5 5", "0"),
        ("f_Quotient 17 0", "99"), ("f_Remainder 17 0", "99"),
        ("f_Quotient 0 0", "99"), ("f_Remainder 0 0", "99"),
        ("f_Quotient 0 5", "0"), ("f_Remainder 0 5", "0"),
        ("f_Quotient 17 1", "17"), ("f_Remainder 17 1", "0"),
        ("f_Mixed", "5"), ("f_LeftAssociative", "1"),
        ("f_Grouped", "3"), ("f_DivThenMul", "12"), ("f_ModThenMul", "4"),
        ("f_Specialized 23", "6"), ("f_StaticDivisor 0 23", "23"),
        ("c_StaticQuotient", "3"), ("c_StaticRemainder", "2")))
    pure_negatives = (
        ("pure-negation-type", "public bool Wrong() => !1;", "type"),
        ("pure-logical-type", "public bool Wrong() => false || 2;", "type"),
        ("pure-ordering-type", "public bool Wrong() => true < false;", "type"),
        ("pure-inequality-type", "public bool Wrong() => 1 != false;", "type"),
        ("pure-subtraction-type", "public Nat Wrong() => true - 1;", "type"),
        ("pure-division-type", "public Nat Wrong() => true / 2;", "type"),
        ("pure-remainder-type", "public Nat Wrong() => 2 % false;", "type"),
        ("pure-subtraction-underflow", "public const Nat Wrong = 2 - 5;", "type"),
        ("pure-zero-divisor", "public const Nat Wrong = 17 / 0;", "type"),
        ("pure-zero-remainder-divisor", "public const Nat Wrong = 17 % 0;", "type"),
        ("pure-division-static-dependency", "public Nat Wrong(Nat runtime) { "
         "const Nat Value = runtime / 1; return Value; }", "unsupported"),
        ("pure-skipped-name", "public bool Wrong() => false && missing;", "name"),
        ("pure-skipped-runtime-dependency", "public bool Wrong(bool runtime) { "
         "const bool Value = false && runtime; return Value; }", "unsupported"),
    )
    natural_arithmetic = Fixture("checked-natural-arithmetic", b"""module NatReplay;
public Nat Difference(Nat left, Nat right) requires right <= left => left - right;
public Nat Exact() => Difference(9, 2) + (-)(3, 1);
public Nat Quotient(Nat count, Nat divisor) {
    if (divisor == 0) { return 99; }
    return count / divisor;
}
public Nat Remainder(Nat count, Nat divisor) requires divisor > 0 => count % divisor;
public Nat LeftOver() => Remainder(17, 5);
public bool AtCapacity(Nat count, Nat capacity) => count > capacity || capacity - count == 0;
public const Nat Saturated = Nat.SaturatingSub(2, 5);
""", observations=(
        ("holdfast_d1_Exact tt", "9"), ("holdfast_d2_Quotient 17 5", "3"),
        ("holdfast_d2_Quotient 17 0", "99"), ("holdfast_d4_LeftOver tt", "2"),
        ("holdfast_d5_AtCapacity 5 2", "true"), ("holdfast_d5_AtCapacity 2 5", "false"),
        ("holdfast_d6_Saturated", "0"),
    ))
    natural_negatives = (
        ("unguarded-natural-subtraction", "Nat Wrong(Nat left, Nat right) => left - right;",
         "Nat subtraction requires proof"),
        ("unguarded-natural-division", "Nat Wrong(Nat dividend, Nat divisor) => dividend / divisor;",
         "Nat division requires proof of a nonzero divisor"),
        ("unguarded-natural-remainder", "Nat Wrong(Nat dividend, Nat divisor) => dividend % divisor;",
         "Nat remainder requires proof of a nonzero divisor"),
        ("constant-natural-subtraction-underflow", "const Nat Wrong = 2 - 5;", "Nat subtraction requires proof"),
        ("constant-natural-zero-divisor", "const Nat Wrong = 17 / 0;", "Nat division requires proof of a nonzero divisor"),
        ("constant-natural-zero-remainder-divisor", "const Nat Wrong = 17 % 0;",
         "Nat remainder requires proof of a nonzero divisor"),
        ("natural-subtraction-call-precondition",
         "Nat Difference(Nat left, Nat right) requires right <= left => left - right; Nat Wrong() => Difference(2, 5);",
         "call precondition"),
        *((f"unconstrained-natural-{operation}-value", f"definition Fn(Nat,Nat) -> Nat Wrong() => ({symbol});",
           "callback precondition")
          for operation, symbol in (("subtraction", "-"), ("division", "/"), ("remainder", "%"))),
        *((f"unsafe-natural-{operation}-operator-call", f"Nat Wrong(Nat a, Nat b) => ({symbol})(a, b);",
           "call precondition")
          for operation, symbol in (("subtraction", "-"), ("division", "/"), ("remainder", "%"))),
    )
    dependent_playground = Fixture("dependent-playground-observations", b'''module DependentPlaygroundReplay;
public definition T Identity<T>(T value) => value;
public definition U Apply<T,U>(Fn(T value) -> U function,T value) => function(value);
public definition Nat HigherOrder() => Apply(function: value => value + 1, value: 41);
public definition Vec<Nat,3> Samples() => VCons(10, VCons(20, VCons(30, VNil<Nat>())));
public definition Nat Second() => At(Samples(), FSucc(FZero<1>()));
public definition bool SelectedValue() => Second() == 20;
public definition Vec<T,n> Copy<T,ghost Nat n>(Vec<T,n> values) => values;
public definition Fn(Nat n,Vec<Nat,n> values) -> Vec<Nat,n> Preserve() =>
    (Nat n,Vec<Nat,n> values) => values;
public definition Vec<Nat,1> Original() => VCons(42, VNil<Nat>());
public definition Nat PreservedValue() =>
    At(Preserve()(n: 1, values: Copy(Original())), FZero<0>());
public definition Vec<Nat,10> HeaderTag() => """[demo-hdr]""";
public TextBuilder<36> FormatPacket(Nat id, bool ok) {
    let TextBuilder<36> builder = TextBuilder.Empty();
    let TextBuilder<36> withHeader = builder.Write($"hdr={HeaderTag()} ");
    return withHeader.Write($"id=0x{id:x4} ok={ok}");
}
public definition Nat PacketWritten() => FormatPacket(42, true).Written;
public definition bool PacketFits() => FormatPacket(42, true).Fits;
public record Counter(Nat Value, Nat Limit) {
    public bool AtLimit => this.Value >= this.Limit;
    public Nat Remaining => Nat.SaturatingSub(this.Limit, this.Value);
}
public Nat DefaultStep => 1;
public definition Counter Advance(Counter counter, Nat step) =>
    if (counter.AtLimit) counter
    else counter with { Value = counter.Value + step };
public Nat StepIfPositive(Nat value, Counter counter) {
    let Succ(previous) = value else {
        return counter.Value;
    }
    let Counter(Value: base, Limit: limit) = counter;
    return if (previous is Succ(inner)) base + inner + limit else base + limit;
}
public definition Nat AdvancedRemaining() =>
    Advance(Counter(Value: 2, Limit: 5), DefaultStep).Remaining;
public definition Nat GuardedStep() =>
    StepIfPositive(2, Counter(Value: 10, Limit: 5));
''', observations=(
        ("holdfast_d2_HigherOrder Corelib.Init.Datatypes.tt", "42"),
        ("holdfast_d4_Second Corelib.Init.Datatypes.tt", "20"),
        ("holdfast_d5_SelectedValue Corelib.Init.Datatypes.tt", "true"),
        ("holdfast_d9_PreservedValue Corelib.Init.Datatypes.tt", "42"),
        ("holdfast_d12_PacketWritten Corelib.Init.Datatypes.tt", "32"),
        ("holdfast_d13_PacketFits Corelib.Init.Datatypes.tt", "true"),
        ("holdfast_d23_AdvancedRemaining Corelib.Init.Datatypes.tt", "2"),
        ("holdfast_d24_GuardedStep Corelib.Init.Datatypes.tt", "15")))
    widths = Fixture("symbolic-format-width", b"""module FormatWidth;
definition TextBuilder<2> Hex(Nat value) =>
    TextBuilder<2>.Empty().Write($"{value:x2}");
definition TextBuilder<2> Word(u32 value) =>
    TextBuilder<2>.Empty().Write($"{value:x2}");
definition bool Fits255() => Hex(255).Fits;
definition bool Fits256() => Hex(256).Fits;
definition Nat WordLength() => Word(0xffffffffu32).Written;
""", observations=(("holdfast_d2_Fits255 tt", "true"), ("holdfast_d3_Fits256 tt", "false"),
                   ("holdfast_d4_WordLength tt", "0")))
    capacity = Fixture("specialized-slot-capacity", b"""module SlotCapacity;
definition usize CapacityOf<ghost Nat n>(Slots<byte,n> s) => s.Capacity;
definition usize Closed(Slots<byte,4> s) => s.Capacity;
definition bool Agrees() => let s = Slots.AllocVacant<byte,4>() in CapacityOf(s) == Closed(s);
""", observations=(("holdfast_d2_Agrees tt", "true"),))
    slots = Fixture("vacant-slot-representation", b"""module Storage;
definition Slots<u32, 4> Pair() =>
    let s = Slots.AllocVacant<u32, 4>(0usize) in
    let first = Slots.Write(s, 0usize, 11u32) in
    Slots.Write(first, 1usize, 22u32);
definition bool Contents() => Pair().Model.At(0) == 11u32 && Pair().Model.At(1) == 22u32;
definition bool Occupancy() => Pair().LivePrefix(2usize) && !Pair().VacantRange(0usize, 2usize);
definition bool Overlap() => Slots.Disjoint(Pair(), Slots.AllocVacant<u32, 4>(1usize));
definition bool MatchEmpty() => Slots.RepEqual(Slots.AllocVacant<u32,4>(8usize), Pair(), 2usize);
definition Nat PrefixLength() => PrefixModel(Pair(), 1usize).Count;
Slots<u32,4> Replace(Slots<u32,4> input)
    requires input.CanWrite && input.LivePrefix(2usize)
{
    var s = input;
    s[0usize] = 33u32;
    return s;
}
definition bool Replaced() => Replace(Pair()).Model.At(0) == 33u32 && Replace(Pair()).Model.At(1) == 22u32;
""", observations=(("holdfast_d1_Contents tt", "true"), ("holdfast_d2_Occupancy tt", "true"),
                   ("holdfast_d3_Overlap tt", "false"), ("holdfast_d4_MatchEmpty tt", "false"),
                   ("holdfast_d5_PrefixLength tt", "1"), ("holdfast_d7_Replaced tt", "true")))
    span_model = Fixture("span-sequence-projection", b"""module SpanModel;
definition Nat Size(Span<byte> s) requires s.CanRead => s.Model.Count;
definition bool HasMark(Span<byte> s) requires s.CanRead => s.Model.Any(b => b == 42u8);
definition Span<byte> Marked() => Span.AllocZeroed(3usize).Write(1usize, 42u8);
definition Nat Nonempty() => Size(Marked());
definition bool InSlice() => HasMark(Marked().Slice(1usize, 1usize));
definition bool OutsideSlice() => HasMark(Marked().Slice(2usize, 1usize));
definition bool InEmpty() => HasMark(Span.AllocZeroed(0usize));
""", observations=(("holdfast_d3_Nonempty tt", "3"), ("holdfast_d4_InSlice tt", "true"),
                   ("holdfast_d5_OutsideSlice tt", "false"), ("holdfast_d6_InEmpty tt", "false")))
    composed_span = b"""module ComposedSpan;

definition Vec<Nat, length> Keep(
    Nat length @ NatExact(0), Vec<Nat, length> samples @ NatExact(1)
) => samples;

Nat SampleAndMark(ref Span<byte> bytes, Fin<2> selected)
    ~> writes(bytes)
    requires bytes.CanRead && bytes.CanWrite
    requires 3usize <= bytes.Length
{
    let head = bytes.Slice(0usize, 1usize).ReadOnly();
    bytes[1usize] = 9u8;
    let samples = VCons(Nat(head[0usize]), VCons(Nat(bytes[1usize]), VNil<Nat>()));
    return At(Keep(2, samples), selected);
}

(Nat, Nat, Nat, Nat) Exercise(bool first)
{
    var bytes = Span.AllocZeroed(3usize).Write(0usize, 4u8).Write(2usize, 7u8);
    let selected = if (first) FZero<1>() else FSucc(FZero<0>());
    let sample = SampleAndMark(ref bytes, selected);
    return (sample, Nat(bytes[0usize]), Nat(bytes[1usize]), Nat(bytes[2usize]));
}
"""
    composed_checks = (
        Fixture("graded-dependent-span", composed_span, observations=(
            ("holdfast_d8_Exercise true", "(4, (4, (9, 7)))"),
            ("holdfast_d8_Exercise false", "(9, (4, (9, 7)))"),
        )),
        Fixture("graded-dependent-span-demand",
                composed_span.replace(b"samples @ NatExact(1)", b"samples @ NatExact(0)"),
                "grade", refusal_contains="fails exact computation demand"),
        Fixture("graded-dependent-span-index",
                composed_span.replace(b"Fin<2> selected", b"Fin<1> selected", 1),
                "type", refusal_contains="dependent indices are not definitionally equal"),
        Fixture("graded-dependent-span-overlap",
                composed_span.replace(b"bytes[1usize] = 9u8;", b"bytes[0usize] = 9u8;"),
                "type", refusal_contains="cannot prove Span view read is disjoint from an update to 'bytes'"),
    )
    indexed_loans = b"""module ComposedIndexedLoans;

union Selection<ghost Nat extent> {
    Only : Selection<1>;
    Last : Selection<2>;
}

definition Vec<Nat, extent> Keep(
    Nat extent @ NatExact(0), Vec<Nat, extent> samples @ NatExact(1)
) => samples;

definition Nat Choose<ghost Nat extent>(Selection<extent> choice, Vec<Nat, extent> samples) =>
    match (choice) {
        Only => At(Keep(1, samples), FZero<0>()),
        Last => At(Keep(2, samples), FSucc(FZero<0>())),
    };

definition Nat ChooseOnly(Vec<Nat, 1> samples) => Choose(Only, samples);
definition Nat ChooseLast(Vec<Nat, 2> samples) => Choose(Last, samples);

Nat SampleAndMark(ref Span<byte> bytes, bool first)
    ~> writes(bytes)
    requires bytes.CanRead && bytes.CanWrite
    requires 3usize <= bytes.Length
{
    if (first) {
        let slice = bytes.Slice(0usize, 1usize).ReadOnly();
        bytes[1usize] = 9u8;
        let samples = VCons(Nat(slice[0usize]), VNil<Nat>());
        return ChooseOnly(samples);
    } else {
        let slice = bytes.Slice(1usize, 2usize).ReadOnly();
        bytes[0usize] = 8u8;
        let samples = VCons(Nat(slice[0usize]), VCons(Nat(slice[1usize]), VNil<Nat>()));
        return ChooseLast(samples);
    }
}

(Nat, Nat, Nat, Nat) Exercise(bool first)
{
    var bytes = Span.AllocZeroed(3usize).Write(0usize, 4u8).Write(1usize, 5u8).Write(2usize, 7u8);
    let sample = SampleAndMark(ref bytes, first);
    return (sample, Nat(bytes[0usize]), Nat(bytes[1usize]), Nat(bytes[2usize]));
}
"""
    indexed_loan_checks = (
        Fixture("graded-indexed-branch-loans", indexed_loans, observations=(
            ("holdfast_d14_Exercise true", "(4, (4, (9, 7)))"),
            ("holdfast_d14_Exercise false", "(7, (8, (5, 7)))"),
        )),
        Fixture("graded-indexed-branch-demand",
                indexed_loans.replace(b"samples @ NatExact(1)", b"samples @ NatExact(0)"),
                "grade", refusal_contains="fails exact computation demand"),
        Fixture("graded-indexed-branch-index",
                indexed_loans.replace(b"Last => At(Keep(2,", b"Last => At(Keep(1,"),
                "type", refusal_contains="dependent indices are not definitionally equal"),
        Fixture("graded-indexed-branch-overlap",
                indexed_loans.replace(b"bytes[0usize] = 8u8;", b"bytes[2usize] = 8u8;"),
                "type", refusal_contains="cannot prove Span view read is disjoint from an update to 'bytes'"),
    )
    intervals = Fixture("span-interval-boundaries", b"""module Extents;
definition bool Apart(usize a, usize n, usize b, usize m) =>
    Span.AllocZeroed(a, n).Disjoint(Span.AllocZeroed(b, m));
definition bool LastByte() => Apart(0xffffffffffffffffusize, 1usize, 0xffffffffffffffffusize, 1usize);
definition bool EmptyInside() => Apart(2usize, 4usize, 3usize, 0usize);
definition bool Touch() => Apart(2usize, 4usize, 6usize, 2usize);
""", observations=(("holdfast_d1_LastByte tt", "false"), ("holdfast_d2_EmptyInside tt", "true"),
                   ("holdfast_d3_Touch tt", "true")))
    arithmetic = Fixture("checked-word-operations", b"""module WordReplay;
definition u8 Next(u8 x) requires x < 255u8 => x + 1u8;
definition i8 Divide() => -10i8 / 2i8;
definition i8 Neg(i8 x) requires x != i8.Min => -x;
definition u8 Shift() => ShiftLeft(3u8, 2usize);
definition u8 ModularShift() => WrappingShiftLeft(255u8, 2usize);
""", word_proofs=True)
    def word(tag: int, hex_digits: str) -> str:
        bits = "holdfast_bnil"
        for digit in reversed(hex_digits):
            bits = f"(holdfast_x{digit} {bits})"
        return f"(holdfast_mk_int {tag} {bits})"

    zero64 = word(8, "0000000000000000")
    symbolic_wide = Fixture("symbolic-wide-word-operations", b"""module WideReplay;
definition u32 Next(u32 x) requires x < u32.Max => x + 1u32;
definition usize Add(usize x, usize y) requires x <= 5000000000usize requires y <= 6000000000usize => x + y;
definition u64 Distance(u64 x, u64 y) requires x >= y => x - y;
definition u16 Divide(u16 x, u16 d) requires d != 0u16 => x / d;
definition i64 Remainder(i64 x, i64 d) requires d != 0i64 => x % d;
definition i64 SignedDivide(i64 x, i64 divisor) requires divisor != 0i64 requires x != i64.Min => x / divisor;
definition i16 Flip(i16 x) requires x != i16.Min => -x;
definition i32 Right(i32 x, usize c) requires c < 32usize => ShiftRight(x, c);
definition u16 Left(u16 x, usize c) requires c < 16usize => WrappingShiftLeft(x, c);
""", word_proofs=True, word_expectations=(
        (b"x + 1u32", f"forall x, holdfast_int_lt 2 x {word(2, 'ffffffff')} = true -> "
         f"holdfast_int_chk_add 2 x {word(2, '00000001')} = holdfast_Result_Ok _ _ (holdfast_d0_Next x)"),
        (b"x + y", f"forall x y, holdfast_int_le 4 x {word(4, '000000012a05f200')} = true -> "
         f"holdfast_int_le 4 y {word(4, '0000000165a0bc00')} = true -> "
         "holdfast_int_chk_add 4 x y = holdfast_Result_Ok _ _ (holdfast_d1_Add x y)"),
        (b"x - y", "forall x y, holdfast_int_ge 3 x y = true -> "
         "holdfast_int_chk_sub 3 x y = holdfast_Result_Ok _ _ (holdfast_d2_Distance x y)"),
        (b"x / d", f"forall x d, holdfast_int_ne 1 d {word(1, '0000')} = true -> "
         "holdfast_int_chk_div 1 x d = holdfast_Result_Ok _ _ (holdfast_d3_Divide x d)"),
        (b"x % d", f"forall x d, holdfast_int_ne 8 d {zero64} = true -> "
         "holdfast_int_chk_rem 8 x d = holdfast_Result_Ok _ _ (holdfast_d4_Remainder x d)"),
        (b"x / divisor", f"forall x d, holdfast_int_ne 8 d {zero64} = true -> holdfast_int_ne 8 x {word(8, '8000000000000000')} = true -> "
         "holdfast_int_chk_div 8 x d = holdfast_Result_Ok _ _ (holdfast_d5_SignedDivide x d)"),
        (b"-x", f"forall x, holdfast_int_ne 6 x {word(6, '8000')} = true -> "
         "holdfast_int_chk_neg 6 x = holdfast_Result_Ok _ _ (holdfast_d6_Flip x)"),
        (b"ShiftRight(x, c)", f"forall x c, holdfast_int_lt 4 c {word(4, '0000000000000020')} = true -> "
         "holdfast_int_chk_shr 7 x c = holdfast_Result_Ok _ _ (holdfast_d7_Right x c)"),
        (b"WrappingShiftLeft(x, c)", f"forall x c, holdfast_int_lt 4 c {word(4, '0000000000000010')} = true -> "
         "holdfast_checked_wrap_shl 1 x c = holdfast_Result_Ok _ _ (holdfast_d8_Left x c)"),
    ))
    widened_byte_shift = Fixture("widened-byte-shift-replay", b"""module ByteShiftReplay;
definition u32 ShiftByte(u8 b) => (u32.From(b)).ShiftLeft(24usize);
""", word_proofs=True, word_expectations=(
        (b"(u32.From(b)).ShiftLeft(24usize)",
         f"forall b, holdfast_int_chk_shl 2 (holdfast_int_from 0 2 b) {word(4, '0000000000000018')} = "
         "holdfast_Result_Ok _ _ (holdfast_d0_ShiftByte b)"),
    ))
    named_words = Fixture("named-static-word-replay", b"""module NamedWordReplay;
const usize Stride = 16usize;
const usize Last = 1008usize;
definition usize After(usize offset) requires offset <= Last => offset + Stride;
const u8 Max = 254u8;
const u8 One = 1u8;
definition u8 Next(u8 x) requires x <= Max => x + One;
const usize Shift = 24usize;
definition u32 ShiftByte(u8 b) => (u32.From(b)).ShiftLeft(Shift);
""", word_proofs=True, word_expectations=(
        (b"offset + Stride", "forall offset, holdfast_int_le 4 offset holdfast_d1_Last = true -> "
         "holdfast_int_chk_add 4 offset holdfast_d0_Stride = holdfast_Result_Ok _ _ (holdfast_d2_After offset)"),
        (b"x + One", "forall x, holdfast_and (holdfast_int_le 0 x holdfast_d3_Max) true = true -> "
         "holdfast_int_chk_add 0 x holdfast_d4_One = holdfast_Result_Ok _ _ (holdfast_d5_Next x)"),
        (b"(u32.From(b)).ShiftLeft(Shift)",
         "forall b, holdfast_int_chk_shl 2 (holdfast_int_from 0 2 b) holdfast_d6_Shift = "
         "holdfast_Result_Ok _ _ (holdfast_d7_ShiftByte b)"),
    ))
    signed_sums = Fixture("guarded-signed-word-sums", b"""module SignedSums;
definition i32 Increment(i32 x) requires x < i32.Max => x + 1i32;
definition i16 Decrement(i16 x) requires x > i16.Min => x - 1i16;
definition i64 Add(i64 a, i64 b)
    requires a >= -4000000000i64 requires a <= 4000000000i64
    requires b >= -6000000000i64 requires b <= 6000000000i64 => a + b;
definition i32 Difference(i32 x, i32 y) requires x >= 0i32 requires y >= 0i32 => x - y;
definition i16 Offset(i16 x) requires x == -1i16 => x + -32767i16;
definition i32 Previous(i32 value) requires value != i32.Min => value + -1i32;
""", word_proofs=True, word_expectations=(
        (b"x + 1i32", f"forall x, holdfast_int_lt 7 x {word(7, '7fffffff')} = true -> "
         f"holdfast_int_chk_add 7 x {word(7, '00000001')} = holdfast_Result_Ok _ _ (holdfast_d0_Increment x)"),
        (b"x - 1i16", f"forall x, holdfast_int_gt 6 x {word(6, '8000')} = true -> "
         f"holdfast_int_chk_sub 6 x {word(6, '0001')} = holdfast_Result_Ok _ _ (holdfast_d1_Decrement x)"),
        (b"a + b", f"forall a b, holdfast_int_ge 8 a {word(8, 'ffffffff1194d800')} = true -> "
         f"holdfast_int_le 8 a {word(8, '00000000ee6b2800')} = true -> "
         f"holdfast_int_ge 8 b {word(8, 'fffffffe9a5f4400')} = true -> "
         f"holdfast_int_le 8 b {word(8, '0000000165a0bc00')} = true -> "
         "holdfast_int_chk_add 8 a b = holdfast_Result_Ok _ _ (holdfast_d2_Add a b)"),
        (b"x - y", f"forall x y, holdfast_int_ge 7 x {word(7, '00000000')} = true -> "
         f"holdfast_int_ge 7 y {word(7, '00000000')} = true -> "
         "holdfast_int_chk_sub 7 x y = holdfast_Result_Ok _ _ (holdfast_d3_Difference x y)"),
        (b"x + -32767i16", f"forall x, holdfast_int_eq 6 x {word(6, 'ffff')} = true -> "
         f"holdfast_int_chk_add 6 x {word(6, '8001')} = holdfast_Result_Ok _ _ (holdfast_d4_Offset x)"),
        (b"value + -1i32", f"forall x, holdfast_int_ne 7 x {word(7, '80000000')} = true -> "
         f"holdfast_int_chk_add 7 x {word(7, 'ffffffff')} = holdfast_Result_Ok _ _ (holdfast_d5_Previous x)"),
    ))
    widened_product = Fixture("widened-word-multiplication", b"""module WidenedProduct;
const usize Stride = 16usize;
const usize LargestFactor = 4294967297usize;
definition usize Offset(u32 slot) => usize.From(slot) * Stride;
definition usize Last(u32 slot) => LargestFactor * usize.From(slot);
""", word_proofs=True, word_expectations=(
        (b"usize.From(slot) * Stride",
         "forall slot, holdfast_int_chk_mul 4 (holdfast_int_from 2 4 slot) holdfast_d0_Stride = "
         "holdfast_Result_Ok _ _ (holdfast_d2_Offset slot)"),
        (b"LargestFactor * usize.From(slot)",
         "forall slot, holdfast_int_chk_mul 4 holdfast_d1_LargestFactor (holdfast_int_from 2 4 slot) = "
         "holdfast_Result_Ok _ _ (holdfast_d3_Last slot)"),
    ))
    wide_refusals = (
        ("wide-add-overflow", "definition u32 Next(u32 x) requires x <= u32.Max => x + 1u32;", "type"),
        ("wide-zero-divisor", "definition i64 Rem(i64 x, i64 d) => x % d;", "type"),
        ("wide-min-div-negative-one", "definition i64 Quot(i64 x, i64 d) requires d != 0i64 => x / d;", "type"),
        ("wide-invalid-count", "definition u64 Right(u64 x, usize c) requires c <= 64usize => ShiftRight(x, c);", "type"),
        ("unreplayed-symbolic-product", "definition u64 Product(u64 x) requires x <= 100u64 => x * 2u64;", "unsupported"),
    )
    signed_refusals = (
        ("signed-increment-at-max", "definition i32 Inc(i32 x) requires x <= i32.Max => x + 1i32;", "addition on 'i32'"),
        ("signed-decrement-at-min", "definition i16 Dec(i16 x) requires x >= i16.Min => x - 1i16;", "subtraction on 'i16'"),
        ("signed-negative-add-underflow", "definition i64 Add(i64 x) requires x <= 0i64 => x + -1i64;", "addition on 'i64'"),
        ("signed-negative-sub-overflow", "definition i32 Sub(i32 x) requires x >= 0i32 => x - -1i32;", "subtraction on 'i32'"),
    )
    static_effects = ("module StaticEffects; public Nat Base() => 5; "
                      "public Nat Dynamic() ~> calls(Base) => Base(); ")
    pattern_implication = Fixture("pattern-implication-scope", b"""module PatternImplication;
public Nat Lift(Nat value)
    ensures result is Succ(previous) ==> previous == value
    => Succ(value);
public Nat Zero()
    ensures result is Succ(previous) ==> previous == 5
    => 0;
public definition bool Agree(Nat left, Nat right) =>
    (left is Succ(x) && (right is Succ(y) && x > 0)) ==> (x == y || y == 0);
""", observations=(
        ("holdfast_d4_Agree 3 3", "true"),
        ("holdfast_d4_Agree 3 2", "false"),
        ("holdfast_d4_Agree 3 1", "true"),
        ("holdfast_d4_Agree 3 0", "true"),
        ("holdfast_d4_Agree 0 3", "true"),
        ("holdfast_d4_Agree 1 3", "true"),
    ))
    frozen_table = Fixture("target-static-table-and-text", """module FrozenTable;
definition Type Layout(Nat width) => type Vec<Nat,width>;
definition Vec<Nat,3> TagBytes() => "Aé";
const type[Layout(3)] Tag = TagBytes();
definition Vec<usize,2> MakeOffsets() => VCons(4294967297usize, VCons(17usize, VNil<usize>()));
const Vec<usize,2> Offsets = MakeOffsets();
definition Nat ApplyTag(const Vec<Nat,3> tag, Nat value) => value + tag[1];
definition Nat Scale(Nat value) => ApplyTag(Tag, value);
definition bool Wide() => Offsets[0] == 4294967297usize && Offsets[1] == 17usize;
definition Nat Last() => Tag[2];
""".encode(), observations=(("holdfast_d6_Scale 0", "195"), ("holdfast_d6_Scale 11", "206"),
                            ("holdfast_d8_Wide tt", "true"), ("holdfast_d9_Last tt", "169")),
                           freeze_expectations=(
                               ("holdfast_d2_Tag_freeze", "holdfast_d1_TagBytes tt = holdfast_d2_Tag"),
                               ("holdfast_d4_Offsets_freeze", "holdfast_d3_MakeOffsets tt = holdfast_d4_Offsets"),
                               ("@holdfast_freeze_observe _ _ _ holdfast_d2_Tag_freeze "
                                "(fun bytes => holdfast_Fin (S (holdfast_d5_ApplyTag bytes 11))) "
                                "(fun bytes => holdfast_fzero (holdfast_d5_ApplyTag bytes 11))",
                                "@eq_rect _ (holdfast_d1_TagBytes tt) (fun bytes => holdfast_Fin (S (holdfast_d5_ApplyTag bytes 11))) "
                                "(holdfast_fzero 206) holdfast_d2_Tag holdfast_d2_Tag_freeze = holdfast_fzero 206"),
                           ))
    return (arithmetic, symbolic_wide, widened_byte_shift, named_words, widened_product,
            Fixture("widened-word-multiplication-overflow",
                    widened_product.source.replace(b"4294967297usize", b"4294967298usize"),
                    "type", word_proofs=True, refusal_contains="integer multiplication on 'usize' may overflow"),
            Fixture("named-static-word-overflow", named_words.source.replace(b"1008usize", b"usize.Max"),
                    "type", word_proofs=True, refusal_contains="may overflow"),
            Fixture("widened-byte-shift-overflow", widened_byte_shift.source.replace(b"24usize", b"25usize"),
                    "type", word_proofs=True, refusal_contains="may overflow"),
            Fixture("widened-byte-shift-invalid-count", widened_byte_shift.source.replace(b"24usize", b"32usize"),
                    "type", word_proofs=True, refusal_contains="requires shift count < 32"),
            signed_sums, frozen_table, pattern_implication,
            Fixture("pattern-implication-disjunction-no-binding", b"""module PatternDisjunction;
Nat Wrong(Nat value)
    ensures (result is Succ(previous) || result == 0) ==> previous == value
    => Succ(value);
""", "name", refusal_contains="previous"),
            Fixture("pattern-implication-does-not-export-bindings", b"""module PatternEscape;
Nat Wrong(Nat value)
    ensures (result is Succ(previous) ==> previous == value) && previous == value
    => Succ(value);
""", "name", refusal_contains="previous"),
            Fixture("runtime-static-table-element", b"""module RuntimeElement;
Nat Use(Nat runtime) {
    const Vec<Nat,1> table = VCons(runtime, VNil<Nat>());
    return table[0];
}
""", "type", refusal_contains="nonstatic binding 'runtime'"),
            Fixture("runtime-static-table-layout", b"""module RuntimeExtent;
Nat Use(Nat extent, Vec<Nat,extent> input) {
    const Vec<Nat,extent> table = input;
    return table.ByteLength;
}
""", "type", refusal_contains="nonstatic binding 'extent'"),
            Fixture("static-table-budget", b'module TooLong; const Vec<Nat,65> Table = "'
                    + b"x" * 65 + b'";', "limit", refusal_contains="64 vector slots"),
            Fixture("static-checked-generic-callback", b"""module StaticCallback;
definition T Apply<T>(Fn(T v) -> T f, T x) => f(x);
public Nat Inc(Nat x) ~> none => x + 1;
public const Vec<Nat,1> Table = VCons(Apply(Inc, 4), VNil<Nat>());
lemma First() ensures At(Table, FZero<0>()) == 5 proof { assert At(Table, FZero<0>()) == 5; }
"""),
            Fixture("static-effectful-function-choice", (static_effects +
                    "const Vec<Nat,1> Bad = VCons((if (true) Base else Dynamic)(), VNil<Nat>());").encode(),
                    "type", refusal_contains="empty effect footprint"),
            Fixture("effect-arrow-callback-footprint", b"""module CallbackFootprint;
Nat Apply(Fn(Nat x) -> Nat ~> none f) ~> none => f(5);
Nat Identity(Nat x) ~> none => x;
Nat Forward(Nat x) ~> calls(Identity) => Identity(x);
Nat Wrong() ~> none => Apply(Forward);
""", "type", refusal_contains="checked ~> none bound"),
            Fixture("static-effectful-public-helper", (static_effects +
                    "public Nat Wrapper() => Dynamic(); const Vec<Nat,1> Bad = VCons(Wrapper(), VNil<Nat>());").encode(),
                    "type", refusal_contains="empty effect footprint"),
            *(Fixture(name, ("module WordNegative; " + source).encode(), expected, word_proofs=True)
              for name, source, expected in wide_refusals),
            *(Fixture(name, ("module SignedNegative; " + source).encode(), "type", word_proofs=True,
                      refusal_contains=f"integer {operation} may overflow") for name, source, operation in signed_refusals),
            *(Fixture(name, holdfast_parser.read_source(root / path)) for name, path in EXAMPLES.items()),
            pure, division, natural_arithmetic, dependent_playground, intervals, span_model, *composed_checks,
            *indexed_loan_checks, slots, capacity, widths,
            *(Fixture(name, ("module NatNegativeReplay; " + source).encode(), "type", refusal_contains=message)
              for name, source, message in natural_negatives),
            *(Fixture(name, ("module PureNegativeReplay; " + source).encode(), expected, pure=True)
              for name, source, expected in pure_negatives),
            *(Fixture(name, source.encode()) for name, source in positives),
            *(Fixture(name, ("module NegativeReplay; " + source).encode(), expected)
              for name, source, expected in negatives))


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _rocq_bin() -> Path | None:
    candidate = proofenv.opam_root() / proofenv.ROCQ_SWITCH / "bin"
    if all((candidate / name).is_file() for name in ("rocq", "rocqchk", "ocamlc")):
        return candidate
    return None


def _opam(arguments: list[str]) -> list[str]:
    if arguments and (bin_dir := _rocq_bin()) is not None and (bin_dir / arguments[0]).is_file():
        return [str(bin_dir / arguments[0]), *arguments[1:]]
    return ["opam", "exec", "--switch", proofenv.ROCQ_SWITCH, "--", *arguments]


def _run(arguments: list[str], directory: Path, log: Path,
         steps: list[dict[str, object]], *, source: bytes | None = None,
         combined_output: bool = False) -> str:
    solver_ledger.check_prover_flags(arguments)
    if log.exists():
        log = log.with_name(f"{log.stem}-{len(steps)}{log.suffix}")
    started = time.monotonic()
    row: dict[str, object] = {"command": arguments, "directory": str(directory)}
    run_env: dict[str, str] | None = None
    if arguments and (bin_dir := _rocq_bin()) is not None and Path(arguments[0]).parent == bin_dir:
        run_env = os.environ.copy()
        run_env["PATH"] = f"{bin_dir}{os.pathsep}{run_env.get('PATH', '')}"
    if any(Path(arg).name == "rocqchk" for arg in arguments):
        run_env = rocq_cache.scrubbed_checker_env(run_env)
    try:
        done = subprocess.run(arguments, cwd=directory, env=run_env, input=source, capture_output=True,
                              timeout=TIMEOUT, check=False)
    except subprocess.TimeoutExpired as error:
        output = (error.stdout or b"") + (error.stderr or b"")
        log.write_bytes(output)
        row.update({"status": "timeout", "seconds": round(time.monotonic() - started, 6),
                    "log": str(log), "log_sha256": _sha256(output)})
        steps.append(row)
        raise RuntimeError(f"HoldFast replay command exceeded {TIMEOUT} seconds") from error
    except OSError as error:
        output = str(error).encode("utf-8")
        log.write_bytes(output)
        row.update({"status": "unavailable", "log": str(log), "log_sha256": _sha256(output)})
        steps.append(row)
        raise
    output = done.stdout + done.stderr
    log.write_bytes(output)
    row.update({"status": "passed" if done.returncode == 0 else "failed", "exit": done.returncode,
                "seconds": round(time.monotonic() - started, 6),
                "log": str(log), "log_sha256": _sha256(output)})
    steps.append(row)
    if done.returncode:
        raise RuntimeError(f"HoldFast replay command exited {done.returncode}: "
                           + output.decode("utf-8", errors="replace")[-3000:])
    return (output if combined_output else done.stdout).decode("utf-8")


def _inputs(root: Path) -> dict[str, str]:
    paths = (
        *EXAMPLES.values(),
        "tools/opam/rocq.lock",
        "tools/pyproject.toml",
        "tools/uv.lock",
        "tools/toolchain/proofenv.py",
        "tools/toolchain/env.py",
        "tools/toolchain/pyversion.py",
        "tools/toolchain/commands.py",
        "tools/toolchain/toolenv.py",
        *(f"tools/toolchain/{name}" for name in holdfast_elaborate.FRONTEND_SOURCES),
        *(f"tools/rocq/{name}" for name in graded_source.SUPPORT_FILES),
        *(f"tools/rocq/{name}" for name in loan_saturation.SUPPORT_FILES),
        "tools/toolchain/solver_ledger.py",
        "tools/toolchain/elaboration_check.py",
        "tools/toolchain/atomic.py",
    )
    return {**holdfast_parser._inputs(root),
            **{name: file_sha256(root / name) for name in paths}}


def _toolchain(root: Path, directory: Path, steps: list[dict[str, object]]) -> dict[str, object]:
    lock = (root / "tools/opam/rocq.lock").read_text(encoding="utf-8")
    runtime_tcb = solver_ledger.locked_runtime_tcb(lock)
    if findings := solver_ledger.verify_critical_bug_register(lock):
        raise ValueError("; ".join(findings))
    version = _run(_opam(["rocq", "c", "--version"]), directory,
                   directory / "toolchain.log", steps).strip()
    solver_ledger.check_prover_version(version, locked=True)
    compiler = _run(_opam(["ocamlc", "-version"]), directory,
                    directory / "ocaml.log", steps).strip()
    if compiler != proofenv.ROCQ_OCAML_VERSION:
        raise ValueError("HoldFast replay OCaml differs from the proof snapshot")
    bin_dir = _rocq_bin()
    binary_dir = (bin_dir if bin_dir is not None
                  else Path(_run(["opam", "var", "bin", "--switch", proofenv.ROCQ_SWITCH], directory,
                                 directory / "tool-path.log", steps).strip()))
    if not binary_dir.is_absolute():
        raise ValueError("HoldFast replay tool directory must be absolute")
    return {"switch": proofenv.ROCQ_SWITCH, "rocq": version, "ocamlc": compiler,
            "runtime_tcb": runtime_tcb,
            "binary_sha256": {name: file_sha256(binary_dir / name)
                              for name in ("rocq", "rocqchk", "ocamlc")}}


def _load_path_identity(listing: str, directory: Path) -> tuple[set[Path], str]:
    """Normalize the qualification cwd while retaining every external load-path row."""
    roots: set[Path] = set()
    lines = re.sub(r"\n\s+(/)", r" \1", listing).splitlines()
    if not lines or lines[0] != "Installed / Logical Path / Physical path:":
        raise ValueError("HoldFast replay prover load-path listing is unsupported")
    identities = [lines[0]]
    for line in lines[1:]:
        found = re.fullmatch(r"\s*(?:i\s+)?(?:<>|[\w.]+)\s+(/.+)", line)
        if found is None:
            raise ValueError("HoldFast replay prover load-path row is unsupported")
        path = Path(found[1]).resolve()
        if path == directory.resolve():
            identities.append(line[:found.start(1)] + "<qualification-directory>")
        else:
            roots.add(path)
            identities.append(line)
    return roots, "\n".join(identities) + "\n"


def _runtime(directory: Path, steps: list[dict[str, object]]) -> dict[str, object]:
    """Bind the actual runtime roots, including user-contrib and plugin inputs."""
    probes = (
        (_opam(["rocq", "c", "-config"]), directory / "runtime-config.log", None),
        (_opam(["rocqchk", "-where"]), directory / "runtime-where.log", None),
        (_opam(["rocq", "top", "-q", "-quiet"]), directory / "runtime-loadpath.log", b"Print LoadPath.\n"),
    )

    def run_probe(item: tuple[list[str], Path, bytes | None]) -> tuple[str, list[dict[str, object]]]:
        cmd, log_path, src = item
        local_steps: list[dict[str, object]] = []
        out = _run(cmd, directory, log_path, local_steps, source=src)
        return out, local_steps

    with ThreadPoolExecutor(max_workers=3) as pool:
        results = list(pool.map(run_probe, probes))
    for _, local_steps in results:
        steps.extend(local_steps)
    config = results[0][0]
    where = results[1][0].strip()
    listing = results[2][0]
    settings = dict(line.split("=", 1) for line in config.splitlines() if "=" in line)
    if any(key not in settings or not Path(settings[key]).is_absolute()
           for key in ("COQLIB", "COQCORELIB")):
        raise ValueError("HoldFast replay prover library configuration is unsupported")
    if not where or not Path(where).is_absolute():
        raise ValueError("HoldFast replay kernel library path is unsupported")
    roots = {Path(settings[key]).resolve() for key in ("COQLIB", "COQCORELIB")}
    roots.add(Path(where).resolve())
    additional, identity = _load_path_identity(listing, directory)
    roots.update(additional)
    files = installed_library_hashes(roots, "HoldFast replay library")
    if not files:
        raise ValueError("HoldFast replay runtime inventory is empty")
    return {"config": config, "load_path": identity, "files_sha256": files}


def _work_root(root: Path) -> Path:
    directory = env.lane_root(env.lane_of(root)) / "holdfast-elaboration"
    kind = env.filesystem(directory)
    if not kind or kind in env.CROSS_OS_FILESYSTEMS | env.VOLATILE_FILESYSTEMS:
        raise ValueError("HoldFast replay outputs require a persistent native filesystem")
    directory.mkdir(parents=True, exist_ok=True)
    return directory


def _parser_outputs(compiled: holdfast_parser.Build) -> dict[str, str]:
    outputs = cast("dict[str, str]", compiled.receipt["generated_sha256"])
    current = {name: file_sha256(compiled.directory / name)
               for name in (*holdfast_parser.GENERATED, "holdfast-parser")}
    if current != outputs:
        raise ValueError("HoldFast replay parser output changed after its build")
    holdfast_parser.runtime_digest(compiled)
    return current


def _case(compiled: holdfast_parser.Build, case: Fixture, directory: Path, index: int,
          steps: list[dict[str, object]], *, prelude_dir: Path | None = None) -> dict[str, object]:
    """A parsing failure can never satisfy a semantic negative fixture."""
    stem = f"Case{index:03d}"
    source_path = directory / f"{stem}.hf"
    source_path.write_bytes(case.source)
    parsed = holdfast_parser.parse_source(compiled, case.source, surface=not case.pure)
    syntax_path = directory / f"{stem}.syntax.json"
    publish_report(syntax_path, parsed)
    row: dict[str, object] = {"name": case.name, "source": str(source_path),
                              "source_sha256": _sha256(case.source), "expected": case.expected,
                              "consumer": "pure" if case.pure else "mathematical",
                              "syntax": str(syntax_path), "syntax_sha256": file_sha256(syntax_path)}
    def consume(source: bytes, syntax: object) -> holdfast_elaborate.Elaboration | holdfast.Translation:
        if case.pure:
            return holdfast.translate_ast(source, syntax)
        return holdfast_elaborate.elaborate(source, syntax, require_word_proofs=case.word_proofs)

    try:
        translated = consume(case.source, parsed)
    except HoldFastError as error:
        row.update({"category": error.kind, "line": error.line, "column": error.column,
                    "message": error.message})
        if error.kind != case.expected or case.expected == "accepted" or case.refusal_contains not in error.message:
            raise ValueError(
                f"HoldFast replay {case.name}: expected {case.expected}, got {error.kind} "
                f"at {error.line}:{error.column}: {error.message}"
            ) from error
        return row
    if case.expected != "accepted":
        raise ValueError(f"HoldFast replay {case.name}: expected {case.expected}, source was accepted")
    repeated = consume(case.source, parsed)
    if translated != repeated:
        raise ValueError(f"HoldFast replay {case.name}: elaboration is nondeterministic")
    module = holdfast.gallina_module_name(translated.module)
    checks = "".join(
        f"\nDefinition holdfast_replay_check_{index} : Corelib.Init.Logic.eq "
        f"({module}.{expression}) ({expected}) := Corelib.Init.Logic.eq_refl ({expected}).\n"
        for index, (expression, expected) in enumerate(case.observations))
    word_checks = solver_ledger.word_exports(translated.gallina)
    if case.word_expectations:
        _require(len(word_checks) == len(case.word_expectations), f"{case.name}: unexpected number of word equations")
        checks += f"\nImport {module}.\n"
        for consumer, (expression, expected_type) in enumerate(case.word_expectations):
            start = case.source.index(expression)
            site = f"holdfast_word_{start}_{start + len(expression)}_"
            witnesses = [name for name in word_checks if name.startswith(site)]
            _require(len(witnesses) == 1, f"{case.name}: missing unique word proof at {expression!r}")
            checks += (f"Lemma holdfast_word_consumer_{consumer} : {expected_type}.\n"
                       f"Proof. intros. apply {witnesses[0]}; assumption. Qed.\n")
    if case.freeze_expectations:
        checks += f"\nImport {module}.\n"
        for consumer, (proof, equation) in enumerate(case.freeze_expectations):
            checks += f"Example holdfast_freeze_consumer_{consumer} : {equation} := {proof}.\n"
    target = directory / f"{stem}.v"
    unit_source = translated.gallina + checks
    rocq_flags = ["-q", "-R", str(directory), "HoldFastElaboration"]
    if prelude_dir is not None and not case.pure:
        unit_source, used_prelude = rocq_cache.use_cached_prelude(
            unit_source, prelude_dir, compiler=[*_opam(["rocq", "c"]), "-q"],
        )
        if used_prelude:
            rocq_flags = ["-q", "-Q", str(prelude_dir), "", "-R", str(directory), "HoldFastElaboration"]
    target.write_text(unit_source, encoding="utf-8", newline="")
    _run(_opam(["rocq", "c", *rocq_flags, target.name]),
         directory, directory / f"{stem}.compile.log", steps)
    exports = (re.findall(r"^Definition ([fc]_[A-Za-z_][A-Za-z0-9_]*)\s*(?:\(|:)", translated.gallina, re.MULTILINE)
               if case.pure else solver_ledger.math_exports(translated.gallina))
    exports.extend(word_checks)
    row["word_operation_checks"] = len(word_checks)
    if not exports:
        raise ValueError(f"HoldFast replay {case.name}: no generated exports to audit")
    audited = [f"{module}.{name}" for name in exports]
    audited.extend(f"holdfast_replay_check_{index}" for index in range(len(case.observations)))
    audited.extend(f"holdfast_word_consumer_{index}" for index in range(len(case.word_expectations)))
    audited.extend(f"holdfast_freeze_consumer_{index}" for index in range(len(case.freeze_expectations)))
    query = directory / f"{stem}Assumptions.v"
    query.write_text(
        solver_ledger.build_audit_script(
            f"From HoldFastElaboration Require Import {stem}.",
            [f"{stem}.{name}" for name in audited],
        ),
        encoding="utf-8",
        newline="",
    )
    assumptions = _run(_opam(["rocq", "c", *rocq_flags, query.name]),
                       directory, directory / f"{stem}.assumptions.log", steps)
    trusted = solver_ledger.ledger(translated.gallina)
    reported_trust, statements_sha256 = solver_ledger.parse_full_audit(
        assumptions, len(audited), module, trusted,
    )
    if reported_trust:
        raise ValueError(f"HoldFast replay {case.name}: translation emitted solver-trust axioms")
    artifact = directory / f"{stem}.vo"
    row.update({"category": "accepted", "module": translated.module,
                "gallina": str(target), "gallina_sha256": file_sha256(target),
                "assumptions": str(query), "assumptions_sha256": file_sha256(query),
                "assumption_exports": exports,
                "statements_sha256": statements_sha256,
                "solver_trusted": [entry.as_json() for entry in trusted],
                "observations": [list(value) for value in case.observations],
                "library": f"HoldFastElaboration.{stem}", "vo": str(artifact),
                "vo_sha256": file_sha256(artifact)})
    return row


_UNPATCHED_CASE = _case


def check_arithmetic(root: Path, path: Path, *, portable: bool = False) -> dict[str, object]:
    source = holdfast_parser.read_source(path)
    with holdfast_parser.cached_build(root) as compiled:
        parsed = holdfast_parser.parse_source(compiled, source, surface=True)
    if not portable:
        return _replay_arithmetic(path, source, parsed)
    checks = []
    for spec in (_USIZE32, _DEFAULT_SPECS["usize"]):
        try:
            with _USIZE_SPEC.set(spec):
                receipt = _replay_arithmetic(path, source, parsed)
        except HoldFastError as error:
            raise HoldFastError(error.kind, error.line, error.column,
                                f"{spec.bits}-bit usize: {error.message}", rule=error.rule) from error
        except (RuntimeError, ValueError) as error:
            raise ValueError(f"{spec.bits}-bit usize: {error}") from error
        checks.append({"usize_bits": spec.bits, **receipt})
    return {"source_sha256": _sha256(source), "widths": checks, "status": "kernel-checked"}


def _replay_arithmetic(path: Path, source: bytes, parsed: object) -> dict[str, object]:
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        checked = holdfast_elaborate.elaborate(source, parsed, require_word_proofs=True)
        if holdfast_elaborate.elaborate(source, parsed, require_word_proofs=True) != checked:
            raise ValueError(f"HoldFast replay {path.name}: elaboration is nondeterministic")
        if solver_ledger.ledger(checked.gallina):
            raise ValueError(f"HoldFast replay {path.name}: translation emitted solver-trust axioms")
        module = holdfast.gallina_module_name(checked.module)
        exports = solver_ledger.math_exports(checked.gallina)
        word_checks = solver_ledger.word_exports(checked.gallina)
        exports.extend(word_checks)
        if not exports:
            raise ValueError(f"HoldFast replay {path.name}: no generated exports to audit")
        compiler = [*proofenv.rocq_command(), "-q"]
        solver_ledger.check_prover_flags(compiler)
        stem = "WordArithmetic"
        unit_source, used_prelude = rocq_cache.use_cached_prelude(
            checked.gallina, directory, compiler=compiler,
        )
        compiled_unit = rocq_cache.compile_cached_unit(
            directory, f"{stem}.v", unit_source.encode("utf-8"), compiler=compiler, timeout=TIMEOUT,
        )
        if compiled_unit.returncode != 0:
            detail = (compiled_unit.stderr or compiled_unit.stdout).strip()
            raise RuntimeError(f"Rocq compilation of {stem}.v failed: {detail}")
        audited = [f"{module}.{name}" for name in exports]
        audit_source = solver_ledger.build_audit_script(
            f"Require Import {stem}.",
            [f"{stem}.{name}" for name in audited],
        )
        audit_unit = rocq_cache.compile_cached_unit(
            directory, f"{stem}Assumptions.v", audit_source.encode("utf-8"), compiler=compiler, timeout=TIMEOUT,
        )
        if audit_unit.returncode != 0:
            detail = (audit_unit.stderr or audit_unit.stdout).strip()
            raise RuntimeError(f"Rocq audit of {stem}.v failed: {detail}")
        reported_trust, statements_sha256 = solver_ledger.parse_full_audit(
            audit_unit.stdout, len(audited), module, (),
        )
        if reported_trust:
            raise ValueError(f"HoldFast replay {path.name}: translation emitted solver-trust axioms")
        chk_units = ["HoldFastPrelude", stem] if used_prelude else [stem]
        rocq_cache.check_kernel(directory, chk_units, timeout=TIMEOUT, allowed_axioms=())
        return {
            "source_sha256": _sha256(source),
            "gallina_sha256": _sha256(checked.gallina.encode("utf-8")),
            "word_operation_checks": len(word_checks),
            "statements_sha256": statements_sha256,
            "status": "kernel-checked",
        }


def _observations(rows: list[dict[str, object]], steps: list[dict[str, object]]) -> dict[str, str]:
    files: dict[str, str] = {}
    for row in rows:
        for field in ("source", "syntax", "gallina", "assumptions", "vo"):
            if field in row:
                path = Path(str(row[field]))
                digest = file_sha256(path)
                expected = str(row[f"{field}_sha256"])
                if digest != expected:
                    raise ValueError("HoldFast replay artifact changed during qualification")
                files[str(path)] = digest
    for step in steps:
        path = Path(str(step["log"]))
        digest = file_sha256(path)
        if digest != step["log_sha256"]:
            raise ValueError("HoldFast replay process transcript changed during qualification")
        files[str(path)] = digest
    return files


def qualify(root: Path) -> dict[str, object]:
    """Fresh native syntax/term/kernel replay with no production-language verdict."""
    work = _work_root(root)
    with FileLock(work / "qualification.lock", timeout=1):
        latest = work / "qualification.json"
        latest.unlink(missing_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="replay-", dir=work))
        steps: list[dict[str, object]] = []
        rows: list[dict[str, object]] = []
        attempt: dict[str, object] = {"schema": 1, "scope": "holdfast-elaboration-kernel-replay",
                                      "status": "running", "directory": str(directory),
                                      "steps": steps, "fixtures": rows, "checked_parser": False,
                                      "source_correspondence": False, "production_admission": False}
        publish_report(directory / "attempt.json", attempt)
        try:
            inputs = _inputs(root)
            tools = _toolchain(root, directory, steps)
            runtime = _runtime(directory, steps)
            compiled = holdfast_parser.build(root)
            parser_receipt = copy.deepcopy(compiled.receipt)
            outputs = _parser_outputs(compiled)
            attempt.update({"inputs": inputs, "toolchain": tools, "runtime": runtime,
                            "parser": parser_receipt, "parser_outputs": outputs})
            cases = fixtures(root)
            with tempfile.TemporaryDirectory(prefix="holdfast-prelude-") as prelude_tmp:
                prelude_dir = Path(prelude_tmp)
                if cast("object", _case) is _UNPATCHED_CASE and any(not case.pure and case.expected == "accepted" for case in cases):
                    rocq_cache.materialize_prelude(prelude_dir, compiler=[*_opam(["rocq", "c"]), "-q"])
                if len(cases) > 1:
                    def run_case(item: tuple[int, Fixture]) -> tuple[dict[str, object], list[dict[str, object]]]:
                        index, case = item
                        case_steps: list[dict[str, object]] = []
                        return _case(compiled, case, directory, index, case_steps, prelude_dir=prelude_dir), case_steps

                    with ThreadPoolExecutor(max_workers=min(os.process_cpu_count() or 1, len(cases))) as pool:
                        results = list(pool.map(run_case, enumerate(cases)))
                    for row, case_steps in results:
                        rows.append(row)
                        steps.extend(case_steps)
                    publish_report(directory / "attempt.json", attempt)
                else:
                    for index, case in enumerate(cases):
                        rows.append(_case(compiled, case, directory, index, steps, prelude_dir=prelude_dir))
                        publish_report(directory / "attempt.json", attempt)
                libraries = [str(row["library"]) for row in rows if row["category"] == "accepted"]
                _require(bool(libraries), "HoldFast replay has no accepted library to kernel-check")
                chk_flags = ["-R", str(directory), "HoldFastElaboration"]
                chk_units = libraries
                if (prelude_dir / "HoldFastPrelude.vo").is_file():
                    chk_flags = ["-Q", prelude_tmp, "", *chk_flags]
                    chk_units = ["HoldFastPrelude", *libraries]
                kernel_out = _run(_opam(["rocqchk", "-silent", "-o", *chk_flags, *chk_units]),
                                  directory, directory / "kernel.log", steps, combined_output=True)
                solver_ledger.audit_rocqchk_context(kernel_out)
            _require(_inputs(root) == inputs and _toolchain(root, directory, steps) == tools
                     and _runtime(directory, steps) == runtime,
                     "HoldFast replay inputs, toolchain or runtime changed during qualification")
            _require(compiled.receipt == parser_receipt and _parser_outputs(compiled) == outputs
                     and holdfast_parser._toolchain(root) == parser_receipt["toolchain"],
                     "HoldFast replay parser identity changed during qualification")
            attempt.update({"status": "passed", "kernel_checked": True,
                            "artifacts_sha256": _observations(rows, steps)})
            publish_report(directory / "attempt.json", attempt)
            publish_report(latest, attempt)
        except Exception as error:
            attempt.update({"status": "failed", "kernel_checked": False,
                            "error": f"{type(error).__name__}: {error}"})
            publish_report(directory / "attempt.json", attempt)
            raise
        else:
            return attempt
