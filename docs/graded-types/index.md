<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Graded Types Explained with HoldFast Examples -->
<!-- description: Learn how graded types track usage, from linear and affine types to exact counts, upper bounds, and graded modal types. Replay HoldFast examples with Rocq. -->

# Graded types and usage tracking

Graded types let a type checker track how a program uses its inputs. A grade can
mean "exactly once," "at most twice," or "only in types." HoldFast checks
computation uses and type dependencies separately, so a vector length can determine
a result type without being read by the computation.

[Replay the graded example](#grade-replay) ·
[Try indexed vectors in the Playground](../index.html?example=vectors#playground)

<a id="linear-and-affine"></a>

## How do graded types relate to linear and affine types?

Linear usage requires exactly one use. Affine usage allows zero or one.
Natural-number grades generalize both rules to exact counts and upper bounds of any
size. Quantitative type theory brings this idea to dependent types, where a
parameter can also appear in the type of a later parameter or the result.
[Robert Atkey's Quantitative Type Theory paper](https://pureportal.strath.ac.uk/en/publications/the-syntax-and-semantics-of-quantitative-type-theory/).

Grades count demand in a checked derivation. Access to a particular memory location
is governed by its ownership and loans, and claims about executable costs require
evidence at the compiled representation.
[How borrow checking controls access](../borrow-checking/index.md).
[What a proof covers](../formal-verification/index.md#compiled-artifacts).

<a id="natural-grades"></a>

## Exact and bounded natural grades

| Annotation | Computation allowance |
| --- | --- |
| `@ NatExact(0)` | The computation must use the parameter zero times. Its value can still appear in types. |
| `@ NatExact(1)` | The computation must use the parameter exactly once, as in a linear usage rule. |
| `@ NatBound(1)` | The computation may use the parameter at most once, as in an affine usage rule. |
| `@ NatBound(2)` | The computation may use the parameter zero, one, or two times. |

A call scales the demand of an argument by the callee's declared grade. Below, the
callee advertises a bound of two on `x`, and its argument uses `n` twice. The
caller therefore needs an allowance of four. This still holds when the callee body
returns `x` once. Changing `NatBound(4)` to `NatBound(3)` makes the fixture fail
its grade check.

```hf
public definition Nat ScalePublishedBound(Nat n @ NatBound(4)) =>
    ((Nat x @ NatBound(2)) => x)(n + n);
```

[Bounded usage source fixture](../../tools/tests/fixtures/graded-bounded.hf).
[Grade domain rules](../extensions/graded-foundation.md#dimensions-and-lawful-domains).

<a id="dependent-grade"></a>

## A vector length used only in types

`Specialize` applies `PreserveLength` at length `n + n`. The returned function
accepts and returns a vector of that length.

```hf
public definition Fn(Vec<Nat, (n + n)> values @ NatExact(1)) -> Vec<Nat, (n + n)>
    Specialize(Nat n @ NatExact(0)) => PreserveLength()(n + n);
```

The returned function uses `values` once. The checker counts four type uses of `n`,
two in the vector parameter type and two in the result type. The first argument of
`PreserveLength` has computation grade zero, so applying it to `n + n` contributes
zero computation uses of `n`.

<a id="graded-modal-types"></a>

## What is a graded modal type?

A graded modal type attaches a usage rule to a wrapped value. For example, a
HoldFast `Box<Nat, 2>` with an exact grade makes its natural number payload
available for two computation uses when the box is opened. Research on graded modal
types describes how the same idea can capture other resource properties through
different grade domains.
[Orchard, Liepelt, and Eades on graded modal types in Granule](https://kar.kent.ac.uk/74450/).

```hf
record Box<T, grade q : NatExact>(T Value @ q);
```

The `OpenTwo` fixture uses the box once in a `match` and uses its payload `n` twice
in `n + n`. The match also returns a function whose vector length depends on the
payload. The checker tracks this use in the returned function's types.
[Exact graded box source fixture](../../tools/tests/fixtures/graded-modal.hf).
[Graded box replay](../tooling/elaboration-prototype.md#graded-box-source-replay).

<a id="grade-replay"></a>

## Replay the grade checks with Rocq

Run these commands from the repository root. On Linux, use `python3`. In the
reports, compare the `computation` and `type` fields for `n`. `Specialize` reports
zero computation and four type uses. `ScalePublishedBound` reports a computation
allowance of four and zero type uses.

```shell
python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-dependent.hf Specialize
python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-bounded.hf ScalePublishedBound --domain NatBound
```

To see a rejected exact grade, change `Nat size @ NatExact(0)` to
`Nat size @ NatExact(1)` in the lambda inside `PreserveLength`. Rerun the
`Specialize` check on your copy. The checker follows the reference to
`PreserveLength` and rejects its annotation because `size` has zero computation
uses.
[Dependent usage source fixture](../../tools/tests/fixtures/graded-dependent.hf).

The native elaborator checks natural grades for supported pure definitions and
their locked dependencies. General grade domains have separate research replays and
qualification criteria.
[Graded syntax and interfaces the native elaborator checks](../tooling/elaboration-prototype.md#default-grade-checking).

<a id="browser-exercise"></a>

## Explore dependent indices in the browser

The browser example shows what a type-level dependency does. Evaluate `Second()` in
the console to get `20`. Then evaluate `Read(FZero<3>())` to see the type error.
`FZero<3>()` has type `Fin<4>`, and `Read` requires `Fin<3>` because its vector has
three elements.
[Open the indexed vector exercise](../index.html?example=vectors#playground).
[How dependent types encode vector bounds](../dependent-types/index.md).
