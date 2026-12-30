<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Graded Types Explained with HoldFast Examples -->
<!-- description: Learn how graded types track usage, from linear and affine types to exact counts, upper bounds, and graded modal types. Replay HoldFast examples with Rocq. -->

# Graded types and usage tracking

A grade tells you how often a function may use an input. For example,
you can require exactly one use or allow at most two. HoldFast counts
uses in types separately from uses in calculations.

[Replay the graded example](#grade-replay) ·
[Try length-indexed vectors in the browser](../index.html?example=vectors#playground)

<a id="linear-and-affine"></a>

## How do graded types relate to linear and affine types?

**Linear** means exactly once. **Affine** means at most once. A number
in a grade lets you set a different count, such as exactly three uses.

Grades describe uses in the source code. To find out who can read or
write a value, see [borrow checking](../borrow-checking/index.md).
To count operations on the machine, you need to examine the
[compiled program](../formal-verification/index.md#compiled-artifacts).

<a id="natural-grades"></a>

## Exact and bounded natural grades

| Annotation | Uses in a calculation |
| --- | --- |
| `@ NatExact(0)` | None. The input can still appear in a type. |
| `@ NatExact(1)` | Exactly one use (linear). |
| `@ NatBound(1)` | At most one use (affine). |
| `@ NatBound(2)` | Zero, one or two uses. |

Why does [this example](../../tools/tests/fixtures/graded-bounded.hf)
need a bound of four when `n` appears only twice in `n + n`?

```hf
public definition Nat ScalePublishedBound(Nat n @ NatBound(4)) =>
    ((Nat x @ NatBound(2)) => x)(n + n);
```

The inner function takes `n + n` as its argument `x`. Its grade allows
two uses of `x`. The checker multiplies the two uses of `n` by that
allowance of two, even though this particular function uses `x` only
once. Change `NatBound(4)` to `NatBound(3)` and the check fails.

<a id="dependent-grade"></a>

## A vector length used only in types

[`Specialize`](../../tools/tests/fixtures/graded-dependent.hf) returns
a function that takes a vector of length `n + n` and returns a vector
of the same length.

```hf
public definition Fn(Vec<Nat, (n + n)> values @ NatExact(1)) -> Vec<Nat, (n + n)>
    Specialize(Nat n @ NatExact(0)) => PreserveLength()(n + n);
```

The function uses `values` once. The checker counts four uses of `n` in
types, two for each vector. Why does `NatExact(0)` still work?
`PreserveLength` needs the length only for the types. It returns the
vector without using the length in a calculation.

Even a grade of zero applies only to the resulting value. If computing
that value also writes a byte, the program must still perform the write.

<a id="graded-modal-types"></a>

## What is a graded modal type?

A graded modal type bundles a value with a rule for using it. Here
`T` is the type of the value inside the box and `q` is its grade.

```hf
record Box<T, grade q : NatExact>(T Value @ q);
```

In [`OpenTwo`](../../tools/tests/fixtures/graded-modal.hf), opening a
`Box<Nat, 2>` once requires exactly two uses of the number inside.
The function returns a pair. Its first part, `n + n`, uses the number
twice. Its second part is a function whose vector lengths depend on
`n`. Those lengths count only as uses in types.

<a id="grade-replay"></a>

## Replay the grade checks with Rocq

Run these commands from the repository root with the
[native tools](../../tools/README.md#native-tooling) installed.
Use `python3` on Linux or in WSL.

```shell
python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-dependent.hf Specialize
python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-bounded.hf ScalePublishedBound --domain NatBound
```

Compare the counts for `n`. In `Specialize`, it has four uses in types
and none in calculations. In `ScalePublishedBound`, it has no uses in
types and up to four in calculations.

Copy `graded-dependent.hf` to a new file. In `PreserveLength`, change
`Nat size @ NatExact(0)` to `Nat size @ NatExact(1)`. Run the first
command with your file's path. Checking `Specialize` now fails because
`PreserveLength` never uses `size` in a calculation.

<a id="browser-exercise"></a>

## Explore dependent indices in the browser

Open the [vector example](../index.html?example=vectors#playground)
and select **Run** in **Console**.
`Second()` returns `20`. Enter `Read(FZero<3>())` and run it with result
type `Nat` to see the mismatch between the supplied `Fin<4>` and required
`Fin<3>`. The browser lets you try [indices and lengths](../dependent-types/index.md).
Use the local tools above to check grades.

For the theory behind these examples, see Robert Atkey's paper on
[quantitative type theory](https://pureportal.strath.ac.uk/en/publications/the-syntax-and-semantics-of-quantitative-type-theory/)
and Orchard, Liepelt and Eades on
[graded modal types in Granule](https://kar.kent.ac.uk/74450/).
