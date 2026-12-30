<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Dependent Types and Safe Vector Indexing | HoldFast -->
<!-- description: Learn dependent types by running a length-indexed vector example. Use Vec and Fin in the HoldFast Playground to see how a type checker rules out invalid indices. -->

# Dependent types by example

A dependent type can include a value, such as the length of a vector.
If a vector has three elements, the only valid positions are 0, 1 and 2.
HoldFast can check that rule before your code runs.

[Try safe vector indexing in your browser](../index.html?example=vectors#playground) ·
[See a dependent function signature](#dependent-functions)

<a id="indexed-vectors"></a>

## Length-indexed vectors and bounded indices

In `Vec<T, n>`, `T` is the element type and `n` is the length.
Start with an empty vector, `VNil<T>()`. Each `VCons` adds one element
at the front. To read an element with `At`, supply an index of type
`Fin<n>`, a position below `n`.

```hf
module SafeLookup;

public definition Vec<Nat, 3> Samples() =>
    VCons(10, VCons(20, VCons(30, VNil<Nat>())));

public definition Nat Read(Fin<3> index) => At(Samples(), index);

public definition Nat Second() => Read(FSucc(FZero<1>()));
```

`Samples()` builds `[10, 20, 30]`. In `Second()`, `FZero<1>()` starts
at position 0 in `Fin<2>`. The 1 counts how many positions come after
zero. `FSucc` increases both the position and the bound by one, giving
position 1 in `Fin<3>`. The [Idris tutorial](https://idris2.readthedocs.io/en/latest/tutorial/typesfuns.html)
uses the same idea.

<a id="try-indices"></a>

## Try a valid index and a mismatched bound

Open the [indexed vectors example](../index.html?example=vectors#playground).
In **Console**, enter an expression, set **Result type** to `Nat`, and select
**Run**. You can also select a suggested expression to run it immediately.

| Expression | Result |
| --- | --- |
| `Read(FZero<2>())` | `10` at index zero in `Fin<3>`. |
| `Second()` | `20` at index one in `Fin<3>`. |
| `Read(FSucc(FSucc(FZero<0>())))` | `30` at index two in `Fin<3>`. |
| `Read(FZero<3>())` | Rejected. Position zero is valid, but the index has type `Fin<4>` and `Read` needs `Fin<3>`. |

## Check a position once

Suppose a file gives you a position as a number (`Nat`). To read one of
three elements, use `TryIndex` from the local [Bounds library](../../examples/math-packages/helpers/v1/Bounds.hf).
`TryIndex(3, 1)` returns a valid index wrapped in `Some`.
`TryIndex(3, 3)` returns `None` because position 3 is past the end.

If two columns have the same length, `ReadPair` checks the position once
and uses the resulting index for both reads. With columns `[10, 20, 30]`
and `[4, 5, 6]`, position one gives `Some(Columns(20, 5))`. If the second
column has four entries, the type checker rejects the call.

Two values of `Fin<n>` can still select the same element. When one loan
permits a write, [borrowing two rows](../borrow-checking/index.md#disjoint-loans)
also requires evidence that their indices differ.

What if you need to find the index first? In the
[vector search](../index.html?example=iteration#playground),
the samples are `[3, 7, 7]`. The loop supplies each element and its
position. Run `Find(Samples(), 9)`. The result is `3`, the length of
the vector. The function returns a `Nat` so it can report that miss.
A `Fin<3>` could only report a valid position.

## Select several elements

Suppose you want the last sample, then the first, then the last again.
For the samples above, selecting positions `[2, 0, 2]` gives `[30, 10, 30]`.
The [Gather function](../../examples/math-packages/selection/v1/Selection.hf)
takes a `Vec<T, n>` of values and a `Vec<Fin<n>, m>` of positions.
Each position is valid for the input, and the result has type `Vec<T, m>`.
You can repeat a position because the function returns values without
borrowing from the input.

For a two-byte field, selecting positions `[1, 0]` reverses the byte order.
To check that doing it twice restores the original pair, run the
[proof audit](../tooling/authoring-tools.md#reviewing-a-checked-statement)
from a local checkout.

```console
python tools/run.py holdfast audit examples/math-packages/selection/v1/Selection.hf --show ReverseTwice
```

Use `python3` on Linux or in WSL.

<a id="dependent-functions"></a>

## Dependent functions preserve relationships

In the [dependent functions example](../index.html?example=dependent#playground),
`Copy` uses the same `length` in its input and output types. HoldFast
works out that length from the argument.

```hf
public definition Vec<TElement, length>
    Copy<TElement, ghost Nat length>(Vec<TElement, length> values) => values;
```

In the [local Playground](../tooling/playground.md#scope-and-launch),
load **Dependent functions & length proofs**. In `Preserved()`, change
`length: 1` to `length: 2` and select **Compile**. **Problems** reports
that the function now expects two elements and received only one.

<a id="type-and-proof"></a>

## What the type tells you about the program

A function could reorder a vector and still keep its length. To check
what comes back in the one-element example, run `PreservedValue()` in
the browser. The result is `42`. Follow the [vector proof](../formal-verification/index.md#lemma-example)
to see how `SameValue` proves that claim.
