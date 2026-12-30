<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Dependent Types and Safe Vector Indexing | HoldFast -->
<!-- description: Learn dependent types by running a length-indexed vector example. Use Vec and Fin in the HoldFast Playground to see how a type checker rules out invalid indices. -->

# Dependent types by example

A dependent type can mention a value. Pairing a vector of three natural numbers
(`Vec<Nat, 3>`) with an index below three (`Fin<3>`) rules out out-of-bounds
lookups during type checking.

[Try safe vector indexing in your browser](../index.html?example=vectors#playground) ·
[See a dependent function signature](#dependent-functions)

<a id="indexed-vectors"></a>

## Length-indexed vectors and bounded indices

`Vec<T, n>` takes an element type and a natural length. `VNil<T>()` is empty.
`VCons` prepends an element and adds one to the length. `At` requires a `Fin`
index with that length as its bound.

```hf
module SafeLookup;

public definition Vec<Nat, 3> Samples() =>
    VCons(10, VCons(20, VCons(30, VNil<Nat>())));

public definition Nat Read(Fin<3> index) => At(Samples(), index);

public definition Nat Second() => Read(FSucc(FZero<1>()));
```

`FZero<k>()` is zero in `Fin<k + 1>`. `FSucc` advances both the index and bound.
In `Second()`, it turns zero in `Fin<2>` into one in `Fin<3>`. See the same encoding in the
[Idris tutorial on indexed types](https://idris2.readthedocs.io/en/latest/tutorial/typesfuns.html).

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
| `Read(FZero<3>())` | Refused. The argument has type `Fin<4>`, and `Read` requires `Fin<3>` even when the index value is zero. |

## Check a position once

Suppose the position comes from a file. You have a `Nat`, and `At` needs
a `Fin<3>`. In the local [Bounds library](../../examples/math-packages/helpers/v1/Bounds.hf),
`TryIndex(3, 1)` returns `Some(FSucc(FZero<1>()))`. Both `TryIndex(3, 3)`
and `TryIndex(0, 0)` return `None`.

If two columns have the same length, `ReadPair` checks the position once
and uses the resulting index for both reads. With columns `[10, 20, 30]`
and `[4, 5, 6]`, position one gives `Some(Columns(20, 5))`. If the second
column has four entries, the type checker refuses the call.
[How the library checks inputs](../tooling/elaboration-prototype.md#gathering-vector-elements)

Two values of `Fin<n>` can still select the same element. When one loan
permits a write, [borrowing two rows](../borrow-checking/index.md#disjoint-loans)
also requires evidence that their indices differ.

What if you need to find the index first? In the
[vector search](../index.html?example=iteration#playground),
`foreach (let item, let i in values)` supplies each element and its
position. Run `Find(Samples(), 9)`. The result is `3`, the length of
the vector. The function returns a `Nat` so it can report that miss.
A `Fin<3>` could only report a valid position.
[Collection loop rules](../language/first-release.md#sequence-models-and-iteration)

## Select several elements

Suppose you want the last sample, then the first, then the last again.
For the samples above, selecting positions `[2, 0, 2]` gives `[30, 10, 30]`.
The [Gather function](../../examples/math-packages/selection/v1/Selection.hf)
takes a `Vec<T, n>` of values and a `Vec<Fin<n>, m>` of positions.
Each position is valid for the input, and the result has type `Vec<T, m>`.
You can repeat a position because this function selects mathematical values.
It creates no loans into the input.

For a two-byte field, selecting positions `[1, 0]` reverses the byte order.
To check that doing it twice restores the original pair, run the
[proof audit](../tooling/authoring-tools.md#reviewing-a-checked-statement)
from a local checkout.

```console
python tools/run.py holdfast audit examples/math-packages/selection/v1/Selection.hf --show ReverseTwice
```

Use `python3` on Linux or in WSL.
[How Gather works](../tooling/elaboration-prototype.md#gathering-vector-elements)

<a id="dependent-functions"></a>

## Dependent functions preserve relationships

`Copy` preserves the length for every input. The type checker infers it from
the argument. [Dependent functions example](../index.html?example=dependent#playground)

```hf
public definition Vec<TElement, length>
    Copy<TElement, ghost Nat length>(Vec<TElement, length> values) => values;
```

The example also passes `length` explicitly to a function whose next argument
depends on it. In the local Playground, load **Dependent functions & length
proofs**. Change `length: 1` to `length: 2` in `Preserved()` and select
**Compile**. **Problems** reports that the argument has one element where the
call expects two.
[Launch the local Playground](../tooling/playground.md#scope-and-launch)

<a id="type-and-proof"></a>

## What the type tells you about the program

`Copy`'s signature fixes the output length. A function with that signature
could reorder the elements. For this one-element example, `SameValue` also
proves that the returned element is `42`. Run `PreservedValue()` in the
browser to see the value, or compile locally and replay the proof in Rocq.
[Follow the program verification example through Rocq](../formal-verification/index.md).

[Graded types](../graded-types/index.md) specify input usage.
[Borrow checking](../borrow-checking/index.md) tracks access to owned storage.
The [HoldFast elaborator guide](../tooling/elaboration-prototype.md) covers
supported indexed data, dependent functions and proof terms.
