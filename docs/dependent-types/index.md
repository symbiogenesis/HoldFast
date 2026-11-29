<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Dependent Types and Safe Vector Indexing | HoldFast -->
<!-- description: Learn dependent types by running a length-indexed vector example. Use Vec and Fin in the HoldFast Playground to see how a type checker rules out invalid indices. -->

# Dependent types by example

A dependent type can mention a value. In HoldFast, `Vec<Nat, 3>` describes a vector
of exactly three natural numbers, and `Fin<3>` describes an index below three. A
function that requires both types can rule out an out-of-bounds lookup during type
checking.

[Try safe vector indexing in your browser](../index.html?example=vectors#playground) ·
[See a dependent function signature](#dependent-functions)

<a id="indexed-vectors"></a>

## Length-indexed vectors and bounded indices

The first parameter of `Vec<T, n>` is a type, and the second is a natural number.
`VNil<T>()` has length zero. Each `VCons` prepends an element and increases the
length by one. `At` takes an index whose `Fin` bound matches the vector length.

```hf
module SafeLookup;

public definition Vec<Nat, 3> Samples() =>
    VCons(10, VCons(20, VCons(30, VNil<Nat>())));

public definition Nat Read(Fin<3> index) => At(Samples(), index);

public definition Nat Second() => Read(FSucc(FZero<1>()));
```

`FZero<k>()` represents zero in `Fin<k + 1>`. `FSucc` advances both the index and
its bound. In `Second()`, `FZero<1>()` starts at zero in `Fin<2>`, and `FSucc`
produces index one in `Fin<3>`. The same encoding appears in the
[Idris tutorial on indexed types](https://idris2.readthedocs.io/en/latest/tutorial/typesfuns.html).

<a id="try-indices"></a>

## Try a valid index and a mismatched bound

Open the [indexed vectors example](../index.html?example=vectors#playground) and
evaluate these expressions as `Nat` in the console.

| Expression | Result |
| --- | --- |
| `Read(FZero<2>())` | Returns `10`. The index is zero and its bound is three. |
| `Second()` | Returns `20`. The index is one and its bound is three. |
| `Read(FSucc(FSucc(FZero<0>())))` | Returns `30`. The index is two and its bound is three. |
| `Read(FZero<3>())` | Fails because the argument has type `Fin<4>` and `Read` requires `Fin<3>`. Even though both types contain zero, the argument must carry the required length. |

When the index comes from external input, the program must validate it before
establishing a bounded index. Once it has a `Fin<n>`, the caller can use it with a
`Vec<T, n>`.

<a id="dependent-functions"></a>

## Dependent functions preserve relationships

In the [dependent functions example](../index.html?example=dependent#playground),
the input and result of `Copy` share the same length. The type checker infers that
length from the argument. The relationship holds for every length accepted by the
definition.

```hf
public definition Vec<TElement, length>
    Copy<TElement, ghost Nat length>(Vec<TElement, length> values) => values;
```

The example also passes `length` explicitly to a function whose next argument
depends on it. In the local Playground, load the same example, change `length: 1`
to `length: 2` in `Preserved()`, and compile. The native checker rejects the
one-element vector where the call now requires a vector of length two.
[Launch the local Playground](../formal-verification/index.md#kernel-replay).

<a id="type-and-proof"></a>

## What the type tells you about the program

The signature of `Copy` gives you the returned vector's length. The lemma
`SameValue` also states that a specific call preserves the element `42`. The
browser evaluates these examples in its preview. Use the native elaborator and Rocq
for proof checking and replay.
[Follow the program verification example through Rocq](../formal-verification/index.md).

Dependent types describe relationships among values and types.
[Graded types](../graded-types/index.md) express how code may use its inputs.
[Borrow checking](../borrow-checking/index.md) tracks access to owned storage. The
[HoldFast elaborator guide](../tooling/elaboration-prototype.md) documents
supported indexed data, dependent functions, and proof terms.
