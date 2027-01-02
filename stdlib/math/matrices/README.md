# Matrices with typed axes

[**Math.Matrices**](Matrices.hf) represents a matrix by a function from a
row and a column to a value. The [mathematical target](../../../docs/tooling/elaboration-prototype.md#locked-mathematical-packages)
can check a new view or an identity between views without allocating a
second rectangular array.

`FromRows` takes a `Vec<Vec<T, n>, m>` to a `Matrix<Fin<m>, Fin<n>, T>`.
A call to `Cell` needs an index of the right type for each axis. Use
[TryIndex](../../core/bounds/Bounds.hf) to check a natural index, or give an
axis a domain type such as a union of station names. `Transpose`
exchanges the two types. `Select` can repeat or reorder positions and
`Map` changes what each cell returns.

## Count connections

Suppose each source can reach some of three hubs, and each hub serves
some destinations. The [connections client](../../../examples/library-clients/connections/Connections.hf)
represents the edges with two Boolean matrices.

| Source | Hubs it can reach | Paths to destination 0 | Paths to destination 1 |
| --- | --- | --- | --- |
| 0 | 0 and 2 | 2 | 1 |
| 1 | 1 | 0 | 1 |

Hub 0 serves both destinations, hub 1 serves only destination 1 and hub 2
serves only destination 0. Read one answer with
`Cell(Via(incoming, outgoing), source, destination)`. The type checker
requires the two hub axes to have the same size. Each outer axis keeps its
own type.

`Multiply` computes natural-number products. `Contract` generalizes
the inner product to two element types and an accumulator, all of which
can differ. It starts with a seed and processes the shared axis in
ascending order. `Via` adds one when both edges exist. `Counts` proves
that this agrees with converting the Boolean matrices to zeroes and ones
and then multiplying. The client also checks the order of the three steps
using a base-four accumulator, where order changes the answer.

## Which transformations are safe?

| Law | Guarantee at every requested cell |
| --- | --- |
| `TransposeTwice` and `SelectComposition` | Two transposes cancel. Two index selections compose. |
| `ContractMappedInputs` | Converting both inputs inside the step preserves the result. |
| `TransposeContract` | Transposing a contraction exchanges the inputs and flips the two element arguments to the step. The accumulator still moves forward. |
| `ContractEmptyAxis` and `FoldStepCount` | Width zero returns the seed. Counting one tick per step gives exactly the width in additional ticks. |

For width `k`, a requested cell uses `k` steps. Work inside each step
includes reading both operands, which can themselves be computed views.
Repeated requests can repeat work. These are mathematical operations and
identities. The proofs make no claims about native layout or execution time.
For background on composing index and value functions, see
[Rey and Paruchuri's tensor model](https://arxiv.org/abs/2611.10855).
The finite axes use length-indexed vectors like those in
[Idris 2](https://idris-lang.org/Idris2/base/docs/Data.Vect.html).

From the checkout root, [lock and replay](../../README.md#import-a-package)
`connections` v1. The [focused tests](../../../tools/tests/test_holdfast_matrices.py)
also check rejection of incompatible axes, a skipped step and wrong answers.
