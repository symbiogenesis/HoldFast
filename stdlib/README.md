# HoldFast standard library

Each package declares its revision in `holdfast-package.toml`.
The library uses the [mathematical package target](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
Some operations also support native execution. The
[first-release catalog](../docs/language/first-release.md#public-standard-library)
describes the full release requirements.

## Find a module

Start with the subject directory. A package name identifies the dependency
in your manifest. The module name identifies the import in your program.
For example, `collections/fenwick-tree/FenwickTree.hf` belongs to
`fenwick-tree` and declares `Collections.FenwickTree`. Use its short name
after importing it, as in `FenwickTree.PrefixSum(in tree, limit)`.

- [Core](#core) covers values, ranges, checked arithmetic, text and byte order.
- [Collections](#collections) operate on caller-owned buffers.
- [Sequences](#sequences) covers slicing, searching, selection, sorting and checksums.
- [Math](#mathematical-models-and-proofs) provides reusable models and proofs.
- [Tensor](#tensor-shapes) and [Graded](#graded-terms) cover dimensions, types and variable use.

## Core

| Package | Modules and operations |
| --- | --- |
| [ranges](core/ranges/holdfast-package.toml) | [Core.Ranges](core/ranges/Ranges.hf) defines half-open ranges, intersections, minimum and maximum. Its laws cover empty ranges, splits, offsets and order. |
| [values](core/values/holdfast-package.toml) | [Core.Values](core/values/Values.hf) transforms and chains optional values and results. |
| [bounds](core/bounds/holdfast-package.toml) | [Core.Bounds](core/bounds/Bounds.hf) checks vector indices and divisors. |
| [arena-placement](core/arena-placement/holdfast-package.toml) | [ArenaPlacement](core/arena-placement/ArenaPlacement.hf) checks buffer placements, exclusive access tickets and byte offsets. Its single-part module name lets the [pure compiler](../docs/tooling/pure-prototype.md#source-fragment) translate the same source for the [placement proofs](../docs/assurance/arena-placement.md#proof-and-checks). |
| [text](core/text/holdfast-package.toml) | [Core.Text](core/text/Text.hf) checks UTF-8 slices and appends a decimal field to a bounded builder. |
| [uint16-codec](core/uint16-codec/holdfast-package.toml) | [Core.UInt16Codec](core/uint16-codec/UInt16Codec.hf) reads, writes and swaps 16-bit words. |
| [uint32-codec](core/uint32-codec/holdfast-package.toml) | [Core.UInt32Codec](core/uint32-codec/UInt32Codec.hf) reads and writes a little-endian `u32` in the first four bytes of a span. The caller proves those bytes are available. |

## Collections

| Package | Modules and operations |
| --- | --- |
| [bounded-collections](collections/bounded-collections/holdfast-package.toml) | [Collections.Bytes](collections/bounded-collections/Bytes.hf) implements bounded vectors, FIFO queues, maps, sets and counting. [Collections.Deque](collections/bounded-collections/Deque.hf) extends the FIFO with operations at both ends. [Collections.PriorityQueue](collections/bounded-collections/PriorityQueue.hf) pairs byte priorities with byte payloads. [Collections.HashMap](collections/bounded-collections/HashMap.hf) stores 32-bit keys and values. |
| [fenwick-tree](collections/fenwick-tree/holdfast-package.toml) | [Collections.FenwickTree](collections/fenwick-tree/README.md) builds a Fenwick tree in place, updates counts, queries ranges and selects an observation by rank. The [median client](../examples/library-clients/quantiles/Quantiles.hf) uses four bytes of storage per bin. |
| [key-policies](collections/key-policies/holdfast-package.toml) | [Collections.KeyPolicies](collections/key-policies/KeyPolicies.hf) derives equality and bucket selection from the same projection. |

The [hash map](collections/bounded-collections/HashMap.hf) and [Fenwick tree](collections/fenwick-tree/FenwickTree.hf)
both pass four-byte slices to `Core.UInt32Codec`. The map chooses which key or
value to access. The tree computes the offset of a node. Neither operation
requires a word-aligned address.

See [bounded collections](../docs/tooling/bounded-collections.md) for storage
requirements, examples and how each operation handles an empty or full buffer.

## Sequences

| Package | Modules and operations |
| --- | --- |
| [byte-sequences](sequences/byte-sequences/holdfast-package.toml) | [Sequences.Order](sequences/byte-sequences/Order.hf) models slices. [Sequences.Search](sequences/byte-sequences/Search.hf) scans bytes and searches sorted byte spans. [Sequences.PairedSort](sequences/byte-sequences/PairedSort.hf) sorts up to three key and payload pairs and guarantees that equal keys retain their payload order. |
| [sorted-ranges](sequences/sorted-ranges/holdfast-package.toml) | [Sequences.SortedRanges](sequences/sorted-ranges/README.md) finds both ends of a run of equal bytes and counts matches with at most two binary searches. |
| [word-search](sequences/word-search/holdfast-package.toml) | [Sequences.WordSearch](sequences/word-search/WordSearch.hf) finds the first position whose value is at least the key in sorted `i64` and `usize` spans. The [proofs](../tools/rocq/lower_bound_words.v) cover both word types. |
| [selection](sequences/selection/holdfast-package.toml) | [Sequences.Selection](sequences/selection/Selection.hf) gathers vector elements by checked indices and proves that reversing a pair twice restores it. |
| [checksum](sequences/checksum/holdfast-package.toml) | [Sequences.StreamingChecksum](sequences/checksum/StreamingChecksum.hf) updates a rolling byte checksum and combines summaries of adjacent chunks in order. |

## Mathematical models and proofs

These packages let clients reuse a definition or apply a theorem across a
[package boundary](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
For example, the [shift roster](../examples/library-clients/roster/Shifts.hf)
uses `Math.Maps.ReadOutside` twice to prove that hours outside two shifts
keep their previous assignments.

| Package | What it provides | Example |
| --- | --- | --- |
| [matrices](math/matrices/holdfast-package.toml) | [Math.Matrices](math/matrices/README.md) checks the shared dimension of a contraction and proves that transpose and conversion can move through the reduction. | [Count two-hop paths](../examples/library-clients/connections/Connections.hf) |
| [queues](math/queues/holdfast-package.toml) | [Math.Queues](math/queues/README.md) proves FIFO order, batch insertion and an amortized work bound along one sequence of versions. | [Schedule tasks and retries](../examples/library-clients/worklist/Worklist.hf) |
| [tries](math/tries/holdfast-package.toml) | [Math.Tries](math/tries/README.md) supports exact and longest-prefix lookup. Changing a binding preserves every other exact binding, including descendants. | [Withdraw a route](../examples/library-clients/routing/Table.hf) |
| [finite-maps](math/finite-maps/holdfast-package.toml) | [Math.Maps](math/finite-maps/Maps.hf) reads and updates values over a fixed range of natural keys. A range update preserves the size and all entries outside the range. | [Apply a sequence of edits](../examples/library-clients/edits/Edits.hf) |
| [chains](math/chains/holdfast-package.toml) | [Math.Chains](math/chains/Chains.hf) counts, joins and folds chains. The queue and demand-vector packages share its length function. A fold can resume after any prefix. | [Continue a checksum](../examples/library-clients/digest/Digest.hf) |
| [arithmetic](math/arithmetic/holdfast-package.toml) | [Math.Arithmetic](math/arithmetic/Arithmetic.hf) checks grid bounds and recovers coordinates. [Math.TriangularNumbers](math/arithmetic/TriangularNumbers.hf) defines triangular sums and proves how to split them. | Wrap a grid index or reduce a checksum with [Math.NumberTheory](math/arithmetic/NumberTheory.hf) |
| [divisibility](math/divisibility/holdfast-package.toml) | [Math.Divisibility](math/divisibility/Divisibility.hf) proves that divisibility is transitive and that a common divisor divides the sum. It also supplies a quotient and remainder for a positive divisor. | [Pack an extended order](../examples/library-clients/packing/Batches.hf) |
| [grid-traversal](math/grid-traversal/holdfast-package.toml) | [Math.GridTraversal](math/grid-traversal/GridTraversal.hf) derives a traversal count from the row and column steps. | [Bound a clipped scan](../examples/library-clients/raster/Scan.hf) |
| [dispatch](math/dispatch/holdfast-package.toml) | [Math.Dispatch](math/dispatch/Dispatch.hf) proves work bounds under reservation and transfer rules. | [Budget two jobs](../examples/library-clients/schedule/Pair.hf) |
| [simulation](math/simulation/holdfast-package.toml) | [Math.Simulation](math/simulation/Simulation.hf) proves that two transitions preserve a relation over any finite number of steps. | [Compare cursor representations](../examples/library-clients/cursor/Offset.hf) |

The offline reference indexes `finite-maps` v1. Its [upgrade review](../docs/language/first-release.md#offline-upgrade-reviews)
also checks the roster against the [v2 implementation](math/finite-maps/v2/Maps.hf).

## Graded terms and tensor shapes

The [structural induction proofs](../docs/tooling/elaboration-prototype.md#structural-induction)
relate these modules to the graded calculus. Try [comparing two vector lengths](../examples/library-clients/shape-conversion/Rows.hf)
or [checking which variables a closure captures](../examples/library-clients/weakening/Weakening.hf).

### Tensor shapes

| Package | Modules and laws |
| --- | --- |
| [indices](tensor/indices/holdfast-package.toml) | [Tensor.Indices](tensor/indices/Indices.hf) simplifies natural-number expressions and proves that evaluation gives the same result. |
| [conversion](tensor/conversion/holdfast-package.toml) | [Tensor.Conversion](tensor/conversion/Conversion.hf) defines `SameNormalForm` for the shape checker and proves that a match implies equal lengths. |
| [index-usage](tensor/index-usage/holdfast-package.toml) | [Tensor.IndexUsage](tensor/index-usage/IndexUsage.hf) counts references in dimension expressions and proves when a substitution can be skipped. |
| [type-usage](tensor/type-usage/holdfast-package.toml) | [Tensor.Types](tensor/type-usage/Types.hf) extends reference counts and substitution to vectors, boxes and function types. |
| [shape-equivalence](tensor/shape-equivalence/holdfast-package.toml) | [Tensor.Equivalence](tensor/shape-equivalence/Equivalence.hf) compares shapes and proves that a match preserves every interpreted dimension. |
| [typing](tensor/typing/holdfast-package.toml) | [Tensor.Typing](tensor/typing/Typing.hf) computes variable use counts and checks that type conversion preserves both demand rows. |

### Graded terms

| Package | Modules and laws |
| --- | --- |
| [demands](graded/demands/holdfast-package.toml) | [Graded.Demands](graded/demands/Demands.hf) builds, adds and scales vectors of use counts. |
| [contexts](graded/contexts/holdfast-package.toml) | [Graded.Contexts](graded/contexts/Contexts.hf) inserts an unused slot or replaces a slot with the demands of a substitution. |
| [renaming](graded/renaming/holdfast-package.toml) | [Graded.Renaming](graded/renaming/Renaming.hf) renames free variables under binders and proves identity and composition. |
| [substitution](graded/substitution/holdfast-package.toml) | [Graded.Substitution](graded/substitution/Substitution.hf) substitutes without capturing free variables and proves that removing a fresh slot undoes weakening. |
| [erasure](graded/erasure/holdfast-package.toml) | [Graded.Erasure](graded/erasure/Erasure.hf) removes annotations and boxes and checks when a pure value can be discarded. |
| [graded-evaluation](graded/graded-evaluation/holdfast-package.toml) | [Graded.Evaluation](graded/graded-evaluation/Evaluation.hf) distinguishes values, faults and exhausted fuel. The [evaluation examples](../examples/library-clients/evaluation/Observations.hf) exercise all three outcomes. |

## Import a package

The [encoding example](../examples/library-clients/encoding/holdfast-package.toml)
declares the dependency for optional values alongside its text and codec dependencies.

```toml
[dependencies]
values = "v1"
```

In [Client.Encoding](../examples/library-clients/encoding/Encoding.hf),
an optional index selects a word. If either the index or the word is
missing, the caller gets the fallback. A stored zero stays zero.

```hf
import Core.Values { Option, LookupU16, BindOption, OptionOr };

public definition u16 FieldOr(Seq<u16> words, Option<Nat> index, u16 fallback) => OptionOr(BindOption(index, i => LookupU16(words, i)), fallback);
```

For a second optional source, use `FirstSome(primary, backup)` before
`OptionOr`. A present zero takes priority over the backup. The
[prefix map](math/tries/Tries.hf) uses the same rule to prefer the deepest route
and applies `FirstSomeAssociative` to prove that grouping fallbacks preserves that choice.

From the repository root with the [native tools](../tools/README.md#native-tooling),
lock the example and replay its proofs. Use `python3` on Linux or in WSL.

```console
python tools/run.py holdfast-parser lock-package . encoding v1 --output encoding.lock
python tools/run.py holdfast-parser check-assurance . encoding.lock --preset safe --replay-rocq
```

The [checkout workspace](../holdfast-workspace.toml) lists the six library
directories and `examples/library-clients`. Regenerate the lock after moving
a package, changing an import or editing a dependency. To check a library
package alone, use the [standalone workspace](holdfast-workspace.toml).

```console
python tools/run.py holdfast-parser lock-package stdlib values v1 --output values.lock
python tools/run.py holdfast-parser build-package stdlib values.lock
```

## Use the library in another workspace

Copy this directory into your project as `stdlib/`. Put your client in
`packages/<name>/` and create `holdfast-workspace.toml` at the
project root.

```toml
roots = [
    "stdlib/core", "stdlib/collections", "stdlib/sequences",
    "stdlib/math", "stdlib/tensor", "stdlib/graded", "packages",
]
```

Pass that root as the workspace to the package tools. Declare direct
dependencies and [import](../docs/language/first-release.md#modules-and-packages)
each module you use. For example, `byte-sequences` depends on `ranges`. Declare
both if your code also imports `Core.Ranges` directly.

To import `Sequences.WordSearch` for `i64` or `usize` spans, declare `word-search = "v1"`.
The [native client check](../docs/tooling/tooling-protocols.md#locked-client-isolation)
compares the C output of every executable module in a package. Keeping
word searches separate lets byte clients use `byte-sequences` with the current
byte-span backend.

The [offline reference](../docs/tooling/authoring-tools.md#offline-library-reference)
indexes the public declarations, proofs and example callers. Search by
name, signature, effect or contract.

## Naming conventions

Follow the [HoldFast naming rules](../docs/language/reference.md#lexical-structure).
Use lowercase package names separated by hyphens. A package name must be
unique across all [workspace roots](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
Keep alternate revisions under the same package, as in `math/finite-maps/v2/`.

- Use the subject as the namespace and the file stem as the module name.
  Keep modules in PascalCase, such as `Sequences.WordSearch`.
- Name a type for the value it represents, such as `IndexRange`. Name
  an operation for what it does, such as `SelectByRank`. Include the
  width when it distinguishes operations, as in `ReadLittleEndian32`.
- Start a law with the operation or property it explains. For example,
  `MapOptionNone` describes one case and `AppendAssociative` states a law.
- Use camelCase for value parameters and locals. Use `start` and `limit`
  for half-open ranges, `index` for a position and `count` for a quantity.
  Short mathematical variables work well for local indices and type parameters.
