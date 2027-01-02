# HoldFast standard library

Each package declares its revision in `holdfast-package.toml`.
The library uses the [mathematical package target](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
Some operations also support native execution. The
[first-release catalog](../docs/language/first-release.md#public-standard-library)
describes the full release requirements.

| Package | Modules and operations |
| --- | --- |
| [common](common/holdfast-package.toml) | [Math.Common](common/Common.hf) defines half-open ranges, intersections, minimum and maximum. Its laws cover empty ranges, splits, offsets and order. |
| [helpers](helpers/holdfast-package.toml) | [Math.Values](helpers/Values.hf) transforms and chains optional values and results. [Math.Bounds](helpers/Bounds.hf) checks vector indices and divisors. [Math.Wire](helpers/Wire.hf) reads, writes and swaps 16-bit words. [Math.Text](helpers/Text.hf) checks UTF-8 slices and appends a decimal byte to a bounded builder. |
| [wire32](wire32/holdfast-package.toml) | [Math.Wire32](wire32/Wire32.hf) reads and writes a little-endian `u32` in the first four bytes of a span. The caller proves those bytes are available. |
| [key-policies](key-policies/holdfast-package.toml) | [Math.Keys](key-policies/Keys.hf) derives equality and bucket selection from the same projection. |
| [selection](selection/holdfast-package.toml) | [Math.Selection](selection/Selection.hf) gathers vector elements by checked indices and proves that reversing a pair twice restores it. |
| [sequences](sequences/holdfast-package.toml) | [Sequences.Order](sequences/Order.hf) models slices. [Sequences.Search](sequences/Search.hf) scans bytes and searches sorted byte spans. [PairedSort](sequences/PairedSort.hf) sorts up to three key and payload pairs and guarantees that equal keys retain their payload order. |
| [word-search](word-search/holdfast-package.toml) | [LowerBound](word-search/LowerBound.hf) finds the first position whose value is at least the key in sorted `i64` and `usize` spans. The [proofs](../tools/rocq/lower_bound_words.v) cover both word types. |
| [checksum](checksum/holdfast-package.toml) | [StreamingChecksum](checksum/StreamingChecksum.hf) updates a rolling byte checksum and combines summaries of adjacent chunks in order. |
| [collections](collections/holdfast-package.toml) | [Collections.Bytes](collections/Bytes.hf) implements bounded vectors, FIFO queues, maps, sets and counting. [Collections.Deque](collections/Deque.hf) extends the FIFO with operations at both ends. [Collections.PriorityQueue](collections/PriorityQueue.hf) pairs byte priorities with byte payloads. [Collections.HashMap](collections/HashMap.hf) stores 32-bit keys and values. |
| [cuts](cuts/holdfast-package.toml) | [Sequences.Cuts](cuts/README.md) finds both ends of a run of equal bytes and counts matches with at most two binary searches. |
| [rank](rank/holdfast-package.toml) | [Collections.Rank](rank/README.md) builds a Fenwick tree in place, updates counts, queries ranges and selects an observation by rank. The [median client](../examples/math-packages/quantiles/Quantiles.hf) uses four bytes of storage per bin. |

The [hash map](collections/HashMap.hf) and [Fenwick tree](rank/Rank.hf)
both pass four-byte slices to `Math.Wire32`. The map chooses which key or
value to access. The tree computes the offset of a node. Neither operation
requires a word-aligned address.

See [bounded collections](../docs/tooling/bounded-collections.md) for storage
requirements, examples and how each operation handles an empty or full buffer.

## Mathematical models and proofs

These packages let clients reuse a definition or apply a theorem across a
[package boundary](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
For example, the [shift roster](../examples/math-packages/roster/Shifts.hf)
uses `Math.Maps.ReadOutside` twice to prove that hours outside two shifts
keep their previous assignments.

| Package | What it provides | Example |
| --- | --- | --- |
| [matrices](matrices/holdfast-package.toml) | [Math.Matrices](matrices/README.md) checks the shared dimension of a contraction and proves that transpose and conversion can move through the reduction. | [Count two-hop paths](../examples/math-packages/connections/Connections.hf) |
| [queues](queues/holdfast-package.toml) | [Math.Queues](queues/README.md) proves FIFO order, batch insertion and an amortized work bound along one sequence of versions. | [Schedule tasks and retries](../examples/math-packages/worklist/Worklist.hf) |
| [tries](tries/holdfast-package.toml) | [Math.Tries](tries/README.md) supports exact and longest-prefix lookup. Changing a binding preserves every other exact binding, including descendants. | [Withdraw a route](../examples/math-packages/routing/Table.hf) |
| [finite-maps](finite-maps/holdfast-package.toml) | [Math.Maps](finite-maps/Maps.hf) reads and updates values over a fixed range of natural keys. A range update preserves the size and all entries outside the range. | [Apply a sequence of edits](../examples/math-packages/edits/Edits.hf) |
| [chunks](chunks/holdfast-package.toml) | [Math.Chunks](chunks/Chunks.hf) counts, joins and folds chains. The queue and demand-vector packages share its length function. A fold can resume after any prefix. | [Continue a checksum](../examples/math-packages/digest/Digest.hf) |
| [arithmetic](arithmetic/holdfast-package.toml) | [Arithmetic](arithmetic/Arithmetic.hf) checks grid bounds and recovers coordinates. [Induction](arithmetic/Induction.hf) defines triangular sums and proves how to split them. | [Wrap a grid index or reduce a checksum](arithmetic/NumberTheory.hf) |
| [divisibility](divisibility/holdfast-package.toml) | [Math.Divisibility](divisibility/Divisibility.hf) proves that divisibility is transitive and that a common divisor divides the sum. It also supplies a quotient and remainder for a positive divisor. | [Pack an extended order](../examples/math-packages/packing/Batches.hf) |
| [walk](walk/holdfast-package.toml) | [Math.Walk](walk/Walk.hf) derives a traversal count from the row and column steps. | [Bound a clipped scan](../examples/math-packages/raster/Scan.hf) |
| [dispatch](dispatch/holdfast-package.toml) | [Math.Dispatch](dispatch/Dispatch.hf) proves work bounds under reservation and transfer rules. | [Budget two jobs](../examples/math-packages/schedule/Pair.hf) |
| [simulation](simulation/holdfast-package.toml) | [Math.Simulation](simulation/Simulation.hf) proves that two transitions preserve a relation over any finite number of steps. | [Compare cursor representations](../examples/math-packages/cursor/Offset.hf) |
| [indices](indices/holdfast-package.toml) | [Math.Indices](indices/Indices.hf) simplifies natural-number expressions and proves that evaluation gives the same result. | [Compare tensor dimensions](conversion/Conversion.hf) |
| [demands](demands/holdfast-package.toml) | [Math.Demands](demands/Demands.hf) builds, adds and scales vectors of use counts. | [Count references to slots](usage/Usage.hf) |
| [contexts](contexts/holdfast-package.toml) | [Math.Contexts](contexts/Contexts.hf) inserts an unused slot or replaces a slot with the demands of a substitution. | [Track uses under binders](../examples/math-packages/bindings/Bindings.hf) |

The offline reference indexes `finite-maps` v1. Its [upgrade review](../docs/language/first-release.md#offline-upgrade-reviews)
also checks the roster against the [v2 implementation](finite-maps/v2/Maps.hf).

### Graded terms and tensor shapes

The [structural induction proofs](../docs/tooling/elaboration-prototype.md#structural-induction)
relate these modules to the graded calculus. Try [comparing two vector lengths](../examples/math-packages/shape-conversion/Rows.hf)
or [checking which variables a closure captures](../examples/math-packages/weakening/Weakening.hf).

| Package | Modules and laws |
| --- | --- |
| [conversion](conversion/holdfast-package.toml) | [Tensor.Conversion](conversion/Conversion.hf) defines `SameNormalForm` for the shape checker and proves that a match implies equal lengths. |
| [usage](usage/holdfast-package.toml) | [Tensor.Usage](usage/Usage.hf) counts references in dimension expressions and proves when a substitution can be skipped. |
| [type-usage](type-usage/holdfast-package.toml) | [Tensor.Types](type-usage/Types.hf) extends reference counts and substitution to vectors, boxes and function types. |
| [shape-equivalence](shape-equivalence/holdfast-package.toml) | [Tensor.Equivalence](shape-equivalence/Equivalence.hf) compares shapes and proves that a match preserves every interpreted dimension. |
| [typing](typing/holdfast-package.toml) | [Tensor.Typing](typing/Typing.hf) computes variable use counts and checks that type conversion preserves both demand rows. |
| [renaming](renaming/holdfast-package.toml) | [Graded.Renaming](renaming/Renaming.hf) renames free variables under binders and proves identity and composition. |
| [substitution](substitution/holdfast-package.toml) | [Graded.Substitution](substitution/Substitution.hf) substitutes without capturing free variables and proves that removing a fresh slot undoes weakening. |
| [erasure](erasure/holdfast-package.toml) | [Graded.Erasure](erasure/Erasure.hf) removes annotations and boxes and checks when a pure value can be discarded. |
| [graded-eval](graded-eval/holdfast-package.toml) | [Graded.Evaluation](graded-eval/Evaluation.hf) distinguishes values, faults and exhausted fuel. The [evaluation examples](../examples/math-packages/evaluation/Observations.hf) exercise all three outcomes. |

## Import a package

The [encoding example](../examples/math-packages/encoding/holdfast-package.toml)
declares the package and revision it needs.

```toml
[dependencies]
helpers = "v1"
```

In [Client.Encoding](../examples/math-packages/encoding/Encoding.hf),
an optional index selects a word. If either the index or the word is
missing, the caller gets the fallback. A stored zero stays zero.

```hf
import Math.Values { Option, Lookup, BindOption, OptionOr };

public definition u16 FieldOr(Seq<u16> words, Option<Nat> index, u16 fallback) => OptionOr(BindOption(index, i => Lookup(words, i)), fallback);
```

For a second optional source, use `FirstSome(primary, backup)` before
`OptionOr`. A present zero takes priority over the backup. The
[prefix map](tries/Tries.hf) uses the same rule to prefer the deepest route
and applies `FirstSomeChain` to prove that grouping fallbacks preserves that choice.

From the repository root with the [native tools](../tools/README.md#native-tooling),
lock the example and replay its proofs. Use `python3` on Linux or in WSL.

```console
python tools/run.py holdfast-parser lock-package . encoding v1 --output encoding.lock
python tools/run.py holdfast-parser check-assurance . encoding.lock --preset safe --replay-rocq
```

The [checkout workspace](../holdfast-workspace.toml) lists both `stdlib` and
`examples/math-packages`. Regenerate the lock if a package moves between
these roots. To check a library package alone, use `stdlib` as the workspace
in both commands.

```console
python tools/run.py holdfast-parser lock-package stdlib helpers v1 --output helpers.lock
python tools/run.py holdfast-parser build-package stdlib helpers.lock
```

## Use the library in another workspace

Copy this directory into your project as `stdlib/`. Put your client in
`packages/<name>/` and create `holdfast-workspace.toml` at the
project root.

```toml
roots = ["stdlib", "packages"]
```

Pass that root as the workspace to the package tools. Declare direct
dependencies and [import](../docs/language/first-release.md#modules-and-packages)
each module you use. For example, `sequences` depends on `common`. Declare
both if your code also imports `Math.Common` directly.

To import `LowerBound` for `i64` or `usize` spans, declare `word-search = "v1"`.
The [native client check](../docs/tooling/tooling-protocols.md#locked-client-isolation)
compares the C output of every executable module in a package. Keeping
word searches separate lets byte clients use `sequences` with the current
byte-span backend.

The [offline reference](../docs/tooling/authoring-tools.md#offline-library-reference)
indexes the public declarations, proofs and example callers. Search by
name, signature, effect or contract.
