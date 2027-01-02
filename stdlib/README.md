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
| [key-policies](key-policies/holdfast-package.toml) | [Math.Keys](key-policies/Keys.hf) derives equality and bucket selection from the same projection. |
| [selection](selection/holdfast-package.toml) | [Math.Selection](selection/Selection.hf) gathers vector elements by checked indices and proves that reversing a pair twice restores it. |
| [sequences](sequences/holdfast-package.toml) | [Sequences.Order](sequences/Order.hf) models slices. [Sequences.Search](sequences/Search.hf) scans bytes and searches sorted spans. [PairedSort](sequences/PairedSort.hf) stably sorts up to three key and payload pairs. |
| [collections](collections/holdfast-package.toml) | [Collections.Bytes](collections/Bytes.hf) implements bounded vectors, FIFO queues, maps, sets and counting. [Collections.Deque](collections/Deque.hf) extends the FIFO with operations at both ends. [Collections.PriorityQueue](collections/PriorityQueue.hf) pairs byte priorities with byte payloads. [Collections.HashMap](collections/HashMap.hf) stores 32-bit keys and values. |

See [bounded collections](../docs/tooling/bounded-collections.md) for storage
requirements, examples and how each operation handles an empty or full buffer.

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

From the repository root with the [native tools](../tools/README.md#native-tooling),
lock the example and replay its proofs. Use `python3` on Linux or in WSL.

```console
python tools/run.py holdfast-parser lock-package . encoding v1 --output encoding.lock
python tools/run.py holdfast-parser check-assurance . encoding.lock --preset safe --replay-rocq
```

The [checkout workspace](../holdfast-workspace.toml) lists both `stdlib` and
`examples/math-packages`. To check a library package alone, use `stdlib` as
the workspace in both commands.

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

The [offline reference](../docs/tooling/authoring-tools.md#offline-library-reference)
indexes the public declarations, proofs and example callers. Search by
name, signature, effect or contract.
