# HoldFast standard library

These versioned packages provide reusable HoldFast operations and proofs.
They use the [mathematical package target](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
Some operations also support native execution. The
[first-release catalog](../docs/language/first-release.md#public-standard-library)
describes the full release requirements.

| Package | Modules and operations |
| --- | --- |
| [common](common/v1/holdfast-package.toml) | [Math.Common](common/v1/Common.hf) defines half-open ranges, intersections, minimum and maximum. Its laws cover empty ranges, splits, offsets and order. |
| [helpers](helpers/v1/holdfast-package.toml) | [Math.Values](helpers/v1/Values.hf) transforms and chains optional values and results. [Math.Bounds](helpers/v1/Bounds.hf) checks vector indices and divisors. [Math.Wire](helpers/v1/Wire.hf) reads, writes and swaps 16-bit words. [Math.Text](helpers/v1/Text.hf) checks UTF-8 slices and appends a decimal byte to a bounded builder. |
| [key-policies](key-policies/v1/holdfast-package.toml) | [Math.Keys](key-policies/v1/Keys.hf) derives equality and bucket selection from the same projection. |
| [selection](selection/v1/holdfast-package.toml) | [Math.Selection](selection/v1/Selection.hf) gathers vector elements by checked indices and proves that reversing a pair twice restores it. |
| [sequences](sequences/v1/holdfast-package.toml) | [Sequences.Order](sequences/v1/Order.hf) models slices. [Sequences.Search](sequences/v1/Search.hf) scans bytes and searches sorted spans. [PairedSort](sequences/v1/PairedSort.hf) stably sorts up to three key and payload pairs. |
| [collections](collections/v1/holdfast-package.toml) | [Collections.Bytes](collections/v1/Bytes.hf) implements bounded vectors, queues, maps, sets and counting. [Collections.HashMap](collections/v1/HashMap.hf) stores 32-bit keys and values in caller-owned storage. |

## Import a package

The [encoding example](../examples/math-packages/encoding/v1/holdfast-package.toml)
declares the package and revision it needs.

```toml
[dependencies]
helpers = "v1"
```

In [Client.Encoding](../examples/math-packages/encoding/v1/Encoding.hf),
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
`packages/<name>/<revision>/` and create `holdfast-workspace.toml` at the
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
