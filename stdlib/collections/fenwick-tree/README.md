# Dynamic rank and selection

Use [Collections.FenwickTree](FenwickTree.hf) to maintain a histogram in caller-owned
storage. For example, a scheduler can count jobs by priority and ask which
priority contains the median job without storing a sorted list of jobs.

Declare `fenwick-tree = "v1"` under `[dependencies]` as in the
[quantiles package](../../../examples/library-clients/quantiles/holdfast-package.toml).
Import `Collections.FenwickTree`. Give the index an initialized, readable and writable
`Span<byte>` with four bytes per bin. Queries need only read access.

## Median example

With a 20-byte span named `tree`, call `FenwickTree.Clear(ref tree)`, then
`FenwickTree.Add(ref tree, 1usize, 2u32)` and `FenwickTree.Add(ref tree, 4usize, 3u32)`.
Both calls succeed. This represents five observations, in sorted order
`[1, 1, 4, 4, 4]`, in five possible bins.

| Call | Result |
| --- | --- |
| `FenwickTree.PrefixSum(in tree, 4usize)` | Two observations below bin 4 |
| `FenwickTree.RangeSum(in tree, 1usize, 5usize)` | Five observations in bins 1 through 4 |
| `FenwickTree.SelectByRank(in tree, 2u32, ref bin)` | Returns `true` and writes 4 to `bin` |
| `FenwickTree.SelectByRank(in tree, 5u32, ref bin)` | Returns `false` and preserves `bin` |
| `FenwickTree.Remove(ref tree, 1usize, 3u32)` | Returns `false` and preserves every byte |

The [upper median caller](../../../examples/library-clients/quantiles/Quantiles.hf)
counts all observations and selects zero-based order `total / 2`. It chooses
the larger middle value for an even total. On empty input it leaves the
caller's output unchanged.

## Representation

Start from an empty index with `Clear`, or supply one little-endian `u32`
frequency per bin and call `Build`. Construction checks the total before
writing. A sum above 4,294,967,295 returns `false` with every input byte
intact. On success keep the same span and modify it only with the index
operations. `Restore` writes the current frequencies back in place. Call
`Build` again before querying the restored counts. The caller tracks which
representation the bytes hold.

- The bin count is `n = tree.Length / 4`, rounded down. Only `Clear` touches
  any trailing partial word. Zero bins are valid.
- `PrefixSum` counts bins strictly below its limit. `RangeSum` counts bins in
  `[start, limit)`. Both clip to the available bins. Empty and reversed
  ranges return zero.
- `Add` and `Remove` reject a bin outside `[0, n)`, even for an amount of
  zero. `Add` also rejects total overflow. `Remove` rejects an amount greater
  than the selected bin's count. A rejection preserves all bytes.
- For a zero-based order `k` below the total, `SelectByRank` returns the unique bin
  `i` with `Prefix(i) <= k < Prefix(i + 1)`. Otherwise it returns `false`
  without changing the output. Zero-frequency bins are skipped.

This [Fenwick tree](https://www.cambridge.org/core/journals/journal-of-functional-programming/article/you-could-have-invented-fenwick-trees/B4628279D4E54229CED97249E96F721D)
keeps a block sum in word `j - 1` for every one-based endpoint `j`.
The block ends at `j` and has width equal to the largest power of two
dividing `j`. For example, word 5 counts bins 4 and 5. The total bound
ensures that every block sum fits in a `u32`. Construction adds each
completed block to its parent. Restoration subtracts the same blocks in
reverse order. A prefix query clears one set bit per block. Selection uses
[predecessor search on prefix sums](https://arxiv.org/abs/1904.12370)
to skip blocks from the highest power of two down without recomputing
prefixes.

Every operation uses constant scratch storage. For nonzero `n`, let
`h = floor(log2(n)) + 1`. Take `h = 0` for zero bins.

| Operation | Maximum four-byte reads | Maximum four-byte writes |
| --- | ---: | ---: |
| `Build` | `3n` | `n` |
| `Restore` | `2n` | `n` |
| `PrefixSum`, `SelectByRank` | `h` | 0 |
| `RangeSum` | `2h` | 0 |
| `Add` | `2h` | `h` |
| `Remove` | `3h` | `h` |

`Clear` writes the whole span once.

## Check the contracts

Run from the repository root with the [native tools](../../../tools/README.md#native-tooling).
Use `python3` on Linux and in WSL.

```console
python tools/run.py holdfast-parser lock-package . quantiles v1 --output quantiles.lock
python tools/run.py holdfast-parser check-assurance . quantiles.lock --preset safe --replay-rocq
```

The source proofs cover clearing, the empty prefix, the interval equation,
update and build decisions, preservation on refusal, and a successful
selection's index bound through the median caller. `Restore` has baseline
safety checks. The block representation, inverse transform, order statistics
and access bounds have [native differential tests](../../../tools/tests/test_holdfast_rank.py)
against a [flat histogram](../../../tools/tests/fixtures/rank.c). Run these in
Linux or WSL with `python3 tools/run.py test --only holdfast_rank --require-toolchain`.
