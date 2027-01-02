# Count duplicates in a sorted byte span

[Sequences.SortedRanges](SortedRanges.hf) finds a whole run of matching bytes. Add
`sorted-ranges = "v1"` to the [dependencies](../../README.md#import-a-package) of a client.
Pass a readable span in nondecreasing order.

```hf
module Client.Channels;

import Sequences.SortedRanges;

public usize RecordsFor(in Span<byte> channels, byte channel)
    ~> reads(channels)
    requires channels.CanRead
    requires (forall (usize i, usize j) when i <= j < channels.Length => channels[i] <= channels[j])
{
    return SortedRanges.CountEqual(in channels, channel);
}
```

Use `SortedRanges.EqualRange(in channels, channel)` when the records themselves
matter. Its `IndexRange` result gives the first index and the exclusive end.
`SortedRanges.UpperBound` returns just the end, so a caller can insert after the
last existing record for the same channel.

For the bytes `[0, 3, 3, 3, 255, 255]` the calls give these results.

| Channel | First | End | CountEqual |
| --- | --- | --- | --- |
| 0 | 0 | 1 | 1 |
| 3 | 1 | 4 | 3 |
| 4 | 4 | 4 | 0 |
| 255 | 4 | 6 | 2 |

On a miss both cuts give the insertion point. Both are zero for empty
input. As in [Rust's slice partition example](https://doc.rust-lang.org/std/primitive.slice.html#method.partition_point),
the first cut separates smaller keys and the second separates larger keys.
For bytes below 255, the second cut is the [lower bound](../byte-sequences/Search.hf)
of the next byte. For 255 it is the length, with no addition or span read.

For length `n`, each search reads at most `ceil(log2(n + 1))` bytes.
`UpperBound` needs at most one search. `EqualRange` and `CountEqual` need
at most two, regardless of how many keys match. All use constant scratch.

## Check the laws

The HoldFast contracts specify both cuts and the count in terms of the
imported search and each other. The [Rocq proof](SortedRanges.v) uses those contracts
with the function bodies hidden. For any valid index it proves that the
byte is smaller before the run, equal inside and larger afterwards. It also
proves that the cuts are ordered and in bounds and that the returned count
equals the exact width. A separate proof examines the represented lower
bound loop. For any `k` with `n < 2^k`, the guard is false after `k` steps
and the loop has already reached its final result.

Run the [focused test](../../../tools/tests/test_holdfast_cuts.py) from the
repository root on Linux or in WSL. The package lock includes the proof
file. The focused test replays it against the generated declarations and
compares emitted C11 with a linear scan for all 256 queries, checking the
read budget and unchanged backing bytes.

```console
python3 tools/run.py test --only test_holdfast_cuts --require-toolchain
```
