<!-- description: Try HoldFast's native tools on a byte copy, a publication bug, a missing proof, a clipped image scan and a packet with a bad checksum. -->

# HoldFast native feature tour

How can a copy go wrong even when every byte fits? Start with the bounds
on a single write, then check what happens if a reader can see a request
too soon. You can also [repair a proof](#repair-a-proof),
[prove a pixel count](#prove-a-count-by-induction),
[reuse that result across packages](#reuse-a-proof-across-packages) or
[trace a packet rejection](#trace-a-packet-rejection).

Install the [native tools](../../tools/README.md#native-tooling) and run
these commands from the repository root. Use `python3` on Linux or in WSL.
On Windows, `python` launches the native tools in WSL. For each experiment,
edit a copy and pass its path to the command.

## Copy a span

In [CopyInto](../../tools/tests/fixtures/indexed-lending.hf), the
[loan modes](../borrow-checking/index.md#loan-modes) give the function
exclusive access to the destination and shared access to the source.
The [effect bound](../effect-system/index.md) after `~>` allows reads
from both spans and writes only to the destination.

```hf
public Unit CopyInto(ref Span<byte> dst, in Span<byte> src)
    ~> reads(src), writes(dst)
    requires dst.CanRead && dst.CanWrite
    requires src.CanRead
    requires dst.Length <= src.Length
    requires dst.Disjoint(src)
{
    foreach (ref item, let i in dst)
    {
        item = src[i];
    }
}
```

```console
python tools/run.py holdfast-parser elaborate tools/tests/fixtures/indexed-lending.hf
```

Look for `CopyInto_post_dst` in the generated Gallina, the language of
the Rocq proof assistant. Each
[loop iteration](../language/loan-analysis.md#indexed-collection-iteration)
lends one writable element and binds its position to `i`. Remove one
requirement at a time and rerun the command. Both edits fail at `src[i]`.

| Remove | Why the checker stops |
| --- | --- |
| `dst.Length <= src.Length` | A valid destination index could overshoot the source. |
| `dst.Disjoint(src)` | The source could overlap the destination under an exclusive loan. |

To limit how often a pure definition uses an input, try the
[exact and bounded grade checks](../graded-types/index.md#grade-replay).

## Find a broken event order

The [CopyHistory machine](../../examples/copy_history.hf) models two
requests. Each `Stage` initializes one request. Each `Publish` makes one
visible. This rule must hold after every event.

```hf
always PublishedDataReady: published <= initialized
```

```console
python tools/run.py holdfast-parser model-check examples/copy_history.hf CopyHistory
```

The checker reports `safe` after exploring 49 states and 86 transitions.
In the `Publish` guard, replace `published < initialized` with
`published < 2u8` and rerun the check. The shortest counterexample takes
just one step.

| Event | Initialized | Published |
| --- | ---: | ---: |
| Initial state | 0 | 0 |
| `Publish` | 0 | 1 |

The report names `PublishedDataReady` under `counterexample.always`.
This search covers the finite model. To check an observed sequence of
calls, [replay a recorded trace](model-checking.md#checking-every-event).

## Repair a proof

The [triangular sum proof](../../examples/induction.hf) shows that twice
the sum from 1 through `n` equals `n * (n + 1)`. Save a copy as
`out/unresolved.hf` and replace `by Triangle(k)` with `by ?step`.
This leaves a hole in the calculation.

```hf
== 2 * SumTo(k) + 2 * Succ(k);
== k * (k + 1) + 2 * Succ(k) by ?step;
```

```console
python tools/run.py holdfast-parser elaborate out/unresolved.hf
```

The diagnostic gives the missing equality and the local fact
`n = Succ(k)`. To compare possible repairs in memory, select `?` with the
[language server's `holdfast/probeProof` request](lsp-prototype.md#mathematical-proof-hover)
or give its UTF-8 byte offset to [`probe_proof` over MCP](agent-proof-playbook.md#trying-a-proof-expression).
Use `"candidates": ["Triangle(n)", "Triangle(k)", "Triangle"]`.

| Candidate | Result |
| --- | --- |
| `Triangle(n)` | Fails because the argument stays the same. |
| `Triangle(k)` | Fits because `k` is strictly smaller than `n`. |
| `Triangle` | Fails because a recursive step needs a direct call. |

The probe leaves the file and the goal unchanged. Replace `?step` with
`Triangle(k)` and run the [Rocq audit](authoring-tools.md#compiler-commands-and-publication).

```console
python tools/run.py holdfast audit out/unresolved.hf
```

The audit reports `"accepted": true`. To see which facts disappear when
you edit a guard,
[repair an inline assertion in the local Playground](playground.md#repair-an-inline-assertion).

## Prove a count by induction

The [row walk](../../examples/row_walk.hf) counts a partial row followed
by full rows. With width 5, the pair `(rows, cells)` goes from `(2, 1)`
to `(2, 0)` to `(1, 5)`. The last step resets the cell count. Can the
proof still call itself?

```hf
public theorem Remaining(Nat rows, Nat cells, Nat width)
    decreases (rows, cells)
    ensures FullRows(rows, width) + cells == rows * width + cells
```

```console
python tools/run.py holdfast audit examples/row_walk.hf --show Remaining
```

Look for `RowWalk.Remaining` and an empty list of assumptions in
`statement_review`. [Induction on a tuple](elaboration-prototype.md#induction)
compares rows first. Fewer rows allow any new cell count. Reverse the pair
in `decreases` and the proof fails at the reset.

## Reuse a proof across packages

[Math.Walk](../../examples/math-packages/walk/v1/Walk.hf) proves the count
for any function with the same starting value, reset and single-cell steps.
[Raster.Scan](../../examples/math-packages/raster/v1/Scan.hf) imports that
theorem to bound a scan whose first row may be shorter than the rest.

```hf
assert pixels(height, clipped) == height * width + clipped by Walk.Count(pixels, width, height, clipped);
assert pixels(height, clipped) <= Succ(height) * width;
```

[Lock the inputs and replay both packages](elaboration-prototype.md#locked-mathematical-packages).

```console
python tools/run.py holdfast-parser lock-package examples/math-packages raster v1 --output out/raster.lock
python tools/run.py holdfast-parser check-assurance examples/math-packages out/raster.lock --preset safe --replay-rocq --show Raster.Scan.Fits
```

The lock lists `walk` and `raster`. The second command reports `accepted`.
Find the fourth `requires` clause in the
[statement review](authoring-tools.md#reviewing-a-checked-statement) for
`Raster.Scan.Fits`. Its source span points to `clipped <= width`, the
premise that makes the final bound work.

## Trace a packet rejection

Run the [packet validator](packet-walkthrough.md) twice. Only the checksum
byte changes.

```console
python tools/run.py holdfast-parser packet-example "56 02 FF 01 11 22"
python tools/run.py holdfast-parser packet-example "56 02 6B 01 11 22"
```

| Checksum | Result | Destination bytes |
| --- | --- | --- |
| `FF` | `Err(ChecksumRejected)` | `00 00 00 00 00 00 00 00 A5` |
| `6B` | Read-only view of `11 22` | `56 02 6B 01 11 22 00 00 A5` |

Both runs preserve the ninth byte, `A5`. The commands run generated C.
A separate [Clight proof](../../tools/README.md#packet-clight-header)
follows all four errors and the successful copy through return in the
compiler's intermediate language. It derives entry memory from a checked
write history. The report lists the required operations under
`operation_coverage.rows` and their executable model under `operation_model`.
The installed caller and the link to the qualified compiler remain open.
[What the deployed executable still needs to establish](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
