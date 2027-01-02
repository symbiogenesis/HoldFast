<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Borrow Checking Explained with HoldFast Examples -->
<!-- description: Learn how a borrow checker enforces ownership, aliasing, and lifetimes. Try HoldFast examples of shared and exclusive loans, disjoint indices, and initialization. -->

# Borrow checking and ownership

When you lend a function some data, can it change the data? When can
you use the data again? A borrow checker answers these questions before
the program runs.

[See a borrow checker accept and reject a call](#disjoint-loans) ·
[See argument modes in the Playground](../index.html#argument-modes)

<a id="ownership"></a>

## What does a borrow checker track?

| Concept | What the checker tracks |
| --- | --- |
| Ownership | A move gives the new owner control. The old owner can no longer use the moved value. |
| Aliasing | Two names can refer to the same bytes. Both can read them, but an exclusive loan blocks competing access. |
| Lifetime | A loan must end while the data still exists. Its last use can differ from one branch to another. |

In the calls below, each borrowed argument has a label. If you know
[Rust references](https://doc.rust-lang.org/book/ch04-02-references-and-borrowing.html),
the distinction between `in` and `ref` is similar to `&T` and `&mut T`.

<a id="loan-modes"></a>

## Loan modes and ownership transfer

| Mode | Access rules |
| --- | --- |
| `in` | Share read access. Nobody can write those bytes while the loan lasts. |
| `ref` | Give the function exclusive read and write access to initialized data. You can still use other data if the checker can tell it is separate. |
| `out` | The function must initialize the output before reading it and before any normal return. |
| `move` | Give ownership to an `owned` parameter. The caller gives up the value. |

The [parameter mode](../language/reference.md#loans-and-parameter-modes)
`ref` allows a write. A function can promise to do less.
[CopyValue](../effect-system/index.md#follow-effects-through-helpers)
takes both arguments by `ref`, yet only the destination may change.

<a id="disjoint-loans"></a>

## Example of borrowing two elements of the same vector

`ReadAfterClear` lends one row to `ClearPeer` for reading and another for
writing. If both arguments referred to the same row, clearing the target would
also empty the source before the read.

```hf
module NestedIndexedInvalidation;

private Result<byte, bool> ClearPeer(in Seq<byte> source, ref Seq<byte> target) {
    target = Seq.Empty<byte>();
    if (0 < source.Count) {
        return Ok(source[0]);
    }
    return Err(false);
}

public Result<byte, bool> ReadAfterClear(ref Vec<Seq<byte>, 3> rows, Nat i, Nat j) {
    if (i < 2 && j < 2 && i != j) {
        return ClearPeer(in rows[i], ref rows[j]);
    }
    return Err(false);
}
```

The [vector type](../dependent-types/index.md#indexed-vectors) says there
are three rows. The first two tests restrict the call to rows 0 and 1.
The last test, `i != j`, proves the two loans cover different rows.
With `i = 0` and `j = 1`, the helper clears row 1, reads the first byte of
row 0 if present and leaves row 2 alone.

In the [local Playground](#borrow-local), remove `&& i != j` from
[this example](../../tools/tests/fixtures/nested-indexed-invalidation.hf).
The compiler rejects `ref rows[j]` because both indices could now name
the same row.

<a id="initialization"></a>

## Example of an initialization loan

`InitBounds` accepts a starting value up to 100. The two `ensures`
clauses say what the caller will find in `low` and `high`.

```hf
module LoanExample;

public Unit InitBounds(u32 base, out u32 low, out u32 high)
    requires base <= 100
    ensures low == base + 1
    ensures high == base + 2
{
    low = base + 1;
    high = low + 1;
    return;
}

public u32 SumInitializedBounds()
    ensures result == 23
{
    InitBounds(10, out var low, out var high);
    return low + high;
}
```

`out var` creates each local variable at the call. With 10 as the starting
value, [`InitBounds`](../../examples/proofs/DependentTypes.hf) sets `low` to 11 and
`high` to 12, so their sum is 23. Remove `high = low + 1;` and the
compiler rejects the return because `high` still has no value.

<a id="loan-ends"></a>

## When does a borrow end?

In [`ObserveAndWrite`](../../tools/tests/fixtures/branch-view-last-use.hf),
`selected` is a read-only view of the byte at `values[i]`.

- If `readFirst` is true, saving the byte is the last use of the view.
  The loan ends, so the function can overwrite `values[i]`.
- If `readFirst` is false, the function still needs the view. It can
  overwrite `values[0]` only when `i != 0`.

Move the first read of `selected[0usize]` after the overwrite, or change
the second branch to write `values[i]`. In either case, the write would
change a byte the function still needs to read through the view.

A loan can outlast a call. The [packet validator](../tooling/packet-walkthrough.md#success-returns-a-read-only-view-of-the-destination)
returns a read-only view of the copied payload. The caller must close
the view before writing to the buffer again.

<a id="borrow-local"></a>

## Check loans with the native tools

These exercises need the [local compiler](../tooling/playground.md#scope-and-launch).
Run this command from the repository root. Use `python3` on Linux or in WSL.

```shell
python tools/run.py holdfast-playground
```

Open the printed URL and paste a complete module into the editor. For
`ObserveAndWrite`, copy the linked source file. Select **Compile**, make
the suggested edit and compile again. **Problems** shows which check failed.
