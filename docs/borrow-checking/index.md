<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Borrow Checking Explained with HoldFast Examples -->
<!-- description: Learn how a borrow checker enforces ownership, aliasing, and lifetimes. Try HoldFast examples of shared and exclusive loans, disjoint indices, and initialization. -->

# Borrow checking and ownership

Borrow checking is a compile-time analysis that tracks who can use a value, what
access they have, and how long that access lasts. It can prevent a reference from
outliving its data or a mutation from invalidating a live reference.

[See a borrow checker accept and reject a call](#disjoint-loans) ·
[See argument modes in the Playground](../index.html#argument-modes)

<a id="ownership"></a>

## What does a borrow checker track?

| Concept | What the checker tracks |
| --- | --- |
| Ownership | The owner controls the resource. Moving ownership transfers that control and makes the moved-from binding unavailable. |
| Aliasing | Two access paths alias when they refer to overlapping storage. Shared reads can coexist. An exclusive loan suspends competing access to the borrowed storage while it is live. |
| Lifetime | A borrow grants temporary access while the owner keeps the resource. The borrow must end before the resource it refers to goes away. In HoldFast, the end can depend on which path through the function still uses the loan. |

Readers familiar with Rust's `&T` and `&mut T` will recognize shared and exclusive
access. HoldFast uses explicit modes on ordinary call arguments so the access
granted is visible at the call site.
[The Rust Book on references and borrowing](https://doc.rust-lang.org/book/ch04-02-references-and-borrowing.html)

<a id="loan-modes"></a>

## Loan modes and ownership transfer

| Mode | Access rules |
| --- | --- |
| `in` grants shared read access | Other shared loans can overlap the same place. An overlapping write must wait for those loans to end. |
| `ref` grants exclusive access | The callee can read and write an initialized place. Overlapping parent access is suspended until the loan ends. Proven disjoint places can stay available. |
| `out` lends a place for initialization | The callee establishes an initialized value on every normal return. Reads through the loan require prior initialization. |
| `move` transfers ownership | A call can consume an argument for an `owned` parameter. The caller's moved-from binding becomes unavailable. |

See the
[language reference on loans and parameter modes](../language/reference.md#loans-and-parameter-modes)
for how these rules apply to calls and receivers.

<a id="disjoint-loans"></a>

## Example of borrowing two elements of the same vector

`ReadAfterClear` lends two rows of a vector to a helper. `ClearPeer` empties the
target row before reading from the source row, so the two loans must cover
different rows.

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

The range checks restrict the operation to the first two rows. The `i != j` guard
proves that `in rows[i]` and `ref rows[j]` cover disjoint storage. For `i = 0` and
`j = 1`, the helper can clear row 1 and still read the first byte of row 0 if it
has one. Row 2 stays untouched.

Remove only `&& i != j` and the two indices can now name the same in-bounds row.
The native checker rejects the call at `ref rows[j]` because it cannot prove that
this loan is disjoint from the shared argument. The regression test checks that
refusal and independently replays the accepted example's read and writeback
properties in Rocq.
[Complete HoldFast source](../../tools/tests/fixtures/nested-indexed-invalidation.hf) ·
[Nested-row replay and comparison](../language/loan-analysis.md#nested-row-invalidation)

<a id="initialization"></a>

## Example of an initialization loan

Here `InitBounds` assigns two outputs. Its `requires` clause limits the input, and
its `ensures` clauses let the caller reason about the initialized values after the
call.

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

The `out var` arguments create two new locals. After the call, `low` is 11 and
`high` is 12. The postcondition of `SumInitializedBounds` states their sum. Remove
`high = low + 1;` and the native checker refuses the return because `high` remains
uninitialized.
[Initialization example in the source module](../../examples/dependent.hf)

<a id="loan-ends"></a>

## When does a borrow end?

The last use of a borrowed view can differ across branches. In `ObserveAndWrite`,
`selected` is a read-only view of the byte at index `i`. When `readFirst` is true,
the function saves the byte and can then overwrite `values[i]` because the branch
is done using the view. On the other path, the view stays live across a write to
`values[0]` only where `i != 0` proves the write misses the view.

Move the first read of `selected[0usize]` after the overwrite and the checker
rejects that read. The same conflict occurs on the second path if the write targets
`values[i]`.
[Complete branch example](../../tools/tests/fixtures/branch-view-last-use.hf) ·
[Branch-local borrowing checks](../language/loan-analysis.md#branch-local-view-use)

A function that returns a borrowed view can instead carry the loan into the caller.
The packet validator does this on success and returns a read-only slice of the
destination.
[Run the packet validator and try a write through its read-only view](../tooling/packet-walkthrough.md#success-returns-a-read-only-view-of-the-destination)

<a id="borrow-local"></a>

## Check loans with the native tools

Launch the native Playground, paste either complete example into the editor, and
select Compile. Then try the rejected edit and compare the diagnostic. Run this
command from the repository root. Use `python3` on Linux.
[Playground launch guide](../tooling/playground.md#scope-and-launch)

```shell
python tools/run.py holdfast-playground
```

The hosted Playground evaluates supported mathematical examples. Local elaboration
checks these loans and emits Gallina. Independent replay can then check properties
of that mathematical model.
[Replaying proofs with Rocq](../formal-verification/index.md#kernel-replay)
