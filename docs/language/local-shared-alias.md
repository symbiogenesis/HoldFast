<!-- description: Follow two shared references to one HoldFast record. See how a field update affects each alias and when the caller can reuse the record. -->

# Local shared aliases of a stable record

In the [rack client](../../tools/tests/fixtures/shared-rack.hf), two
`shared ref` handles point to one record. After one updates a field, the
other must see the new value. A snapshot would still hold the old value.
The [borrowing rules](core-design.md#borrow-analysis-promotion) require
a source computation, a resource interpretation and checked exits.

## Identity and lifetime

A fixed `let` binding captures a named `ref` parameter or a previously
captured local shared alias. Both captures denote the same caller storage.
The observer can still read while its shared writer is live. The selected
[lowering](../../tools/toolchain/sync_lowering.py) uses local pointers to a
plain record of integer fields. It excludes direct use of the borrowed root
throughout the function, whole-record use through an alias, further address
passing and borrowed results. The qualified client returns three byte values.

`Update` snapshots both fields. The early return leaves both unchanged.
On the other path the writer updates `First`. A reread through the observer
sees the new byte, the historical byte stays fixed and the `Second` field
retains its original value. Both returns end the writer before the observer.
The caller in `Reuse` can then overwrite `First` without changing the result.

## Evidence boundary

The [source replay](../../tools/tests/test_holdfast_shared_rack.py) checks the
resolved captures, projections, branches and caller effects. The
[loan diagnostic](loan-analysis.md) conservatively includes a source loan in
the returned captures. The [Rocq proof](../../tools/tests/fixtures/shared-rack.v)
checks that the emitted constructor contains only copied bytes and that its
two post-states agree with the [loan machine](../../tools/rocq/loan_semantics.v).
The replay compares both projected source paths with the machine operations,
including reverse-order cleanup at each exit. The final machine states have
the original backing identity and no outstanding local loans.

The source controls distinguish an exclusive reborrow, a stale equality and
an escaping loan of a local copy from forms outside the lowering envelope.
The machine also refuses parent cleanup, owner writes and disposal during
the loan, and access through expired handles. The C11 oracle checks every
byte triple and both exits at `-O0` and `-O2`, including reuse. Changing the
destination field or substituting a snapshot for the current read must fail.

This evidence covers the selected client. It supplies no general source-to-C
proof, transferable cleanup authority, movable backing or escaping aliases.
