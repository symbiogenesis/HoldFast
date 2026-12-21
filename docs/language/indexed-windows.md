# Restoring two indexed windows

## Frozen trial

The [package comparison](../../PLAN.md#q25hy) uses an eight-byte sample
buffer. A library returns two read-only windows over the same buffer.
The first covers bytes 0 and 1. The second starts at 3 and covers four
bytes. The caller writes to the gap, consumes each window once, reuses its
first byte after its last use, and finally reuses the full buffer.
Run both consumption orders. Check every single-byte write at each stage.
The independent oracle removes the positions of **every live window**
from the set of writable positions. An out-of-range write always fails.

Change a private alias without changing the windows. Independently replace
the second width witness `n + n` with `n + 2` at `n = 2`. Recheck the proof
even though the width at this instantiation is unchanged. The held-out
case moves the second window to the end of the backing, at offset 4, and
repeats the witness edit. Challenge both with premature writes and stale
dependencies. Keep the public type rows separate from computation demand.

The maps lane reviewed the task and selected the boundary change,
oracle and decision rule before implementation at base `4f5eec4f`.
Count explicit caller restoration hints and scope annotations needed for
direct acceptance. A gain needs at least one fewer on every case than the
strongest matched baseline, zero accepted invalid programs, and no increase
in descriptor bytes or runtime checks. Counts are exact. Record a tie or
incomparable results separately. A rewrite changes the comparison question.
Keep prototype and baseline authoring, independent reproduction and
[adoption evidence](../assurance/workflow-contract.md#freeze-and-independence)
separate.

## Peers

The shared borrowing task uses [Rust slice splitting](https://doc.rust-lang.org/std/primitive.slice.html#method.split_at_mut)
as a safe rewrite and [Ante places](https://antelang.org/blog/safe_cyclic_mutability/)
for indexed invalidation. Compare erased and single-use binders with
[Idris 2 quantities](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html).
[Fractional uniqueness](https://arxiv.org/abs/2310.18166) addresses
shared and exclusive use in a graded calculus. Neither a statement about
that calculus nor a multiplicity annotation alone supplies evidence of a
specific byte offset in an imported function.
