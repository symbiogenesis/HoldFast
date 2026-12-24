<!-- description: Follow two shared slices across a HoldFast package boundary and check which bytes the caller can safely overwrite after each read. -->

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

## Replay and interpretation

```console
python tools/run.py holdfast-borrow-compare --indexed-windows-holdfast
python tools/run.py holdfast-borrow-compare --indexed-windows-rust
python tools/run.py holdfast-borrow-compare --indexed-windows-ante /path/to/ante
```

The [provider](../../tools/tests/fixtures/window-provider.hf) exports a
record and two exact-use vector operations. The widths are tied to those
operations by checked equations at index 2. The record stores ordinary
shared spans. Its type alone does not encode either width. The frontend
retains a literal interval and input position per shared field when it
can recover them from a sealed nonrecursive constructor return. It checks
the actual argument against intervening writes when the caller reads a
projection or forwards the record. An unknown interval on a projected
field requires preservation of the entire affected input.

The [consumers](../../tools/tests/fixtures/window-consume.hf) use no
explicit close operations or local lifetime annotations. Both orders
write byte 2 in the gap, then bytes 0 and 4 after the corresponding reads.
Byte 4 belongs to the second window in both layouts. The six locked
packages use identical client bytes. The [replay](../../tools/toolchain/indexed_windows.py)
checks the producer, width equations, opaque observation, reads and final
stores for a concrete initialization, and six allowed-write sets per
package. The index edit reduces the second index's type demand from four
to two uses while retaining zero computation uses and one vector use.
The old schedule certificate survives the alias edit and fails the index
edit. A fresh one gives the same allowed writes. The 360 byte decisions
come from this public model. Separate source controls challenge all six
live bytes and both premature reuses in the original layout.

The [C11 probe](../../tools/tests/fixtures/window_probe.c) models the
fixed widths with two pointers, writes to the start of the released
window and compares every byte with the independent oracle. A provider
that aliases the gap changes the result. The Linux ARM64 probe needs
16 bytes and no dynamic loan checks. Its two object files remain
identical through the alias and index edits for each layout. This
handwritten probe measures the proposed ABI only.

On Windows, pinned Rust nightly `2026-11-20` refused the direct gap,
live and partially released writes with E0506 in all four modes.
The [safe rewrite](../../tools/tests/fixtures/indexed_windows.rs)
splits the backing and keeps the two lifetimes independent. It passed
both orders and layouts with two pointers and zero extra scope hints.
Tying the two lifetimes together lost early reuse. On Linux ARM64,
Ante `3916c257dd01e23a05564f925ea15b1f70a7435e` refused both gap and
live indexed updates to a shared vector of rows. Separate vectors ran
but changed the backing. These results establish no matched annotation
advantage. The [remaining comparison](../../PLAN.md#q25hy) needs the
graded peer and independent author and reviewer measurements.
