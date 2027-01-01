<!-- description: Trace an AArch64 driver as it submits and cancels a transfer during a byte search. See when HoldFast allows the caller to reuse the buffer. -->

# Replaying a device grant beside byte search

Run `python3 tools/run.py holdfast-parser check-find-byte` on AArch64 Linux
or in AArch64 WSL. From Windows, use `python` to dispatch the same command
to WSL. The
[search replay](../language/systems-profile.md#aarch64-search-replay)
links three [driver routines](../../tools/toolchain/find_byte_mmio.S) into
the same executable as the search function. The `device` report gives
the address and instruction words for each routine. The
[image reader](../../tools/toolchain/find_byte_image.py#driver) checks
every word in the executable mapping. Rocq reconstructs each encoding
from the [register operations](../../tools/rocq/find_byte_mmio.v#encode).

## Register layout

The modeled interface uses one aligned, little-endian 72-byte register
window. The caller passes its address in `x0`. A single driver owns the
queue and serializes access. Offsets are in bytes.

| Offset | Width in bytes | Operation |
| --- | ---: | --- |
| 4, 8, 12, 16, 20 | 4 each | Write allocation ID, grant generation, packet revision, offset and count. |
| 24 | 8 | Write the translated device address. |
| 0 | 4 | After `dmb oshst`, write the generation here to submit the transfer. |
| 32 | 4 | After `dmb oshst`, write the live generation to request cancellation. |
| 40 | 4 | Pop the next queued completion and latch its fields. A value of 1 confirms quiescence. A value of 0 consumes an unconfirmed record. |
| 44, 48, 52, 56, 60 | 4 each | After `dmb oshld`, read the latched ID, generation, revision, offset and count. |
| 64 | 8 | Read the latched device address. |

The receiver issues `dmb osh` before storing the status and six fields
into a separate 32-byte caller buffer in `x1`. It reads the status once
per available record. The model skips polling when the input queue is empty.
The [trace check](../../tools/rocq/find_byte_mmio.v#latched) recovers the
record from those stores. It assumes the queue supplies a stable snapshot
until the next status read and the driver supplies representable values.

## Ownership and replay

The [submission proof](../../tools/rocq/find_byte_mmio.v#search) uses the
staged immutable payload, binds the doorbell to the descriptor writes and
bounds search traffic and addresses during the grant. The translation
must cover the arena and stay within the caller's address limit.

[Cancellation](../../tools/rocq/find_byte_mmio.v#until_drained) preserves
the arena reservation and packet loan. A prefix without a matching
confirmation consumes one record per attempt. The first matching
confirmation retires the grant and leaves the suffix unread.
[A delayed completion](../../tools/rocq/find_byte_mmio.v#late) for an
older generation or different allocation cannot release a replacement.
[Reclamation](../../tools/rocq/find_byte_mmio.v#reclaimed) uses the
[joint release rule](../../tools/rocq/publication_dma.v#joint_reuse).
When the device holds the last packet loan and the arena has no other
allocations, the same confirmation allows an arena reset after the
release gate and returns the unchanged bytes to a private writer.

The [host exercise](../../tools/toolchain/find_byte_driver.c#devices)
checks 256 transfers against ordinary memory with nonzero high address
bits and sentinels. [Mutations](../../tools/tests/test_holdfast_find_byte.py#_maps)
change each of the 29 instructions separately. The kernel also rejects
a missing acquire barrier. Register side effects, coherent mappings,
the ordering supplied by each barrier and truthful device quiescence
are modeled premises. The [device ownership contract](../language/systems-profile.md#device-ownership-across-a-foreign-boundary)
requires evidence from the selected driver and installed hardware.
