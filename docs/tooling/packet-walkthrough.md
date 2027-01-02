<!-- seo-title: HoldFast packet validation example with bounds checks -->
<!-- description: Run the HoldFast packet validator on four inputs. Check the destination, the read-only payload and the start of the next packet. -->

# Run the packet validator

Run the [validator](../../examples/first_slice.hf) on four packets.
Watch which bytes change in the destination and what the caller can read.
Each command takes up to eight input bytes. The output below shows excerpts.

Run from the repository root with `python` on Windows or `python3` on Linux
or in WSL. The tool checks the source and contracts, then uses `cc` to
compile and run the generated C11. For each edit, start from a fresh copy
of the validator and add `--source PATH` to the command.

With the [offline starter](../../examples/lookup/README.md#install-the-starter),
run from the installation directory. Replace `python tools/run.py holdfast-parser`
with `python -I tools/starter.py` in each example. Keep the installed
validator intact and use `--source` for edits.

## A short header leaves the destination intact

```console
python tools/run.py holdfast-parser packet-example "56 02 6B"
```

Each hex pair is a byte. The header needs magic, payload length, checksum and
flags, so `PrepareAndValidatePacket` refuses these three bytes. The driver
sets eight destination bytes to `CC` and a ninth to `A5` to detect writes
beyond the working range.

```text
before CC CC CC CC CC CC CC CC A5
Err(FramingShort)
after  CC CC CC CC CC CC CC CC A5
```

Change the first guard from `pkt.Length < 4` to `pkt.Length < 3` and rerun.
The checker stops before execution. The new guard would let a three-byte
packet reach `pkt[3]`, which needs a fourth byte.

## A bad checksum clears the working bytes

```console
python tools/run.py holdfast-parser packet-example "56 02 FF 01 11 22"
```

After the framing check, the validator clears the first eight destination
bytes. The length and flags pass, but the checksum `5A ^ 02 ^ 11 ^ 22`
is `6B`. The supplied `FF` fails, so the validator copies nothing.

```text
Err(ChecksumRejected)
after  00 00 00 00 00 00 00 00 A5
```

Change the `dst.Fill(0, 8, 0x00)` immediately after the framing guard to clear
nine bytes. That would wipe the caller's `A5` and overrun an eight-byte
destination. The checker reports an unproved bound.

## Success returns a read-only view of the destination

```console
python tools/run.py holdfast-parser packet-example "56 02 6B 01 11 22"
```

The checksum `6B` passes. The caller can read both payload bytes through the
returned view at offset 4 from the destination base.

```text
Ok copied=2 offset=4 length=2 read=1 write=0
payload 11 22
after  56 02 6B 01 11 22 00 00 A5
```

Replace the success return with these statements. The write has an in-bounds
index and a mutable binding. The view's read-only permission causes the checker
to refuse it at `Span.CanWrite`.

```hf
var payloadView = dst.Slice(4, payloadLen).ReadOnly();
if (payloadLen > 0) { payloadView[0] = 0x00; }
return Ok(ValidatedPacket(payloadLen, in payloadView));
```

From a development checkout, replay the original proofs in Rocq and run Sail capability controls with
`python tools/run.py holdfast-parser first-slice`.
[Native tooling setup](../../tools/README.md#native-tooling) ·
[Check scope and remaining target evidence](../language/first-release.md#first-slice-qualification)

## Successive packets

Give the validator two packets with empty payloads in one input.

```console
python tools/run.py holdfast-parser packet-example "56 00 5A 01 56 00 5A 01"
```

The driver makes one call. The first header passes and the destination has
room for eight bytes, but only four belong to this packet.

```text
Ok copied=0 offset=4 length=0 read=1 write=0
payload
after  56 00 5A 01 00 00 00 00 A5
```

On success, advance the input by `4 + CopiedBytes`. Even this empty payload
consumes its four-byte header. Close the read-only view before reusing the
destination. The remaining input starts at the second `56`.
Run `python tools/run.py holdfast-parser packet-costs --path successive`
to [check the four reads](tooling-protocols.md#runtime-costs-at-a-source-site)
in the instrumented C driver.

The [Rocq proof](../../tools/rocq/packet_resources.v#successive_packets)
applies to any number of complete, valid packets followed by arbitrary
bytes. It checks each result, destination byte and view against the isolated
packet, then shows the remaining span is ready for the next call. The whole
input must be initialized and disjoint from the writable destination.
Appending bytes can complete a truncated packet or create an overlap.
The [trace check](../../tools/rocq/packet_footprint.v#frame_reads) separately
requires that arena reads cover exactly the current packet. These claims
apply to the source model and checked histories.
[Packet replay](../../tools/README.md#individual-packet-checks)
