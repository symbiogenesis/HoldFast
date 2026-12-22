# Check a placement and consume it on a device

The [HoldFast checker](../../examples/arena_placement.hf) checks a proposed
layout independently of the solver. The [command](../../tools/toolchain/arena_placement.py)
accepts a bounded [ArenaPlan instance](https://github.com/symbiogenesis/ArenaPlan/blob/main/docs/planning.md#input-format)
and a placement array. It can also generate a freestanding C11 header.
The device needs neither Python nor a solver.

## Try the example

Run from the HoldFast root with the [native tools](../../tools/README.md#native-tooling).
Use a fresh output directory and stop if any step fails.

```sh
mkdir -p out/arena
python3 tools/run.py arena-lifetimes examples/arena_lifetimes.hf > out/arena/instance.json
python3 tools/run.py arena-placement out/arena/instance.json examples/arena_placement.json --emit-header out/arena/plan.h
```

The [lifetime exporter](arena-lifetimes.md) produces the input. In the
[example placement](../../examples/arena_placement.json), `b0` and `b2`
both use the first four bytes. Their lifetimes meet at tick 5. Moving
the start of `b2` to tick 4 causes rejection.

Success prints a JSON report with the input digests, caller assumptions,
slot names in **instance order**, checker and proof digests and, when
requested, the header digest. The command requires an unused header path.
Only use the output after a successful exit. Keep the instance, layout
and report together. Digests enable comparison without authenticating
who supplied an input.

## Accepted layouts

- Each UTF-8 JSON input fits in 1 MiB. Duplicate keys, unknown fields,
  booleans in numeric positions and integers outside 0 through 2⁶³ − 1
  are refused.
- One pool supplies 1 through 64 positive-sized buffers. Each has one
  nonempty half-open lifetime and a positive alignment, default 1.
  The checker refuses reservations and additional pools or intervals.
- Each buffer has exactly one placement. Pool, fixed location, alignment
  relative to the pool base and capacity must agree. A direct alias
  fits in its root at the specified displacement. Alias chains and
  explicit conflicts within an alias family are refused.
- For distinct families, every explicit conflict or overlapping lifetime
  requires disjoint bytes. All pairs are checked, including pairs involving
  aliases. This decision establishes feasibility for the supplied inputs.
  It makes no claim that a layout is optimal.

## Consume the header

Allocate a zero-initialized `hf_arena` with one exclusive owner and keep it
at a stable address. Its storage includes the pool and three 64-bit words
plus any target padding. The read-only table stores four 64-bit numbers
per slot. The [generator](../../tools/toolchain/arena_consumer.py) emits
fixed storage and byte accessors. No function allocates a heap object
or lends out an interior pointer.

```c
#include "plan.h"

static hf_arena scratch = {0};

bool save_byte(uint8_t value)
{
    uint64_t ticket = hf_arena_acquire(&scratch, 0, 1);
    if (!ticket) return false;
    bool stored = hf_arena_write(&scratch, ticket, 3, value);
    return hf_arena_release(&scratch, ticket) && stored;
}
```

Acquisition takes a slot index and logical tick. It requires an idle arena,
a nondecreasing tick in the selected lifetime and room for another ticket.
Zero signals refusal. At most one ticket is live. Writes and releases
return false on refusal. Reads return a byte or −1. Releasing a ticket
prevents further access with it even after the same bytes are reissued.
Ticket exhaustion stops acquisition before wraparound.

The caller must serialize access, supply truthful ticks, release before
advancing logical time, and keep tickets local to the issuing context.
Do not copy or reset the context or edit its fields. Tickets detect stale
use under these conditions and can be guessed by malicious code.
The API supports byte access. Pool-relative alignment alone does not
establish typed pointer alignment on a device. Reuse retains the bytes.
Initialize them before reading and erase sensitive values before release.
The caller must ensure device quiescence before reuse.

## Proof and checks

The [Rocq proofs](../../tools/rocq/arena_placement.v) import the actual
Gallina output of the [pure compiler](../tooling/pure-prototype.md).
The command requires kernel replay and an empty assumptions audit.
The theorems characterize the extent, alias and pair decisions and
establish that conflicting buffers from different families cannot
address a common byte. They also characterize the exclusive grant,
ticket and index checks, including rejection after release and reissue.
The target guard expressions come from the same parsed HoldFast functions.

These are proofs of the translated predicates. JSON decoding, iteration
over the rows and pairs, the static evaluator, translation to C, state
updates in the wrapper and machine execution remain outside those proofs.
Actual lifetime coverage and safe reuse require
[separate evidence](../extensions/assurance-profiles.md#static-memory-claims-stay-separate).

Run the [focused cases](../../tools/tests/test_holdfast_arena_placement.py)
in Linux or WSL. Set `HOLDFAST_ARENAPLAN` to a trusted checkout to run
the Python oracle on the same accepted and rejected plans. Without the
variable the tests use their recorded expected decisions. The suite also
requires rejection of a weakened byte bound and exercises generated C
at two optimization levels.

```sh
HOLDFAST_ARENAPLAN=../ArenaPlan python3 tools/run.py test --only holdfast_arena_placement --require-toolchain --no-cache
```
