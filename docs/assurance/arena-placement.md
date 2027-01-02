<!-- description: Check buffer offsets and memory pools against HoldFast lifetime constraints, then generate a freestanding C11 header for the device. -->

# Check a placement and consume it on a device

Give the [placement command](../../tools/toolchain/arena_placement.py)
a [lifetime export](arena-lifetimes.md#source-contract) and an array of
proposed offsets and pools. The [HoldFast checker](../../stdlib/core/arena-placement/ArenaPlacement.hf)
validates the layout independently of the planner. You can then use the
generated C11 header on a device without Python or a planner.

Each JSON instance includes a `name`, a `pools` array and a `buffers` array.
A pool supplies `id`, `capacity` and optional `reserved` spans. A buffer
supplies `id`, `size`, `allowed_pools` and `intervals`. It may also specify
`alignment`, `alias_of`, `alias_offset`, `fixed_pool` and `fixed_offset`.
Optional `conflicts` pairs and `assumptions` apply to the instance.
A proposed placement has one row with `id`, `pool` and `offset` per buffer.
The checker accepts a wider range of constraints than the single-pool
ArenaPlan binding. Supply a separate layout for those cases.

## Try the example

Run from the HoldFast root with the [native tools](../../tools/README.md#native-tooling).
Use a fresh output directory and stop if any step fails.

```sh
mkdir -p out/arena
python3 tools/run.py arena-lifetimes examples/memory/ArenaLifetimes.hf > out/arena/instance.json
python3 tools/run.py arena-placement out/arena/instance.json examples/memory/arena-placement.json --emit-header out/arena/plan.h
```

The [lifetime exporter](arena-lifetimes.md) produces the input. In the
[example placement](../../examples/memory/arena-placement.json), `b0` and `b2`
both use the first four bytes. Buffer `b0` holds them through tick 4. Buffer `b2` can
start at tick 5. Starting it one tick earlier would cause an overlap.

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
- Each instance has 1 through 64 pools and 1 through 64 positive-sized
  buffers. Each buffer has at least one nonempty half-open lifetime and
  a positive alignment, default 1. The input can contain up to 64 lifetime
  intervals and 64 reserved byte spans in total. Overlapping spans still
  count individually.
- Each buffer has one placement for all its lifetimes. Its chosen pool
  must be allowed. Fixed locations, alignment relative to the pool base
  and capacity must agree. Reserved spans are nonempty half-open ranges
  within their pool. A buffer may touch a reserved span at either boundary.
  It cannot occupy any reserved byte.
- A direct alias fits in its root in the same pool at the specified
  displacement. The checker refuses alias chains and explicit conflicts
  within an alias family.
- Different pools have separate storage. Within one pool, distinct families
  need disjoint bytes if an explicit conflict exists or any two lifetimes
  overlap. The checker compares every interval of one buffer with every
  interval of the other, including pairs involving aliases.

For example, a buffer live over `[0, 1)` and `[3, 4)` can share its bytes
with a buffer live over `[1, 3)` if there is no explicit conflict. Extending
the latter interval to tick 4 requires separate bytes. The decision establishes
feasibility for the supplied inputs. It makes no claim about optimality.

## Consume the header

The C11 generator requires one unreserved pool and one lifetime interval
per buffer. The report for that subset gives `pool` and `capacity`. For
other accepted layouts, omit `--emit-header` to get a report with the
`pools` array and a `slot_pools` map from buffer name to pool name.
Requesting a header for these layouts fails before creating the file.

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
Its grammar accepts a single identifier for the module name. The
[placement tool](../../tools/toolchain/arena_placement.py#_checker_module)
checks the `module Core.ArenaPlacement;` header and substitutes an underscore
for its dot during parsing. It restores the qualified name before emitting
Gallina. The function bodies, source positions and original file digest
stay intact. The command requires kernel replay and an empty assumptions audit.
The theorems characterize extent, alias and pool decisions, validate
reservation bounds and establish that accepted slots exclude reserved
bytes. The interval theorem relates a nested check over both lifetime
lists to separation for every interval pair from distinct families in
a common pool. The proofs also characterize the exclusive grant,
ticket and index checks, including rejection after release and reissue.
The target guard expressions come from the same parsed HoldFast functions.

These are proofs of the translated predicates. JSON decoding, iteration
over the rows and pairs, the static evaluator, translation to C, state
updates in the wrapper and machine execution remain outside those proofs.
Actual lifetime coverage and safe reuse require
[separate evidence](../extensions/assurance-profiles.md#static-memory-claims-stay-separate).

The [shared cases](../../tools/tests/fixtures/arena-placement-cases.json) contain
four accepted and three rejected layouts. They exercise equal offsets in
different pools, boundary contact with a reservation, and reuse between
two lifetimes. Each group pairs an `instance` with named placement arrays
under `accepted` and `rejected`. The tests also check that the generator
declines each accepted layout in this file.

Run the [focused cases](../../tools/tests/test_holdfast_arena_placement.py)
in Linux or WSL. Set `HOLDFAST_ARENAPLAN` to the local clone used in the
[pipeline](arena-lifetimes.md#try-the-pipeline) to build the pinned extension
and check its offsets on the scheduling example. Without the variable the
tests use recorded offsets. Both modes check the same accepted and rejected
layouts, require rejection of weakened byte and reservation bounds and
exercise generated C at two optimization levels.

```sh
HOLDFAST_ARENAPLAN="$PWD/../ArenaPlan" python3 tools/run.py test --only holdfast_arena_placement --require-toolchain --no-cache
```
