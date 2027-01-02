<!-- description: Use HoldFast vectors, deques, priority queues, sets and maps in caller-supplied storage. Check capacity limits and replay the collection contracts with Rocq. -->

# Bounded byte collections

Use [Collections.Bytes](../../stdlib/collections/bounded-collections/Bytes.hf)
to keep a vector, ring FIFO, map or set in caller-supplied storage.
Use a [deque](#double-ended-queue) to add or take work at either end,
or a [priority queue](#priority-queue) to take the lowest numbered priority first.
For 32-bit keys and values, use the [hash map](#hash-map-for-32-bit-keys).
The [importing client](../../examples/library-clients/containers/Client.hf)
logs a byte, schedules and dispatches bytes, and reads and saves settings.
To check its contracts against the locked provider, run these commands from
the repository root. Use `python3` on Linux or in WSL.

```console
python tools/run.py holdfast-parser lock-package . containers v1 --output containers.lock
python tools/run.py holdfast-parser check-assurance . containers.lock --preset safe --replay-rocq
```

## Storage and results

Initialize a readable and writable `Span<byte>` and set the live count to
zero. Pass the same count by `ref` on each update. The span length fixes
capacity, including zero. The ring also starts with head zero. A nonempty
buffer requires a head strictly below capacity. The map takes a second,
disjoint span of equal length for values.

| Collection | Logical contents | What the operations do |
| --- | --- | --- |
| Vector | The first `count` bytes, in order | `Append` adds one byte. `VectorAt` copies a live element. `Pop` copies the last element to `value` and shortens the prefix. |
| FIFO | `count` bytes in circular order from `head` | `Enqueue` adds at the tail. `Front` copies the oldest byte. `Dequeue` copies that byte to `value` and advances the head, wrapping after the final slot. |
| Map | Each live key maps to the value at the same index | `Lookup` copies a bound value. `Put` increases the count on insertion and writes the displaced value to `prior` on replacement. `Remove` writes the old value to `prior`. |
| Set | The distinct keys in the live prefix | `Contains` tests membership. `Insert` succeeds even for an existing member in a full set. `Erase` removes a member. |

These operations return a Boolean. A `false` result indicates absence
or exhaustion and leaves the caller's state unchanged.
`Position` returns the first matching index
or `count`. Both key collections use byte equality. Start from empty or
supply distinct live keys. Removal fills the hole with the last live
entry, so indices may change. Vacated storage stays initialized and can
retain old bytes. A shared element loan still in use blocks removal.
Copy the value first if you need to use it after removal.
[Public library contract](../language/first-release.md#public-standard-library) ·
[Relocation rules](../language/first-release.md#relocation-and-storage-reuse)

## Double-ended queue

Import [Collections.Deque](../../stdlib/collections/bounded-collections/Deque.hf) and
[Collections.Bytes](../../stdlib/collections/bounded-collections/Bytes.hf) together. Both use the
same ring, head and live count. Start with `head` and `count` at zero.

| Operation | Front | Back |
| --- | --- | --- |
| Add | `Deque.PushFront(ref items, ref head, ref count, value)` | `Bytes.Enqueue(ref items, head, ref count, value)` |
| Inspect | `Bytes.Front(in items, head, count, ref value)` | `Deque.Back(in items, head, count, ref value)` |
| Take | `Bytes.Dequeue(in items, ref head, ref count, ref value)` | `Deque.PopBack(in items, head, ref count, ref value)` |

For example, enqueue jobs 4 and 5 in a three-slot ring. Calling
[`RetryFirst`](../../examples/library-clients/containers/Jobs.hf#RetryFirst)
with job 3 wraps the head from slot 0 to slot 2. The order is now 3, 4, 5.
Popping the back returns 5 and leaves the head at slot 2. Dequeuing the
front returns 3 and wraps the head to slot 0, where job 4 is waiting.

Each call takes constant time and accesses at most one byte of storage.
Adding to a full ring or reading or taking from an empty one returns
`false` without changing any argument. At zero capacity all six calls fail.

## Priority queue

Import [Collections.PriorityQueue](../../stdlib/collections/bounded-collections/PriorityQueue.hf).
Supply two disjoint, initialized spans of equal length and start `count` at
zero. Slot `i` pairs `priorities[i]` with `jobs[i]`. Both bytes can take
any value, including zero. Smaller priorities run first.

| Operation | Successful result |
| --- | --- |
| `PriorityQueue.Enqueue(ref priorities, ref jobs, ref count, priority, job)` | Appends the pair and increments the count. |
| `PriorityQueue.PeekMin(in priorities, in jobs, count, ref priority, ref job)` | Copies the minimum pair into the two outputs and leaves the queue intact. |
| `PriorityQueue.DequeueMin(ref priorities, ref jobs, ref count, ref priority, ref job)` | Copies out the same pair, fills its slot with the last live pair and decrements the count. |

Ties go to the first live slot with the minimum priority. For example,
enqueue jobs 7, 8 and 9 with priorities 0, 2 and 2. Taking job 7 moves job 9
to the first slot, so [`NextJob`](../../examples/library-clients/containers/Jobs.hf#NextJob)
now reports job 9 ahead of job 8. Repeated pairs occupy separate slots.

Capacity `c` takes `2c` backing bytes. Enqueue writes two bytes in constant
time. Peek and removal each scan the live priorities once and use constant
scratch space. Enqueue on a full queue and either minimum operation on an
empty queue return `false` with both spans, the count and all outputs unchanged.

## Hash map for 32-bit keys

Import [`Collections.HashMap`](../../stdlib/collections/bounded-collections/HashMap.hf)
from `bounded-collections` revision `v1`. Give it two disjoint, initialized
`Span<byte>` buffers. For capacity `c`, supply `c` bytes of `tags`, at least
`8c` bytes of `entries` and a `usize` count. For example, 256 slots take
256 tag bytes and 2,048 entry bytes. Use the same buffers and count
throughout. Start with `var count = 0usize;` and call
`HashMap.Clear(ref tags, ref count)` before the first
insertion. It zeroes the tags and count, leaving the entry bytes alone.

| Call | On success | On failure |
| --- | --- | --- |
| `HashMap.Put(ref tags, ref entries, ref count, key, value, ref prior)` | A new key increases the count and leaves `prior` alone. Replacement writes the previous value to `prior`, even in a full table. | A new key in a full table returns `false` without changing anything. |
| `HashMap.Lookup(in tags, in entries, key, ref value)` | Copies the stored value and returns `true`. | A miss returns `false` and leaves `value` alone. |
| `HashMap.Remove(ref tags, ref entries, ref count, key, ref prior)` | Copies the removed value to `prior`, decreases the count and repairs the probe sequence. | A miss returns `false` without changing anything. |

All `u32` keys and values work, including zero. The
[route lookup](../../examples/library-clients/containers/Routes.hf#ReadRoute)
passes the default gateway as the output so that a miss keeps the default.
With zero slots, all three calls return `false`. Only the map operations
should change the buffers and count. Removed and cleared entries can
retain their previous bytes.

For short probes, choose a power of two with room to spare. At half load,
the 256-slot example holds 128 bindings. A multiply and two XOR shifts mix
the key. A power of two uses a mask to select the starting slot. Other
nonzero capacities use one remainder per bucket calculation. Linear
probing wraps at the end. A zero tag stops the search. A live tag holds
seven hash bits and a set high bit. Only a matching tag triggers a full
key comparison. Each entry stores the little-endian key followed by its
little-endian value.

Lookup and insertion inspect at most `c` slots. Deletion can examine
another `c - 1` slots after a hit. It moves an entry back only when its
probe path crosses the gap, then clears the final gap. This keeps displaced
keys reachable without accumulating deleted markers. All operations use
constant scratch space. The deterministic hash is for trusted inputs.
Keys chosen to collide can force linear work.

Run `python3 tools/run.py test --only holdfast_hashmap --require-toolchain`
in Linux or WSL. The [native tests](../../tools/tests/test_holdfast_hashmap.py)
check generated C11 against an independent dictionary and measure optimized
lookups. The [comparison](../../tools/tests/fixtures/hashmap.c) uses the
same shuffled byte-sized queries and equal numbers of hits and misses
for both maps. A linear scan can be faster for a handful of byte keys.
The larger run keeps 32,768 bindings in 65,536 slots and measures
lookups and remove-and-insert pairs on shuffled 32-bit keys. Each timing
is the median of seven batches of 131,072 operations after a warm-up.
The tests check results and access bounds independently of elapsed time.

## Counting by key

Use `Increment(ref keys, ref values, ref count, key)` for a byte histogram.
The [client's `CountRead`](../../examples/library-clients/containers/Client.hf)
uses it to count setting reads. The live count tracks distinct settings.
The associated bytes track their frequencies. The return type is `CountUpdate`.

| Return case | Condition | Change |
| --- | --- | --- |
| `Added` | Absent key with room | Append the key with value one and increase the live count. |
| `Incremented` | Present key with value below 255 | Increase only its value, including when the table is full. |
| `CountOverflow` | Present key with value 255 | Preserve both spans and the live count. |
| `TableFull` | Absent key without room | Preserve both spans and the live count. |

One scan distinguishes absence from a stored zero. A hit reads one
counter after the scan. A miss reads none. The source contracts specify
the returned case, live count and both complete spans after each call.
The [native checks](../../tools/tests/fixtures/bounded_collections.c)
compare the full backing bytes and count every read and store, including
the transition from 254 to 255 and refusal at 255.

## Moving a FIFO in arrival order

`MoveFifo` transfers the queue between two disjoint, initialized byte spans.
Pass both spans and both pairs of head and count by `ref`. The destination
must be empty with room for the live bytes. No element loan may remain
in use during the move.

For example, start with five slots, head three and count three. The move
copies slots 3 and 4, then slot 0, into destination slots 0 through 2.
It never reads slots 1 or 2. Both heads become zero, the source count
becomes zero and the destination count becomes three. The caller may reuse
the source immediately. Its inactive bytes remain initialized and may
retain data. The destination suffix stays unchanged.

The first range has length `min(count, capacity - head)`. A second range
copies any remaining bytes from slot zero. An empty queue, including one
with zero capacity, needs no byte access. A full queue moves every byte.
The operation uses constant scratch space, reads and writes exactly
`count` bytes and needs no per-slot flags. Logical occupancy follows
the head and count. The operation is specific to initialized byte spans.
It does not transfer ownership of arbitrary values in vacant storage.

The [FIFO proofs](../../tools/rocq/bounded_fifo.v) check the generated
destination and metadata against the queue's logical order, and relate the
two source ranges to the occupied slots. The
[C11 checks](../../tools/tests/fixtures/bounded_collections.c) record each
copy address independently and drain the destination after overwriting
the old storage.

## Moving jobs with vacant slots

The [job queue](../../examples/memory/FifoJobs.hf) stores records with a ticket
and a priority. To move a queue with capacity `c`, head `h` and live count
`n`, split the source at the head and the empty destination after `c - h`
slots. Pass the four disjoint buffers to `MoveJobs`. Bases and capacities
use slot units. Each source buffer needs only its live prefix initialized.

| Buffer | Capacity | Live entries before the move | Live entries after the move |
| --- | ---: | ---: | ---: |
| Source tail | `c - h` | `min(n, c - h)` | 0 |
| Source wrap | `h` | `n - min(n, c - h)` | 0 |
| Destination first | `c - h` | 0 | `min(n, c - h)` |
| Destination second | `h` | 0 | `n - min(n, c - h)` |

For five slots, head three and three jobs, the two calls to
`CopyRepresentation` stage slots 3 and 4, then slot 0. The two
`TransferType<Job>` calls release those source slots and give the
destination ownership. The caller uses head zero and count three for
the destination and can initialize the source again. The C11 client
reserves staging space for `c` records and performs two passes over
the `n` live records. Neither pass examines the vacant source gap.

The [ownership proof](../../tools/rocq/owned_fifo.v) assigns each entry a
distinct identity even when two records have the same value. Enqueue
initializes a vacant slot. Dequeue releases the head while preserving
the other owners. The two runs visit each live slot once in arrival order.
The staged destination stays unreadable until transfer. The moved queue
has the same sequence of owners and preserves the unused destination
suffix. The proof assumes separate buffers under exclusive access and
requires the [element relocation law](../language/first-release.md#relocation-and-storage-reuse)
at each old and new address. A type with interior pointers must establish
that law separately.

The [record proof](../../tools/rocq/fifo_job_transfer.v) links the four
generated post-states to that sequence for the caller's split. Draining
the moved queue returns every owner in order and leaves both buffers
vacant. The
[native caller](../../tools/tests/fixtures/owned_fifo.c) checks all
capacities through 32, all valid heads and counts, and reuse of both
donor ranges before reading the result. These checks cover the record
model and local C11 execution. The
[deployment requirements](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
also cover target representations, address mapping and caller authority.

Run the [job tests](../../tools/tests/test_holdfast_owned_fifo.py) in Linux
or WSL with `python3 tools/run.py test --only holdfast_owned_fifo --require-toolchain`.

## Moving the backing store

The [slot client](../../examples/memory/CollectionSlots.hf) uses two disjoint
`Slots<byte, 256>` buffers. If the span has capacity `c`, initialize the
first `c` source slots and leave the destination vacant. Move all `c`
bytes, including inactive entries. Moving just a physical prefix could lose
the tail of a wrapped FIFO. Keep the head and count unchanged and use the
new storage for subsequent operations. Move the map's key and value
buffers separately before using the map again.

`SaveAndMove` copies the first physical byte into a local before calling
`MoveBacking`. Passing that element by shared loan across the move is a
source error. At capacity zero, call `MoveBacking` directly. The C11
implementation stages `c` bytes and copies them to the vacant destination
before clearing the source live count. Each move needs two passes and
room for `c` staged bytes. Ordinary collection operations have no staging
cost.

The [slot proofs](../../tools/rocq/bounded_collection_slots.v) relate each
represented read to the generated span model and prove the processed
prefix and remaining suffix at each logical step. A zero head visits the
vector and set in index order. The map pairs matching indices. The same
step follows the FIFO across wraparound. The proofs cover any fitting
capacity. They show that no element of the destination is readable
between copy and transfer, and no element of the source is readable
afterward. Reusing the vacated storage requires fresh initialization.

## Cost and replay

For `Collections.Bytes` at capacity `c`, the caller supplies `c` bytes for the vector, ring or set,
and `2c` bytes for the map, plus the descriptors and scalar state above.
Apart from relocation, vector and FIFO operations make at most one byte access. A map or set
operation compares at most `count` keys. Beyond the scan, map removal
reads at most three bytes and writes at most two. Other map operations
need at most one extra read and two writes. Set updates need at most one
extra read and one write. Scratch space is constant. These operations
use at most four scalar locals each and can call the key scan once.

Run the [collection tests](../../tools/tests/test_holdfast_bounded_collections.py)
in Linux or WSL.

```console
python3 tools/run.py test --only holdfast_bounded_collections --require-toolchain
python3 tools/run.py test --only holdfast_deque --require-toolchain
python3 tools/run.py test --only holdfast_priority_queue --require-toolchain
```

The [deque checks](../../tools/tests/fixtures/deque.c) exercise every head at
capacities zero through 256. The [priority queue checks](../../tools/tests/fixtures/priority_queue.c)
compare the generated C11 with independent counts for each priority and job.
They check minimum selection, ties, reuse of a freed slot and access bounds.

The [FIFO proof](../../tools/rocq/bounded_fifo.v) reads the generated results
and post-states at every capacity representable by `usize`. It follows the
head one step at a time. For each live position `i`, the slot is
`(head + i) mod capacity` using unbounded arithmetic. With space available,
`Enqueue` writes only the next free slot. On success, `Dequeue` removes the
head from the live slots and returns the byte that `Front` sees. Repeated
calls drain the sequence in order, then report absence. At capacity zero
the ring is both full and empty. All three operations return `false`
without changing caller state.

The [collection proofs](../../tools/rocq/bounded_collections.v) retain the
four-slot comparison with the [ring transfer model](../assurance/workflow-contract.md#bounded-fifo-ring-trial-and-disposition).
They also check append framing, first-match search, binding replacement,
reinsertion, exhaustion, removal and agreement between the map and set.
The [C11 checks](../../tools/tests/fixtures/bounded_collections.c)
run instrumented operations at capacities zero through 256. They cover
every starting head and every byte key, including full replacement and
wraparound. They move each collection and reuse its old storage before
reading the new one. The FIFO also moves back after its first removal
without replacement. The driver detects a stale transfer count and
repeated copies of the first byte. The first capacity that exposes a
corrupted wrapped byte with four live entries is five.
The source proofs and C checks concern
initialized byte spans.
The [executable assurance rules](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
govern deployment claims.

## Counting words in borrowed storage

The [span counter](../../examples/systems/WordCountSpans.hf) implements the
[mathematical example](../../examples/systems/WordCount.hf) with two entries
and a caller-owned, three-byte key buffer. Start with zeroed metadata
and supply a disjoint span of validated UTF-8 for each call. Reuse the
input as soon as the call returns. Only a new word needs key storage.
A hit in either entry succeeds with no byte copies even when the key
buffer is full. An exhausted `usize` counter returns `CountOverflow`.
On refusal the table, including its key bytes, stays unchanged.

The [native comparison](../../tools/tests/test_holdfast_word_count_spans.py)
checks each call against a dictionary, including the offsets, bytes copied
and unused capacity. It overwrites the input after every operation.
Its [caller](../../tools/tests/fixtures/word_count_spans.c) checks
[UTF-8 in two parts](../language/first-release.md#ordered-utf-8-validation),
including a split inside `é`. A malformed word fails before entry, leaving
the table, both descriptors and arena bytes unchanged. The benchmark
validates its contiguous inputs during setup, outside the timed update.
Run it in Linux or WSL with
`python3 tools/run.py test --only holdfast_word_count_spans --require-toolchain`.
