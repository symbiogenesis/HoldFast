<!-- description: See how HoldFast models interior mutability through invariant-guarded cells, checked dynamic borrows, snapshots, and concurrent scalar updates. -->

# Interior mutability and interference contract

> Design for local cells, checked dynamic borrows and concurrent protocols
> beyond the [first-release subset](../language/first-release.md#release-boundary).

## Scope and shared interface

Cells, dynamic borrows and concurrent protocols need clients and checked
representation and operation laws. Sealed interfaces grant only declared rights.
[Ordinary ownership and loans](../language/first-release.md#ownership-libraries)

The core judgment supplies stable `Gamma`, use and dependency rows and `Delta`
for owners, loans and protocols. Outcome-indexed transitions preserve captures,
effects, event counts, representation and exit duties.
[Resource interface](graded-foundation.md#resource-and-computation-interface) ·
[Core judgments](../language/core-design.md#judgments-and-interpretations)

`Capture`, `Dup`, `Dispose`, `Suspend`, `Transfer` and `Share` need resource
laws. Invocation counts need trace interpretation. `Own(r,shape,snapshot)`
belongs in `Delta`. Stable identity `r` and historical snapshots can index
`Gamma`. Current contents require synchronization.

The concurrent candidate uses private packets and tasks with an atomic scalar
counter. Qualify it with a client and proof over the selected memory model.
[Atomic profile](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-15-026)
· [Exclusive-access constraints](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-096a)

### Interpretation commitment

Interpret local operations in the resource logic and target operations and
interference in pinned Sail. Prove substitution, capture, exit preservation
and erasure over those computations and representations.
[Frontend admission](full-language-review.md#frontend-admission)

## Representation, authority and open invariants

A cell declaration binds identity, domain, fixed footprint/layout, lifetime/generation, contents type, invariant, transitions, interference, operation rights and concrete memory representation. The latter includes CHERI permissions, tags, provenance, temporal state and initialization; naming an invariant proves none of them.

The arrows relate assertions about the selected anchor computation.

```text
CellDecl(c, domain, generation, footprint, representation, invariant, protocol)
Closed(c, state) * OpRight(c, operation) * Frame
  -- operation --> Exit(result, Closed(c, state') * Returned(result) * Frame)

open:  Closed(c, s) * OpenPermit(c, scope)
       -> Open(c, scope, s) * Representation(c, s) * CloseDebt(c, scope)
close: Open(c, scope, s) * Representation(c, s') * invariant(s')
       * CloseDebt(c, scope) -> Closed(c, s')
```

Opening needs exclusive permission, a reentry mask and separation from
overlapping permissions. `open (ref ...) lifts Clause, ... { ... }` records
`CloseDebt(c, scope, lifted)`. Restore lifted clauses at the closing brace and
unlifted clauses at every write that invalidates them. Live debt forbids
`return`, `break`, `continue`, `recur`, `?`, suspension, capture and whole-receiver calls.
Nest in acyclic order over disjoint footprints and frame unborrowed resources.
[Selective invariant syntax](../language/surface-grammar.md#resource-contracts-and-lexical-handler-capabilities)

A local opening permits no interfering activation before close. A concurrent invariant opens only for a proved logically atomic operation or a proved exclusive ownership phase; an indivisible AMO does not make surrounding code atomic. Close consumes its debt once, restores the current representation and ends interior loans before return.

Seal representation primitives against forged handles, casts, exposed fields and untyped bypasses in source and final code. Load/store capability permission alone proves no ownership state. [R-05-096b](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-096b) still requires binary splits and the manifest join. Shared scalar capabilities are privately injected at composition; a received integer identity grants none.

## Local cells

`LocalCell(d,c,T,I)` is confined to domain `d`, with state `Full(v)` satisfying `I(v)` or an explicitly supported `Empty`. Its fixed representation stores authority once. Private storage may hold owners/capabilities only under its representation and lifecycle laws; this grants no concurrent sharing.

| Operation | Entry and result contract |
| --- | --- |
| `snapshot` | Establish a stable mathematical value related to the current representation during one authorized observation. An executable copy additionally requires a duplicable contents representation and declared destination storage. |
| `replace(new)` | Consume the new represented value, prove `I(new)`, install it and return the old value by move. No copy of either owner survives inside the cell. |
| `take` | Available only for a cell whose invariant includes `Empty`. Move the value out, leave `Empty`, and make operations requiring `Full` return a typed empty result. |
| `put` | Consume `Empty` and one owned replacement; return `Full` under its invariant. An occupied-cell result returns the unconsumed replacement. |
| `with_update(f)` | Open the invariant and pass a scoped view to a callback with checked transitive effects and captures. Every callback outcome closes the invariant and returns no interior view. The contract states whether an error preserves the entry value or returns a valid changed value. |

Authority-bearing `T` supports scoped observation, authority-free pure projection or `take` by move, never unrestricted `get : T`. An unretained displaced value from `replace` requires explicit disposal.

A scoped callback cannot suspend, capture control, call unknown/reentrant code, publish its view or retain it transitively in a result, closure, cell, task, continuation or exception-like encoding. Exclude the opening identity and descendant loans from the whole result capture closure; a lifetime marker alone is insufficient. Frame laws permit disjoint resources. The default rule also forbids alias reentry into the open cell.

## Checked dynamic borrows

`BorrowCell(d,c,T,I)` supports aliases within a domain. States are `Idle(v)`,
`Readers(v,S)` for a bounded set of live identities and `Writer(v,g)` for one
write guard. A counter and guard-slot implementation proves identity
correspondence, overflow exclusion and exact decrement at release.

| Transition | Required result |
| --- | --- |
| `try_read` from `Idle` or `Readers` | Allocate a guard from declared capacity, preserve the same immutable contents, suspend conflicting writes and return a scoped read view. |
| `try_read` from `Writer` | Return `BorrowConflict`; leave cell and caller resources unchanged. |
| `try_write` from `Idle` | Produce one scoped write guard, suspend all overlapping parent access and open the representation under its close debt. |
| `try_write` from `Readers` or `Writer` | Return `BorrowConflict` without a view or partial state change. |
| Reader capacity exhausted | Return the declared capacity verdict, with no counter wrap and no guard created. |
| Release read guard | Consume its identity once, remove exactly that reader, and restore `Idle` only when no reader remains. |
| Release write guard | End descendants, prove the invariant of the final value, consume guard and close debt, and restore `Idle`. |

Public `with_try_read` and `with_try_write` bracket nonescaping guards. Examine
conflict and capacity results and release each guard once. The checker rejects
duplicated guards, missed or repeated releases and forged decrements.

Reader guards permit compatible reads and forbid footprint mutation; writer guards exclude all overlapping parent, wrapper, device and closure access. Reborrows suspend parents until descendants end. Both scopes forbid suspension/capture, including ready `await`; a future stable read-guard extension needs its own `Suspend`, represented lifetime and cancellation release proof. A conflict branch runs only the sealed state operation, with no callback or second opening.

### Scoped byte-cell replay

Run the [two-reader example](../../tools/tests/fixtures/borrow_cell.hf) with
the [cell checker](../../tools/toolchain/borrow_cell.py).

```text
python tools/run.py holdfast-parser check-cells --source tools/tests/fixtures/borrow_cell.hf --max-readers 2
```

The outer reader sees 5 before and after the second reader. A third reader
gets `CapacityExhausted`, and a writer gets `BorrowConflict`. After both
readers close, the writer obtains the cell, excludes an alias read and sets
the byte to 9. The next alias read observes 9. Set `--max-readers 1` to see
the checker reject the second reader's success assertion.

The supported source ends in one closed public `Unit` function. Start with
one to 32 fresh `BorrowCell.New` bindings of the same payload type. Each owns
a distinct guard table. A local `shared ref` alias keeps the original cell
identity. Declare a reader capacity from 0 to 32 per cell. The checker
allows up to 32 definitions of scoped callbacks and 32 `WithTryRead` and
`WithTryWrite` calls, counting both source sites and executed calls.
Use one `scoped in` or `scoped ref` parameter of the payload type, a unit
return and an immediate assertion of each call's outcome. No view may escape
to a result or nested callback. The checker checks even skipped callbacks for
forbidden operations, including suspension and explicit release.

The payload may be a byte, a Boolean or the last plain record declared before
the function. Each record has distinct named fields of type `byte`, `u8`,
`bool` or an earlier record. Initialize with positional constructors and
matching literals. Up to 32 scalar fields are supported after expanding
nested records. A reader can assert the value of a scalar or a selected
field. A writer can replace a scalar byte once or assign Boolean and record
fields in sequence. Values may be matching literals or immutable scalar
copies. The checker allows 128 executed scalar accesses.

The [record fixture](../../tools/tests/fixtures/borrow_cell_record.hf) writes
each field in a separate callback, then reads both fields through a cell
alias. Rocq checks each projected write and its preserved companion field.
The [nested fixture](../../tools/tests/fixtures/borrow_cell_nested.hf) writes
the same field twice, changes two Boolean fields and attempts a conflicting
write through an alias. Two readers observe the final values and the bytes
that must survive unchanged. The receipt lists the field paths, types and
zero-based indices in declaration order. Each `write_field` or `observe_field`
step gives the guard, field index, value and source span. In particular,
the receipt identifies each write separately from the guard release.

The [field proof](../../tools/rocq/mutation_cell_laws.v#mut_borrow_field_frame)
checks the field type and byte range, preserves the number of fields and
frames every other index. The [writer proof](../../tools/rocq/mutation_cell_laws.v#mut_borrow_field_write_keeps_guard)
keeps the same guard live after an update and excludes both reads and writes
through the cell until the writer closes.

The [protocol checker](../../tools/toolchain/mutation_laws.py) derives each
outcome independently from the active guards. The receipt binds source and
Gallina digests and records the steps and source spans. Rocq checks each
acquisition, observation, refusal and release against the
[borrow-state definitions](../../tools/rocq/mutation_cell_laws.v).
The source projection, field path resolution and scope checks run in the
development tools. The proof covers the projected trace.

### Callback captures and task checkpoints

Run the [copy client](../../tools/tests/fixtures/borrow_cell_captures.hf) and
[task client](../../tools/tests/fixtures/borrow_cell_task.hf) through the same
checker.

```text
python tools/run.py holdfast-parser check-cells --source tools/tests/fixtures/borrow_cell_captures.hf --max-readers 2
python tools/run.py holdfast-parser check-cells --source tools/tests/fixtures/borrow_cell_task.hf --max-readers 2
```

A callback may be inline or bound by an earlier `let`. A reader can save a
scalar from its current view with `let saved = input.Value;`. Passing this
copy to a nested writer retains the scalar. Passing the reader's guard
would violate its scope. A callback can delegate its current view directly
to a checked callback of the same mode, as in `copySample(in observed);`.
The delegate uses the original guard and must finish before the caller
continues. Repeated delegation counts toward the same write limit.
The checker refuses recursion, unsealed getters, suspension under a guard
and attempts to use another callback's view. It limits expansion at a
delegation site to 160 actions and budgets 8,192 resource nodes across
callback definitions, active callback stacks and checkpoints.

The copy client reads the same source twice with an update in between.
Each invocation copies a byte and a Boolean into a second cell while
preserving both tags. An attempted write through a source alias conflicts
with the two readers. During the source update a nested reader also
conflicts. Neither blocked callback executes. The receipt identifies each
callback, its captures in first-use order, the copied scalar slots, each
delegated call site and the guard it uses. `assert Dup(advance);` checks an
environment containing a byte. Replacing `Dispose(forward)` with
`Dup(forward)` fails because the delegated callback retains cells.

For the async entry, declare a single closed `async Unit` helper immediately
before the client. The helper body and both cancellation bodies must each
return unit with no other actions. The entry awaits the helper directly at
one to 32 sites. Each [ready checkpoint](handlers-async.md#sequential-async-composition)
requires closed guards. The checker records every binding still in scope
except discharged verdicts and checks suspension and disposal of the frame
and its continuation. The example reads 7 before the first checkpoint,
updates through the alias and reads 13 after the second checkpoint.

The [structural predicates](#transfer-sharing-and-lifecycle-eligibility)
apply separately to a callback, its enclosing frame and the continuation
retaining that frame. The guarded profiles also include every active
callback, its cell and guard identities and each writer's close debt.
Rocq checks all five Boolean results for arbitrary contents of the
captured scalar slots. A live guard prevents suspension and disposal.
At the task checkpoints both become possible, but the retained cell still
excludes transfer and sharing. These are checks of the projected resource
trees. The ready helper exercises no pending task execution, frame allocation
or cross-domain transport.

## Snapshots and dependent indices

`Snapshot(c,e,x)` records immutable `x` at logical event `e` unless the
interface represents it. Current facts need fresh agreement and read
permission. Concurrent scalar observations describe one linearization point.

For a packet with capacity `N`, represented length `n` and `length(xs) = n <= N`, snapshot `n0,xs0` remains stable after replacement with length `n1`. `i < n0` still indexes `xs0`; current access needs fresh permission and `i < n1`. A type-changing shape update consumes the old owner and returns a dependent pair with represented `n1` and erased inequality proof.

A multi-field copy needs exclusion throughout or a proved snapshot protocol; separate loads, a sequence counter around a racing non-atomic copy, or atomic payload bytes do not suffice. The selected interface publishes a complete immutable payload. Retained refinements must withstand actual interference, including hidden getters/callback writes.

### Snapshot histories and packet copies

The [mutation checker](../../tools/toolchain/mutation_laws.py) records each
`replace_packet` with the packet identity and replacement bytes. A
`take_snapshot` binds one name to one observation and a position in that
history. The [frame theorem](../../tools/rocq/mutation_cell_laws.v#mut_snapshot_exact_frame)
proves agreement exactly when every intervening replacement targeted
another packet. The [non-revival theorem](../../tools/rocq/mutation_cell_laws.v#mut_snapshot_no_revival)
covers arbitrary writes before and after the replacement, even when the
bytes and length return to their original values. Logical events are
unbounded natural numbers.

Use `read_snapshot` for a historical byte. For `read_current`, omit
`snapshot` to observe the packet afresh or supply the snapshot name to
require agreement. A current read and a new observation require exclusion
of a live writer. On a published packet, supply an active `reader`.
The publisher must reclaim the packet before replacement.
The checker refuses duplicate packet identities and snapshot names.

The `copy_nonatomic_payload` operation checks the same current agreement
and requires a separate initialized `destination` byte array. The
[copy theorem](../../tools/rocq/mutation_cell_laws.v#mut_snapshot_copy)
checks the prefix, original extent, preserved suffix and capacity refusal.
The [replay cases](../../tools/tests/test_holdfast_mutation_laws.py#_snapshot_history)
cover equal-byte replacement, same-length changes, disjoint writes and
restoring a prior value.

### Fixed packet backing and publication

The packet checker uses one initialized byte array per packet. At
`init_packet`, the optional `backing` array must begin with `payload`.
Omitting it gives the packet exactly the initial payload's capacity.
A replacement must fit within that allocation. It sets the represented
length, advances the event and preserves the unused backing bytes. Shortening
the packet leaves the old tail in storage. A copy stops at the new length.
The [storage proof](../../tools/rocq/mutation_cell_laws.v#mut_storage_history)
relates each packet's projected transitions to the global replacement
history, including writes to other packets.
The `packet_slots` diagnostic shows the full backing to the trace author.
Use `packet_copies` to inspect what each successful copy placed in its
destination.

| Operation | Required transition |
| --- | --- |
| `publish_spsc` | Consume private writing and offer the initialized prefix for immutable use. |
| `spsc_acquire_reader` | Issue a fresh `reader` ticket on a published packet. The holder can observe the event, length and bytes. |
| `spsc_acquire_dma` | Issue a fresh `holder` ticket on a published packet. It delays reuse and grants no CPU read permission. |
| `spsc_release_reader` or `spsc_release_dma` | Retire the matching live ticket. A device release represents confirmed quiescence. |
| `spsc_reclaim_write` | Restore private writing on a published packet after the last ticket retires. |

A ticket name denotes one grant per packet and kind. Use a new name at
each acquisition, including after reclaim. The checker assigns even
identities to readers and odd ones to devices. The
[retirement proof](../../tools/rocq/mutation_cell_laws.v#mut_ticket_retirement)
excludes later reads, release or reacquisition through a retired ticket.
An initial `published` flag starts with an already published packet and no
holders. A private `writer_live` flag excludes observations until publication.

Rocq checks the projected actions against the initial and final backing
and live and retired tickets. The
[copy proof](../../tools/rocq/mutation_cell_laws.v#mut_publication_copy)
allows each byte to come from a different state reachable during the
reader's grant. Other holders can arrive and leave. The live grant keeps
the descriptor and allocation stable and excludes reclaim and replacement.
The [two-publication example](../../tools/tests/test_holdfast_mutation_laws.py#_publication_scenario)
copies three bytes, retires two readers and a device ticket, then reuses
the same four-byte allocation for a one-byte packet.
The [reuse theorem](../../tools/rocq/mutation_cell_laws.v#mut_publication_reuse)
constructs a successful reclaim, write, publication and fresh observation
for every fitting byte sequence and fresh reader after quiescence. Even
an identical replacement invalidates the previous snapshot's current facts.

The freestanding C11 replay provides eight tickets and two bit masks for this
example. Rocq checks the [membership test](../../tools/rocq/mutation_cell_laws.v#mut_ticket_mask_test),
[release](../../tools/rocq/mutation_cell_laws.v#mut_ticket_mask_release)
and [reclaim test](../../tools/rocq/mutation_cell_laws.v#mut_ticket_mask_reclaim)
for the modeled masks. The checker uses unbounded logical events and
ticket identities. The bounded C driver refuses an exhausted counter
or a ticket outside its mask. It exercises sequential transitions.
Hardware ordering, capability separation, authentic device completion
and the correspondence from compiled operations to the model require the
[machine publication laws](#immutable-publication-and-reclamation).

#### Packet transfers through the arena

Run `python tools/run.py holdfast-parser check-arena-trial` to exercise
the [joint protocol](../../tools/rocq/publication_dma.v) with a fixed
[device arena](../language/systems-profile.md#fixed-capacity-arena-trial).
One queue stages the published prefix in a disjoint device range.
The arena generation selects an odd ticket in the packet's eight-bit
mask. A busy arena, an unpublished packet or exhaustion of the four
device tickets refuses the transfer. The ticket gives no CPU read access.

A completion must match the generation, packet event, offset and length
and carry confirmation of quiescence. Cancellation leaves both grants
live. The [stability proof](../../tools/rocq/publication_dma.v#stable_until_completion)
covers any finite interleaving of cancellations, refused completions and
other packet actions that leave the device ticket outstanding. The
[staging proof](../../tools/rocq/publication_dma.v#staged_bytes) identifies
every copied byte and preserves all bytes outside the requested extent.
After confirmation, a remaining CPU reader still prevents packet reuse.
Resetting the arena through its release gate preserves the generation.

The [C11 replay](../../tools/toolchain/publication_dma.c) runs four
transfers. It alternates the order of CPU release and device completion,
shortens the packet, checks the old tail, and tries the previous completion
after reissue. The tests run the sequential operations on private copies
before committing both states. The queue owner must serialize these
changes, protect the receipt and ticket table, and obtain confirmation
from the real device. Neither a matching receipt nor a local store
followed by a load establishes quiescence.

### Ante as a candidate for static invalidation

[Ante's place-and-mutation design](https://antelang.org/blog/safe_cyclic_mutability/) could infer local-view invalidation. Distinguish address validity from current-content refinements: stable scalar overwrite may preserve a view while invalidating `current(c) = x`. Accept disjoint stable-field updates preserving view/invariant; reject use after invalidating replacement, container mutation or destruction. Hidden callback writes and handler capture need the same analysis.

The proposed proof context records a current fact's dependency footprint
separately from a view's address and lifetime footprint. Dependencies use resolved
places and operation contracts, including transitive call effects. After a
possibly overlapping write, reuse needs checked preservation or re-establishment
of the current fact; an unknown effect leaves that premise unresolved. Historical
snapshot facts remain stable. The [borrow-analysis promotion contract](../language/core-design.md#borrow-analysis-promotion)
connects these obligations to source checking without selecting shared mutation
for the synchronous release.

Qualification requires ownership, opening, closing and capture laws for every
exit, including suspension and cancellation, plus local-domain and artifact
exclusivity evidence. [Ante design comparison](https://github.com/symbiogenesis/FreeHold/blob/main/docs/background/architectural-alternatives.md#ante-place-sensitive-mutation-and-invalidation)

## Transfer, sharing and lifecycle eligibility

Eligibility is transitive through fields, instantiated parameters, environments, tasks and stored continuations. Sealing representation requires a checked theorem exposing its real captures/operations to verification.

| Predicate | Evidence required |
| --- | --- |
| `Capture(v)` | Whole transitive set of retained identities, permissions, loans, close debts and terminal obligations; distinguish temporary evaluation effects from retained state. |
| `Dup(v)` | Duplicating the represented value and its associated resource predicate preserves ownership and all protocol obligations. A duplicable descriptor does not duplicate an access grant. |
| `Dispose(v)` | Exact disposal transition for stored owners, must-erase values, guards and relevant results. An unknown finalizer is no evidence. |
| `Suspend(v)` | Stable represented storage, closed invariants, permitted live loans, preserved obligations and a bounded resume/cancel path at the checkpoint. |
| `Transfer(v,d1,d2)` | Sender loses access before receiver gains it; every retained field is transferable and remains live. Cross-compartment transfer conforms to the fixed grant/manifest protocol. |
| `Share(v,D)` | All participants have separately justified operation rights; the contents representation, permitted interference and observation policy remain sound under simultaneous use. |

Default `LocalCell`/`BorrowCell` have no cross-domain `Share`. Moving a quiescent cell requires no guards, loans or open debt, loss of old-domain handles, and proved domain/storage transfer/rebinding. Wrappers, grades, callbacks and hidden local/thread-local state bypass none of these. [Ambient-state exclusion](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-039) includes caches, registries and lazy initialization behind pure-looking methods.

Shared scalar capabilities stay in private participant environments. Shared mutable memory holds only declared scalars, never capabilities, capability-bearing closures/continuations or task frames. Private stable storage may hold a capability-bearing continuation; transferring it needs a proved fixed-authority-graph protocol, not a pointer serialized into a shared cell.

The [local protocol checker](../../tools/toolchain/mutation_laws.py) checks
`Dup`, `Dispose`, `Suspend`, `Transfer` and `Share` over the supplied resource
tree. A frame or closure lists its fields in order. A local cell, borrow cell
or continuation contains exactly one resource. Scalars, capabilities, loans,
guards and close debts are leaves. Unknown kinds, hidden children, mismatched
fields and nesting beyond 64 levels refuse before checking eligibility.
The generated proof checks the requested predicate on the whole tree.

For example, a continuation may retain a frame containing a closure over an
idle local cell with a scalar payload. The structural check permits suspension
in this case. It rejects transfer because the tree supplies no proof that the
cell can change domains. A retained guard also prevents suspension and
disposal. The [suspension theorem](../../tools/rocq/mutation_cell_laws.v#mut_suspend_retained)
applies to any retained descendant. The [transfer theorem](../../tools/rocq/mutation_cell_laws.v#mut_transfer_requires_quiescent_unrestricted_storage)
also excludes capabilities and both kinds of local cell. The
[scoped source checker](#callback-captures-and-task-checkpoints) reconstructs
these trees for its selected clients. Runtime quiescence, cross-domain
delegation and rebinding require separate evidence.

## Concurrent protocols and the actual memory model

`ConcurrentCell(c,g,S,P)` declares state machine `P`, interference, participant roles, scalar representation `S`, rights and linearization/release points. Each operation proves its functional relation, invariant preservation, published resource transfer and observations. An atomic success is one transition at its proved point; failures establish declared unchanged/partial state, not implicit rollback.

The target is [Ztso](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-15-004) with [whole-path ordering](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-15-015a). The [Sail AMO implementation](https://github.com/symbiogenesis/FreeHold/blob/main/model/model/extensions/A/zaamo_insts.sail) decodes `AMOADD`, adds a word and writes it; [memory access](https://github.com/symbiogenesis/FreeHold/blob/main/model/model/sys/mem.sail) classifies accesses. These are inspected subjects, not checked HoldFast atomic laws or a concurrent-logic instance.

Lowering names the same pinned Sail term, width/alignment, capability load/store permissions, PMA support, tags, `aq`/`rl` and observations. Distinguish ordinary memory, MMIO and DMA. Forbid widening across neighbors, synthesized CAS/LR-SC, locking `libatomic`, unsupported capability atomics and non-atomic aliases into atomic footprints.

### Immutable publication and reclamation

The [SPSC lifecycle](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-12-094) permits exclusive initialization, consumes writing at publication, grants immutable reader access and restores writing only after all readers/device holders end or are revoked with quiescence. Shared descriptors contain scalar indices/lengths; receivers resolve private tables and validate generation, extent and rights.

Publication orders payload stores and producer loads before the publication-index store; consumption orders the observing load before subsequent descriptor/payload loads and consumer stores. Prove these store-to-store/load-to-store and load-to-load/load-to-store edges from Ztso, compiler preservation and per-hart fabric ordering. The [fence-free ring contract](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-12-008) requires that proof; annotations supply none.

Ztso lacks general store-to-later-load ordering. Reclamation needs terminal acknowledgments and ownership transitions; local store-then-load proves no peer stop. A protocol needing that edge must prove a legal drain fence's semantics/bound or use another protocol. Fences cannot repair overlapping non-atomic authority. Guard release, publication, cancel acceptance, terminal completion and reuse remain distinct.

#### Visibility through FIFO store buffers

The [publication model](../../tools/rocq/publication_order.v#visibility)
uses separate ranges for packet data and completion. Each peer sees a
prefix of the sender's FIFO store buffer. The producer enqueues each byte,
then the new length, then a fresh event. A poll can observe the event
exactly when all these writes have drained. The consumer loads the length
after the poll and each byte after the length. Each load may see a
different prefix. The [reader proof](../../tools/rocq/publication_order.v#through_reader)
relates the result to the live packet ticket, the logical copy and its
capacity check. A shorter publication preserves unused backing bytes.

The consumer retires its ticket and posts a completion on the reverse
channel. The [reuse proof](../../tools/rocq/publication_order.v#reuse_iff)
requires the completion byte, length and new event to reach the producer
and every other ticket to retire. The [controls](../../tools/rocq/publication_order.v#ordering_matters)
exhibit stale bytes when the marker arrives first, either consumer load
is hoisted, or a marker is reused. The [local audit](#counter-representation-and-operation)
checks these cases. Event freshness, store order, ordered consumer loads,
the physical address map and authentic device quiescence still need proofs
for the actual compiler and fabric.

[R-12-099](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-12-099) changes generation before restart/revocation reuse, invalidating old handles/queued indices. Equal indices/counts prove no freshness: retire all old-generation rights. [R-08-046](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-08-046) also retains quarantine, revocation and sweep where applicable.

## Concrete scalar service and composed client

The concurrent candidate sums committed packet lengths in an aligned atomic
`u64` `CountCell(c,g)`, zeroed per generation and requiring private capabilities
and operation rights. Issue the unique `AddOnce(c,g,k,n)` for live request
`k` and represented length `n` only if the sum and all allowances fit in `u64`.
Commit consumes the token and adds `n`. Precommit cancellation retires the
token and frees its range. New traffic needs fresh allowance or a quiescent reset.

```text
commit_add(private_handle, AddOnce(c,g,k,n), represented n)
    -> Added(c,g,k,n,old)

cell transition: value = old  -> value = old + n
resource transition: AddOnce -> one committed receipt
target candidate: one aligned AMOADD.d, aq = false, rl = false
```

The AMO commits counter arithmetic only (no payload publication, stable current value, or cross-client old-value ordering; `aq`/`rl` bits must be proved; callback grades prove neither AMO execution nor allowance consumption). In [the combined client](full-language-review.md#composed-client-and-inhabited-entry), `commit_add` is a child action excluding packet/frame owners and `AddOnce` from handler capture (witness: `N=4`, `n=2`, backing `[1,2,0,0]`, prefix `[1,2]`, immutable 2-use callback env, free slots, live grants, zero counter, allowance 2; or two children with allowances 3 and 2 yielding 5 with intermediate 3 or 2—requiring checked [resource carrier](full-language-review.md#the-representation-the-composed-duties-are-stated-over) inhabitants and grant/atomicity/publication/schedule proofs).

### Counter representation and operation

In the [byte model](../../tools/rocq/counter_word.v#commit_refines), an
authorized operation requires an unsealed tagged handle, a suitably aligned
eight-byte extent, read and write rights and ordinary memory with doubleword
atomic support. The counter occupies one untagged granule. The load checks
initialization and byte bounds. The model computes the modular add, writes
little-endian bytes and returns the old value. For any checked allowance
commit, Rocq derives the absence of wrap from the outstanding sum, proves
the new representation, preserves every disjoint byte and tag, and rejects
immediate replay.

Run `python tools/run.py holdfast-parser check-extension-clients` to replay
the [counter audit](../../tools/toolchain/counter_probe.py#qualify). When
Clang is installed the probe compiles a freestanding relaxed fetch-add for
RV64IA at `-O2`. It requires the whole function to consist of
`amoadd.d a0,a1,(a0)` and a return, with no code relocations. The kernel
checks the extracted instruction against the model and refuses four separately
compiled neighbors changing width, ordering or operation. Without Clang,
`rv64_object` is null and supplies no object evidence.

This development object uses the scalar LP64 ABI. The proof assumes the
machine executes the modeled memory update indivisibly. The purecap ABI,
installed authority and address map, absence of overlapping non-atomic
access, register effects, and correspondence to the pinned Sail step remain
outside this check.

### Cancellation, completion and reset

Under [R-12-097](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-12-097), final checkpoint, AMO, and private committed-receipt store form one bounded no-suspend/no-capture/no-reentry/no-source-failure region with sticky cancellation (arrivals between checkpoint and AMO decide postcommit).

| Reachable outcome | Cell and resource result |
| --- | --- |
| Cancel before registered child starts | No AMO; retire allowance, place returned inputs in reserved `cancelled` completion record, keep frame until terminal collection and release gate. |
| Cancel at pre-commit checkpoint | Close prior scopes, retire allowance unchanged, clean private state, join `cancelled`. |
| Commit succeeds | Consume allowance at AMO, keep receipt until normal terminal completion, bar replay. |
| Cancel after checkpoint/commit region starts | Decide at next point; once committed, answer `too_late` and finish normal completion without decrement or replay. |
| Stale or nonexistent request | Answer `not_live` under generation/request test without allowance or stale access. |
| Frame or completion capacity unavailable | Return pool capacity verdict pre-start with unstarted inputs intact and no AMO obligation. |
| Parent stops waiting | Scope retains child/packet/frame until terminal join (wait timeout releases nothing). |
| Generation restart or environmental fault | Fail-stop, revocation, and quiescence (no assumed source cleanup, normal completion, cross-generation counter preservation, or replay). |

DMA quiescence is `n/a` here (task/reader quiescence and pool release still apply; DMA extensions keep packet loans until HAL completion/quiescence—`too_late`, dropped handles, or seen increments prove none). Completion uses private records or immutable SPSC publication; reset requires joining all terminals and retiring old-generation rights; live loads require single-copy width/alignment atomicity laws (not multi-field snapshots). [Task outcome policy](handlers-async.md#task-completion-and-scope-failure) leaves `Err(BorrowConflict)` / `Err(CapacityExhausted(...))` as ordinary completed values rather than implicit `Failed` outcomes.

The [counter history checker](../../tools/rocq/counter_history.v#from_zero)
accepts finite interleavings of issues, commits, cancellations, scalar
observations and joins. It takes an order of indivisible actions as input.
For each prefix starting at zero, every returned old value and sample must
equal the sum of earlier commits. The final bytes represent that sum.
Live allowances fit in the remaining budget. A cancellation frees the
budget while keeping its request identity reserved in the eight-slot
ledger. Commit and cancellation are mutually exclusive for each key.
The [reset proof](../../tools/rocq/counter_history.v#joined_reset) requires
all issued requests to reach terminal states and all completions to be
collected. Reset clears the counter, preserves disjoint memory and refuses
generation wrap. A stale handle [remains invalid](../../tools/rocq/counter_history.v#no_revival)
across later generations. The model assumes an exclusive reset and a
protected ledger. A join represents actual collection by the owner.

### Counting a published packet

The [composed replay](../../tools/rocq/counter_publication.v#service)
uses the same even number for the packet's reader ticket and the counter
request. It charges the length recovered by the consumer and checks the
returned old value. The packet remains on loan until the owner collects
the reply. Other requests can commit and other readers or device holders
can arrive and depart. At [every prefix](../../tools/rocq/counter_publication.v#while_pending)
of a successful collection, the original charge cannot repeat and the
counter cannot reset. Collection joins the request and returns the writer.
The new total includes exactly the original charge and the intervening
commits.

The [two-worker example](../../tools/rocq/counter_publication.v#combined_client)
charges two bytes in a four-byte allocation, adds three from a second
worker, retires a device ticket and checks that both completions permit
reset. Twelve [controls](../../tools/rocq/counter_publication.v#refused_compositions)
change visibility, lengths, observations, a cancellation, grants or joins.
The model assumes protected pending records and linear access to the
ledger. It excludes device and task scheduling, compiler transport and
the timing of real completion.

### Private completion records

The [physical grant check](../../tools/rocq/counter_footprint.v#alias_exclusion)
takes the peer ranges after address translation. The aligned counter and
the owner's 64-byte completion slot occupy disjoint ranges of ordinary
memory. A peer CPU or device grant must miss both ranges. An atomic peer
can hold exactly the same counter word for the same cell and generation.
The [narrowed access](../../tools/rocq/counter_footprint.v#peer_execution)
gives the same result and memory as the owner's operation. Adjacent
writes are allowed, including one ending immediately before the counter
and one starting immediately after the record.

The [charge](../../tools/rocq/counter_pending.v#begin_charge) checks an
empty record and field widths before committing. It saves eight
little-endian words on the same byte and tag bank as the counter. These
hold the live flag, cell, generation, worker index, ticket, packet event,
observed length and returned old value. The [reader](../../tools/rocq/counter_receipt.v#exact_record)
requires untagged, initialized words. Across any finite interleaving of
peer writes, other counter operations and packet actions, the
[pending record](../../tools/rocq/counter_pending.v#pending_history)
keeps every byte and tag. Even if collection never succeeds, the live
request [blocks](../../tools/rocq/counter_pending.v#protected) repeat
charges, cancellation, reset, packet reuse and record replacement.

[Collection](../../tools/rocq/counter_collection.v#take_exactly) matches
every field, requires the fresh acknowledgment and retires the last
ticket. It joins the charge, restores private writing and clears the
record. A second collection fails. The [reset proof](../../tools/rocq/counter_collection.v#reset_after_take)
keeps the record vacant and excludes the old handle through later
generations. The [two-worker replay](../../tools/rocq/counter_collection.v#joined_service)
checks the final count, adjacent writes and the packet's untouched tail.

This model assumes a complete physical grant inventory, serialized
operations on a protected ledger and packet slot, truthful device
releases and the [ordered store buffers](#visibility-through-fifo-store-buffers).
A grant names an entire physical interval. Installed translation,
capability provenance and the ordering and atomicity of the deployed
machine require separate evidence.

### Compiled charge and cancellation

With Clang present, the [counter audit](../../tools/toolchain/counter_probe.py#qualify)
also compiles a complete RV64IA LP64 charge. The [instruction proof](../../tools/rocq/counter_instructions.v#bound_to_charge)
executes its eleven words given an accepted charge and the declared
register inputs. One relaxed atomic add returns the old value. Eight
stores install the exact private receipt, with the live flag last.
The audit rejects six compiled changes. Moving the flag one store earlier
keeps the final bytes identical and exposes an incomplete live record.

The [cancellation proof](../../tools/rocq/counter_checkpoint.v#cancellation_race)
checks a request that could commit. Cancellation at the final checkpoint
retires the allowance and preserves memory. A later arrival, including
one just before the atomic add, latches until the region ends and gets
`too_late`. The proof splits execution at
[every boundary](../../tools/rocq/counter_checkpoint.v#every_boundary)
and checks the [marker](../../tools/rocq/counter_checkpoint.v#live_last)
before and after the last store. It assumes an uninterrupted region,
indivisible addition and sticky delivery. The instruction count excludes
checkpoint handling and scheduling. This local model covers the register
inputs, scalar effects and return of the development object. The deployed
ABI, instruction semantics and elapsed bounds need independent evidence.

### Interference during receipt stores

The [inventory](../../tools/rocq/counter_inventory.v#exact_coverage)
intersects each root's bounds with every translation window in its
address space. It includes multiple mappings of the same virtual byte.
The resulting physical intervals cover exactly the mapped bytes for each
operation class. Narrowing a root preserves separation. An atomic grant
must still identify the exact counter word and generation. For a transfer
across windows, the [scatter proof](../../tools/rocq/counter_inventory.v#scatter)
checks each contiguous piece and the order of its writes. The caller must
supply all reachable roots and mappings and keep them stable.

After the atomic add, the worker may pause between any two instructions.
While the scheduler protects the reservation, other workers can update the
counter, access the packet through their own tickets and store through
disjoint grants. The [prefix proof](../../tools/rocq/counter_interference.v#prefix)
compares the physical execution with two simpler runs. The registers and
private bytes agree with the worker running alone. The ledger and memory
outside the receipt agree with replaying peer actions after the charge.
The runs agree on peer refusal. The [live flag](../../tools/rocq/counter_interference.v#visible)
stays clear until the last field is present. On return, the
[collection invariant](../../tools/rocq/counter_interference.v#concurrent_return) holds
on the actual bank, including any intervening peer additions.

For two valid packets of equal length the [observation proof](../../tools/rocq/counter_observation.v#public_trace)
compares the modeled registers, counter and receipt bank, next addresses,
holder lists, cancellation latch, refusals and collection outcomes at
every cut. An authorized reader's bytes are private outputs. The reader
identity and revision are public. A bounded [scheduler](../../tools/rocq/counter_observation.v#adaptive)
can choose each action from the public history. These checks assume the
same initial public inputs and scheduling policy. They exclude elapsed
machine time, caches, speculative behavior and any observer with direct
access to the private packet contents.

### Device completion after a charge

The [transfer proof](../../tools/rocq/counter_dma.v#from_instructions)
submits the returned packet to a device using the same bank and pending
counter receipt. The device holds an odd ticket, while the worker
retains its even reader ticket. Cancellation, refused completions and
other permitted activity [keep both grants live](../../tools/rocq/counter_dma.v#withheld).
The arena cannot reset and the counter owner cannot collect the charge.
A [matching confirmed completion](../../tools/rocq/counter_dma.v#confirmed)
retires the device ticket once. Collection still requires the final
reader and a visible acknowledgment. The controller serializes these
steps and must protect the device ticket from ordinary release. The
device supplies the quiescence confirmation. The arena and packet use
separate storage.

## Exit closure and bounded progress

Ordinary outcome-indexed exits restore invariants and end guards without unproved destructors:

| Exit or control event | Closure obligation |
| --- | --- |
| Fallthrough, return, `Result` propagation | End descendants, discharge close/release debts and establish the outcome's cell state and resources. Roll back only if contracted. |
| `continue`, [`recur`](../language/core-design.md#ownership-loops), other back edges | Close loop-local invariants and guards. Reestablish the loop predicate and prove progress on the successor state. |
| `break` | Close loop-local invariants and guards. Establish the exit predicate and transfer any result resources. |
| Effect operation, callback, reentrant call | Close before calls that can capture, suspend or reenter. Running a callback while open requires a contract excluding those behaviors. |
| Ready/pending `await`, cancellation checkpoint | Closed invariants, no default guards, stable frame storage, explicit `Suspend`/cleanup derivation (direct helpers share the task without fresh guard/cancel budgets; ready does not skip checkpoint). |
| Handler discard / deferred multi-shot | Account for transitive `Dispose` or `Dup` (open debts/guards/allowances fail unsupported discard/duplication). |
| Accepted cancellation | Enter bounded cleanup with invariant closed, retire/return tokens, join before reuse. |
| Cleanup failure | Default close/release are total; fallible external cleanup needs an explicit quarantined terminal state and proved containment (never ordinary reusable ownership). |
| Panic, trap, environmental fail-stop | Prove trap absence under premises (no unwinding); external faults stop domain/session with revocation/quiescence without assuming source closing. |

Map local steps, checkpoints, cleanup/publication, joins, and quiescence to [R-07-037a](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-07-037a) and [R-11-006](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-11-006), composing elapsed bounds `Lcheckpoint`, `Lcleanup`, `Ljoin`, `Lterminal` (direct helpers share enclosing state/bounds without an extra child term; postcommit has its own bound; no-checkpoint AMO region must fit locally). Progress names admitted activations and service/HAL bounds without hidden fairness, spinning, or hardware-recovery substitution.

## Qualification cases and rejection neighbors

Commissioned extensions freeze consumer, ops, and cases under [the delivery plan](../../PLAN.md#holdfast-first-release-delivery) (local cells, dynamic borrows, and concurrent protocols may qualify separately; async/multi-shot apply when selected; negatives parse/elaborate from satisfiable entry states and fail at the named premise).

| Case | Expected accepted derivation or first rejected premise |
| --- | --- |
| Local `replace` returns owner by move | Updates invariant and returns displaced resource once; returning a second copy fails split. |
| Two readers then writer | Both read guards keep one immutable value; writer returns `BorrowConflict`; releasing both restores `Idle`. |
| Writer updates then returns `Err` | Error predicate holds valid updated state; guard release precedes propagation (rollback needs own proof). |
| Child returns borrow/capacity error | Local handling keeps siblings active; scope-crossing propagation runs early-exit join; silent `Failed` promotion violates outcome policy. |
| Snapshot length 3, replacement length 1, access index 2 | Snapshot stays valid history; current access fails fresh bound/resource predicate. |
| Hide owner in cell inside unrestricted callback | Transitive capture includes stored owner; duplicating callback fails `Dup` regardless of grade. |
| Return view in nested wrapper or continuation | Result capture retains scoped loan; escape fails scope closure. |
| Reenter same cell via pure-looking getter | Transitive effects expose conflict; open-invariant callback premise fails. |
| Cancel or await with open write invariant | Checkpoint lacks closed invariant/release proof (ready/pending alike); bounded-region arrivals wait for checkpoint. |
| Read immutable published packet, reclaim after holders end | Publication consumes write, readers share immutable access, quiescence restores write once (early reclaim fails). |
| Copy non-atomic payload under live writer | Exclusive-access premise fails pre-copy (sequence counters/retries cannot repair). |
| Two additions with conserved allowances 3 and 2 | Either linearization gives 5 post-join; second call with allowance 1 fails linear consumption. |
| Check counter below limit, add without allowance | Historical load cannot exclude concurrent adds; overflow premise fails. |
| Precommit vs postcommit cancel | Precommit retires allowance without add; postcommit gives `too_late` and completes once (in-region arrival decides afterward; pre-join parent reuse fails ownership). |
| Capability-bearing frame in shared cell | Representation/`Share` reject shared mutable capabilities even through sealed wrappers. |
| Generic CAS, LR/SC loop, or widened sub-word AMO | No admitted exact-op lowering law; target rejects unsupported instruction/footprint. |
| Both components accept with overlapping non-atomic grants | Composed manifest join fails R-05-096b. |
| Observe completion and reuse old generation handle | Generation and rights-retirement premises fail despite matching scalar indices. |
| Ignore child failure or borrow/capacity result | Missing mandatory verdict elimination (cell restoration does not discharge it). |

## Separate theorems and missing-law handoff

| Guarantee | Required theorem subject and premises |
| --- | --- |
| Functional correctness | Interpreted state machine refines contracts; `commit_add` linearizes once and generation count matches committed allowances (needs representation/read/write/atomic laws, conserved bound, no-replay history; linearizability alone does not prove intended meaning). |
| Race freedom | Composed source derivation excludes conflicting non-atomic access and transports via correspondence/lowering/TAL to all binary/manifest-admitted Sail executions (needs exact footprints, atomic classes, permissions/frames, device participants). |
| Progress and release | Normal/accepted-cancel traces reach declared terminal predicates within bounds and reusable regions quiesce (needs bounded activations, total local close/release, reserved terminal capacity, external bounds; race freedom ≠ progress). |
| Leakage and policy | Related initial states preserve public observations over architectural leakage model and final artifact (needs security labels, allowed releases, address/branch/AMO observations, schedule/resource accounting, relational compiler preservation). |

Example exposes public lengths, schedules, and count while keeping contents private (no declassification of secret lengths, failures, occupancy, AMO order, or completion time; security grades alone give no relational theorem). [Sharing/disposal](../assurance/verification-strategy.md#effect-handlers-sharing-and-protocol-logics) and [Rust surveys](../assurance/verification-strategy.md#rust-and-low-level-verification) note mechanized temporary guarding (`MUT-CELL`), resource-leak adequacy (`MUT-EXIT`), VerusBelt, and RustHornBelt Cell/Mutex proofs, alongside OxCaml's [Data Race Freedom à la Mode](https://doi.org/10.1145/3704859) (POPL 2025) and [Mode Crossing](https://doi.org/10.1145/3828681) (ICFP 2026) as Iris/Rocq mechanized references for statically separating `uncontended`/`shared`/`contended` access and crossing deeply immutable values across concurrent boundaries—all over foreign languages/models/provers, leaving HoldFast responsible for its concrete Ztso, CHERI, and non-capability-atomic proofs.

Applies to the selected elaboration image and exact source correspondence ([Extension plan](../../PLAN.md#language-extensions)):

| Debt | Concrete acceptance predicate and ownership boundary |
| --- | --- |
| `MUT-CELL` | Interpret sealed cell predicates, invariant masks, unique open/close debts, and framing over concrete resource logic; prove `replace`/`take`/`put`/callback rules. |
| `MUT-BORROW` | Borrow-state correspondence, bounded guard capacity, alias exclusion, exact release, and all exits (incl. nested captures) with graded substitution/handler exit rules. |
| `MUT-SNAPSHOT` | Observation-to-snapshot intro, interference stability, current-predicate invalidation, dependent shape transport, and executable copy to initialized memory. |
| `MUT-SHARE` | Transitive capture and `Dup`/`Dispose`/`Suspend`/`Transfer`/`Share` across sealed reps, frames, and handlers, excluding shared mutable capabilities and bypasses. |
| `MUT-ATOMIC` | Concrete counter invariant/history, one-use allowance, exact AMO linearization, overflow exclusion, width/alignment/permission/PMA, and atomic observation against pinned Sail. |
| `MUT-PUBLISH` | Instantiate SPSC proof with immutable packet/completion publication, Ztso/compiler/fabric ordering, reader/DMA quiescence, and generation retirement. |
| `MUT-EXIT` | Join cancellation, checkpoint masks, helper cleanup, no-replay receipt storage, child completions, and reset with async rules (outcome-indexed resources/bounds; `Completed(Err)` ≠ `Failed`; helper preserves commit phase and cleanup count). |
| `MUT-OBSERVE` | Information-flow contract for counter/packet (AMO results, occupancy, cancellations, schedules) preserved through optimization and final bytes with noninterference/WCET/compiler owners. |
| `MUT-CLIENT` | Construct inhabited concrete entry witnesses, replay all positives/negatives, independently review byte/behavior contracts, and connect trace to final representation (plus [composition rules](full-language-review.md) when combined). |

### Local qualification evidence (`Q25bi` and `Q25bl`)

Local qualification for `Q25bi` (`MUT-CLIENT`) and `Q25bl` (`cell-frontend`) uses [`ExtensionClients`](../../tools/rocq/extension_clients.v) (17 zero-axiom theorems under Rocq and `rocqchk`, without importing `graded_cbv_span_carrier`), [`extension_clients.py`](../../tools/toolchain/extension_clients.py) and [extension-client tests](../../tools/tests/test_holdfast_extension_clients.py).

- `Q25bi` (`MUT-CLIENT`): proves `mut_client_linearization_sound`, `mut_client_double_add_refused`, and `mut_client_pre_join_reuse_refused` in Rocq, and runs a freestanding C11 (`-O0`/`-O2`) and FreeHold CompCert 3.17 scalar-counter oracle covering `AddOnce` linear conservation, both linearization orders (`3 + 2 = 5` and `2 + 3 = 5`), precommit cancellation, postcommit `too_late`, and stale-generation `not_live`.
  C11 controls exercise double commit, unbudgeted increment, and pre-join reuse.
  Further controls change a live request's amount within the aggregate budget
  and attempt cancellation with a wrong amount, cell, request or generation,
  a spent token, or no token. The refusals preserve the cell and supplied token
  bytes. The original allowances then support commit, cancellation and joined
  backing reuse.
  At the 32-bit generation limit, retirement refuses and preserves the cell.
  Retirement from the preceding generation succeeds and makes its handle
  stale. Rocq checks that a represented successor strictly increases within
  the bound and that exhaustion refuses.
  C11 and Rocq replay the exact `u64` allowance boundary after cancellation.
  The C11 control also fills the eight request slots and checks that joins
  permit retirement, after which a new generation can reuse a request ID.
- `Q25bl` (`cell-frontend`): proves `snapshot_valid_before_write`, `snapshot_invalidated_by_write`, `reentrant_open_invariant_refused`, and `escaped_guard_refused` in Rocq, and checks source-bound HoldFast positives and well-formed negatives that pass snapshot reads before writes and refuse stale post-write snapshots, reentrant mutation during open invariants, and escaping cell guards/open invariants at the intended elaboration rules.

The Q25bl source replay checks the historical byte, the current byte after an
alias write and the disjoint field separately. It also checks the restored
window bounds and ordering and both reads through a local cell alias. Changing
the write from 9 to 8 still elaborates. Rocq refuses the original observation
and checks the updated byte with the same history and frame.

The mathematical prototype's `New`, `Get`/`Read`, and `Set`/`Write` cell
operations require a deeply immutable, authority-free payload. The structural
check follows instantiated record and union fields. The source replay proves
the observed values of cells with nested immutable wrappers. The neighboring
cases refuse copying or overwriting wrapped authority, writing through an
`in` parameter or field, and writing while a shared `in` loan is live.
The Gallina cell primitives are internal to emission. A source call naming a
raw getter fails resolution.
[Mode crossing](modal-staged-polymorphism.md#mode-crossing-and-adjoint-boundaries)

CHERI/Ztso target transport and machine-connected atomic/publication laws ([`Q25bt`](../../PLAN.md#q25bt), [`Q25bu`](../../PLAN.md#q25bu), and [`Q25bv`](../../PLAN.md#q25bv)) remain external and open.

<a id="requirement-disposition-owed-at-q25d"></a>

### Platform requirements

| Requirement | Acceptance evidence |
| --- | --- |
| R-05-096a and R-05-096b | Retain exclusive non-atomic access and explicitly atomic shared cells; check binary and manifest together. |
| R-15-024 through R-15-027 | Use admitted scalar `Zaamo`/`Zabha` ops; exclude CAS, LR/SC, and shared mutable capability storage. |
| R-05-039 and R-05-100 | Inject mutable state and use explicit bounded exits. |
| R-05-020a and R-05-026 | Check interpretation and exact source-to-artifact correspondence. [Frontend admission](full-language-review.md#frontend-admission) |
| R-05-132 through R-05-134 | Use admitted TAL attributes and separate kernel-checked source evidence. |
| R-07-037a and R-11-006 | Use cooperative reactions, bounded masking, and nonblocking guard acquisition. |
| R-08-045 through R-08-047 | Declare storage and exhaustion behavior; reuse requires checked lifecycle release. [Runtime storage](full-language-review.md#runtime-storage) |
| R-12-094 through R-12-099 | Implement publication, capacity, cancellation/commit, terminal, and generation rules. |
