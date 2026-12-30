<!-- seo-title: HoldFast systems programming and target requirements -->
<!-- description: Review the HoldFast trials for device buffer ownership, fixed-capacity allocation, machine operations, and the runtime costs of a specific build. -->

# Systems profile qualification

A systems package declares the operations and guarantees it needs. The target
supplies the representation, ABI, machine laws, and permitted execution
contexts. The synchronous first release uses caller-owned bounded storage.
These trials qualify additional claims for a named client, architecture, and
build.
[Target guarantees](../assurance/verification-strategy.md#required-guarantees-not-feature-flags) ·
[First-release boundary](first-release.md#release-boundary)

## Device ownership across a foreign boundary

Use a third-party driver's safe interface to submit a buffer and retrieve its
completion. The binding states who owns the allocation, its extents, alignment,
read/write permissions, initialization, address stability and lifetime. Bind
the device mapping and address translation to that same backing. On a target
with capability pointers, carry the required bounds, permissions, provenance
and tag through the ABI. An integer descriptor provided by a peripheral
requires validation through the driver's mapping before it can name storage.
Record which boundary facts follow from a checked implementation, which are
checked at entry, and which depend on hardware enforcement or a named foreign
assumption. Treat a foreign routine's promise to stop using a pointer as an
assumption until its implementation or confinement establishes it.

| Event | Observable ownership contract |
| --- | --- |
| Submission succeeds | The device can access only the authorized range. Its grant keeps the backing and mapping live. The host retains only the access allowed by the protocol. |
| Submission fails | Return the specified unchanged or partially submitted state. A handed-off descriptor retains its grant until retired. |
| Cancellation is requested | Record the request. Device completion or a proved abort-and-drain event determines when the last device access has finished. |
| Completion is observed | Establish the required ordering and visibility of payload writes before reading the declared initialized extent. Bind the event to the outstanding request and its generation. |
| Storage is reused | Consume all live grants, account for outstanding translations or cache maintenance where required, then reissue the backing. A late completion for an earlier generation cannot release the new grant. |

Replay completion racing with cancellation, a second submission using the same
backing too early, a late completion after reuse, a descriptor with the wrong
extent, and a doorbell published before its payload becomes visible. If the
device may still write after a timeout, the timeout result must keep the
backing unavailable. A reclamation deadline requires a bound on quiescence or
on a containment mechanism that terminates device access.
[Publication and reclamation](../extensions/interior-mutability.md#immutable-publication-and-reclamation)

### Fixed-capacity arena trial

Use a bump arena over one caller-owned byte region for the
[asynchronous systems-resource trial](../../PLAN.md#q25bs). Each successful
allocation derives a correctly aligned, bounded view from that region and
advances the cursor past its extent. Establish disjointness from live views
and preserve the backing identity, permissions and initialization guarantees
through the actual device binding. Report capacity exhaustion as an explicit
result that preserves the cursor, existing allocations and caller ownership.

For the alignment and exhaustion case, use a 16-byte region with a base aligned
to 8 bytes. Allocate 3 bytes at alignment 1 and 1 byte at alignment 8. The cursor
is then 9, with 4 live payload bytes and 5 padding bytes. A further 1-byte
request at alignment 8 would end at offset 17. Verify that it fails with the
cursor still at 9 and the existing allocations intact.

End the first allocation and verify that its 3 bytes still consume arena
backing. For the device case, allocate a region with the extent and alignment
the binding requires. Exercise submission failure under the binding contract.
On successful submission, cancel while the device grant is outstanding and
verify that reset refuses and keeps the backing unavailable. Observe completion
or prove abort and drain. Discharge the remaining loans and cleanup obligations
and satisfy the [release gate](../extensions/handlers-async.md#cancellation-commit-and-all-exits)
before resetting the arena and reissuing the backing. Replay a late completion
for the previous grant and verify that the new grant stays live.

The trial [checks the lifecycle model](../tooling/model-checking.md#finding-states-and-deadlocks)
for a single history with both reset refusal and late completion, retains
the replayable witness in `model_check.reach.recording` and requires an
enabled transition in every reachable state before late completion.

The local C11 trial preserves the represented state on an overlapping
submission and accepts half-open grants that touch either end of a live
allocation. The model records the granted offset, size and alignment.
Cancellation retains that extent, a matching completion releases it, and a
stale completion preserves the entire state. At the final represented
generation, a grant can complete and release its backing. A later
submission refuses with generation exhaustion and leaves the arena unchanged.

The [local report](../../tools/toolchain/arena_systems_trial.py) records
allocator peaks of four live payload bytes and nine backing bytes. For the
device workload it counts both ordinary allocations and live grants as
payload. Backing consumed counts each byte in the bump prefix or the grant
once. The cancelled left-hand grant raises the payload peak to nine bytes
while backing stays at nine. The right-boundary control consumes all 16
backing bytes with eight live payload bytes. Refused overlap and stale
completion leave the counted footprints unchanged. Matching completion
stops charging the grant. Both workloads reserve the full 16-byte arena.

Record peak live payload bytes and peak backing consumed over the workload.
Backing consumed includes alignment padding and ended allocations that occupy
space until reset, including buffers superseded by growth. Charge the full
backing reservation for its lifetime to the
[admitted memory budget](../extensions/assurance-profiles.md#what-complete-coverage-must-mean).

## Low-level operations and portability

Keep scalar, atomic, device and vector operations distinct in the target
interface. A driver package declares which of the following it uses.

| Operation | Required target facts and failure case |
| --- | --- |
| Pointer arithmetic and layout | Relate source offsets, allocation identity, extent, alignment and permissions to the access. Exercise a valid interior view and an equal numeric address presented with stale ownership. |
| Atomic publication | Bind width, alignment, access kind, order, scope and progress requirements to actual instructions and the memory model. Check that a reader cannot observe publication with stale payload. An emulated lock requires its own cost, blocking and interrupt-safety contract. |
| MMIO and DMA | Specify access width, ordering, visibility, coherence and effects of reads and writes. A register read with side effects occurs the declared number of times. A cached ordinary load cannot stand in for it. |
| Vector or intrinsic operation | State lanes, alignment, feature detection and masking semantics on the chosen ISA. Check a tail at the boundary of a valid region, including inactive lanes. A scalar fallback must satisfy the same public behavior, memory-access, leakage and resource requirements. See [numerical workloads](../extensions/numerical-workloads.md#portability-and-numerical-guarantees) for verified scheduling and SIMD/data-parallel boundaries. |

Freeze the client, required properties and public API before selecting a second
architecture. Reuse the same source and client proof where their assumptions
hold. Identify every changed representation, primitive proof, foreign contract
and measured cost. Exercise an unavailable target guarantee and report the first
missing law. The [machine contract](../extensions/unified-source-contract.md#machine-model)
owns the instruction and device semantics.

### Qualified target variants

For a primitive with multiple implementations, freeze one portable baseline
and bind each specialization to its preconditions, target feature and ABI
requirements, and checked correspondence to the public operation. Replay
result equivalence in Rocq, including exact bit patterns where required by
the public contract. Establish each route's access, authority, effect and
resource obligations against its own lowering. A runtime dispatcher may select
the specialized route only with admitted feature evidence. Charge the selection
and its storage in the caller's cost record.

For a multiversion artifact, expose a test selector that forces the baseline
in the same executable. The selected route goes in the run record. Compare
the automatic and baseline routes under identical inputs and verify through
route evidence that the specialization actually ran on a supported target.
Exercise automatic fallback on a target without the feature and refuse forcing
an unavailable specialization. Treat compile-time target selection as its own
artifact comparison. [Cinch target profiles](https://cinch.systems/reference/19-targets-and-components/)

### Bounded byte search

For a portable SIMD trial, find the first occurrence of a byte in a
readable, initialized span. Compare the exact first index or absence with a
scalar search. For a 32-byte block, prove `at <= length` before subtraction
and require `length - at >= 32` before loading. Advance by 32 only after a
miss. Scan the final partial block one byte at a time.

Use lengths 0, 31, 32 and 33 with the span ending at the access boundary.
Include a hit in the final byte, repeated matches and a miss. Reject a
full-width tail load that reads beyond the span even if a later mask discards
the extra bytes. Check the selected target instructions and accesses for each
implementation. [Vector preservation cases](../extensions/unified-source-contract.md#qualification-cases)

### AArch64 search replay

Run `python tools/run.py holdfast-parser check-find-byte` on Windows with
an AArch64 Linux guest, or use `python3` on AArch64 Linux. The
[driver](../../tools/toolchain/find_byte.py#qualify) checks the surface tree
of [Find](../../examples/math-packages/sequences/v1/Search.hf) and
builds the [AAPCS64 leaf](../../tools/toolchain/find_byte.S) twice. Both
linked executables must have identical bytes. Each call supplies a readable
immutable span in ordinary memory, a byte, a requested route and a feature
bit. The return gives the first index or length, the selected route and
the count of 32-byte probes.

| Request | Linux reports ASIMD | Feature withheld |
| --- | --- | --- |
| Automatic | Vector | Scalar |
| Force scalar | Scalar | Scalar |
| Force vector | Vector | Refuse before reading |
| Unknown selector | Refuse before reading | Refuse before reading |

The [native harness](../../tools/toolchain/find_byte_driver.c) checks
`HWCAP_ASIMD` and can withdraw that evidence. It runs all eight choices on
each of 3,540 inputs against a read-only page followed by an inaccessible
page. The vector loop loads two unaligned 16-byte vectors, compares both
with the replicated key and reduces their combined mask. On a hit it
searches the same block in byte order. A miss advances past the block.
For a hit at index 31 in a 32-byte span this costs 64 input bytes.
Both paths read 33 bytes for a miss in a 33-byte span.

The [proof](../../tools/rocq/find_byte.v#selection) bounds reads by the
input length plus 32 bytes. The [block model](../../tools/rocq/find_byte_blocks.v#simulation)
checks the exact leaf words and bounds retired instructions by seven
times the length plus 26. The [word interpreter](../../tools/toolchain/find_byte_image.py#execute)
compares each test's modeled reads with those derived from the first
index. It checks the returned registers against native observations.
The [audit](../../tools/toolchain/find_byte_image.py#audit) visits both
edges of each conditional branch and records file offsets and assembly
lines. It rejects a stack allocation, a known spill and an indirect
call inserted separately in the refusal path. An unknown word or a
stack store without allocation provenance leaves the audit inconclusive.

The [device model](../../tools/rocq/find_byte_device.v#delivered) applies the
same block interpretation to the immutable bytes of a submitted grant.
The doorbell names the allocation, address and count after publication.
Another store invalidates publication. A [poll](../../tools/rocq/find_byte_device.v#release)
consumes one sample per read and stops at the first matching confirmation.
Cancellation and timeout leave the grant live. A different allocation
identity or older generation prevents [stale release](../../tools/rocq/find_byte_device.v#reuse)
at the same address.

These checks assume the block interpretation, Linux feature reporting and
ordinary-memory semantics. The driver model needs stable mappings, a
protected identity sequence, truthful ordered observations and quiescence
on confirmation. The host replay uses a handwritten implementation and
models instruction counts. It supplies no cycle measurements or deployed
compiler, instruction or device correspondence.

### CHERI-RISC-V search replay

Run `python tools/run.py holdfast-parser check-find-rv64` with the FreeHold
Sail simulator and its matching profile. The [driver](../../tools/toolchain/find_rv64.py#qualify)
checks the same surface declaration and links the handwritten 15-word
leaf twice through CheriAsm. This target supplies no vector feature
evidence. Automatic and scalar requests select byte loads. The remaining
selectors return zero for both the result and route without reading.

The [word model](../../tools/rocq/find_rv64.v#simulation) checks the linked
words against a fixed layout. It relates the result, route and ordered
reads to the scalar specification with a budget of six instructions per
input byte plus seven. It assumes ordinary immutable bytes, a readable
capability with representable cursor increments, an intact return link
and nonwrapping arithmetic. The [audit](../../tools/toolchain/find_rv64.py#audit)
checks both edges of conditional branches against the closed instruction
set and binds the range to the executable image.

The [Sail replay](../../tools/toolchain/find_rv64.py#replay) compares the
retired paths, register results and byte reads against an independent
first-index oracle. It runs four requests on empty input and on misses,
final-byte hits and repeated matches at lengths 31, 32 and 33. Each
call receives a bounded load-only capability. Shifting the byte load
forward one byte must trap at the load on the first nonempty miss.
These are development-model observations. The word model assumes the
instruction meanings and supplies no timing or hardware qualification.

### Emitted-code audits

The proposed bounded audit checks frozen performance constraints for a declared
hot region in supported IR or object code. Bind the audit policy, exact input
bytes, target, decoder and covered functions or instruction ranges. Include
every reachable call edge needed by the policy. Report the offending source
site and artifact offset for a forbidden spill, allocation or indirect call
where the required maps and classifiers are available. Distinguish spills from
other stack accesses using allocation provenance or an admitted machine-level
classifier. Incomplete ranges, unresolved control flow,
unsupported instructions and absent provenance report an inconclusive audit.

Exercise a positive region and independent controls containing one prohibited
operation each. Replay against a changed artifact or stale region map and
require refusal. Keep the audit receipt alongside the measurement and
[deployed-claim evidence](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim).
It covers the declared static checks on its exact subject.

## Runtime costs and reproducibility

Compare costs on a frozen workload. A claimed erased loan witness adds zero
call operands, stores, and branches relative to a hand-written implementation
that meets the same contract. A claim of closure-free static specialization
or non-escaping locality needs corresponding evidence in the final image.
Compare Rust on the same target when the guarantees, ABI, and backend permit
it. For scoped allocation, Rust 1.100 `Vec` and `Box` support a per-instance
allocator. Freeze the allocator policy, workload, and failure and cleanup
behavior for the comparison. Account for costs due to a different hardware
representation or trust boundary separately.
[Rust 1.100 allocator API](https://blog.rust-lang.org/2026/11/12/Rust-1.100.0/#allocator-api) ·
[Allocation examples](https://cetra3.github.io/blog/state-of-allocators-2026-finally-stabilised/) ·
[Staging reference](../extensions/metaprogramming.md#design-references) ·
[Final-image cost protocol](../assurance/workflow-contract.md#cost-of-the-verified-abstraction)

The run record binds exact source and public contract, dependency and tool
revisions, target/ABI/ISA features, compiler options, linked image digest,
input classes and the measurement or proof used for each quantity. For each
successful, rejected and cleanup path, report represented witnesses, validation
branches, code bytes, peak stack and live storage, copies, memory traffic,
synchronization and per-case cycles where available. Count dynamic alias
checks, reclamation and device fences when the client uses them. Include code
growth from specialization. Report the proof and checking costs off device,
including changes after replacing a private representation. Rebuild and compare
the artifact identities or record precisely which part of reproduction failed.
The [measurement protocol](../assurance/workflow-contract.md#measurement-record-and-sampling)
governs repeated runs. A sampled cycle count supports a measurement claim.
A worst-case bound requires coverage of the declared inputs, schedules and
target conditions. The [source view](../tooling/tooling-protocols.md#runtime-costs-at-a-source-site)
uses this record to explain costs along one path.

## Rust caller trial

The [application](../../tools/rust/packet/client/src/main.rs) forbids unsafe
code and uses the [packet validator](first-release.md#first-slice-qualification)
through one [local crate](../../tools/rust/packet/validator/src/lib.rs).
The crate exports `validate(&mut [u8], Range<usize>, Range<usize>)`
and a Rust error type. Success borrows a read-only slice from the input.
The [host trial](../../tools/toolchain/packet_rust.py) checks the
[foreign declarations](https://doc.rust-lang.org/nomicon/ffi.html) and
[field layouts](https://doc.rust-lang.org/reference/type-layout.html#the-c-representation)
against the generated C11 component before calling it.

- Take one mutable byte slice and two ranges. Check both ranges and integer
  conversions before entry. Build the [two descriptors and result](first-release.md#foreign-entry)
  in distinct storage, with each cursor equal to its logical base.
  Pass valid short or overlapping ranges through to `FramingShort` without
  constructing overlapping Rust references.
- Decode the result as scalars. Check the discriminants, copied count,
  tag, permissions and exact payload extent before borrowing a read-only
  slice from the original arena at destination offset four. Report invalid
  inputs to the adapter and inconsistent result metadata separately from
  the four protocol errors. Neither error path returns a view.
- Compare all five outcomes, including destination bytes and untouched
  regions, with independent expectations. Require a Rust caller that writes
  to the arena before a later use of the view to fail compilation, even for
  an empty payload. Check immediate reuse after rejection and reuse after
  the last view use. Record which disjoint writes the whole-arena borrow
  also prevents.

Run `python3 tools/run.py holdfast-parser check-packet-rust --receipt FILE`
on Linux or WSL. Use the [first-slice receipt](../../tools/README.md#freehold-packet-pilot-replay)
from a compiler-backed run on the same revision.
The trial rechecks the retained proof identities
and the protected component digest without repeating the kernel run.
Omitting the receipt gives an `unbound` development report. The selected host
is Ubuntu AArch64 Linux with LP64, GCC 15.2.0 and Rust and Cargo 1.93.1.
Two fresh offline [workspace](../../tools/rust/packet/Cargo.toml) builds must
reproduce the C object, static archive, Rust library and executable. The
[build script](../../tools/rust/packet/validator/build.rs) accepts one C digest.
The [C assertions](../../tools/rust/packet/validator/abi.c) reject changes to
the field order, error codes and entry signature in three compile-only controls.

The private call relies on the pinned C implementation and host toolchain.
The caller provides one initialized, exclusively borrowed arena. For an empty
arena a local byte supplies a live pointer with both logical extents empty.
The generated entry checks framing before backing access, bounds the payload,
retains no pointer and makes no callback. Neither side may unwind across
the call. A result check cannot undo a bad foreign write. The adapter needs
no extra payload copy or heap allocation. The two 40-byte descriptors and
56-byte result occupy 136 ABI bytes. Beyond the input, overlap and metadata
checks, success rereads the packet length. Even a disjoint arena write must
wait until the last use of a successful view. The report distinguishes these
[binding costs](#runtime-costs-and-reproducibility) from the linked symbol
size and leaves cycles and peak stack unmeasured.

The verdict covers host interoperability under these
[assumptions](../extensions/assurance-profiles.md#composition-across-mixed-assurance).
The source proof covers neither the wrapper nor the linked host binary.
[Deployment](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
requires its own evidence.

## Secret-processing client

Use fixed-length authentication-tag verification as the first client for this
trial. An
independent specification accepts exactly when every byte of the submitted tag
equals the expected tag. Treat the expected tag as secret, and length and the
submitted tag as public. The caller receives one declassified Boolean result at
the declared output. A separate proof connects a cryptographic primitive to the
expected tag when a client claims message authentication.

Freeze the allowed attacker observations and execution context alongside the
public signature. For any two invocations with the same public inputs, require
equal control-flow and address traces until the verdict is released. If later
behavior branches on the verdict, compare those observations for equal
verdicts. Check independently expected outputs for an equal tag and
for mismatches at the first, middle and last byte. Pair two distinct mismatch
positions yielding the same verdict. A comparison that exits at the first
mismatch passes all the functional examples and fails that trace obligation.

The claim names the actual instruction, cache and scheduling observations
covered on each target. Check source and final-image traces against the same
policy. If the contract requires data-independent instruction latency, name the
applicable instruction and hardware guarantees. A claim covering speculation
also needs a transient-execution model. Record which physical observations
(for example power or electromagnetic emissions) have evidence. Explicitly
authorize any declassification in the policy, including what may be logged or
returned on failure. [Jasmin's verification models](https://jasmin-lang.readthedocs.io/en/v2026.09.0/tools/ct.html)
provide a comparison for ordinary and speculative constant-time checking.

For a component that promises erasure, specify the storage under its control
and the point by which disposal completes. Inventory represented copies,
registers, spills, temporaries, diagnostic output and shared buffers on every
permitted exit. Inspect the final image for a removed clear and unaccounted
copies. Name any memory retained by the caller, foreign runtime or device in
the assumptions. A nonce-using protocol additionally needs its own freshness
contract across retries and restarts, together with the source and assumptions
for keys and randomness. Each claim reports its evidence independently under
the [assurance policy](../extensions/assurance-profiles.md#what-complete-coverage-must-mean).
