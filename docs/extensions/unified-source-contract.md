<!-- description: Read HoldFast's qualification criteria for authoring software, proofs, machine semantics, and hardware in one language, including native self-hosting. -->

# HoldFast Whole-System Authoring Contract

> Qualification criteria for optional HoldFast-authored software, proofs,
> machine semantics and hardware.
> [Whole-system plan](../../PLAN.md#holdfast-whole-system-authoring-proposal)

## Authoring end state

Whole-system authorship extends the [first-release subset](../language/first-release.md#release-boundary).
Apply the extension selection criteria to each proposed replacement. Qualified
replacements can author artifacts that the selected backend emits as Rocq terms,
Clight, machine code or RTL. Proved libraries can remain dependencies behind
HoldFast interfaces.

Declare the source closure for a whole-system authorship claim. Include firmware,
kernel, storage, services, bootstrap and ISA/ABI primitives. A toolchain claim also
covers compilers, proof automation and generators. Identify any first-party C,
Gallina, VST or Sail that still requires handwritten maintenance. Generated
instruction and assembly stubs are permitted. Their primitives must have
a meaning in the admitted machine and the required source and binary
evidence. Inline assembly and foreign stubs follow the same rule. Record
the dependency and qualification boundary of each retained library and
imported RTL unit.

Each accepted component has one maintained operational definition, reviewed
contract, representation and proofs. Its software reference and production
executable derive from that definition with exact-final-image correspondence;
manual optimized rewrites and generated-output repairs are excluded. Authored
algorithm/layout choices need refinement evidence. Arbitrary Gallina computations
are not presumed efficiently lowerable.

The initial software and proof surface uses admitted interpretations. Selected
machine and hardware extensions add architectural transitions and cycle-level
hardware under their own admission and replacement criteria. Module interfaces
state phase and target restrictions. A runtime use of unbounded mathematics
requires a proved finite representation, and runtime control, allocation, encoding
and circuit state require represented inputs.

The [metaprogramming contract](metaprogramming.md) supplies explicit static
computation first and constrains separately selected structural-description and
hygienic-generation extensions. Generated definitions, proof terms,
specialization inputs and descriptor dictionaries belong to the declared
source/dependency closure.
Generator removal and final-code cost have separate acceptance predicates;
static generation supplies no software, machine or hardware refinement theorem.
Compiler services expose the same source identities and elaborated meanings to
tools without adding an admission path or runtime evaluator.

Contracts retain independent review and telling rejected behaviors. Architecture
and processor implementation remain distinct theorem subjects even when sharing
arithmetic/decoding definitions; an implementation cannot define its own correctness.

## Software and proof boundary

Initially elaborate into admitted interpretations, reconstruct evidence in
Rocq/CIC and lower supported explicit-memory code through the selected compiler;
generated Clight is permitted. A replacement for a required verified-C or Rust producer must satisfy the
[compiler replacement contract](../assurance/compiler-route-contract.md#conditional-amendment-and-reviewer-requirements).
Language unification and source-neutral admission alone retire neither.

The following evidence is needed before handwritten C and component VST scripts
can retire:

- Checked correspondence from the authored source closure through parsing,
  resolution, implicit insertion, elaboration and erasure to the interpreted
  program and contract. A valid proof about another program is insufficient.
- Concrete representation and ownership laws for layout, initialization, CHERI
  tags, bounds, provenance, permissions, frame preservation and every supported
  exit, including failure, cancellation and device quiescence where applicable.
- Composed lowering, optimization, ABI, assembly, linking and image evidence for
  the final bytes. Hidden allocation or runtime support must meet the same
  declared resource and admission obligations as explicit code.
- Separate statements and proofs for functional behavior, termination or reactive
  progress, adversarial-context isolation, permitted leakage and resource bounds
  wherever the component's accepted claim includes them.

The [foundation map](https://github.com/symbiogenesis/FreeHold/blob/main/docs/hardware/cheri-foundation-map.md#required-connections)
owns missing concrete laws; generic separation logic or surface syntax supplies
no CHERI instance. VST may remain internal. Its replacement needs sound rules and
connections to the admitted machine logic, preserving every discharged obligation.

A full proof-authoring replacement must cover the selected proofs, including
inductive reasoning, universes, quantified mathematics, logical relations and
compiler and hardware metatheory. Reactive proofs need an encoding within the
accepted kernel profile, such as guarded interaction trees. Keep Rocq-authored
proofs until the selected clients express and replay their replacements in
HoldFast. Kernel replay and assumption audits apply to reconstructed evidence,
including evidence proposed by automation. [Guarded interaction trees](credits-reactive-layouts.md#guarded-interaction-trees)

The long-term default is a proof kernel written in HoldFast. Rocq remains the
checker until the HoldFast kernel qualifies for the proof rules and assumptions
that the supported programs use. Maintain the Gallina backend after that
transition so developers can opt into independent Rocq replay of the same
statements and audit their assumptions. The
[frontend disposition](full-language-review.md#frontend-admission)
governs the calculus's interpretation commitment and admission.

## Native verified compiler and self-hosting

Full self-hosting is HoldFast's long-term goal. The default toolchain must
build itself, check its proofs and emit target binaries directly from
HoldFast-owned IRs using tools written in HoldFast. Demonstrate the post-seed
rebuild and proof checks with Rocq and external SMT solvers unavailable.
The first software release uses one retained compiler route. Qualify the
native compiler on a concrete consumer and compare it with
extending that route, accounting for compiler proofs, bootstrap, maintenance
and licensing. Consumers can use the retained producer throughout qualification.

Development uses the [Menhir route](../assurance/verification-strategy.md#development-parser-and-grammar)
with a reviewed grammar and located AST, preserving separate lexer, parsing,
elaboration and source-correspondence duties. The selected native compiler includes
a HoldFast-authored parser qualified against the reviewed grammar and corpus.
Adopting a general-purpose parser generator requires its own consumer and
qualification decision.

Select [LSP, DAP and DWARF interoperability](../tooling/tooling-protocols.md) according to
actual compiler/editor and execution-backend consumers. The initial software
release requires useful diagnostics, navigation, formatting and proof inspection;
it does not wait for every debugger or export adapter.
Editor services consume the compiler's located and resolved source state and
preserve batch-only proof acceptance. Native compilation carries source, type,
scope, variable-location and unwind mappings through optimization and final
image construction into separately stored DWARF information. DAP consumes a
matching debug artifact and a qualified execution backend, preserving lifecycle
authorization and CHERI authority. These interfaces have separate plan owners;
compiler correctness and self-hosting alone do not qualify them.

### Stage 0 packet validator

Run `python tools/run.py holdfast-parser check-native-ir --packet` for
the [packet validator](../../examples/first_slice.hf), both static
callees and the two [standalone helpers](#stage-0-frame-bounds).
The [projector](../../tools/toolchain/native_packet_replay.py)
reads the erased [schema 2 export](../../tools/README.md#stage-0-client-exports).
It preserves short-circuit branches and expands the fill to eight stores.
The checksum loop runs four iterations. The copy and return each select
a slice width from zero to four using the checked payload register.
The report binds the source, erased module and emitted Rocq terms by digest.

The [execution proof](../../tools/rocq/native_packet.v) runs the validator
and its callees in the [Stage 0 evaluator](../../tools/rocq/native_stage0_ir.v)
at depth 48. The destination and packet are tagged capabilities with
their cursors at their bases. Both grant reads and only the destination
grants writes. For all bases, lengths and initial memories, execution
terminates without a trap and preserves caller slots and loan flags.
Framing refusal leaves all memory unchanged. The other errors clear eight
destination bytes. Success copies the header and declared payload,
leaves the rest of those eight bytes zero and returns a read-only capability
to the destination payload.

When the packet bytes agree at the logical addresses, Rocq relates the
result and each destination byte to the [authored core](../../tools/rocq/packet_authored_core.v)
with the canonical erased steps. It proves packet preservation, the frame
outside the work area and the contents of the returned view.
The [controls](../../tools/tests/test_holdfast_native_stage0_ir.py) change the
checksum seed, copy source and returned write permission independently.
Each breaks the execution proof. The [schema 2 reader](#stage-0-projection)
checks all five projected functions. Mapping logical addresses to machine
memory requires separate evidence.
The [ordered replay](#stage-0-ordered-accesses) also checks accesses
that leave the final bytes unchanged.

### Stage 0 copy-service slots

Run `python tools/run.py holdfast-parser check-native-ir --slots` to replay
the [copy service](../../examples/copy_service.hf) slot operations. The
[projector](../../tools/toolchain/native_slot_replay.py) reads the erased
[schema 2 export](../../tools/README.md#stage-0-client-exports) and emits
terms for the [Stage 0 evaluator](../../tools/rocq/native_stage0_ir.v).
The report records the source, erased module and projected term digests.

The [Rocq proofs](../../tools/rocq/native_slot_check.v) check termination
and results for all six current and requested states and every natural
reader count. They check the static call from `StepSlotTransition` to
`CanTransitionSlot`, the six wire codes and decoding, including the
fallback to `Free`. The five slot helper frames use an evaluation depth of 12.

Six scalar frames also run at depth 12. The
[copy-service laws](../../tools/rocq/copy_service_laws.v) supply the
independent ring and payload specifications. The occupancy proof checks
wrapping subtraction for 32-bit counters and recovers the distance across
the 256-position wire boundary, including empty and full rings. `ViewValid`
calls the emitted occupancy frame before testing the capacity of 64.
`SlotIndex` and `LowByte` return the residues modulo 64 and 256.
`UsizeToU32` preserves values below 2³² and returns zero above the
representable range. `PayloadLimit` checks all five operations and
the fallback for unknown codes. All six preserve memory, caller slots
and loan flags.

At depth 24, `WriteU32` slices four bytes and calls `LowByte` once
per byte. `ReadU32` uses a read-only slice and reconstructs the word
in little-endian order. The evaluator shifts natural numbers. The
projection accepts shifts of 8, 16 and 24 bits on byte loads or 32-bit
store inputs. For any 32-bit value and any offset with four bytes left,
the write followed by the read returns that value, preserves every other
byte and restores caller slots and loan flags. The read agrees with
the live request ID scan when the four metadata bytes agree. A short
slice or missing permission traps without changing memory.

Given a tagged read-write metadata span, `WriteSlotStateBytes` narrows it
to 16 bytes and writes the state and reader count at offsets 12 and 13.
All other memory, caller slots and loan flags survive. An insufficient
extent traps before the stores. The `Take` fragment starts with an already
narrowed metadata view. It reads the count and state, calls the decoder
and both transition steps, then tests for reclamation. For an accepted
slot it proceeds exactly when there are no readers. Its evaluation depth
is 24. Removing read permission traps on the first load.

Two contiguous client fragments run at depth 48, starting just after
the payload copy and ending before the ring update. Each uses a tagged
read-write metadata span with at least 16 bytes left. The projection
specializes each writer's slice to the caller's metadata offset plus
the displacement at that call site. The evaluator runs the argument
moves and additions, static calls and state transitions. Starting in
Writing, `Submit` publishes the request ID, operation and converted length
as three 32-bit words followed by Accepted and zero readers. Starting
in Reclaimed with no readers, `Take` clears all three words and writes
Free and zero readers. For 32-bit inputs, the three `ReadU32` calls at
offsets 0, 4 and 8 recover those fields. Both fragments preserve the
last two bytes, every other slot and all memory outside the record,
as well as caller slots and loan flags.

The [controls](../../tools/tests/test_holdfast_native_stage0_ir.py) change
the reader guard, the source of a metadata store, the caller's load
offset, the order of the ring arguments, the low-byte mask, the conversion
fallback and the shifts on the load and store paths separately. Other
controls alias the length with the operation, publish Submitted and
clear the operation to one. Each changed projection fails its consumer
proof. Projection rejects stale constants, a writable reader parameter,
a shift of 32 and a changed ring field after the fragment.
These results trust the projection from exported instructions. They
cover the selected frames and client fragments under the evaluator's memory model.
The [service replay](#stage-0-service-control-flow) checks complete runs.
Source correspondence and concrete CHERI machine state require separate proofs.

### Stage 0 service control flow

Run `python tools/run.py holdfast-parser check-native-ir --service` to
replay the [copy service](../../examples/copy_service.hf) with its static
callees. The [projection](../../tools/toolchain/native_service_replay.py)
splits the ring into three scalar registers. It preserves short-circuit
branches and folds local slices into indexed accesses on the parent span.
The [separate slice proofs](#stage-0-staged-payloads) retain narrowing
and spills. The [schema 2 reader](#stage-0-projection) checks the translation.
The replay assumes cursors at the span bases.

At depth 111, the [scan proof](../../tools/rocq/native_service.v#scan_execution)
checks `HasLiveRequestId` on every readable tagged metadata span with at
least 1024 bytes agreeing with the metadata model. The loop invariant
tracks the wire counter, remaining iterations and accumulated result
through the slot calculation, state decoder and four byte loads. The
result is true on excessive occupancy. On a well-formed ring with
represented rows it agrees with [logical queue membership](../../tools/rocq/copy_service_laws.v#represented_live_id_scan_membership).
Memory, caller slots and loan flags survive all these runs.
The [generation proof](../../tools/rocq/native_service.v#generation_execution)
checks every result and ring field of `InitGeneration` against the queue
model for consumed counters below 256.

The [submission](../../tools/rocq/native_service_guards.v#can_submit) and
[retrieval](../../tools/rocq/native_service_guards.v#can_take) guards run
at depth 128. The former calls the live ID scan. The latter checks the
head's state and length before testing capacity. The full frames check
permissions, sizes and all three pairs of spans for overlap. On
[submission refusal](../../tools/rocq/native_service_guards.v#submit_refused)
or [retrieval refusal](../../tools/rocq/native_service_guards.v#take_refused)
they return false at depth 160, preserving memory, ring fields and caller
outputs. A live reader prevents reclamation even when the length fits.

Successful execution uses depth 160 plus the payload length. The
[copy proof](../../tools/rocq/native_service_copy.v#transfer) covers every
length from zero through 4096, preserving bytes outside the destination
prefix. [Submit](../../tools/rocq/native_service_execution.v#submit_success)
marks the slot Writing, stages the bytes, publishes the three little-endian
words and Accepted with zero readers, advances the producer modulo 256
and clears the signal. [Take](../../tools/rocq/native_service_execution.v#take_success)
copies the prefix out, clears the three words, state and reader count,
advances the consumer modulo 256 and returns the length and request ID.
Both proofs specify the entire resulting memory, including the two
untouched bytes in each 16-byte record. Caller slots and loan flags
survive every exit.

The [queue comparison](../../tools/rocq/native_service_queue.v) checks
each call against the [logical steps](../../tools/rocq/copy_service_laws.v#submit_step)
on a well-formed ring with represented metadata, disjoint buffers and
adequate storage. Submission requires matching live IDs and a producer
slot that decodes as Free when space remains. Retrieval requires an
Accepted head with no readers and matching length, request ID and staged
bytes when the queue is nonempty. Rocq compares the Boolean, generation,
counters and caller outputs. It checks the submitted prefix in the
staging area and all destination bytes after retrieval, including the
unchanged suffix. The [round trip](../../tools/rocq/native_service_queue.v#staged_round_trip)
starts at slot zero with both counters zero and a free slot. It covers
every 32-bit request ID and write extent length from zero through 4096.
It reconstructs the metadata for retrieval from the bytes written by
submission. The caller can overwrite the entire 4096-byte source between
calls. Retrieval still returns the original prefix and preserves both
the replacement bytes and the destination suffix. The
[controls](../../tools/tests/test_holdfast_native_service.py)
change the scan start, signal, returned ID, operation limit, maximum
payload, copy loop bound and each counter's wrap mask independently.

The [history proof](../../tools/rocq/native_service_history.v#successive_calls)
covers every finite sequence of generation changes, submissions and
retrievals from a represented ring. Each call starts with the preceding
memory. The caller may replace the current client buffer, including a
buffer reused across calls. Each such buffer must have the stated extent
and stay disjoint from metadata and staging. Submissions use 32-bit IDs.
The proof checks the result, generation, both counters, scalar outputs,
client bytes, caller slots and loan flags in order.

The [invariant](../../tools/rocq/native_service_history.v#invariant)
requires a well-formed queue and all 64 slot states. Unoccupied slots
are Free. Occupied slots are Accepted with no readers, exact little-endian
ID, operation and length, and the staged prefix within the operation limit.
Rocq derives the scan, head and producer premises from this representation
and proves it survives each call, including counter wrap and refusal.
The [decoder](../../tools/rocq/native_service_history.v#projection_exact)
recovers the full queue in FIFO order from memory and the three ring
registers after every call.

The [nine-call example](../../tools/rocq/native_service_history.v#wrapped_history)
starts with both counters at 255 and uses one three-byte scratch buffer.
It submits two payloads, rejects a duplicate ID, a generation change and
a short retrieval, drains both items in order and tests the empty queue.
Controls change the operation offset, refusal signal, staged payload and
destination suffix. The machine interpretation remains outside these proofs.

### Stage 0 offline validation

Use `holdfast validate-ir` on Windows or Linux to check a retained
[schema 2 export](../../tools/README.md#stage-0-client-exports). The
[reader](../../tools/toolchain/native_stage0_reader.py) accepts the complete
report or the selected module on its own. It reads only explicit paths and
requires regular files of at most 16 MiB each. It rejects duplicate JSON keys
and input nested more than 64 levels deep.

```sh
python3 tools/run.py holdfast-parser emit-native-ir examples/first_slice.hf > packet.json
python3 tools/run.py holdfast validate-ir --stage pre-erasure packet.json
python3 tools/run.py holdfast validate-ir --stage erased packet.json --source examples/first_slice.hf
python3 tools/run.py holdfast-parser optimize-native-ir examples/first_slice.hf > optimized.json
python3 tools/run.py holdfast validate-ir --stage optimized optimized.json --input packet.json
```

The [grammar](../../tools/toolchain/native_stage0_validation.py) checks each
instruction's fields and position, site and span, call modes and arity,
constant references, frame slots and constructor bindings. Lowering, the
optimizer and the packet, payload, slot and service projectors use the same
checks alongside the existing rule census, capability, frame, loop and loan
checks. For example, an assertion marker in a call's arguments fails even
before erasure.

| Stage | Module in the report | Additional check |
| --- | --- | --- |
| `pre-erasure` | `pre_erasure_ir` | Permit ordered proof markers only in statement lists. Check each marker against the function, kind, span and sequence number in its site identifier. |
| `erased` | `erased_ir` | Reject every remaining proof marker. |
| `optimized` | `optimized_ir` | Require a proof-free fixed point of the [optimizer](#stage-0-optimizer-replay). With `--input`, replay from the supplied pre-erasure module and compare the complete output, including rewrite counts when available. |

For a lowering report, either stage checks both modules, replays erasure,
compares the ordered proof sites and checks the erased digest and reported
counts. Standalone modules can satisfy multiple stages. An already optimized
module can also be a valid erasure. A fixed point alone says nothing about
which input produced it. Pass `--source` to compare the recorded source digest
with the named file.

The command returns JSON with `valid` and the selected `stage`. Success
includes the canonical module digest, instruction census and frame checks.
Failure returns exit status 1 and a `diagnostic` with the failing stage,
control, message, site identifier and UTF-8 byte span where available.
The reader leaves `rocq_verified` false. The [kernel replay](#stage-0-projection)
independently checks the narrower client grammar and interpretation. Source
correspondence and deployed admission remain separate claims.

### Stage 0 projection

For the five packet and twenty service functions, the
[encoder](../../tools/toolchain/native_stage0_projection.py) embeds the
canonical bytes of the entire erased schema 2 module as strings. The
[Rocq decoder](../../tools/rocq/native_stage0_export.v#decode) reads compact
JSON with sorted keys, unsigned numbers, unescaped printable ASCII and
at most 64 entries per container and 64 parser levels. It consumes all
bytes, checks the module, path and source digest fields, decodes decimal
and hexadecimal literals and checks constant references against their
declarations. It checks the parameter slots, bindings, frame layout,
instruction families and loan and capability flags. Duplicate keys,
unexpected fields and stale constant uses fail the replay.

The [signature table](../../tools/rocq/native_stage0_projection.v#contract)
includes each parameter's name, mode, type and spill class, and the
result type. The [argument check](../../tools/rocq/native_stage0_representation.v#admission)
requires representable values, initialized backing for spans and enough
capacity for the header helper. Its outer rejection is distinct from
a policy denial after entry. The checker adds each `in` span to the
caller's protected ranges. [Route comparison](../../tools/rocq/native_stage0_representation.v#coverage)
covers the flattened argument and output positions, including ring
fields and in-place updates, for both programs under both register
assignments. The frontend still owes the correspondence between the
source bodies and these exports.

The [arena check](../../tools/rocq/native_stage0_representation.v#installation)
requires a single tagged parent for each span. Two adjacent grants
cannot justify a span crossing their boundary. A byte is protected by
the [loan table](../../tools/rocq/native_stage0_representation.v#loan_table)
when at least one active slot covers it. On a completed call the
[reconstructed arena](../../tools/rocq/native_stage0_representation.v#reentry)
has the latest bytes and the same loan bits. Every future entry check
on the same grants and signatures gives the same decision. The caller
must establish the origin, installed parent grants, contents and
completeness of the live slots.

For both clients, the [erasure check](../../tools/rocq/native_stage0_erasure.v#matches)
also reads the annotated export. It removes only well-formed proof
markers inside statement lists. It checks the entire remaining document
against the erased export and compares the ordered markers with the
[source-site inventory](../../tools/toolchain/native_stage0_projection.py#erasure).
Each marker must match its declaration, kind, span and sequence number.
The packet contains loop annotations. The service has no such removals.
The [execution theorem](../../tools/rocq/native_stage0_erasure.v#execution)
relates lookup and guarded execution through that erasure to the exported
terms at every depth. The frontend still supplies the annotated module
and the classification of source sites as proofs.

The [Rocq reader](../../tools/rocq/native_stage0_projection.v#interpret)
resolves registers and static calls independently of the Python projectors.
It checks argument modes against the callee signatures, places nested loads
and calls in evaluation order, and reconstructs the branch continuations,
packet width cases, loop bounds, slices, spills and returned values.
For the service, it splits the ring into three registers and folds
nonescaping slices into parent accesses. For the header helper the
caller supplies the loop limit.

The [frame certificate](../../tools/toolchain/native_stage0_frames.py#certificate)
requires equality of the ordered list of named functions and their complete
interpreted and emitted terms, for every header loop limit. It also checks
the dispatch indices, callee bodies and result registers. Given a matching
term and static peak, the
[observation theorem](../../tools/rocq/native_stage0_export.v#observations)
applies to every initial state and evaluation depth. Evaluation fits the
budget, dropping the events recovers ordinary evaluation and replaying a
completed trace recovers the final memory. Reordering two disjoint packet
stores, changing a nested service load offset or changing the borrow mode
of a metadata argument invalidates the retained projection.

The proof starts at the embedded bytes. The host still supplies the
[canonical encoding](../../tools/toolchain/jsonutil.py#canonical_bytes)
and checks its digest against the independent export. The frontend owns
the meaning of source locations and type annotations. The interpretation
specifies the selected register and slice conventions. Semantic preservation
from HoldFast source through those conventions and machine-level authority
require separate proofs.

### Stage 0 ordered accesses

The packet command checks the erased export against the digest from
[FreeHold's independent replay](../assurance/completion-log.md#q25dd-define-and-admit-the-native-compiler-interpretations).
The service command checks the exact export with the occupancy and
generation guarantees. The [export tests](../../tools/tests/test_holdfast_native_stage0_ir.py#_at_reviewed_service_locations)
also verify the original digests for both schemas. They remove just those
two clauses to check the original source digest and translate byte offsets
in spans and site identifiers back to the reviewed locations. The full
schema 1 report and the erased schema 2 module must then match byte for
byte, including all executable operations and frame layouts.
The [traced evaluator](../../tools/rocq/native_stage0_trace.v#traced)
records the address and value of each successful byte read and write.
[Removing the log](../../tools/rocq/native_stage0_trace.v#forget_events)
gives the same result as ordinary Stage 0 evaluation at every depth,
including exhaustion, error exits and traps. [Replaying the stores](../../tools/rocq/native_stage0_trace.v#trace_memory)
from the initial memory justifies each read and recovers the complete
memory on every completed run, including a trap after a partial write.

For the [nine packet cases](../../tools/toolchain/packet_entry.py),
the [producer](../../tools/toolchain/native_packet_replay.py#_observations)
reconstructs the expected logs and checks the canonical JSON digest of
the report's `packet_memory` object. Rocq checks all 118 events against
execution of the projected functions, including two refusals with no
access and the second read of each copied payload byte.

For the service, the [comparison](../../tools/toolchain/native_service_observations.py)
checks the [caller](../../tools/tests/fixtures/q25bb-copy-client.c) and
[header](../../tools/tests/fixtures/q25bb-copy-client.h) digests. It checks
the inputs and expected results using the report's `cases_sha256` for each
campaign. An [OCaml driver](../../tools/toolchain/native_service_driver.ml)
runs the extracted evaluator on the projected service frames. The next call
uses the returned counters, generation and arena writes. The driver checks
each read against prior writes, including caller buffer changes. The
comparison checks the verdict, ring and scalar outputs per call and hashes
each call's ordered JSON event list with its terminating newline.

| Campaign | Calls | Arena accesses |
| --- | ---: | ---: |
| Snapshot, generation changes, capacity, wrap and payload limits | 1,200 | 153,526 |
| Wrap, duplicate across wrap and live reader | 6 | 132 |

The [packet](../../tools/tests/test_holdfast_native_stage0_ir.py#_projected_packet_case)
and [service](../../tools/tests/test_holdfast_native_service.py#_service_case)
controls insert redundant loads. The service also rejects altered scalar
responses and an incomplete campaign. These checks compare the pinned
observations on finite inputs. The service comparison trusts extraction,
the mappings of naturals to 63-bit OCaml integers for these inputs, the
driver and the host toolchain. Both comparisons use the
[checked projection](#stage-0-projection). Wider input correspondence,
machine authority and target execution need separate evidence.

### Stage 0 authority and byte histories

For all 25 projected functions, the [frame proof](../../tools/rocq/native_stage0_authority.v#frame_trace)
relates every successful read and write to a tagged root with matching
bounds and permission. The caller supplies the authority inventory for
the entering registers. The fresh frame hides the caller's spill slots.
All completed outcomes restore these slots and the caller's loan flags,
including traps with an observable prefix of writes. Returned register
capabilities stay within the initial authority.

The [history replay](../../tools/rocq/native_stage0_authority.v#checked_execution)
translates each address by the arena origin into the caller's
[write history](../../tools/rocq/packet_entry_bridge.v#Stores).
Assume every root byte initially has the value in Stage 0 memory.
For a completed execution, replay succeeds exactly when each touched
address fits 36 bits, every store fits a byte and no store targets an
owner with an active loan. Each read must match the latest scalar write.
The [representation proof](../../tools/rocq/native_stage0_authority.v#represented_execution)
recovers all accessible bytes and preserves every address outside the
writable roots.

The [guarded interpreter](../../tools/rocq/native_stage0_guard.v#exact_run)
checks the physical address before accessing memory and the byte and
caller loan before a store. A callee starts with fresh local loan flags
but inherits the same caller policy. A denied access aborts the functional
call without publishing state. A capability fault keeps its original trap
and preceding effects. At any depth the guarded run returns exactly the
ordinary results whose ordered accesses pass the policy. Exhaustion and
policy denial both return no result. The [depth check](#stage-0-frame-bounds)
distinguishes the two for the reviewed runs. All nine packet observations and
both extracted service campaigns use this interpreter with the input
buffer protected.

For a [history-backed call](../../tools/rocq/native_stage0_entry.v#publication)
the caller supplies a finite argument vector, address origin, latest writes
and active loan ranges. Entry derives the register roots and checks every
byte of each tagged argument against those writes. Missing, tagged,
over-wide and out-of-range bytes fail entry. Overlapping capabilities
cannot bypass a loan because the check uses the arena address. Every
returned history preserves the loaned bytes, including on error and trap.
The [client checks](../../tools/toolchain/native_stage0_frames.py)
compare every byte on validator success and checksum refusal, and after a
staged copy and a trap on its third store. Both clients refuse a suspended
destination. The installed caller still owes the authenticity of the
arguments, stores and complete loan inventory, and the machine must realize
the checks and publication behavior.

### Stage 0 frame bounds

The [frame checker](../../tools/toolchain/native_stage0_frames.py) reads the
static callees and local spill kinds of every erased function. It computes
four independent maxima over the acyclic call graph. Each of the five packet
and twenty service functions must match the `static_frame_bounds` table in
the [independent report](#stage-0-ordered-accesses).

| Entry | Active frames | Total slots | Capability slots | Integer slots |
| --- | ---: | ---: | ---: | ---: |
| `WritePacket8` | 1 | 9 | 1 | 8 |
| `PrepareSliceHeader` | 1 | 3 | 2 | 1 |
| `PrepareAndValidatePacket` | 2 | 13 | 6 | 10 |
| `Submit` | 4 | 51 | 12 | 39 |
| `Take` | 3 | 32 | 8 | 24 |

The validator's two callees have different mixes of slots, so the two
rightmost maxima need not add up to the total. For all five packet
and twenty service functions, Rocq checks each projected
frame's [slot order and direct call counts by target](../../tools/rocq/native_stage0_frames.v#shape).
It checks the dispatch table and recomputes all four bounds on the actual
terms. The `PrepareSliceHeader` bound holds for every natural number of
permitted loop iterations.

The [helper probes](../../tools/rocq/native_stage0_packet_helpers.v) supply
the actual destination length as the header loop limit. They check every
write during a nine-byte clear, the magic and flag stores and the read-only
four-byte result. They also check all eight stores by `WritePacket8`.
Short buffers of three and seven bytes respectively exercise the failing
prefixes outside the source preconditions. These four finite probes appear
in `helper_probes`, separately from the nine validator observations.

Rocq [bounds every static path](../../tools/rocq/native_stage0_frames.v#upper)
and proves each maximum [has a path](../../tools/rocq/native_stage0_frames.v#attained).
The analysis includes both arms even when one cannot run. It charges
nested calls while the caller is suspended and reuses reservations across
loop iterations. The [execution proof](../../tools/rocq/native_stage0_frames.v#sufficient)
shows that the bound covers the reservations along evaluation at every
depth and from every initial state, including failing prefixes. Recursive
or unresolved callees, an altered spill kind, a missing slot in the budget
and a changed call target fail the [packet](../../tools/tests/test_holdfast_native_stage0_ir.py)
or [service](../../tools/tests/test_holdfast_native_service.py) controls.
These measures count declared slots. Target stack bytes, register spills,
alignment and tag preservation depend on the [target lowering](../../PLAN.md#q25dh).

The [depth analysis](../../tools/rocq/native_stage0_depth.v#completes)
charges one level for a call or frame, the larger child depth for a
sequence or branch plus one, and one level per possible loop back edge.
A finite frame certificate implies that the analysis produces a bound.
The frame replay checks 48 levels for the packet functions, including
header capacities three and nine, and 4,256 for all service functions.
At a sufficient depth every initial state yields a result, error or trap.
The guarded interpreter can then return no result only when a
[specific access violates policy](../../tools/rocq/native_stage0_depth.v#refusal).
These levels measure evaluator recursion. They do not predict target cycles.

### Stage 0 staged payloads

Run `python tools/run.py holdfast-parser check-native-ir --payload` for
the [copy service](../../examples/copy_service.hf) payload transfers.
The [projection](../../tools/toolchain/native_payload_replay.py) keeps
the exported slots, both slice operations and their spills in each
transfer. It specializes offsets and counts to the arguments of the
selected fragments. The `Submit` fragment starts after the state change
to Writing and stops before the request ID store. The `Take` fragment
calls the complete `CopyStagedPrefix` helper after the reclamation guard.

The [loop proof](../../tools/rocq/native_payload.v) follows the two
transfers for every count, including zero. Each span starts at its
base. The selected ranges must fit and the staging range must be
disjoint from each client range. At evaluation depths of count plus
12 and count plus 13 respectively, the two fragments return normally.
Every destination byte in the prefix equals its original source byte.
All bytes outside the staging and destination prefixes, caller slots
and loan flags survive. A short staging area on submission or a short
destination on retrieval traps before any write. The
[controls](../../tools/tests/test_holdfast_native_stage0_ir.py) change
the count, borrow mode, argument order, source slice and staging offset.

This round trip runs the transfers consecutively with the same offset
and count. It assumes the Python projection. The
[service replay](#stage-0-service-control-flow) checks the surrounding
guards, live ID scan, metadata and ring updates for arbitrary represented inputs.

### Stage 0 optimizer replay

`python tools/run.py holdfast-parser check-native-opt` audits the
[optimizer proofs](../../tools/rocq/native_stage0_opt.v) and checks the
[Python optimizer](../../tools/toolchain/native_stage0_opt.py) on 110 generated
programs. Following [Rattle's interpreter comparison](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md#testing),
the [generator](../../tools/toolchain/native_stage0_opt_replay.py) projects
each input and its actual optimized output into the same
[Rocq evaluator](../../tools/rocq/native_stage0_ir.v). Both runs must finish
within depth 32 and agree on the complete result, including any trap or
error code, registers, memory and loan flags.

The cases distinguish folding `7 * 0` from dropping a trapping capability
read. They exercise writes at and beyond a two-byte buffer, permission
changes, explicit and implicit capability destinations, dead branches, zero
iterations and loan restoration before failure. The Python verifier compares
reachable register reads, memory accesses and loan operations even if an
optimization removes the original expression's site identifier.
Four controls distinguish a wrong value, lost trap, displaced store and
missing restoration. A [test](../../tools/tests/test_holdfast_native_stage0_opt.py)
also changes a Python fold and requires Rocq to reject the comparison.

For each generated pair, [translation validation](../../tools/rocq/native_stage0_opt.v#validate_translation)
also compares the two statements after applying the proved passes. A common
term and pointwise agreement of optimized callees imply that each side can
produce exactly the same complete results from **every** initial state.
The proof uses forward and backward simulation. The two runs can require
different depths. Each local statement check also requires a ghost-free
output, a closed instruction census, valid frame slots and restored loan
exits. Replacing `x + 1` by `x ^ 15` passes the differential run at `x = 7`
and fails the common-term check.

The [client replay](../../tools/rocq/native_stage0_opt_clients.v) exercises
the validator, its checksum helper and the copy service's ring arithmetic.
The frozen clients' optimized modules must match their independent
proof-erased lowerings byte for byte. To exercise arithmetic rewrites, the
runner also parses, elaborates and lowers temporary source variants. They
spell the packet offsets with sums and the ring masks with bitwise OR.
The runner records folded, simplified and retained scalar sites and
reconstructs the entire output from the changes. It projects the variants
before and after optimization, requiring the output projections to match
the frozen clients. Rocq replays the [packet](#stage-0-packet-validator)
and [slot](#stage-0-copy-service-slots) proofs on these outputs. It carries
the authored packet outcome and byte effects, the ring validity test and
slot index back to the inputs, including the changed static callees.

For both client variants the [schema 2 reader](#stage-0-projection)
decodes the complete JSON modules and reconstructs all 25 frames
in the input, optimizer output and frozen export. It checks each against its
projected term, including the service entry points, disjointness checks and
nested calls. Shortening the payload copy loop in all three Python
projections still fails this comparison.

The [scalar rewrite proof](../../tools/rocq/native_stage0_opt_trace.v#validate)
normalizes expressions while retaining the control tree. It checks every
callee and result register under the same rule. For these transformations
each initial state, event history and evaluation depth yields the same
complete result and ordered arena accesses. This includes trap and error
returns. The static peak for any slot charge and the budget check along
the executed path agree at every depth. The controls distinguish
[loads in opposite order](../../tools/rocq/native_stage0_opt_trace.v#swapped_loads)
that return the same state and an
[extra frame](../../tools/rocq/native_stage0_opt_trace.v#extra_frame)
that preserves every byte observation.

The [control-flow proof](../../tools/rocq/native_stage0_control.v#traces)
covers all eight passes, including removing zero-trip loops, constant
branches and statements after failure. It compares completed runs in both
directions, allowing the required depth to change. The result and every
successful read and write agree through nested calls. This gives the same
[guarded results](../../tools/rocq/native_stage0_control.v#validate) under
any fixed caller policy. The [static peak](../../tools/rocq/native_stage0_control.v#budget)
of the Rocq optimizer output cannot increase for any slot charge. Dropping
an unreachable frame can reduce it. For each of the 110 projected Python
pairs, Rocq checks the guarded equivalence and exact static peak agreement
at analysis depth 32. An [inserted dead frame](../../tools/tests/test_holdfast_native_stage0_opt.py#_dead_reservation_case)
passes ordinary normalization but fails the separate peak check.

The report binds the generated proofs and projected terms by digest.
With `--no-rocq` both
`differential.rocq_verified` and `translation_validation.rocq_verified` are
false. The synthetic differential cases still trust their Python projection.
Checks on these translations leave wider optimization families, general
optimizer correspondence, target costs and machine refinement open.

### Stage 0 specialization and inlining

`check-native-opt` also transforms the projected Rocq terms from the two
frozen exports. The [composition](../../tools/rocq/native_stage0_pipeline.v#verified)
applies the same passes to every static callee and preserves the complete
result and ordered accesses in both directions. A [frame budget](../../tools/rocq/native_stage0_loops.v#budget)
that covers the original term covers the transformed term for any charge
per frame. The passes operate on the projected terms. The Python optimizer
and frozen JSON format remain separate.

1. [Loop expansion](../../tools/rocq/native_stage0_loops.v#expand)
   replaces a loop with copies of its body when its condition is a nonzero
   constant, it has at most eight iterations and the transformed body
   has at most 32 statement nodes. Sequences stop on a trap or error.
2. [Register specialization](../../tools/rocq/native_stage0_specialize.v#learned)
   propagates scalar values and mask bounds after successful assignments.
   A load, capability operation, reload or call invalidates its destination.
   Branches keep common facts or the weaker of two upper bounds. Unexpanded
   loops discard the facts. The control pass removes resolved tests.
   In the [packet checksum](../../examples/first_slice.hf), this yields
   four reads with constant offsets 4 through 7. All four guards remain.
3. [Inlining](../../tools/rocq/native_stage0_inline.v#call) checks the actual
   callee frame for a scalar assignment followed by a copy to the declared
   result register. It substitutes argument registers and preserves a trap
   on a capability used as a scalar. The control pass removes the temporary
   no-ops that model call depth. For `ViewValid` the static peak drops
   from two IR frames to one.

The [service replay](../../tools/toolchain/native_stage0_pipeline.py#_service)
checks both masks in the [verification example](../tooling/tooling-protocols.md#verification-at-a-source-site).
With mask 63 the assignment makes `raw < CAPACITY` true. The pass removes
the check and inlines all five calls to `SlotIndex`. With mask 127 the
fallback runs at index 64. The pass retains the guard and all five calls.
Rocq compares the argument and destination registers at the transformed
sites. The host checks their UTF-8 byte spans against the respective
sources. The report records the decisions under
`translation_validation.probes.copy_service.pipeline.slot_index`. Use
them as evidence only when `translation_validation.rocq_verified` is true.

The [export theorem](../../tools/rocq/native_stage0_pipeline.v#exports)
compares every named lookup from the annotated JSON with its optimized
counterpart, including policy denial. The [replay](../../tools/toolchain/native_stage0_pipeline.py#proof)
checks the five packet functions with header capacities 3 and 9 at depth
48 and all twenty service functions at depth 4,256. Both sides must pass
the depth, frame, instruction and loan checks. At depth 4,096 the optimized
`Submit` fails the depth check. The [publication theorem](../../tools/rocq/native_stage0_pipeline.v#publication)
relates optimized calls to the original evaluation, latest writes and
unchanged loaned bytes. These results concern the IR interpreter. They do
not establish the origin of installed capabilities, machine costs or
exact-image behavior.

### Reusing optimized callers

The [inliner](../../tools/rocq/native_stage0_inline.v#candidate) can remove
every call to a helper, leaving no relocation to check after an edit.
Following [Rattle's specialization dependency check](https://github.com/anthropics/rattle/blob/main/rattle/compiler/backend/README.md#steps),
the [reuse check](../../tools/rocq/native_stage0_reuse.v#reuse) compares the
projected caller and its ordered decisions. Each copied call records the
dispatch index and the complete provider entry before specialization.
Calls kept out of line use the current dispatch table. The
[rebuild proof](../../tools/rocq/native_stage0_reuse.v#exact_rebuild) shows
that mixing retained and regenerated entries gives the same IR as a fresh
build. The [execution proof](../../tools/rocq/native_stage0_reuse.v#replay)
checks the resulting observations under the new program's depth and
frame checks.

In the [service replay](../../tools/toolchain/native_stage0_pipeline.py#_service),
changing the mask from 63 to 127 preserves the signature. Both versions
return zero at index 64. At 65 the old inlined code returns one even after
relinking, while the current helper returns zero. Under the service's
`pipeline` report, `reuse_after_mask_change` selects the fourteen unchanged
entries for reuse and rejects the old `SlotIndex` and its five inlined callers.
`slot_index` and `ring_occupancy` identify the provider signatures, frame
digests and call sites. Rocq compares the terms directly. The
[nested example](../../tools/rocq/native_stage0_reuse.v#controls) retains
an outer call while regenerating the intermediate function that copied
the helper.

The [two-pass comparison](../../tools/rocq/native_stage0_reuse.v#reusable)
adds a wrapper reached through a package re-export. A second chain leads
from `Library.Slot` through `Bridge.Slot` to `Provider.Slot`. The
[resolver](../../tools/rocq/native_stage0_reuse.v#resolve) checks the named
signature at each step. Missing, duplicate, cyclic and mismatched definitions
prevent reuse. Both builds must resolve every reachable call within the
acyclic graph bound, even for a caller that keeps its calls opaque.

The first pass copies the provider into the wrapper. The second copies
the wrapper into the caller, removing its last call. Reuse checks the
ordered decisions at each pass and the [original entries and paths](../../tools/rocq/native_stage0_reuse.v#same_copies)
for both copies. Renaming the owner, bypassing the bridge or changing an
unreachable fallback from zero to nine invalidates reuse even when the
optimized instructions stay identical. The [rebuild proof](../../tools/rocq/native_stage0_reuse.v#exact_build)
checks equality with a clean caller build. [Composition](../../tools/rocq/native_stage0_reuse.v#preservation)
preserves complete traces and frame bounds with the current dispatch table.
The [guarded execution proof](../../tools/rocq/native_stage0_reuse.v#guarded)
also checks ordered accesses under the caller's loan policy.

In `check-native-opt`, see `translation_validation.probes.copy_service.pipeline.package_reuse`.
The [comparison](../../tools/toolchain/native_stage0_pipeline.py#_package_reuse)
checks both projected `SlotIndex` entries. `copied_providers` identifies
the wrapper at dispatch index 8 and its dependency at index 5 with their
re-export paths. Once the mask changes to 127,
the caller with two copies needs rebuilding to return zero at index 65.
An opaque caller retains its original call and returns zero on relinking.
The re-export table and wrapper are Stage 0 fixtures. Production package
resolution and the [compiled caller](../assurance/workflow-contract.md#reusing-a-compiled-caller)
still need ABI, link and exact-image evidence.

### Stage 0 spill allocation and work bounds

`check-native-opt` checks the [allocated program](../../tools/rocq/native_stage0_delivery.v#exports)
against both annotated client exports. For each named lookup and initial
state the policy interpreter gives the same result and ordered arena
accesses. The [publication theorem](../../tools/rocq/native_stage0_delivery.v#publication)
also covers caller slots, returned authority, loan flags and protected
bytes. As in the [entry proof](#stage-0-authority-and-byte-histories), the
caller must supply the original arguments, write history and loan ranges.

The [host allocator](../../tools/toolchain/native_stage0_pipeline.py#_placements)
reads the original JSON slot declarations in order. It assigns sixteen
bytes per capability, then eight per integer. It pads each local frame
to a multiple of sixteen bytes. For example, the two capabilities in
`PrepareAndValidatePacket` occupy offsets 0 and 16. Its six scalars occupy
offsets 32 through 72. The local frame reserves 80 bytes.

The [Rocq pass](../../tools/rocq/native_stage0_layout.v#lower) computes
locations from the number of earlier slots of each kind. It rewrites
spills and reloads in the optimized entry and every static callee.
The [manifest](../../tools/rocq/native_stage0_placement.v#manifest) must
match the host's local sizes, slot kinds and offsets. For an aligned
stack base, [nested frames](../../tools/rocq/native_stage0_layout.v#suspended)
keep their alignment and avoid the suspended caller's storage. A
[kind check alone](../../tools/rocq/native_stage0_placement.v#controls)
would let a reload start halfway through a capability or use the padding
after an odd number of scalars. The
[placement proof](../../tools/rocq/native_stage0_placement.v#no_padding)
excludes both cases. The [execution proof](../../tools/rocq/native_stage0_stack.v#simulation)
relates each logical slot to the value at its assigned offset, including
tags, permissions and bounds. It checks calls, errors and traps even
when the two programs start with different contents in unused cells.

The [meter](../../tools/rocq/native_stage0_work.v#exact) counts each visited
statement once, including each loop test and any operation the policy
denies. The [static bound](../../tools/rocq/native_stage0_work.v#bound)
adds both parts of a sequence, takes the larger branch and charges every
possible iteration and nested call. For example, nine iterations of
two calls with one store each cost at most 55 visits. Denial at the
first store costs four. The [refusal proof](../../tools/rocq/native_stage0_fault.v#no_publication)
distinguishes an invalid initial history from a policy violation. The
[earliest violation](../../tools/rocq/native_stage0_fault.v#earliest)
has the same legal prefix and denied access before and after the passes.
The explanation of a denied read contains its address and omits its value.

Each pair below gives the static bound before and after optimization and
spill allocation. A smaller bound need not imply fewer visits on a given
input. The stack bound includes calls on both feasible and infeasible paths.

| Entry | Peak spill bytes | Statement visits |
| --- | ---: | ---: |
| `PrepareAndValidatePacket` | 160 → 160 | 143 → 139 |
| `ViewValid` | 48 → 16 | 9 → 4 |
| `HasLiveRequestId` | 192 → 192 | 3,664 → 2,955 |
| `Submit` | 512 → 512 | 28,624 → 27,888 |
| `Take` | 336 → 336 | 24,991 → 24,964 |

Under each `translation_validation.probes` client, `pipeline.spill_layouts`
lists the local assignments and `pipeline.ir_budgets` gives both bounds
for every projected function. Packet keys `3` and `9` give the header
loop limits. The service key `0` marks a projection without that
parameter. Rocq [checks the bounds](../../tools/rocq/native_stage0_delivery.v#resources)
against both terms and rejects an increase. The
[understatement control](../../tools/tests/test_holdfast_native_stage0_opt.py#_undercharged_stack_case)
changes only the validator peak from 160 to 144. Use these claims only
when `translation_validation.rocq_verified` is true.

### Stage 0 register assignment and caller saves

The [register interpreter](../../tools/rocq/native_stage0_machine.v#run)
executes the same lowered terms and static calls. The first 24 register
positions use registers 8 through 31. Each higher position needs a
private sixteen-byte granule. A call reserves one granule per active
hardware position to save the caller. It keeps the caller's overflow
and local frame live, initializes the callee from the original argument
registers and charges the callee's own overflow. Return
[restores the saved registers](../../tools/rocq/native_stage0_bank.v#recovered)
before writing the result or error code. A trap leaves that destination
unchanged. A policy denial publishes no result.

A [granule](../../tools/rocq/native_stage0_bank.v#cell) contains two
scalar positions or one capability. A scalar store in either half
clears its tag. The [separation proof](../../tools/rocq/native_stage0_bank.v#distinct)
also checks the case of two scalar slots in one granule. The
[execution proof](../../tools/rocq/native_stage0_realization.v#simulation)
preserves the observed registers, memory, loan flags, exit and ordered
arena accesses through nested calls, loops and frame reuse. Given the
checked depth and enough storage, [refusal](../../tools/rocq/native_stage0_certificate.v#refusal)
comes from invalid entry data or the first denied access. On
[publication](../../tools/rocq/native_stage0_certificate.v#publication)
the returned capabilities still derive from argument roots and protected
bytes retain their last writes.

The [copy loop](../../tools/rocq/native_stage0_projection.v#prefix)
uses temporaries 80 and 81. The [compact assignment](../../tools/rocq/native_stage0_machine.v#inverse)
swaps them with positions 44 and 45. The inverse swap prevents aliasing
if a function uses both pairs. Rocq [checks both assignments](../../tools/rocq/native_stage0_certificate.v#coverage)
against each annotated export. The report rejects an increased register
span or private reservation. The span counts positions through the
highest referenced register after assignment, including gaps.

| Entry | Register span | Peak private bytes |
| --- | ---: | ---: |
| `PrepareAndValidatePacket` | 10 → 10 | 320 → 320 |
| `CopyStagedPrefix` | 82 → 46 | 1,008 → 432 |
| `Submit` | 82 → 46 | 2,752 → 2,176 |
| `Take` | 43 → 43 | 1,872 → 1,552 |

`Take` benefits from a smaller callee even though its own register span
is unchanged. The validator needs 160 bytes for its ten saved registers
in addition to the 160 peak spill bytes. The two entries in each
`pipeline.registers` row give the original and compact assignments.
Use the numbers only with a successful kernel replay.

### Stage 0 caller transfer instructions

The [assembler](../../tools/toolchain/native_stage0_pipeline.py#_windows)
generates five choices for each of registers 8 through 31. Rocq checks
all 120 words and the prefix selected by each register span in the two
client exports. The report lists the words under
`pipeline.caller_saves.transfers` and the original and compact prefix
lengths under `prefix_lengths`. These lengths describe the save at a call
from that entry. A leaf needs no caller save. Nested calls use their
own [callee span](../../tools/rocq/native_stage0_machine.v#span).

Given the entry register kinds, [selection](../../tools/rocq/native_stage0_window.v#selection)
chooses `sd` and `ld` for a scalar or `sc` and `lc` for a capability.
The [development instruction model](../../tools/rocq/packet_steps.v#execute)
transfers eight bytes and the associated tag. Each register has a
sixteen-byte reservation. For example, register 31 uses bytes 368
through 375 from the stack cursor in c2. Bytes 376 through 383 remain
untouched. The [call budget](../../tools/rocq/native_stage0_return.v#charge)
covers each reservation before callee overflow and private storage.

The [save and restore proof](../../tools/rocq/native_stage0_window.v#across_call)
executes the two blocks separately. The callee can change registers and
memory as long as it restores the stack cursor and preserves the saved
bytes and tags. A [nested save](../../tools/rocq/native_stage0_return.v#nested)
above the caller's reservation preserves them. With zero in x0 the
[cleanup sweep](../../tools/rocq/native_stage0_window.v#cleanup) follows
the loads, clearing all saved words and tags while preserving the
restored registers. Writing even one byte back unchanged to the wrong
slot before a reload can destroy its capability tag.
[Execution controls](../../tools/rocq/native_stage0_window.v#controls)

The [return proof](../../tools/rocq/native_stage0_return.v#returns) uses
the reloaded registers for success, error and trap returns in the
register interpreter. It assumes an aligned, sufficiently large stack
area, the original transfer modes and represented values. These include
unsigned 64-bit scalars and live readable data capabilities with exactly
representable bounds.

The [callee transfer proof](../../tools/rocq/native_stage0_overflow.v#call)
uses the same decoder for the overflow area after the caller saves.
The prologue clears that area. The child must return with the caller
saves intact, the stack cursor restored and its result represented in
registers or overflow storage. The [result selection](../../tools/rocq/native_stage0_overflow.v#result)
moves or loads the value into register 5, materializes an error code
or skips the move on a trap. The epilogue clears both areas, including
tags. The report lists the encodings under `pipeline.callee_transfers`.

The [argument proof](../../tools/rocq/native_stage0_arguments.v#prologue)
adds one instruction for every active callee register. It loads each
argument from the caller's saved window via c2 or the caller's own
overflow via c6. Unused positions start at zero. Reading saved values
lets two arguments trade registers or use the same input without losing
the original value. Both cursors must address aligned, separate areas.
The caller's overflow ends at or below the start of the saves.

After the cleanup, [writeback](../../tools/rocq/native_stage0_destination.v#epilogue)
copies the result from register 5 to its assigned register or overflow
slot. A trap preserves the previous destination. The
[selector table](../../tools/toolchain/native_stage0_pipeline.py#_exchange)
in `pipeline.call_registers` lists scalar and capability words in that
order. The 24 rows in `arguments` each have one zeroing instruction and
82 pairs of loads. The 82 pairs in `destinations` give the moves and stores.
Rocq compares all 4,124 words to the assembler output.

For both assignments [the bounds proof](../../tools/rocq/native_stage0_activation.v#coverage)
checks the nested reservations against the entry's aligned stack area.
The [call proof](../../tools/rocq/native_stage0_activation.v#dispatch)
places the child's overflow immediately above the saves. Child transfers
at or above this address preserve the caller's saved registers and
overflow. The child must supply its represented exit and restore both
cursors. The isolated transfer checks start at the development decoder's
entry address. The [linked call](#stage-0-direct-calls-and-returns) uses
the actual positions in a common instruction list.

`pipeline.registers.<name>.call_word_bound` bounds the transfer
instructions charged to calls along the modeled paths. For `Take` the
bound falls from 2,621 to 2,549 with the compact assignment. A trap
omits result selection and writeback. A denied operation can stop
before the epilogue. The count excludes the body, cursor setup and
call and return branches. It gives no cycle
bound. The [native target proof](../../PLAN.md#q25dh) requires the installed ABI,
code and stack placement, tag selection and execution on the admitted
machine, including any additional storage or cycle costs.

### Stage 0 direct calls and returns

`check-native-opt` publishes `pipeline.relocations` for each client. The
[assembler](../../tools/toolchain/native_stage0_pipeline.py#_relocations)
assigns addresses from `0x80010000` in export order. Each function has
32 KiB. Each static call gets a 1 KiB slot with the direct `cjal` at its
midpoint. The [fit proof](../../tools/rocq/native_stage0_relocations.v#fits)
covers the largest transfer blocks on either side of that word.

The [relocation check](../../tools/rocq/native_stage0_relocations.v#coverage)
walks the lowered statements after inlining, including both arms of a
branch and one copy of a loop body. For each call it checks the caller,
ordinal, dispatch index, callee, instruction address and target address.
The target's lowered body and result register must match the dispatch
entry. Rocq decodes each assembled word and requires a link in c1.
The packet retains two sites and the copy service retains 38. The
[controls](../../tools/rocq/native_stage0_relocations.v#controls) reject a
changed destination, a jump without a link and a missing symbol.

Given the selected blocks and child execution in one instruction list,
the [call proof](../../tools/rocq/native_stage0_dispatch.v#linked)
composes argument setup, `cjal`, the child, `cjalr`, cleanup and writeback.
The [transfer selections](../../tools/rocq/native_stage0_link_words.v#prefix)
preserve the continuation stack and c1. The child must provide its
matching return link and stack, preserve the suspended storage and
supply the represented exit and caller cursors. The proof gives one
fetched trace and the resumed PC, represented caller result, cleared
reservations and exact trace length.

The [control frame](../../tools/rocq/native_stage0_cursors.v#save)
provides two private eight-byte slots for the caller's link in c1 and
cursor in c6. [Invocation](../../tools/rocq/native_stage0_invoke.v#linked)
saves them before the direct call, adjusts c2 and sets up c6.
On return it reloads and clears both slots and restores c2.
The child can change c6. It must return with the expected c1,
c2 and continuation stack, preserve suspended storage and establish
its represented exit. The proof takes that child execution and the
placements of all selected instructions in one text as inputs.
The [nested example](../../tools/rocq/native_stage0_cursors.v#nested)
examines all six live control slots at the innermost call.

For the four calls from `WriteU32` to `LowByte`, the
[child proof](../../tools/rocq/native_stage0_low_byte.v#represents)
derives the byte result for arbitrary represented inputs.
The [caller proof](../../tools/rocq/native_stage0_low_call.v#dispatch)
includes the three child instructions, caller saves, return and cleanup
in a 95-word execution. The [address check](../../tools/rocq/native_stage0_low_call.v#installed)
uses four relocated call blocks and a shared callee.

The report's `relocations.write_u32` adds the enclosing caller to these
blocks. Its [source proof](../../tools/rocq/native_stage0_word.v#guarded)
checks the optimized body, including the four offsets and three shifts.
At depth 24 it returns after the four allowed writes. If the policy refuses
any byte, the guarded evaluator publishes no result. The replay checks
the complete optimized term and every assembled fragment, including the
entry jump, jumps between slots and return.

The [entry proof](../../tools/rocq/native_stage0_word_guard.v#correspondence)
starts at the relocated `WriteU32` with a represented 31-register caller, a matching
return link and space for the caller's overflow, saves and control slots.
The input is a 32-bit value and a writable span with at least four bytes
at the requested offset. This development placement uses a representable
span in the modeled stack below the overflow area. In c3 the caller
provides a read-only capability to a second span below the data, with
one loan byte per data byte. Both spans use the same offset.
The [projection](../../tools/rocq/native_stage0_word_guard.v#projection)
relates these bytes to the arena's indexed loans at any represented origin.
[Overlapping loans](../../tools/rocq/native_stage0_word_guard.v#conflicts)
block a write until the last covering slot retires.

The [entry instructions](../../tools/rocq/native_stage0_word_guard.v#inspect)
read those flags in order and branch on the first nonzero byte. A refusal
returns 1 in register 30, clears c7 and preserves the complete memory and
tag histories. No caller save or destination store has run. A conflict
at offsets zero through three costs 6, 8, 10 or 12 instructions respectively.
These counts reveal the first conflict. For two executions, the
[observation proof](../../tools/rocq/native_stage0_word_guard.v#disclosure)
shows that the instruction counts, ordered instruction words and ordered
PCs each coincide exactly when the first conflict agrees, including the
case where neither call conflicts. It makes no comparison of data effects
or hardware timing.

After four clear flags, the [writer body](../../tools/rocq/native_stage0_word_image.v#correspondence)
runs with the same registers for its data arguments.
Each [shift and call](../../tools/rocq/native_stage0_word_call.v#linked)
uses the selected argument and result slots. The
[store](../../tools/rocq/native_stage0_word_call.v#publish_byte) reloads the
result, advances the buffer capability by the offset and writes one byte.

The nine entry instructions and 405 body instructions reach the parent's
continuation, restore both stack cursors, clear c7 and return zero.
The four bytes agree with the little-endian source result and each affected granule loses
its tag. Below the overflow area, all other bytes and all untouched granule
tags survive. The [controls](../../tools/rocq/native_stage0_word_image.v#controls)
exercise a short extent, missing write permission, changed shift and
displacement, a refused source write and a wrong jump. The
[loan controls](../../tools/rocq/native_stage0_word_guard.v#controls)
also check short, missing and malformed shadow bytes. The proof assumes
an authentic loan table and stable backing throughout the call. Installed
authority, protection against direct entry past the checks and enforcement
in the other client bodies remain separate obligations.

`relocations.writer_cost` reports 405 distinct instruction positions, including
the shared four-word leaf and the three-word refusal stub. The
[cost proof](../../tools/rocq/native_stage0_word_guard.v#cost)
accounts for 324 transfer instructions and 44 control instructions on
success. The guard, caller and four leaf bodies add 46 instructions.
The [placement proof](../../tools/rocq/native_stage0_word_route.v#placement)
fits the modeled frames into the reported 576 private bytes at a 16-byte
aligned address. The caller has 112 bytes for register overflow, 48 for
locals and 384 for saves. The link and cursor take 16 more, followed by
16 for the child. Each successive call uses the same space. The caller's
loan table is separate from that reservation.

The packet report also includes a separate
[two-level example](../../tools/rocq/native_stage0_dispatch.v#control)
in `relocations.nested_text`. The 27 retired instructions exchange a
capability and an integer, spill and reload the link and c6, move both
cursors and recover the capability from the nested frame. The final
state has the original cursors, an empty continuation stack and five
cleared words and tags. The example needs 16 private bytes for the link
and c6 above the caller saves and one higher eight-byte spill. It checks
a short execution budget, lost link, wrong reload, wrong cursor and
scalar reload of a capability. These code and stack placements are
development cases. The client directories supply branch words and
symbol addresses. Executing complete client bodies and establishing
installed code authority belong to [native selection](../../PLAN.md#q25dh).

### Stage 0 nested execution and costs

The [path interpreter](../../tools/rocq/native_stage0_path.v#profile)
records the statement visits, local frames and calls reached during
one guarded execution. Its [visit count](../../tools/rocq/native_stage0_path.v#work)
and [transfer count](../../tools/rocq/native_stage0_path.v#transfers)
agree with the separate meters. The [nested controls](../../tools/rocq/native_stage0_route.v#controls)
exercise a successful read, a trap and a denial inside two calls. The
counts are 314, 310 and 155 transfer words respectively. Two consecutive
successful runs need 628 words and reuse the same 1,728 private bytes.

Given aligned storage in the development stack area, the
[placement proof](../../tools/rocq/native_stage0_path.v#layout)
locates each child's overflow, protects suspended words and tags from
higher transfers and places nested frames above the live reservations.
The [comparison](../../tools/rocq/native_stage0_route.v#coverage) uses
the same annotated export, entry, execution depth and policy for the original
and optimized code, each with both register assignments. It checks the
result and access trace against each register machine and rejects any
increase in the register span, private storage, visit or transfer bounds
along either change. [Symbolic costs](../../tools/rocq/native_stage0_route.v#allowance)
allow independent weights for visits, transfer words and a single terminal
trap or denial.

The `linked_calls` table in each function's register report adds the
[control-frame bounds](../../tools/rocq/native_stage0_envelope.v#coverage).
The arrays list the original and compact register assignments in that
order. A call reserves 16 more bytes, so the additional storage depends
on peak simultaneous depth. Each completed call adds 11 instructions to
the transfer count, including its branches. A denied call executes five
and skips six. The [cost equation](../../tools/rocq/native_stage0_envelope.v#cost)
accounts for these omissions separately from the transfer cleanup.
The bounds exclude child body instructions outside these transfers,
hardware cycles and physical trap handling.

On each route the [exit proof](../../tools/rocq/native_stage0_unwind.v#propagation)
shows that every interrupted call shares the final trap or denial.
[Repricing](../../tools/rocq/native_stage0_unwind.v#refund) just the
calls reached on this path gives the exact saving. A trap omits the two
result instructions for each interrupted call. A refusal also omits
their reloads and cleanup. The [weighted bound](../../tools/rocq/native_stage0_route.v#discount)
deducts these omissions and still charges earlier completed calls in full.
For example, [a denial after one successful nested call](../../tools/rocq/native_stage0_route.v#denied_after_return)
costs 469 of 628 transfer words. The first read is permitted, and the
second is refused. The two interrupted calls omit four result instructions
and 155 words of reloads and cleanup.

`pipeline.registers.<name>.before_optimization` gives the original
`peak_private_bytes` and `call_word_bound` pairs. As in the optimized
rows, the first value uses original register positions and the second
uses compact positions. Optimizing `InitGeneration` cuts the private
bound from 448 to 32 bytes and removes all 81 transfer words. The transfer
bound for `Submit` falls from 20,005 to 14,497 with either assignment.

For optimized code, `pipeline.registers.<name>.call_count_bound` counts
calls along a path, including the calls inside each loop iteration and
nested callee. The [branch proof](../../tools/rocq/native_stage0_branches.v#cost)
adds two words per call to the transfer bound. A stopped call and every
suspended ancestor omit one return each. A modeled trap still returns
through the caller cleanup. The scan allows 128 calls, `Submit` allows
159 and `Take` allows 30. Including the branches gives `Submit` a bound of
14,815 words. Body instructions, cursor changes, spills of the link
and c6, and target timing remain separate charges.

### Optimization stages and evidence

Native compilation uses intermediate representations suited to each optimization
stage and can emit target code directly. Keep structured control flow and proved
type, alias, effect and contract facts available for specialization, inlining and
justified check elimination.
Selected loop, layout and vector transformations need concrete memory and target
information; instruction selection, allocation, scheduling and local rewrites
use the appropriate target representations. The scoped compiler package selects
and qualifies its IRs and pass families.

Runtime erasure may remove proof values while retaining checked compiler facts.
Each later transformation must transport or re-establish the premises it uses
in its current IR; an earlier source annotation alone supplies no such premise.
An interim C/Clight backend may consume already optimized output, with checked
representation transport and backend evidence through to the final artifact.
Bypassing C alone establishes no optimization benefit.

Each IR has a reviewed interpretation and retains or discharges later passes'
ownership, CHERI authority, layout, initialization, effect, protocol, leakage and
resource premises. Compiler/hardware proofs resolve the generation's canonical
machine, Sail or its qualified successor; native compilation adds no private ISA.

Compose reusable correctness theorems for elaboration, erasure, representation,
optimization, instruction selection, allocation, calling conventions, assembly,
linking and image construction, carrying source evidence to exact bytes without
reproving each transform from its output. Functional refinement, termination/progress,
authority, robust isolation, relational leakage and resource bounds remain distinct
where claimed; functional optimization correctness supplies neither CT nor cost.

Independently kernel-check evidence, audit dependencies/assumptions and bind source
and final image. Pass-theorem reuse needs the checked revision, premises and actual
application. Use R-05-023a decompilation and final validation or an admitted composition of
checked substitute evidence.

The [Plinth/Plutus comparison](../assurance/verification-strategy.md#compilation-and-executable-models)
motivates separating each pass, its relation and its proof.
[Staged closure elimination](https://doi.org/10.1145/3674648) provides
a model for translating higher-order abstractions to first-order code
without closures. [Exo 2](https://doi.org/10.1145/3669940.3707218)
illustrates user-directed scheduling of loops, SIMD operations and
layouts. Each selected step must preserve CHERI authority, leakage and
resource guarantees in the qualified kernel.

The proposed native pipeline shares proofs across `Q25df`–`Q25di`
through four mechanisms.

1. **Local rewrite proofs.** Define operational semantics with each IR
   dialect. Use a verified reflective e-graph in Rocq for representation,
   erasure, algebraic and peephole rewrites. Prove each rewrite sound
   locally. See [Verified E-Graphs in Pyrosome](https://chlipala.net),
   [Slotted E-Graphs](https://doi.org/10.1145/3729326) and
   [Versioned E-Graphs](https://doi.org/10.1145/3808249).
2. **Translation validation.** Treat common subexpression elimination,
   loop-invariant code motion, loop rotation and scheduling as untrusted.
   Check each output by symbolic execution of blocks. Use a clean-room
   Apache-2.0 implementation inspired by Chamois-CompCert's BTL design.
   Use pass provenance to partition checks by region and time.
3. **Register allocation and selection.** For linear-time allocation,
   pair an untrusted allocator with a proved symbolic checker in the style
   of `regalloc2`.
   Verify capability tags, bounds, spills, reloads and parallel moves.
   Express CHERI-RISC-V selection in a declarative language like VeriISLE.
   Check rule-chain certificates against pinned Sail in Rocq.
4. **Functional and leakage proofs.** Use [omnisemantics](https://arxiv.org/abs/2504.15550)
   to prove functional refinement and constant-time leakage preservation
   together across nondeterministic passes. Separate secret and public
   stack locations in TAL as in Octal.

A composed record identifies each pass, its inputs and outputs, and the checked
theorem application that justifies it. Each pass interface preserves the facts
later passes consume. Acceptance requires semantic preservation for every step
and every claimed property.

Search and scheduling tools can suggest transformations. A proved checker
or reconstructed proof must establish all premises and required properties.
Missing certificates or failed checks block the optimized artifact.
Any fallback must independently satisfy the same contract.

### Bootstrap and qualification

Verified self-hosting connects executable compiler bytes to the proved definition.
Record the seed compiler, interpreter or proof-grounded evaluation route, exact
sources/tools, target/ABI, bootstrap stages, assumptions and final compiler image.
The compiler must compile its declared HoldFast closure into a successor with checked
compiler correspondence; reproducible stages are an additional check. Resident
compiler/helpers meet storage, runtime and admission rules. Declare initial
checker/bootstrap trust boundaries; self-compilation alone proves no soundness.

For each resident proof rule, state typing and conversion independently of
the algorithm. Prove that acceptance implies derivability in the declared
context and that every supported derivation is accepted given sufficient
resources. Prove a semantic interpretation and consistency for the admitted
rules and assumptions. Include universes, positivity, recursive guards and
elimination. Report unsupported input and exhausted budgets separately from
refutations. Require each optimization, including cached answers and lazy
unfolding, to preserve both directions.

Establish inversion of dependent products and preservation of typing through
weak-head reduction without assuming the normalizer correct. For accelerated
operations, prove recognition of the exact declaration and its dependencies,
then prove that reifying the computed result preserves conversion. A cache hit
must establish the same judgment in the current context, with its transparency
and resource limits. Prove that completing independent checks in any order
preserves the exact ordered result, including failures. A pending, missing
or substituted result cannot authorize publication.
[Checker rules and tests](proof-automation-kernel-diversity.md#conversion-and-parallel-checking)

Prove the file decoder and canonical encoder agree. Connect the decoded
statement, proof and ordered dependency closure to the reviewed source and
to the exact checker executable. Reject replacement by a different statement
even when both reduce to the same value. Record separately the assumptions
of the object proof, checker theorems, model, extraction and host runtime.
The [verified fragment](proof-automation-kernel-diversity.md#what-the-verified-checker-proves)
illustrates these obligations for a subset. An additional checker must
independently enforce the applicable guards before its verdict can count
towards acceptance.

For each faster checker build, bind the reviewed guarantee to the exact
installed bytes, startup, arguments, input reads through end of file and
termination status. State the loader, runtime, memory and input-delivery
assumptions. Compare the same frozen valid and invalid inputs, including
resource limits. Reject a speedup that drops coverage or changes a decision.
Measure work only after replaying the proof for the changed implementation.
The [map comparison](../tooling/map-replay.md#measuring-checker-work) exercises
this process for reduction rules and a bounded checker model.

Record any Menhir dependency used by the seed. Qualify the successor's resident
rebuild of the declared compiler closure with Menhir unavailable, including any
parser generation the rebuild requires. Before retiring Menhir from development,
establish the successor grammar as the syntax owner, preserve accepted syntax and
source meaning, and qualify required [syntax campaigns](../tooling/parser.md#generated-syntax-campaigns)
and [editor assets](../tooling/tooling-protocols.md#syntax-grammars-and-highlighting)
against the successor grammar and shared corpus. Historical seed replay and
optional parser comparisons may use pinned Menhir outside the required rebuild.

Replay retained proofs with search off wherever they cover the declared
bootstrap closure. If resident rebuilding needs additional proof automation,
compare a bounded certificate checker or targeted arithmetic procedure written
in HoldFast with replay of retained proofs and host-side proof discovery.
Qualify any selected resident helper against its semantics and exact executable
under the same closure rules. Any SMT solver used by the fully self-hosted
toolchain must itself be implemented in HoldFast. The solver searches for a
proof and the kernel checks evidence for the original source obligation.
External solvers can serve as references during development.
[Certificate-producing SMT](../assurance/verification-strategy.md#certificate-producing-smt)

Start by qualifying an unoptimized direct CHERI-RISC-V backend for stages
0 and 1. Use the proved allocation checker and declarative instruction
selection rules. Then add optimizations through translation validation.
This order allows commercial rebuilding and CompCert retirement to proceed
independently of the full optimization suite.

For stage 1, self-host the [minimal CIC checker](proof-automation-kernel-diversity.md#independent-minimal-cic-second-checker)
and a clean-room Apache-2.0 checker for reflective arithmetic, e-graph and
Alethe certificates. General tactic support is outside this bootstrap.

Evaluate optimizations separately on representative systems and compute
clients, including held-out cases. Match semantics, security, target and
resources across qualified routes. Measure final code size, stack,
allocation, traffic, target cost, compilation, proof and maintenance.
Plan and budget the optimizer and its proofs before implementation. Report
comparisons only for the workloads and admissible optimizations tested.

Qualify commercial use, distribution and resident rebuilding for the complete
source/proof/helper/runtime closure. Independent infrastructure may use project
terms; adapted passes retain their terms. CompCert/LLVM independence and removal
of non-commercial dependencies require closure audit and consumer retirement under
the [compiler replacement duties](../assurance/compiler-route-contract.md#conditional-amendment-and-reviewer-requirements).

#### Compiler latency and storage trials

Measure dense numeric IDs and structure-of-arrays storage for compiler tables on
the same held-out package closures as the existing representation. Include
conversion and retention costs. Prove index bounds, allocation limits and
preservation of checked references. Bind transient IDs to their snapshot and
preserve the stable external identities consumed by proofs, diagnostics and
incremental rebuilds.

For variable-length tables, compare allocating per item with counting
outputs, computing exclusive prefix sums and filling disjoint slices.
Check counts, byte offsets, overflow and arena capacity before writing.
Reconcile every slice with the corresponding serial output. Include empty
slices, uneven final blocks and an exhausted arena in the comparison.
The [gpucc front end](https://github.com/kklemon/gpucc/blob/master/docs/architecture.md)
motivates the trial. Any chunked tokenizer must preserve the
[surface grammar](../language/surface-grammar.md#entry-points), including
split UTF-8 sequences, nested comments, raw quote runs and template holes.
Compare every split with serial token spans and the first refusal location.
The [surface parser](../tooling/parser.md#parentheses-in-surface-expressions)
indexes nested parentheses while looking ahead. The separate
[runtime UTF-8 scan](../language/first-release.md#ordered-utf-8-validation)
composes byte transitions. It only decides encoding validity. Tokenization
also needs the lexical context and the position of the first error.

Compare a two-wave pipeline with serial checking. The first wave indexes
headers and establishes declarations, explicit recursion groups and dependency
order. The second checks independent bodies against that fixed environment,
joining outputs and diagnostics in deterministic source order. Verify the
checked output and refusal equivalence across worker counts and a clean rebuild.
Exercise a body-only edit, a changed contract, an instance selection change and
a stale proof. Include implementation and evidence edges where a consumer uses
more than the published signature.

Measure cold startup, repeated queries on one snapshot and the first query
after each edit separately. Include retained bytes, peak temporary storage
and median and 95th-percentile latency. Compare a static partition with a
bounded ready queue on closures with skewed body sizes. Allow workers to
take unstarted independent jobs. Preserve the serial resource charges,
first failure and output order even when a later job finishes first.
The [editor](../tooling/tooling-protocols.md#locked-edit-alternatives)
branches from checked providers within one request. The
[MiniCIC checker](../tooling/map-replay.md#measuring-checker-work)
shares checked declarations across independent bodies in one task.
[Rocq support builds](../../tools/README.md#test-and-digest-caching)
schedule whole compilation units.

Run the [support trial](../../tools/tests/test_holdfast_rocq_schedule_trial.py#_compare)
in Linux or WSL with
`python3 tools/run.py test --only holdfast_rocq_schedule --slow --require-toolchain`.
It compares eight handler and pool proof units in serial order, in two
fixed partitions taking alternate jobs, and with two workers taking ready
jobs. Each policy starts with its own empty support cache. Compiler start
and finish times check the worker bound and the independent list of
prerequisites. The report includes the cold build, peak concurrent
compilations, retained object bytes, median and 95th percentile of 20 warm
builds, and the first rebuild after an equivalent change to a helper cost.
Timings include the dependency scan and output copies. They exclude the
kernel audit, which runs once per distinct successful closure. The other
runs must match every object digest and the requested source order.

The [support builder](../../tools/toolchain/rocq_cache.py#materialize_units)
withholds output until the whole build succeeds. Independent successful
jobs can still populate the cache. A warm build with every receipt intact
copies directly without starting workers. An exported theorem rename
forces the importing proof to fail. Two unrelated broken proofs exercise
serial failure order. The [publication controls](../../tools/tests/test_holdfast_rocq_schedule.py#_publication)
also exercise an early consumer, omitted or duplicate completions, a
missing object and a changed external prerequisite. Clean-room replay
uses only the serial path in the supplied order. These checks cover the
development proof build. They give no latency estimate for a native
HoldFast compiler.

Measure direct development emission and overlap of proof replay with code
generation separately from admitted artifact latency. Publication and admission
await the proof and resource checks for the exact selected output. Cancel or
discard speculative output when dependencies change or replay fails. Record
parse, index, body checking, replay, emission and join time along with peak
memory and the set of obligations rechecked. [Cinch incremental compilation](https://cinch.systems/reference/18-artifacts-and-incremental/)

## Machine model

The selected machine subset would replace Sail as the maintained architecture
source and supply its required consumers. Selection requires a consumer and a
feasibility decision. The independently reviewed architecture elaborates into
the accepted kernel theory and supplies the semantics used to judge compiler
and hardware output.

Its scope covers the frozen profile's architectural state and all operations
reachable in a shipped composition: finite-width integer and floating-point
behavior, instruction encoding/decoding, register and memory effects, traps,
misalignment and invalid instructions, CHERI metadata and authority, atomics and
memory ordering, device interactions, interrupts, reset and boot behavior. Its
trace interface also carries the applicable timing, cost and leakage observations.
Unsupported operations and configurations require explicit refusal or a separately
reviewed scope decision; silently omitting a difficult operation is no replacement.

Supply one admitted machine closure, parameterized by actual platform variation,
with explicit configuration, core class and hart identities. Every consumer resolves
that closure and declared instances, without private transcriptions. Resolve the
[canonical term's open configuration question](https://github.com/symbiogenesis/FreeHold/blob/main/docs/assurance/canonical-machine-term.md#2-generation-identity)
before admission. A one-hart term covers only that configuration.

Prove agreement across the entire selected scope against the pinned Sail
definitions. Give explicit state and observation maps and preserve behavior in
both directions, including failures, nondeterminism, termination and required
progress. A stuttering simulation must preserve progress, timing and leakage
observations where claimed. Review architecture changes independently of the
semantics-preserving migration.

Separately transport relational security, preserving public/secret entries,
admissible contexts, independent executions and permitted observations. Coupling
choices to hide leakage is invalid. Cost bounds and hardware refinement also need
checked transport at their claimed scope. Immediate stopping fails required progress.

Reference-emulator compilation needs correspondence evidence and a recorded
host-runtime boundary. Differential/litmus/mutation samples establish no model
equivalence. Resolve unavailable Sail definitions/external operations or explicitly
review them as premises; neither side may hide missing semantics.

To reduce manual transcription and per-instruction proof effort in `Q25dl`,
mechanical generators emit both the HoldFast machine closure and skeleton
per-instruction bisimulation lemmas directly from the pinned Sail AST. Those
skeletons are then discharged using BSD-2-Clause `Katamaran` symbolic execution,
the `Q25fp` agentic replay loop, and `Q25fe` reflective certificates under the
same full-scope agreement and explicit-refusal gates.

## Hardware

A separately selected hardware subset may author state, registers, concurrent
rules and cycles/schedules.
Its semantics/compiler need checked connections to the admitted hardware interpretation
and exact synthesis input. Initial Kami/Kôika elaboration or RTL generation is
permitted; generation alone meets neither connection. The
[RTL boundary](https://github.com/symbiogenesis/FreeHold/blob/main/docs/assurance/rtl-correspondence-boundary.md) distinguishes source
circuit theorems from synthesized artifacts.

Because `mit-plv/koika` is LGPL-2.1, HoldFast vendors no Kôika source; its
rule-based hardware semantics are authored clean-room under Apache-2.0, drawing
modular LTS refinement patterns from MIT-licensed `mit-plv/kami`. Cycle-to-ISA
refinement pairs `CHERIoT-Ibex`-style unbounded observational equivalence and
liveness ([arXiv:2502.04738](https://arxiv.org/abs/2502.04738)) with
certificate-producing SMT discharge and `Q25fp` agentic replay.

Simulator/RTL may share hardware definitions, and architecture/hardware may share
pure helpers. Processor refinement still connects cycles to architecture through
explicit state maps, commits, progress and applicable timing/leakage. Shared
generation supplies neither that theorem nor independent executor checks. Imported
cores retain their qualification path until replacement covers the actual artifact.

Physical implementation, fabrication and device measurement remain separate, with
claims bounded by their artifacts' evidence/theorem tier. Structural-absence and
netlist audits keep independent artifact checks; circuit theorems imply no physical absence.

<a id="migration-and-retirement"></a>

## Replacement admission

A replacement route qualifies under these criteria.

1. Establish the software/proof route over the existing machine term. Qualify
   representative systems and mathematical clients, including a held-out client,
   before claiming the general authoring endpoint. Keep required current routes
   available until each consumer has an accepted replacement.
2. Construct and kernel-check the candidate machine definition and its full-scope
   agreement evidence under a reviewed comparison scope. The
   pinned Sail term is authoritative until the replacement is admitted.
3. Rebind and recheck every affected consumer: compiler/primitive meanings, binary
   refinement and admission, TAL soundness, the machine logic and its relational
   and cost theories, emulator/oracle and generated tooling, and hardware evidence
   and refinement. Generate the consumer inventory from actual dependencies,
   check completeness and record each consumer's revision and verdict.
4. Promote the replacement and retire Sail only when all required destination
   artifacts are admitted, all consumers use the replacement closure, and no
   accepted claim still depends on an unqualified route. Rebuild and revalidate
   affected images and evidence for the promoted semantics and update provenance, admission gates and the trust-base
   inventory.

Replacement admission covers anchor identity and provenance under R-05-019
through R-05-019c, R-05-020's conditions and all affected compiler, primitive,
binary-validation and hardware obligations, including R-05-023 through
R-05-023b, R-05-026, R-13-017 and R-15-090 through R-15-092. The
[FreeHold admission process](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-18-034)
governs the change to the accepted route.

## Qualification cases

Use independently reviewed expected behavior and inhabited premises. These
well-formed changes must fail at their intended obligations:

| Candidate change | Evidence that must fail |
| --- | --- |
| An elaborator resolves a source operation or contract to the wrong definition | Authored-source correspondence, even if the resulting kernel term checks |
| Erasure removes a runtime discriminant or lowering changes failure cleanup | Phase, operational or all-exits refinement |
| A spill loses a capability tag, or bounds/provenance/permissions change | Concrete representation, machine execution or binary admission relation |
| A widened or vectorized load crosses the readable or initialized extent while preserving returned values on nontrapping inputs | Concrete access, initialization and trap preservation, including admitted inputs on which the widened access newly faults |
| An optimizer preserves outputs but changes a required leakage observation or resource bound | The composed security or resource obligation for that transformation |
| An optimization certificate names another pass revision, source or output image | Transformation-premise checking and source/final-image binding |
| A self-compiled binary reproduces stage output but lacks a connection to the proved compiler definition | Verified-bootstrap acceptance; reproducibility alone earns no compiler-correctness claim |
| A decoder changes an exceptional result, admits an excluded encoding or drops a device event | Full-scope model agreement and the affected consumer theorem |
| A comparison omits one core configuration or changes allowed concurrent traces | Configuration coverage or behavioral agreement |
| Functional values agree but a secret changes branches, addresses or permitted latency | Relational leakage or cost/timing agreement |
| A processor or generated RTL retains correct outputs while violating its commit/progress relation | Hardware refinement or synthesis-input correspondence |
| A model change leaves an old binary or hardware certificate marked current | Dependency invalidation and exact-revision evidence binding |

Separate malformed, noncompiling and unsupported variants from semantic rejections.
A required survivor blocks replacement. Independent contracts, distinguishing
inputs and alternative paths address shared-definition errors; generated-artifact
agreement alone is insufficient.
