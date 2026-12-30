<!-- seo-title: HoldFast compiler backends and CHERI-CompCert -->
<!-- description: See what evidence HoldFast requires to compare CHERI-CompCert with a direct compiler backend, from source proofs to timings on the same target. -->

# Compiler route comparison

The first systems release lowers through CHERI-C/Clight and CHERI-CompCert.
FreeHold selected a direct HoldFast backend for later resident distribution.
Comparing the two routes requires proofs over the same canonical machine,
including adversarial linked contexts, and admission of each exact image.
[Release boundary](../language/first-release.md#release-boundary) ·
[Resident backend decision and remaining work](../../PLAN.md#q25dd) ·
[Comparison prerequisites](#re-entry-packages)

## Fixed consumers and common source boundary

The bounded-copy comparison uses two clients. The parser client (P) fills a
fixed destination and checks the ring descriptor copied into it. The held-out
service client (S) copies from a disjoint source into private staging storage.
The release packet validator has its own [deployed claims](#evidence-for-each-deployed-claim).
Freeze the emission rules before adapting S.
For each client, both compiler routes must preserve initialization, results,
reads, callbacks, failures and ownership restoration.
[Clients](workflow-contract.md#clients-and-baseline-evidence) ·
[Independence](workflow-contract.md#freeze-and-independence)

A common content-addressed source package, interpretation and representation fix
operation order, runtime indices, erased evidence, branch resources, loop bounds,
allocation restrictions, closed effects, layout and ABI. Source owners prove parsing,
resolution, desugaring, interpretation and erasure. Each route proves its IR and
helpers preserve machine inputs, outputs, I/O, authority, refusals, faults and
applicable leakage and cost observations. [Source package](verification-strategy.md#mechanically-produced-evidence)

Keep an independent manual baseline at the same endpoint. Regenerate unoptimized and optimized builds from authoritative source with matched edits,
inputs, caller grants, primitive contracts, placement, link context, transforms and evidence. Wider grants or weaker failure behavior invalidate
comparison.

## Baseline identity and evidence

Bind each producer's revision, dependency closure, build recipe, theorem subjects/assumptions, and binary digest at entry. Check concrete CHERI/Sail coverage using the [FreeHold foundation map](https://github.com/symbiogenesis/FreeHold/blob/main/docs/hardware/cheri-foundation-map.md) and [the compiler plan](https://github.com/symbiogenesis/FreeHold/blob/main/PLAN.md#m1-toolchain-spine-incl-the-cheri-compcert-prerequisite). [Workflow baselines](workflow-contract.md#clients-and-baseline-evidence)

## Equivalent artifact endpoint

Bind the authored closure, elaboration and interpretation evidence,
representation, IR, transforms, primitive and ABI contracts, final image and
digest, TAL certificate and tier CIC proofs. Validate assembly, relaxation,
linking, layout and image construction. R-05-019b requires the Sail-generated
Rocq definitions used for hardware refinement. A transcription needs an
accepted agreement theorem.

Prove correspondence for all model- and context-permitted executions under declared assumptions, including failure, divergence and termination,
authority, initialization and observations. Postconditions alone establish no progress. R-05-024 quantifies over adversarial linked contexts beyond
emitted-program induction or hostile-caller samples.

R-05-023a requires CIC-checked decompilation into R-13-017's Iris-over-Sail logic for unary safety, universal capability contracts, relational
constant time and syntax-directed cost. R-05-026 adds TAL soundness and tier duties on the binary. Bounded emission still needs this logic. SMT,
oracle and differential checks on the host can falsify claims.

Validate, run and promote each exact final image. Routes may differ in bytes
under common contracts, assumptions and observations. Changed bytes, relocations,
certificates, source bindings or configuration require fresh affected evidence.

The development harness and program share a label namespace. The assembler
rejects duplicate labels, undefined constants, and cycles in constant
definitions. A constant reference uses the latest preceding assignment or
the first definition for a forward reference. Differential runs check that
`main` names an aligned executable word before image emission. They require
consecutive retirements from harness entry, with every PC in the executable
segment, including startup and the trap handler. The harness checks all
executable segments of handwritten ELF images against the scalar instruction
family. [First-slice harness](../language/first-release.md#first-slice-qualification)

The development receipt retains a handwritten control image with a vector
instruction in an untaken branch, along with its simulator log. Binding
regenerates the one-word mutation, checks that the profile refusal reports the
instruction address and encoding, and compares the passing simulator commit
records from both images. The release image requires its own control.
[Exact-artifact admission](../../PLAN.md#q25aq)

### Evidence for each deployed claim

Bind each claim's law, exact image and entry point, target/ABI, callers and observations to its
[evidence](workflow-contract.md#review-and-evidence-endpoints). Record the TCB, kernel, machine/hardware/runtime/FFI premises, checked transforms,
untrusted tools and premise-to-claim paths for [changed assumptions](workflow-contract.md#reviewing-a-public-contract-change).

The local `freehold-handoff` readiness manifest hashes the checkout bytes for
every tracked file named by the recorded HoldFast revision. This includes
parser and proof-tool support, locked dependencies and replay inputs. Creation
and offline verification require those bytes to match the Git blobs at that
revision. The [packet receipt](../../tools/README.md#shared-cheri-assembler)
also names each external assembler file. The handoff and Clight replays
check those files against the full inventory in the committed CheriAsm pin.
Only tracked paths contribute to the HoldFast source closure and its digest.
Offline verification also checks the file set and digests, declared
producer statuses and any recorded target tool identities. Each present
producer and optional sibling module must occur with the same digest in the
committed source closure. A staged-only or untracked producer refuses even when
its module digest agrees with the local file. Run `--live` at manifest creation
to exercise local producers and recheck the source closure and producer census.
Q25as records the modeled packet exits, loan and phase refusals, and the
proof-erasure check. The core replay checks shared packet authority and
destination reuse on refusal or after closing the returned view on success.
Its restoration law requires the last outstanding loan to close.
On success the modeled result identifies the destination and the shared loan.
Reading that result yields the initialized destination value and records a
read of its parent. Immediately after close, the same read refuses even if a
different shared loan on that parent remains active. The model scopes this
check to the current loan state. Deployed bounds and permissions require the
concrete machine interpretation.
The [packet caller law](../../tools/rocq/packet_caller.v) projects each
in-bounds payload byte to a synchronous-core slot. It checks immediate reuse
on refusal, write refusal while the success view is live, and owner reuse
after close. A zero-length view has no in-bounds payload byte.
The [byte-store proof](../../tools/rocq/packet_resources.v) executes the
modeled writes in one arena. It assumes represented, initialized spans,
read-over-write, preservation of other addresses and stable write access.
An overlap refusal leaves the arena untouched. A later caller write can
change an aliased packet byte. After successful framing every packet byte
is disjoint from a permitted destination write.
The packet core replay also proves that its original and proof-instrumented
returned-view commands agree for every initial signature, store and duty state,
including their result, exit and ordered effects.
Q25at records the supported frontend verdict and the
authored validator's bounded source-core projection. It records the two framing
extent comparisons and the disjointness call, then the byte-derived header,
length and checksum decisions, destination scrub and successful copy. The
framing proof uses the abstract represented spans and relates successful framing
to disjoint backing bytes. The byte proofs check the scrub on protocol refusal
and the copied header and payload, zero padding and untouched suffix on success.
The handoff checks the SHA-256 digest of each of the fourteen Rocq sources used
in the composed packet proof. Twelve come from the committed tree. The generated
validator must match the package's elaborated Gallina, and the generated binding
must match the reconstructed binding. Attaching the compiler-backed receipt
also checks the validator digest against the retained first-slice qualification.
The binding also records the four executable syntax projection digests, checked
before and after erasing pure inline proofs. For the neighbor with six added
proof statements, Rocq checks equality of all four elaborated functions and
their three mutable-argument post-states. In the generated binding, a bounded
Rocq parser reads the bytes of the four validator guard headers and checks
their predicates against the projected syntax. It also parses the four
packet byte bindings and the widening of the length byte to `usize`. It
checks the local names, the indices used by the execution proof, and the
widening operand from the complete statement and initializer spans. It parses
the scrub, header writes and five exact return statements against their
projected operations. Return syntax replay checks the ordered error
constructors and the copied count and shared read-only destination view.
It parses both checksum and copy helper bodies and their invocation statements
against the projected operations, including borrow modes and call order.
A bounded body check covers the complete validator body using the 21 ordered
source fragments and the intervening whitespace and braces.
The declaration parser checks the ordered error cases, region-bound read-only
result field and the three callable signatures through their declared effects.
For each callable, the handoff checks the source bytes between the end of
the signature and the start of the body. The proof decodes the 15 entry
requirements across the three callables and recognizes the ten validator
guarantees in order. A second theorem uses the validator's entry requirements
and the framing and length checks to establish the two helpers' requirements.
The [file proof](../../tools/rocq/packet_package_syntax.v) reconstructs every
declaration and gap from the same source. The [outcome proof](../../tools/rocq/packet_outcome_syntax.v)
compares the parsed specification and the projected result on all five exits.
The binding replays the equality on the elaborated types and exhibits a
counterexample when only the specification's payload limit changes.
The [bounded resolver](../../tools/rocq/packet_package_syntax.v) checks
operand types, modes and origins against the three function bodies. Its
erased steps produce the elaborated result and destination. The
[contract interpretation](../../tools/rocq/packet_contract.v) checks the
ten guarantees on the steps resolved from the theorem-free file. The
[auxiliary declarations](../../tools/rocq/packet_auxiliary.v) and
[theorem witnesses](../../tools/rocq/packet_laws.v) use the same source rows.
Removing all theorem declarations preserves the computational exports and
the remaining contract propositions under the
[module erasure check](../language/first-release.md#qualification-and-receipt-binding).
The handoff independently reconstructs the erased source from declaration
intervals and checks the lowered C digest and arithmetic theorem inventory.
The handoff reconstructs the body and statement spans, bytes, theorem inventories
and comparison units and checks the recorded replay status. Q25ap records the
[abstract entry bridge](../../tools/rocq/packet_entry_bridge.v) proof units,
explicit premises, theorem inventory and replay verdict. Verification matches
all three proof source digests to the committed closure and reconstructs the
bridge's coverage without fresh kernel execution. The store-history theorem
derives metadata initialization and span representation from successful
little-endian decoding of the last stores to both descriptors. The machine
interpretation still owes that history and the live capability premises.
The live entry audit records
the compiler, Sail simulator and model profile it actually used. Handoff
creation checks these identities against the selected tools and any attached
packet receipt. Offline verification checks the identities and execution modes.
The producer entries identify whether Rocq ran. Whole-frontend correspondence
through parsing and erasure remains due.
Q25bb records the committed source and ring-law identities, regenerated
elaboration and live-ID binding, both theorem inventories and empty assumption
inventories. Verification reconstructs those subjects and checks their
recorded replay mode without new kernel execution. The development compiler
replay checks the same compiler digest before and after its caller and
footprint compilations. The installed baseline, qualified target envelopes
and independent admission remain separate requirements.
Q25ba's live producer entry records its inventory of prerequisites and pending
claims. The first-slice inventory and the handoff require Q39-ii and Q43-ii
hosted verdicts, and identify M7.1's installed packet path and admission as
pending even when local compiler and reuse evidence is available. Attach a
separate compiler-backed first-slice replay with `--packet-receipt` to bind
the exact receipt and the CompCert, Sail and profile identities it used. Manifest verification repeats the first-slice binding check
against the local checkout, retained outputs and tools. Its packet replay
summary binds the retained source proof audit, including the theorem lists and
statement digests. When the live Q25at audit is present, handoff creation and
verification match its source, syntax, Gallina and C digests with the checked
first-slice lowering provenance, including during portable bundle verification.
Verification also checks the live Q25ba inventory's missing
deployed claims and stated carrier-law count against the checkout. For the optional
protected entry attachment, the binding check reconstructs the entry component
from the checked packet lowering and requires its SHA-256 to match the report
and retained C bytes. It checks the ordered preprocessing and assembly
commands against the selected compiler and their retained process logs.
The attachment also binds the three retained assembly, ELF
and trace subjects to the same validator revision and tool identities. FreeHold
can replay the traces independently using the bound report digest and producer
revision. The manifest reports the packet's deployed claims as pending.
[FreeHold pilot replay](../../tools/README.md#freehold-packet-pilot-replay)

The protected-entry development report lists the ELF digest, linked entry and
return path, and observed outcome for each bounded case. It states the machine,
fixture caller, and development-linkage premises. Handoff verification
reconstructs the case assembly, reassembles each exact ELF, checks the guard
encodings and recovers the observations from the retained Sail transcripts.
Exact-image admission still requires the deployed-claim proofs and checks
above.

For each deployed claim, reconstruct its expected theorem from the reviewed
contract, binding the exact image, entry, inputs, outputs and premises.
Keep that statement independent of the proof producer. Check the theorem
at that type and audit its dependencies. A missing theorem, a weaker claim
under the same name or a valid proof for another image must fail. The
[protected packet histories](../../tools/README.md#protected-packet-histories)
exercise this check on symbolic inputs and individual development traces.
Their [instruction evaluator](../../tools/README.md#linked-packet-execution)
derives the effects of the executed words and checks the returned memory
on the nine entered cases. Its separate consumer uses retained argument
capabilities. Its [owner proof](../../tools/rocq/packet_owner.v#release)
checks the protected write path, including the live-loan refusal and
restoration after register cleanup. The
[shared-reader dispatcher](../../tools/rocq/packet_dispatch.v#refinement)
checks loan commands and isolated steps over a bounded table. A
[caller](../../tools/rocq/packet_session.v#all_retired) that retains
the counter across returns excludes every retired invocation, including
when a later call assigns the same local key.

The [interrupted return proof](../../tools/rocq/packet_handoff.v#through_close)
uses the argument capabilities present at the first validator instruction
and the memory and tags left after its last resumption. The trusted reader
and owner run as separate routines. Their [scalar loads](../../tools/rocq/packet_abi.v#replay)
depend only on initialized bytes of the four argument objects.
The [payload proof](../../tools/rocq/packet_handoff.v#payload) derives byte
agreement from the source loan. The dispatcher produces the same replies
for every sequence of requests. An error permits an immediate owner write.
On success, including an empty view, all readers must close first.

After any order of closes the [next call](../../tools/rocq/packet_restart.v#after_drain)
can start with the bytes and tags left by the owner's store and fresh
legal registers. [Retired handles](../../tools/rocq/packet_session.v#retired_across_returns)
stay invalid across ordinary and resumed calls. The installed implementation
must protect the counter and table, authenticate handles and keep the
original roots private.
The [path analysis](../../tools/README.md#linked-packet-control-flow)
also covers untaken successors for stack safety. Both rely on the stated
instruction projections. The deployed proof must relate those projections
to the admitted machine and bind the actual view consumer and caller.

The [publication proof](../../tools/rocq/packet_publication.v#isolation)
allows other code to read and write memory between any two validator byte
events. Its accesses must stay outside all four argument objects, including
padding. Under this condition the context reads the same bytes as it would
alone. At return, every byte inside those objects agrees with atomic result
publication. The [caller guarantees](../../tools/rocq/packet_history_claim.v#postcondition)
hold in the combined memory, including the context's own writes. Across
two calls that start with the same outside bytes, the context admits the
same byte observations before return even if the validators take different
paths. This comparison excludes timing, registers, stack traffic and the
reply itself.

The [context proof](../../tools/rocq/packet_context.v#confinement) starts
with all the bounds available to the context in registers, suspended calls
and storage. These must exclude all four objects. A callback can copy or
narrow its grants, reload saved capabilities and return grants to its caller.
The proof allows any access within those bounds, even if permission checks
would deny it. It derives separation for every such step. At
[any interruption](../../tools/rocq/packet_context.v#prefixes), two runs
that agree outside the objects admit the same context byte observations.
An empty register set alone is insufficient. Restoring a saved frame or
reloading a [dormant alias](../../tools/rocq/packet_context.v#dormant_alias)
can expose the temporary write permission
[before the final clear](../../tools/rocq/packet_publication.v#exposed).

For [two disjoint validator calls](../../tools/rocq/packet_reentry.v#both_calls),
Rocq combines their initial memories and checks both caller postconditions
in the same final memory for every interleaving. The replay inserts a
relocated checksum rejection just before a successful call clears the write
permission. The [switcher proof](../../tools/rocq/packet_switcher.v#indistinguishable)
compares private stack histories given the same public authority and
outside bytes. It assumes the supplied registers, suspended banks and
tagged storage describe all potential grants. The
[joined proof](../../tools/rocq/packet_interruption.v#joined) includes all
validator scratch bytes and models six private capability saves at guard
entry. At [instruction cuts](../../tools/rocq/packet_interruption.v#every_cut)
the model executes the register saves and reloads and checks resumption
after finitely many callbacks.

The [instruction-level callback check](../../tools/rocq/packet_callback.v#census)
reads the callback's 32 registers and the current tags at aligned slots
whose first byte is initialized. It includes the supplied suspended banks.
It follows data grants transitively, even where narrower permissions would
prevent a load. It rejects any reachable grant into the validator's entire
16 KiB stack. The callback uses the [same instruction decoder](../../tools/rocq/packet_steps.v#execute_with)
with ordinary memory enabled outside the harness. For every admitted prefix,
[the reachable ranges cannot grow](../../tools/rocq/packet_callback_context.v#retained),
including after tagged spills and reloads. Every read and write projects to
a permitted [byte history](../../tools/rocq/packet_callback_context.v#refinement).
The [paired executions](../../tools/rocq/packet_callback_privacy.v#indistinguishable)
keep callback admission, register and memory effects and next-instruction
refusal identical across changes to any private stack bytes and tags.
They fix the callback's text, starting registers and external memory.

For all ten development cases, the [order proof](../../tools/rocq/packet_callback_order.v#serialize)
moves any finite sequence of callback prefixes from instruction boundaries
between startup and return to just after return. Each callback sees earlier
writes. Both schedules produce the same per-program instruction traces,
final bytes and tags. The [nine validator returns](../../tools/rocq/packet_callback_order.v#linked)
satisfy the source result and loan guarantees. The
[truncated descriptor](../../tools/rocq/packet_callback_order.v#refusal)
returns status 1 without entering the validator. The comparison keeps
programs' registers separate. The
[resumption proof](../../tools/rocq/packet_interruption.v#suspend_prefix)
also executes the switcher's saves and private erasure. The remaining
validator instructions preserve the callback's external bytes and tags.
The [controls](../../tools/tests/test_holdfast_packet_registers.py#_callback)
follow two tagged loads into a grant, spill it, reload it and write a byte.
Redirecting that grant to the private stack fails admission. Without
the check the same instructions can read the private byte.

The installed switcher still has to
identify and isolate all accessible roots and connect each machine step
to the model. The linked proofs use fixed code and ordinary data memory.
Device traffic, code authority, trap entry and return, transfer selection, timing,
progress under repeated interruption and observable stack traffic need
their own arguments.

For the packet, trace results, view authority and pre-metadata descriptor checks to proofs. Include foreign adapters in the evidence and cost ledger.
Substituting host execution must reveal missing target evidence.

Bind the packet entry proof to the [four argument objects and span representation](../language/first-release.md#foreign-entry).
Identify the calling mechanism that establishes those premises before the
first validator metadata read. For a protected entry, prove that all admitted
links and callers establish the premises and that an untrusted caller cannot
bypass the mechanism and reach the raw entry. For an entry adapter, prove its
own descriptor-reading steps safe, then show it establishes the premises
before handing control to the validator. Bind the adapter and its refusal or
isolation behavior and costs to the same admitted image.

For an adapter, exercise a capability whose bounds exclude a required
descriptor field and require the specified refusal or isolation before the
validator reads metadata. For a protected entry, use that invalid input to
check the applicable linkage or caller refusal. Keep a valid short packet and
valid descriptors describing overlapping extents as controls that enter the
validator and return `FramingShort`. The deployed result and returned-view
claims each need checked evidence under the established entry premises.
[Contextual preservation](../../PLAN.md#q25ap) ·
[Exact-artifact admission](../../PLAN.md#q25aq)

For the library, trace one proof or ownership erasure through inlining to admitted bytes. Compare surviving checks, copies, allocations, refcounts and
indirect calls to the [handwritten baseline](workflow-contract.md#cost-of-the-verified-abstraction) using measured or proved bounds and units. Use
`n/a` where inapplicable. Each image has its own evidence, assumptions and costs.

## Route boundaries and closed emission family

**Clight arm.** Prove common-graph-to-imperative transport and CHERI-C/Clight representation bridge (plus C printing if used), keep CHERI-CompCert pass proofs, and complete final Sail validation/admission (simulations may retain invariants; annotation erasure preserves semantics).

**Direct arm.** Prove transport to explicit-memory capability IR at the same boundary, compose bounded emission rules, and verify/validate optimization/allocation before the same Sail/admission endpoint. Explicit blocks are default; SSA requires proved conversion, phi/parallel moves, and capability-preserving allocation (charged here; no general frontend, LLVM path, or optimization framework is commissioned).

The closed producer grammar binds encodings/primitives solely via the selected [profile](https://github.com/symbiogenesis/FreeHold/blob/main/docs/hardware/isa-profile.md) and R-05-023b Sail clauses: input constructor, emitted term, entry/exit representations, consumed/restored frame, word-arithmetic premises, effects/observations, termination/cost duties, and Sail-simulation Rocq constant (missing constants block the rule).

| Rule family | Permitted form | Required proof obligations and refusing neighbor |
| --- | --- | --- |
| `value` | Fixed-width scalar constants, comparisons, arithmetic, explicit extension/truncation; structured initialized values | Checked ranges/modular meaning, field layout, observable result; hidden pointer/int cast refused |
| `read` | Bounded byte or declared scalar read via live read capability | Tag, provenance, permissions, range, alignment, init; frame preserved; hoisting load above guard refused |
| `write` | Declared field/byte write via exclusive fixed-destination authority | Exact initialized-range transition, zero padding read, no overlapping writer; failure exits keep partial state |
| `capability` | Tag-preserving moves/spills/reloads, bounded advance, attenuation, exact narrowing | No forged authority, exact tags/representability, declared width/registers, matches Sail traps; integer spill/outward bounds refused |
| `sequence` | Explicit left-to-right composition and pure local bindings | Matching intermediate predicates, composed frames, legal post-erasure uses; duplicating affine authority refused |
| `branch` | Boolean branch or closed discriminant case with explicit result/resource joins | All ordinary/failure exits restore resources; secret observations obey relational contract; missing failure restoration refused |
| `loop` | Bounded loop with declared invariant and ranking/bound evidence | Init/preservation/exit, finite bound, effects/cost, consistent per-iteration loan restoration; data-dependent unbounded loop/implicit alloc refused |
| `frame` | Static entry/exit and declared spill slots under composed plan | Fresh init live ranges, tag-preserving spills, stack bounds, callee-saved regs, exact return authority; zero runtime alloc/GC/dynamic frame |
| `call` | Statically linked helper or contracted sentry/primitive call with matching return form | ABI/authority, effects, observations, relocations, termination, Sail-bound primitives; unchecked external/callback/suspension/reentrancy excluded |

The trial uses clients' scalar ops, specializing the repeatable zero-byte callback to a proved loop body or contracted static helper (preserving invocation, capture, effect, and restoration duties; unchecked dynamic callbacks excluded). Success qualifies only this family/clients, leaving R-18-014 vector/scalar-FP/production completeness intact (M1.3/M1.3a keep outlining/tail-merging without a second budget).

Closure order (rules and proof constants frozen pre-lowering):

1. Build constructor census from initial graph and post-erasure/lowering/opt/alloc/link intermediates; every reachable construct, helper, and linker stub resolves to one rule/checked contract (unknowns fail with site ID).
2. Prove generic composition theorem across all admitted family programs (loops, branches, failures), compose with source interpretation and Sail connection, and audit assumptions (example enumeration fails).
3. Lower reserved staging client with unchanged grammar, definitions, and proof constants (new client instances/invariants allowed and counted; new semantic constructors, representation exceptions, special rules, or stronger caller assumptions fail—report the gap instead of widening tests).
4. Decode final image and verify total site coverage, primitive meanings, typed linkage, relaxation preconditions, and artifact identity (ignoring linker stubs fails).
5. Run intended-layer mutations on exact artifacts, separating compile-failing stillborns from semantic/admission kills (any survivor is an unresolved finding).

## Reproduction and measurement protocol

Freeze a reviewed pre-entry manifest (missing fields make the package incomplete; `n/a` cannot replace required proofs/targets/comparators; record real artifacts only):

```text
contract_revision; route; client; baseline_kind;
source_closure; SourcePackage; interpretation; representation_instance;
repository_revision; generated_interface_identity; selected_Sail_closure;
producer_source_and_binary; package_locks; commands_and_options;
primitive_contracts; emission_grammar_and_constants; optimization_configuration;
ABI; link_context; composed_layout; target_class; timing_model_and_parameters;
image_digest; TAL_certificate; CIC_obligations_and_assumptions;
post_compilation_validation; reproduction_lane; licence_record; reviewer;
input_generator_and_seed; mutation_identity; host_machine_and_worker_limit;
attended_work_log; wall_and_CPU_time; peak_RSS; result_and_missing_premises
```

Freeze [comparator identities](#baseline-identity-and-evidence) and revisions pre-measurement (post-result baseline/threshold changes require a revised run, rationale, and retained prior output); track licences across compiler binary, runtime/primitives, and copied preambles.

Apply the [target protocol](workflow-contract.md#target-and-production-artifact-protocol) identically across manual, generated unoptimized, and generated optimized runs (secondary unoptimized isolates construction overhead without performance credit) using declaration-generated initial, empty, 1-element, boundary, full, malformed-discriminant, truncated-field, overflow, and failure inputs.

Corpus traces record retired instructions and capability memory effects.
Cycle counts require timing annotations and a core class under R-18-024 and
R-18-025, or a justified timing instrument. Include the effects of SRAM,
interconnect, and capability tags in any timing claim. Report host elapsed
time as build or proof cost and instruction counts as trace size.

| Measurement | Predeclared criterion |
| --- | --- |
| Functional behavior, source identity, initialization, authority, failure and leakage guarantees | Exact correspondence and unchanged assurance assumptions across variants (zero tolerance for safety diffs) |
| Admitted bounds and declared resources | Admitted bounds, island peak footprint, stack/storage/alloc support <= baseline with zero displaced components (R-18-014 constraints override experimental ratios) |
| Executable target cost and encoded image bytes | [Native-code and cycle thresholds](workflow-contract.md#accounting-and-decision-thresholds) govern executable code size and per-case cycles; report total image bytes (incl. padding/metadata) separately without substitution; missing cycles block that verdict, and sampled maxima != WCET |
| Applicable optimization | Optimized per-case cost <= unoptimized and total image bytes <= unoptimized while preserving resource/assurance criteria (failure declines only the optimization result) |
| Host machine budget | Caps: 4 workers, 16 GiB peak RSS, 60 min clean-build/replay, 8 h aggregate wall time per route (workflow's shorter local-edit replay limits keep their own endpoint; caps stop runs rather than estimate missing proofs) |
| Reproduction and stability | Clean independent lane reproduces final images/evidence; deterministic runs repeat cleanly; record cold + complete warm runs (never cherry-pick fastest or drop contention) |
| Adoption and maintenance | Apply [accounting thresholds](workflow-contract.md#accounting-and-decision-thresholds) across full endpoint incl. establishment/repair (source savings cannot offset unmeasured machine work) |

Attribute capability costs by site (narrowing/derivation, redundant auth ops, tag-preserving spills/reloads, peak live capabilities, ABI/slot padding, representability refusals, alloc/promotion tags; merged scalar ops get no capability-saving credit); separate qualified reuse from new proofs in CSE/coalescing/allocation using profile-defined widths/registers.

## Negative and disagreement cases

Freeze each mutation's intended failure layer. Source edits may fail elaboration. Backend and artifact edits must reach downstream checks.

| Mutation or disagreement | Required outcome |
| --- | --- |
| Allow immediate abort alongside the expected return with the same image, arguments and adequate resources | [Progress](../../tools/rocq/packet_residue.v#abort_control) must fail even though replay and every return observation agree. Apply the same control to the admitted target relation. |
| Swap equal-width direction/content fields keeping total size | Layout/source correspondence rejects changed interpretation (arithmetic reflexivity/unchanged bytes missed Q2a's field-order bug) |
| Hoist read above length guard; truncate destination; claim untouched field initialized | Construction/representation proof or final evidence rejects access/exit (error status never excuses OOB reads) |
| Int-cast capability, strip spill tag, widen bounds, or raise permissions | Representation/emission or final Sail/TAL check fails despite matching low bits/host run |
| Duplicate writable loan or drop restoration on error/loop exit/return | Source resource check or binary/frame proof rejects (exempting exits changes the contract) |
| Re-read source post-validation in staging client | Copy-once/source-stability fails on distinct images (distinct from concurrent race over non-atomic writable buffer) |
| Insert secret-dependent addr/branch or variable-latency op in opt | Relational leakage check fails despite matching outputs |
| Add unlisted stub, alter sentry role, or mis-preserve registers | Closed emission coverage or typed linkage fails (no ad-hoc external-call axioms allowed) |
| Change resolution/desugaring, dependency, or representation while reusing old proof | `SourcePackage` or evidence binding invalidates; old-core theorems cannot certify new source |
| Tamper bytes, relocations, layout, TAL evidence, or primitive map post-check | Identity, coverage, typing, or refinement fails at boundary (rebuilding another image does not fix this one) |
| Routes disagree on status, effects, tags, failures, resources, or observations | Keep both images and debug against common source + Sail (neither route wins by incumbency/brevity) |
| Routes agree while weakened contract or broken shared parser/layout fails negative tests | Common-mode dependency flagged in manifest; cross-route agreement != independent proof |

Vary a bound, equal-width field interpretation, representation/ABI and eligible optimization independently. Log generic replay, updated instance and
client proofs, stale certificates and repair effort. New byte semantics require new evidence.

## Pricing and entry conditions

Log attended human and agent hours, machine wall time, CPU and RSS separately. Assign establishment, remaining port, shared upkeep and client repair
to owners at the full endpoint. Estimate before work, measure at adoption, mark missing costs `unpriced`, and charge shared work once per route and in
the joint total.

| Obligation | Clight route ownership and credit | Direct route ownership and credit |
| --- | --- | --- |
| Exact source and interpreted core | Shared source/interpretation owners | Same shared owners and missing prerequisites |
| Primitive, representation and restoration laws | [Foundation map](https://github.com/symbiogenesis/FreeHold/blob/main/docs/hardware/cheri-foundation-map.md#foundation-ownership-ledger) `machine-logic`, `byte-instance`, `scoped-resources` owners; credit checked subject laws | Reuse matching subjects; bounded replacement lemmas must state exact replaced obligation + checked substitute (machine + arbitrary-context parts remain) |
| Decoder realization and source-to-imperative/Clight transport | Q2b owns P + `source-transport` decision; M7.1 owns S (excess scope needs owner extension pre-entry) | Same P/S behavior/baselines; direct graph-to-IR + representation transport needs compiler owner's separate estimate (`unpriced`); reuse source interpretation |
| Capability carrier, permissions, ABI, narrowing and functional backend | Incumbent M1.2 children (canonical cells + acceptance credit) | Reuse only compatibly qualified subjects; direct selection/alloc/emission/composition unpriced |
| Optimization and required target completeness | M1.3/M1.3a + R-18-014 owners with capability/leakage duties | Reuse same owners or price compatible port (no separate speed-only checker/stream) |
| Final validation, TAL, source correspondence, leakage and robust preservation | `context-preservation` + `artifact-admission` producers supply secure-compilation, R-05-023a, TAL evidence | Same endpoint/logic owed plus independently checked arbitrary-context connection (bounded emission does not erase this cost) |
| Linkage, production join and reproduction | Existing assembler/composer + proof owners | Shared if unchanged; modified ABI/link bridges need explicit owner/estimate pre-work |
| Bounded comparison execution and review | Budgeted against completed prerequisites | Same package/caps; per-route repair charged to repaired artifact's owner |

Price full machine/context links, source/representation bridges, direct backend, and maintenance pre-trial: bounded emission organizes local proofs only and still owes all foundation, context, and admission results.

### Re-entry packages

Track owner, inputs, check, consumer, and separated `establishment`/`remaining_port`/`maintenance` costs per package:

| Package and accountable owner | Required output and predeclared check | Join and stopping condition |
| --- | --- | --- |
| Shared foundation and secure-compilation owners | Bind Sail closure + checked constants; list missing arbitrary-context/tier work (closed-client or unagreed machine theorem fails review) | Shared one-record input across routes; halt if common logic/context lacks scope/price (never open direct lane to discover it) |
| Retained compiler producer | Bind source/build/digests to acceptance predicates; audit reuse across source-to-Clight transport, carrier/ABI, emission, opt, certificates for P and S | Join shared foundation + M1 realization; halt if total price extrapolates from functional bring-up or admit counts |
| Direct compiler producer | Break down files/passes/proofs for graph-to-IR transport, representation, alloc, closed emission, composition, reused pass licences, trace relation, ABI/link, hardening | Review pre-lane; halt if needed rules/context theorems are named-only or if closed grammar cannot express P/S |
| Client and baseline owners | Executable byte-memory defs + independent baselines per [workflow contract](workflow-contract.md#freeze-and-independence) (explicit init/failures); price scope excess at existing owner | Qualify concrete laws and freeze interface pre-S adaptation; halt if S leaks design feedback or uses a core fixture |
| Trial and adoption owners | Freeze manifests, cost allocation, reviewer, target/cycle setup, licence readings; apply identity, mutation, closure, and [thresholds](workflow-contract.md#accounting-and-decision-thresholds) | Accepted producer/foundation packages unlock measurement; missing historic/recurring cost leaves adoption `undecided` |

<a id="conditional-amendment-and-reviewer-requirements"></a>

## Alternative route approval

[R-05-043](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-043) mandates Clight for synthesized decoders; alternative intermediates require checked evidence for descriptor transport, fixed-dest init, copy-once, failures, bounded representation, source-to-Sail refinement, automated construction, and bounded runtime:

| Existing duty | Evidence or decision owed before any substitution |
| --- | --- |
| R-05-043 decoder synthesis | Checked synthesis/representation chain through proposed intermediate to final endpoint incl. error paths and source anchor |
| R-05-019b, R-05-020 and R-05-020a | Shared Sail-generated defs; new authoritative semantics/logic/checker must satisfy R-05-020 bridge/non-duplication/retirement; untrusted elaborators satisfy R-05-020a (supplying no resource law, compiler, or artifact acceptance) |
| R-05-023, R-05-023a and R-13-017 | Final CIC-checked Iris-over-Sail refinement (substitutes need explicit approval covering every obligation) |
| R-05-024, R-05-026 and R-05-032 | Adversarial-context robust preservation, binary-tier evidence, authored-source correspondence with declared leakage/progress |
| R-05-023b | Total primitive-site checks vs profile-bound meanings and TAL rules (no private instruction semantics or second consumer checker) |
| R-18-014 and its refinements | Keep CHERI-CompCert TCB and certifying-Rust duties intact (direct generation counts as neither; replacement requires owner/scope/bootstrap/independence decision) |
| Typed interoperation and compiler independence | Proved verified-C/Rust linkage; disclosed shared frontend/model/validator/proof deps (distinct binaries alone != independent assurance) |

Reviewers cover emission and backend, foundation subjects and assumptions, source interpretation and failures, and image admission and timing. A Tier
A reviewer inspects and replays both pinned routes. Inaccessible dependencies block review.

Read file and transitive licenses before incorporation and after changes. Check inspection/replay, commercial use, compiler redistribution, preambles
and helpers. Removal requires absence from the implementation and proof closure. Reused passes keep their terms. Commercial rebuilding must account
for dual-licensed Clight files, TCB and Rust duties, Vélus and the oracle environment.
[CompCert/SECOMP](https://github.com/symbiogenesis/FreeHold/blob/main/THIRD-PARTY.md#compcert-and-secomp) · [Tool
inventory](../../THIRD-PARTY.md#development-tools-contained-by-use)

## Readiness decision

Start the comparison when the [entry packages](#re-entry-packages) pass.
Record source correspondence, image admission, resource bounds and target
timings separately for each route. Compare cost and performance only when
both routes meet the [same artifact requirements](#equivalent-artifact-endpoint).
[Release status](../../PLAN.md#current-execution)
