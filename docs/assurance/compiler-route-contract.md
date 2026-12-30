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

Use the same [two bounded-copy clients](workflow-contract.md#clients-and-baseline-evidence)
on both routes. Freeze emission rules after the parser client (P) and before
adapting the [held-out staging client](workflow-contract.md#freeze-and-independence)
(S). Preserve initialization, results, reads, callbacks, failures and
ownership restoration for both. The release packet validator has its own
[deployed claims](#evidence-for-each-deployed-claim).

A common content-addressed source package, interpretation and representation fix
operation order, runtime indices, erased evidence, branch resources, loop bounds,
allocation restrictions, closed effects, layout and ABI. Source owners prove parsing,
resolution, desugaring, interpretation and erasure. Each route proves its IR and
helpers preserve machine inputs, outputs, I/O, authority, refusals, faults and
applicable leakage and cost observations. [Source package](verification-strategy.md#mechanically-produced-evidence)

Rebuild the independent manual baseline and both generated variants
(optimized and unoptimized) from authoritative sources. Match edits,
inputs, caller grants, primitive contracts, placement, link context,
transforms and evidence. Wider grants or weaker failure behavior invalidate
the comparison.

## Baseline identity and evidence

For each producer, record the revision, dependencies, build recipe, theorem
statements, assumptions and binary digest before the trial. Check concrete
CHERI and Sail coverage against the [FreeHold foundation map](https://github.com/symbiogenesis/FreeHold/blob/main/docs/hardware/cheri-foundation-map.md)
and [compiler plan](https://github.com/symbiogenesis/FreeHold/blob/main/PLAN.md#m1-toolchain-spine-incl-the-cheri-compcert-prerequisite).
Use the [same independence rules](workflow-contract.md#freeze-and-independence)
for both routes.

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

Reconstruct the expected theorem from the reviewed contract independently of
the proof producer. Bind the exact image, entry point, target, ABI, callers,
inputs, outputs, observations and premises. Check the proof at that type and
audit its dependencies. Reject missing theorems, weaker statements under the
same name and proofs for other images. Record the [evidence](workflow-contract.md#review-and-evidence-endpoints),
trusted tools and kernel, checked transformations, untrusted tools and
machine, hardware, runtime and foreign-call assumptions. Trace
[changed assumptions](workflow-contract.md#reviewing-a-public-contract-change)
to every affected claim.

The packet validator needs three proofs on the **installed image**.

1. **Entry.** Establish the [argument layout and both descriptors](../language/first-release.md#foreign-entry)
   before the first validator metadata read. A protected entry must enforce
   the premises for every permitted caller and link, including exclusion of
   direct calls to the raw entry. An adapter must prove its own reads safe
   and establish the same premises before calling the validator.
2. **Return.** Prove the result and destination bytes on every exit for
   every allowed input, including failures.
3. **Authority.** On success prove that the returned view grants read-only
   access to exactly the copied payload. Show when the owner can write again.

Bind any adapter, its refusal or isolation behavior and its costs to that
image. Test a descriptor capability too short to cover a required field.
The adapter must refuse or isolate the call before the validator reads
metadata. For a protected entry, check the corresponding caller or linkage
refusal. With valid descriptors, a short packet and overlapping extents
must both reach the validator and return `FramingShort`. Substituting a host
run must expose the missing target evidence.
[Contextual preservation](../../PLAN.md#q25ap) ·
[Exact-artifact admission](../../PLAN.md#q25aq)

For the library, trace one proof or ownership erasure through inlining to
the admitted bytes. Compare remaining checks, copies, allocations, reference
counts and indirect calls against the [handwritten baseline](workflow-contract.md#cost-of-the-verified-abstraction).
Give measured or proved bounds with units for each image. Use `n/a` where
a measure does not apply.

#### What the development handoff checks

The [FreeHold handoff](../../tools/README.md#freehold-packet-pilot-replay)
records local evidence and leaves the deployed claims open. Both creation
and offline verification compare the complete tracked file set and bytes
with the recorded Git revision. Each producer and optional sibling module
present must match the committed inventory. A staged-only or untracked
producer fails this check. External assembler sources must match the
[committed CheriAsm pin](../../tools/README.md#shared-cheri-assembler).

Run `--live` to exercise local producers and recheck the inventory. Each
entry records whether Rocq ran. Offline verification reconstructs the
expected inputs, theorem lists and recorded replay modes without rerunning
the kernel. It also checks producer status and recorded tool identities.

| Producer | What the verifier checks |
| --- | --- |
| [Q25as](../../PLAN.md#q25as) | Packet exits, loan and phase refusals, and equivalence of the original and proof-instrumented returned-view commands across all initial core states. |
| [Q25at](../../PLAN.md#q25at) | Frontend verdict, validator projection, source spans, contract interpretation, generated bindings, erasure, lowering and negative controls. |
| [Q25ap](../../PLAN.md#q25ap) | [Entry bridge](../../tools/rocq/packet_entry_bridge.v), its proof sources, premises, coverage and verdict. The live entry audit records compiler, Sail simulator and model profile identities. |
| [Q25bb](../../PLAN.md#q25bb) | Committed [copy-service sources and laws](../../tools/README.md#copy-service-trial-replay), regenerated elaboration and live-ID binding, theorem inventories and empty assumption lists. The development replay checks compiler identity before and after compiling the caller and measuring its footprint. |
| [Q25ba](../../PLAN.md#q25ba) | Prerequisites, carrier-law count and missing claims against the checkout. Hosted Q39-ii and Q43-ii verdicts, M7.1 installation and admission remain separate requirements. |

#### Source correspondence and caller access

The [packet file proof](../../tools/rocq/packet_package_syntax.v) checks
the complete source, including gaps between declarations. Its bounded
parser and resolver check the signatures, operands, modes and byte origins
of the validator and both helpers. See the [source evidence table](../../tools/README.md#individual-packet-checks)
for the correspondence between each source fragment, report field and
theorem. The [outcome proof](../../tools/rocq/packet_outcome_syntax.v)
compares the specification and implementation on all five exits. Changing
only the specification's payload limit produces a counterexample.

The [contract proof](../../tools/rocq/packet_contract.v) checks all ten
guarantees on the steps resolved from the theorem-free file. The
[auxiliary declarations](../../tools/rocq/packet_auxiliary.v) and
[theorem witnesses](../../tools/rocq/packet_laws.v) use the same parsed
declarations. The [handoff verifier](../../tools/toolchain/freehold_handoff.py#_check_packet_proof_subjects)
checks the SHA-256 digests of the [committed proof units](../../tools/toolchain/packet_source_core.py#PACKET_PROOF_UNITS),
generated prelude, original and erased modules, erasure proof and
reconstructed binding. It matches the validator to the package elaboration
and checks the [erasure controls](../language/first-release.md#qualification-and-receipt-binding)
and lowered C digest. This proof covers the particular validator.
[General frontend correspondence](verification-strategy.md#mechanically-produced-evidence)
requires additional evidence.

The [caller law](../../tools/rocq/packet_caller.v) maps each in-bounds
payload byte to a core slot. Even an empty view holds a loan. Closing a
loan invalidates reads through that view immediately, even if a different
reader remains. The owner regains write access on failure or after the
last reader closes on success.

The [arena proof](../../tools/rocq/packet_resources.v) assumes represented,
initialized spans, stable write access and the store laws for reads at the
written address and elsewhere. An overlap refusal leaves the arena
untouched. A later owner write can change an aliased packet byte. After
successful framing, destination writes cannot affect packet bytes. The
[store history](../../tools/rocq/packet_guarded_resources.v#guarded_execution)
derives initialized metadata and represented spans from the last writes
to both descriptors. The installed caller must supply that history and
the live capabilities.

#### Compiler receipt and protected entry

Attach a compiler-backed replay with `--packet-receipt`. Verification checks
the receipt, retained outputs, CompCert, Sail and model profile against
the selected inputs. It checks the source proof audit, including theorem
names and statement digests. When the live frontend audit is present, the
source, syntax, Gallina and C digests must match the receipt's lowering
provenance, including in portable bundles.

The optional protected-entry attachment uses the default **three-case**
report. Verification reconstructs the entry component from the checked
lowering and compares its digest with the report and retained C. It checks
preprocessing and assembly commands against the compiler and process logs,
reassembles each ELF, checks the guard encodings and recovers observations
from the retained Sail records. All three cases must use the same validator
revision and tools. FreeHold can replay them independently using the report
digest and producer revision.

#### Execution of the development images

The separate [ten-case report](../../tools/README.md#protected-packet-histories)
checks independently specified theorems for symbolic inputs and individual
traces. Its [instruction evaluator](../../tools/README.md#linked-packet-execution)
reconstructs the effects of each executed word. Nine calls reach the
validator. The tenth stops at the guard.

The [reader dispatcher](../../tools/rocq/packet_dispatch.v#refinement)
checks loan commands and isolated steps over a bounded table. The
[owner proof](../../tools/rocq/packet_owner.v#release) covers both the
refusal of writes during a live loan and restoration after register cleanup.
A [caller](../../tools/rocq/packet_session.v#all_retired) that retains the
invocation counter across calls rejects stale handles even when it reuses
a local key.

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

#### Interleaving calls and callbacks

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

## Route boundaries and closed emission family

Both routes must meet the [same artifact requirements](#equivalent-artifact-endpoint).

- **Clight.** Prove that translation from the common graph to imperative
  code, representation in CHERI-C/Clight and any C printing preserve the
  program's meaning. Retain the CHERI-CompCert pass proofs. Simulations may
  use invariants, but erasing annotations must preserve behavior.
- **Direct.** Prove the translation to capability IR with explicit memory,
  compose the bounded emission rules and verify or validate optimization
  and allocation. Use explicit blocks by default. Static single assignment
  requires proofs for conversion, phi nodes, parallel moves and allocation
  that preserves capabilities. Charge that work here. The comparison
  excludes a general frontend, LLVM backend or optimization framework.

Use only encodings and primitives from the [selected profile](https://github.com/symbiogenesis/FreeHold/blob/main/docs/hardware/isa-profile.md)
and R-05-023b Sail clauses. Record each input constructor, emitted term,
entry and exit representation, consumed and restored frame, arithmetic
premises, effects, observations, termination and cost requirements.
A rule without a Rocq proof of its Sail simulation cannot be used.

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

Use the clients' scalar operations. Specialize the repeatable zero-byte
callback to a proved loop body or a static helper with a contract. Preserve
its invocation, capture, effect and restoration rules. The trial excludes
unchecked dynamic callbacks. Passing qualifies only these clients and
rule families. R-18-014 still requires vector, scalar floating-point and
production coverage. M1.3 and M1.3a keep the existing budget for outlining
and tail merging.

Freeze the rules and proof constants before lowering.

1. List every constructor in the initial graph and after erasure,
   lowering, optimization, allocation and linking. Map each reachable
   construct, helper and linker stub to one rule or checked contract.
   Report unknowns by site ID.
2. Prove composition for every program the rules admit, including loops,
   branches and failures. Connect the theorem to source interpretation and
   Sail, then audit its assumptions.
3. Lower the held-out client with the frozen rules, definitions and proof
   constants. Count new instances and invariants. Record a gap if it needs
   a new constructor, representation exception, special rule or stronger
   caller assumption.
4. Decode the final image. Verify every site and stub, primitive meaning,
   typed link, relaxation precondition and artifact identity.
5. Mutate the exact artifacts. Record compilation failures separately
   from changes rejected by the intended semantic or admission check.
   Investigate every mutation that survives.

## Reproduction and measurement protocol

Freeze a reviewed manifest before the trial. Record actual artifacts only.
Missing fields make the submission incomplete. Required proofs, targets
and comparators cannot be marked `n/a`.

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

Record [baseline identities](#baseline-identity-and-evidence) before measuring.
If a baseline or threshold changes after results are available, explain
the change, retain the original output and repeat the run. Track licenses
for the compiler, runtime, primitives and copied preambles.

Apply the [target protocol](workflow-contract.md#target-and-production-artifact-protocol)
to the manual, generated unoptimized and generated optimized runs. Use the
unoptimized run to isolate construction overhead. Only the optimized run
earns performance credit. Generate initial, empty, single-element, boundary,
full, malformed-discriminant, truncated-field, overflow and failure cases
from the declarations.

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

Measure capability costs at each site. Record derivations and narrowing,
redundant authority operations, tag-preserving spills and reloads, peak live
capabilities, ABI and slot padding, representability failures and allocation
or promotion tags. Merging scalar operations earns no capability savings.
For common subexpression elimination, coalescing and allocation, use the
profile's widths and registers and distinguish reused proofs from new ones.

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
