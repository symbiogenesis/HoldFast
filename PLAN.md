<!-- description: The implementation and release plan for HoldFast, including the FreeHold packet validator pilot and milestones for compiler and proof qualification. -->

# HoldFast Plan and Backlog

## Current execution

Qualify the [FreeHold packet validator](#q25ba) on the deployed executable
alongside FreeHold scalar bring-up. The first release uses C/Clight,
contained CHERI-CompCert and the validated Sail simulator.
[FreeHold sequencing](https://github.com/symbiogenesis/FreeHold/blob/main/PLAN.md#sequencing)

| Evidence available | What it establishes |
| --- | --- |
| [Authored validator](examples/first_slice.hf) and [source replay](docs/language/first-release.md#first-slice-qualification) | Rocq checks the complete file, its contracts and proof erasure without trusting a solver verdict. Given the [caller's writes](tools/rocq/packet_guarded_resources.v#guarded_execution), the [result proof](tools/rocq/packet_result_storage.v#stored_result) connects the nine result fields and destination bytes to caller access. |
| [Clight execution](tools/README.md#packet-clight-header) | The [entry and program proofs](tools/README.md#packet-entry-and-complete-functions) derive memory from a checked write history and compare ten complete functions with an instrumented rebuild. The [private Q39 instance](tools/README.md#packet-compiler-instance) supplies the external operation laws for all five returns. |
| [Protected development images](tools/README.md#protected-packet-histories) | [Instruction replay](tools/README.md#linked-packet-execution) agrees with Sail on nine validator returns and one refusal before metadata access. Under the [caller and switcher assumptions](tools/README.md#linked-packet-caller), the proofs cover [progress after each instruction](tools/rocq/packet_progress.v#progress), [resumed frame bounds](tools/rocq/packet_resumed_control.v#carry), [tagged saves](tools/rocq/packet_physical_stack.v#recover), [harness completion](tools/rocq/packet_verdict.v#publication), [reader closure](tools/rocq/packet_handoff.v#through_close) and [reuse](tools/rocq/packet_restart.v#after_drain). |

For [deployment](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim),
establish the entry memory mapping and arguments from the installed caller,
bind the observed functions to the qualified compiler and prove that the
machine implements the modeled operations. On the exact image, prove
descriptor validity before the first metadata read, the result and destination
bytes on every exit, and the authority of the returned view.

### Next work on the packet validator

Work on the rows in parallel as their inputs arrive. Use `inventory.blocking_dependencies` from
[`holdfast-parser first-slice`](tools/README.md#freehold-packet-pilot-replay)
to find the first missing producer for each claim. When blocked, record the
owner and the exact evidence needed to resume. Pick another ready proof or
[release task](#holdfast-first-release-delivery) while waiting.
The [capacity example](#elapsed-time-and-staffing) covers the full backlog.

| Owner | Work that can proceed before deployment | Hand off to the next proof |
| --- | --- | --- |
| [Frontend](#q25at) | Bind the [ten definitions and span declaration](tools/README.md#packet-entry-and-complete-functions) to the qualified compiler. Relate the [dispatcher instance](tools/README.md#packet-compiler-instance) in compartment 48 to the deployed operations. | Supply one checked [SourcePackage](docs/assurance/verification-strategy.md#mechanically-produced-evidence) for erasure and lowering. Retain the counterexample that changes only `SpecPacketOutcome`. |
| [Core](#q25as) and [resources](#q25an) | Establish the [guard inputs and store history](tools/rocq/packet_guarded_resources.v) from the installed caller. Relate the [result writes](tools/rocq/packet_result_storage.v) and address map to the admitted machine. | Connect owner reuse and live-write refusal to the installed caller and the returned capability. Check the independent packet and destination frames on every exit. |
| [Compiler](#q25ao), [context](#q25ap) and [admission](#q25aq) | Review the Clight call, purecap ABI, observations and adversarial contexts together. In parallel, prove how calls and failures compose, how protected entry establishes the descriptor premises, and how TAL and image validation compose, each against explicit producer statements. | Apply the proofs to the actual compiler, installed caller and linked bytes. Check raw-entry exclusion and the untaken-branch mutation on the release image. |
| [Receipts](#q25ar) | Replay the packet evidence and frozen copy-service baseline. Collect the independent hosted and installation inputs for both clients as they arrive. | Publish each checked packet receipt immediately. Keep both [Q25aq](#q25aq) and Q25ar open for the second client. |

Use reviewed theorem statements as parameters for independent proof work.
Keep the premises visible and acyclic. Each **Start** still governs concrete
work. Discharge every parameter with its producer's checked result, replay the
composition and audit its assumptions before claiming any **Check**. A missing
law blocks the dependent claim even when the conditional proof passes.
[Component foundation](docs/assurance/verification-strategy.md#bounded-component-foundation) ·
[Artifact requirements](docs/assurance/compiler-route-contract.md#equivalent-artifact-endpoint)

### Evidence required to accept the packet

1. **Bind each pilot revision.** Regenerate the compiler-backed packet receipt
   and protected-entry replay for that commit. Reuse the paired emulator check
   at its recorded inputs and regenerate the pair if a model, toolchain or
   generator input changes. Check [FreeHold's pin](https://github.com/symbiogenesis/FreeHold/blob/main/tools/holdfast-pin.json)
   for the selected revision of both clients and the machine inputs. Check
   `route_replays.revision` separately for the fixed packet package and
   the two native replays.
   [Packet and copy receipts](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts) ·
   [Native replay](docs/assurance/completion-log.md#q25dd-define-and-admit-the-native-compiler-interpretations)

   For the next full replay, use [the pin's last complete packet revision](tools/README.md#freehold-packet-pilot-replay)
   as `--base` for `prepare-freehold --with-replays`. Keep the original
   guest runs and the SHA-256 of `replays.json`. For
   [supplemental reports](tools/README.md#freehold-supplemental-reports),
   select `--with-clight`, `--with-native` or both. Check the selected
   inventories in `bundle.json` against the same revision and pilot inputs.
   Compare the package frontend inputs with FreeHold's independent list
   and the locks for both copy providers and the [interface client](docs/tooling/elaboration-prototype.md#checking-a-freehold-export).
   Before advancing the pin, FreeHold independently checks the changed
   producer inputs and licenses, assembler pin and linked instructions,
   Clight proofs and all ten protected histories. Check both Stage 0
   exports against their frame proofs and replay the slot, service
   and optimizer checks on the same programs.
   [FreeHold review procedure](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/README.md#holdfast-development-clients) ·
   [Emulator isolation](https://github.com/symbiogenesis/FreeHold/blob/314bd47d6e5ab398afe9f4af636a54b1a58502dd/docs/implementation/contracts/canonical-tag-outcomes.md#emulator-isolation-check) ·
   [First-slice qualification](docs/language/first-release.md#first-slice-qualification)

2. **Qualify the canonical machine and byte laws.** FreeHold owes Q35o hosted
   emitter qualification and Q35n-ii and Q35q production support qualification,
   including census, controls and cold re-import. On that support, Q35p must
   qualify the bindings and Q35b-ii must supply strict whole-term replay, size
   and exact assumption closure. FreeHold closed F-480 under R-06-011 and
   R-05-164 by admitting the 31 named floating-point axioms solely for the
   canonical Sail term and proofs that load it. With the qualified machine
   inputs, `machine-logic` closes
   [Q25am](#q25am), then `concrete-resources` establishes [Q25an](#q25an).
   [Canonical assumption policy](https://github.com/symbiogenesis/FreeHold/blob/1118513eb489aa68ac3338191c6891f257fc6438/docs/assurance/canonical-machine-term.md#5-undeclared-axioms-and-how-each-can-leave) ·
   [Q35 emission requirements](https://github.com/symbiogenesis/FreeHold/blob/fd6e2ba3fd862bc3c6baba08bcc772dbf3507ccd/docs/assurance/sail-rocq-emission.md#remaining-acceptance) ·
   [Q35p binding requirements](https://github.com/symbiogenesis/FreeHold/blob/314bd47d6e5ab398afe9f4af636a54b1a58502dd/docs/assurance/sail-memory-bindings.md#bound-and-remaining-acceptance)

3. **Join the validator proofs at the deployed image.** Close the
   validator-specific core and frontend evidence in parallel with the retained
   compiler refinement ([Q25ao](#q25ao)) as their inputs pass. The compiler
   refinement joins M1.2g, Q35j and Q35d. Q35d requires the Q39-ii hosted
   compiler verdicts and laws from Q35k and Q35l, still blocked by Q35m's
   dependency refusals. FreeHold readiness also awaits Q43-ii hosted
   qualification and the authenticated M7.1 installation. Establish contextual
   preservation ([Q25ap](#q25ap)), obtain
   exact-image admission ([Q25aq](#q25aq)), and bind each checked receipt to the
   exact inputs as it arrives ([Q25ar](#q25ar)). Accept [Q25ba](#q25ba) only
   when all three deployed claims hold on the same image.

### Independent copy-service trial

Prepare the [Q25bb](#q25bb) baseline in parallel with the pilot.
FreeHold M7.1d-i has the qualified standalone copy-service product.
Before adapting the client, obtain the hosted Q39 and Q43
verdicts, authenticated installed image and capability wiring (M7.1a/d-ii),
and exact-image baseline evidence (M7.1c/e, Q2c and the artifact-admission owners).
Freeze the target envelopes, including qualified per-case cycles and installed
per-class storage peaks, and the benefit thresholds. Run the trial after Q25ba
with [locked packages](docs/assurance/completion-log.md#q25ax-implement-locked-package-and-build-closure), [qualified represented libraries](#q25ay) and
[checked lowering receipts](#q25az). Require the client's own admission receipt
and decide broader adoption from matched workflow and target evidence under
the frozen limits.
[Copy-service admission handoff](https://github.com/symbiogenesis/FreeHold/blob/main/docs/implementation/contracts/production-admission.md#first-case-eligibility-and-consumer-disposition) ·
[Installed admission foundations](https://github.com/symbiogenesis/FreeHold/blob/60dfaa9608414d668ba00b105cfa1702e1c4a267/PLAN.md#production-admission-foundations) ·
[Adoption criteria](docs/assurance/workflow-contract.md#first-release-qualification-and-adoption)

Freeze the public laws and emission rules independently of the held-out
adaptation. Record that adaptation once. Use its three change probes to
collect the [package comparison](#q25eg) and [contract audit](docs/assurance/completion-log.md#q25ho-qualify-directional-semantic-contract-diffs-and-contract-freeze-audit) inputs
where the subjects match. For the private layout change, hold the caller
proof and object fixed, verify both provider locks and call destinations,
and admit each link separately. Keep the incompatible ABI and swapped
receipt controls. A client used to design the interface loses held-out status.
[Independence](docs/assurance/workflow-contract.md#freeze-and-independence) ·
[Compiled caller](docs/assurance/workflow-contract.md#reusing-a-compiled-caller)

### Resident distribution

FreeHold selected the [direct HoldFast backend](#q25dd) for resident
distribution. M1.10 qualifies that closure after M8a; selection does not
qualify native emission, final-byte preservation or the distributable runtime.
FreeHold's [bounded replay](docs/assurance/completion-log.md#q25dd-define-and-admit-the-native-compiler-interpretations)
interprets the [schema 2 exports](tools/README.md#stage-0-client-exports)
through both copy-service returns. The [packet proof](docs/extensions/unified-source-contract.md#stage-0-packet-validator)
checks all five exits against the source classifier. The
[slot proofs](docs/extensions/unified-source-contract.md#stage-0-copy-service-slots)
check thirteen helpers, reclamation and both metadata update fragments. The
[payload proof](docs/extensions/unified-source-contract.md#stage-0-staged-payloads)
checks staging and the copy back out of staging.
The [service history](docs/assurance/completion-log.md#q25mr-prove-successive-stage-0-calls-preserve-the-represented-queue)
relates finite call sequences to the queue decoded from the represented ring.
The [access comparison](docs/extensions/unified-source-contract.md#stage-0-ordered-accesses)
and [frame bounds](docs/extensions/unified-source-contract.md#stage-0-frame-bounds)
use FreeHold's independent records. Rocq checks the
[exported instructions](docs/extensions/unified-source-contract.md#stage-0-projection)
and [byte histories](docs/extensions/unified-source-contract.md#stage-0-authority-and-byte-histories)
of both clients. The [erasure replay](docs/extensions/unified-source-contract.md#stage-0-projection)
checks annotated exports against the retained executable terms. The
[guarded evaluator](docs/extensions/unified-source-contract.md#stage-0-authority-and-byte-histories)
enforces caller loans across nested calls. The
[optimization proof](docs/extensions/unified-source-contract.md#stage-0-specialization-and-inlining)
connects the annotated exports to transformed calls at checked evaluation
depths in both clients. The [spill and work proofs](docs/extensions/unified-source-contract.md#stage-0-spill-allocation-and-work-bounds)
check aligned slot placement, call frames, statement visits and the
first denied access. The [register proof](docs/extensions/unified-source-contract.md#stage-0-register-assignment-and-caller-saves)
checks original and compact assignments for 25 functions. In the
modeled layout the private reservation for `Submit` falls from 2,752
to 2,176 bytes. The [direct call checks](docs/extensions/unified-source-contract.md#stage-0-direct-calls-and-returns)
cover all 40 remaining sites after inlining. Supply the client instruction
bodies and the installed stack and link conventions. Establish source correspondence
and obtain the root capabilities, loan ownership and initial memory from
the installed caller.
Resident rebuilding also requires [verified self-hosting](#q25dk).
The [whole-system migration](#holdfast-whole-system-authoring-proposal) has its
own acceptance gates. [Resident backend decision](https://github.com/symbiogenesis/FreeHold/blob/60dfaa9608414d668ba00b105cfa1702e1c4a267/docs/implementation/comparisons/resident-backend-distribution.md#7-resident-route-decision)

### HoldFast first-release delivery

Prioritize the pilot and the independent trial above. Start each row as its
inputs pass. A producer can publish a checked law for one operation while
its remaining operations are open. Track coverage against the full release
inventory, including exports neither client uses.

| Available input | Work it unlocks |
| --- | --- |
| Reviewed core rules and contract semantics | Extend the [source proofs](docs/assurance/source-theory.md) from typed reads, exact flow and bounded contracts to the [remaining rules](#type-system-and-verifier-metatheory). Use the results in [core interpretation](#q25as) and [frontend correspondence](#q25at) as each fragment passes. |
| Checked frontend results | Share the resolved declaration, source spans, operands and derivations with [diagnostics](docs/assurance/completion-log.md#q25au-qualify-contextual-diagnostics-and-invalidation), [inspection](#q25ch) and [editor services](#q25ci). Combine the frontend and core laws with concrete resources for the [repair trial](#q25av). Reuse the [locked mathematical package build](docs/assurance/completion-log.md#q25ax-implement-locked-package-and-build-closure). |
| Accepted validator and required machine and frontend laws | Publish [primitive representations](#q25aw) as each passes. Feed the relevant laws straight to [ownership](#q25ay) and then the represented operations to [general lowering](#q25az). Start with byte access, checked arithmetic, spans and initialized slots. Return a checked lowering receipt per operation to both libraries for runtime qualification. Continue text and formatting alongside the copy operations. |
| Core loan derivations, locked package graph | Qualify implicit `ref` receiver reservations ([Q25cd](#q25cd)). Use [checked package effect inference](docs/assurance/completion-log.md#q25em-qualify-closed-effect-inference-within-release-packages) for release exports and internal helpers. |
| Natural grade derivations, checked source and resource interpretations | Qualify [default graded checking](docs/language/first-release.md#default-graded-checking) through [Q25be](#q25be), [Q25bj](docs/assurance/completion-log.md#q25bj-reconstruct-checked-graded-domain-evidence) and the [graded client replay](docs/assurance/completion-log.md#q25by-compare-fixed-modes-with-a-bounded-grading-increment). |
| Checked loan derivations, concrete resource laws and frozen comparison inputs | Qualify [default borrow checking](docs/language/first-release.md#default-borrow-checking) through the [held-out comparison](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients) and [loop borrowing](#q25cf). |
| Public package interfaces and represented operations | Join the [common helpers](docs/assurance/completion-log.md#q25hj-package-common-values-arithmetic-bytes-and-text-helpers), [byte collections](docs/tooling/bounded-collections.md) and [bounded algorithms](docs/assurance/completion-log.md#q25hl-publish-reusable-algorithms-and-proofs-for-bounded-sequences) to their release representations. Finish the [collection ownership and lowering proofs](#q25hk). |
| Installed candidate with all three library families | Use the [offline reference](docs/tooling/authoring-tools.md#offline-library-reference) and [lookup exercise](examples/lookup/README.md) for the [first-hour trial](#q25hn). Run separate new developers concurrently on Windows and Linux. Require both hosts to pass on the same candidate. |
| Both clients admitted, required language checks and first-hour trial passed | Close shared evidence coverage across both clients, publish the reproducible release, then rehearse one upgrade ([Q25bc](#q25bc), [Q25bd](#q25bd)). |
| Independent hosted application and pinned host | Use the [qualified rain gauge binding](docs/assurance/completion-log.md#q25eh-qualify-a-hosted-application-runtime-and-foreign-bindings) and TypeScript baseline for the [application usability and recovery trial](#q25ei). |

**Alongside the packet proof**, connect the
[independent settings caller](docs/assurance/completion-log.md#q25ma-compose-stable-sorting-and-lookup-through-public-contracts)
and its [host checks](docs/assurance/completion-log.md#represented-settings-and-provider-replacement) to the [target memory laws](#q25ay).
Use the [feedback measurements](docs/assurance/completion-log.md#q25mb-measure-incremental-feedback-on-the-locked-lookup-exercise)
on the locked exercise to improve the guide and
diagnostics before the [installed first hour](#q25hn). Keep the copy service
independent of these design decisions.

The [Rust design comparison](docs/language/language-landscape.md#rust-libraries-and-tools)
motivates three optional trials. The packet supports [cost inspection](docs/assurance/completion-log.md#q25mc-explain-packet-costs-at-the-source-operation)
and a [Rust caller](docs/assurance/completion-log.md#q25me-trial-a-rust-caller-of-the-generated-packet-validator).
The slices package exercises an [independent proof tool](docs/assurance/completion-log.md#q25md-trial-an-independent-proof-suggestion-tool).
None gates the first release.

Parser, mathematics and editor qualification may proceed within frozen scopes.
Broader language and adapter support requires the synchronous component and an
eligible named consumer.
[Release boundary](docs/language/first-release.md#release-boundary) ·
[Qualification criteria](docs/language/first-release.md#qualification)

The [comparative research trials](#comparative-research-trials) can reuse
these results as they qualify. They add no prerequisites to the first release.

For the [Blood design comparisons](docs/language/language-landscape.md#blood),
reuse the [verification view](docs/assurance/completion-log.md#q25ij-explain-successful-verification-and-surviving-checks),
[package selection](docs/assurance/completion-log.md#q25im-explain-and-rerun-affected-package-checks-proofs-and-tests)
and [static providers](docs/assurance/completion-log.md#q25il-bind-services-statically-for-deterministic-tests).
Use the [bounded worker and publication loops](docs/tooling/ownership-loops.md)
to compare owner transfer with [carried loans](#q25cf). Keep hosted recovery
on its own application and binding.

### Feedback while implementing a slice

Reproduce bugs with a minimal case through the affected entry point. For
contract changes, exercise the consumer with an independent success oracle and a
nearby case reaching the intended refusal. Keep minimized generated failures as
replayable fixtures.

Run commands with `python tools/run.py` (`python3 tools/run.py` on Linux).

| Question | Command and evidence |
| --- | --- |
| Does the changed behavior pass its regression cases? | `test --only <module-substring>` runs matching modules, for example `test --only first_slice`. |
| Did a repair change the specification or drop an obligation? | Run `holdfast-parser spec-closure SOURCE --check GOLDEN` and `holdfast-parser obligations --scope NAME --source SOURCE --receipt RECEIPT --ratchet BASELINE` with the reviewed baselines. Repeat the source and receipt flags for the full scope. Investigate drift before repeating downstream proofs. [Soundness checks](docs/assurance/workflow-contract.md#two-phase-soundness-bug-containment-and-verifier-hardening) |
| Which inputs or edit sequences break the parser or editor? | `holdfast-parser syntax-campaigns` compares generated pure syntax with independent expected trees. `holdfast generated-tests` shrinks editor-state and formatter failures. Use `holdfast-lsp --qualify-clients` for a change to real-client behavior. [Parser campaigns](docs/tooling/parser.md#generated-syntax-campaigns) · [Generated tests](docs/tooling/tooling-protocols.md#generated-development-tests) · [LSP clients](docs/tooling/lsp-prototype.md#acceptance-and-remaining-qualification) |
| Do the proofs still hold? | `holdfast-parser elaborate-qualify` replays the elaboration fixtures in Rocq. For the validator itself, `holdfast-parser first-slice` produces fresh local proof and execution evidence. [Elaboration replay](docs/tooling/elaboration-prototype.md#commands-and-acceptance) · [First-slice qualification](docs/language/first-release.md#first-slice-qualification) |
| Does a retained validator receipt still match? | `holdfast-parser first-slice-bindings <receipt.json>` checks identities. A changed proof, compiler or artifact needs fresh evidence from the producer responsible for that claim. [Receipt checks](docs/language/first-release.md#first-slice-qualification) |

**Reuse proofs before repeating search.** Put provider-independent facts in
the public laws. On a private change, check the new provider and replay the
[retained caller proof](docs/assurance/workflow-contract.md#reusing-a-retained-caller-proof)
with search off. If a semantic input changes, withdraw affected verdicts
immediately, rebuild correspondence and recheck dependent proofs and images.
Invalidate the entire component when [package selection](docs/tooling/tooling-protocols.md#selecting-affected-checks-proofs-and-tests)
cannot justify a narrower rerun.
[Invalidation rules](docs/language/core-design.md#typed-holes-and-invalidation)

**Share discovery costs.** Send the first missing lemma to its owner with the
smallest failing consumer. Prove it there and replay the original clients.
Use the [Rocq harness](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness)
and [SMT certificates](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations)
within their qualified scopes. Route the quantified frame and nonlinear
staging stride directly to their proof owners. Both fell outside the SMT
trial's fragment. Search remains outside the trusted base.
Profile remaining slow checks. Trial a new tool on the actual obligation and
compare setup, review, upkeep, feedback time and defect coverage at the same
endpoint. Pin and qualify new dependencies before relying on them.
[Tool reuse criteria](docs/assurance/verification-strategy.md#where-time-might-be-saved) ·
[Dependency policy](tools/README.md#dependency-and-version-policy)

Prefer preserving source abstractions when repairing proofs. Evaluate a proposed
inlining, duplicated model, extra annotation or executable rewrite against a
reusable checked law first. Charge recurring annotation, review and refactor
costs to the proof approach. Reject weakened statements and hidden runtime work.
[Proof search and replay](docs/assurance/workflow-contract.md#proof-search-and-replay-under-change)

Check skips against the guarantee at issue. Run its native or independent-client
qualification when the guarantee changes. Require artifact evidence for each
client. [Validation profiles](tools/README.md#validation-profiles) ·
[Local handoff](AGENTS.md#tool-execution-and-validation)

<a id="checklist-conventions"></a>
<a id="calibration-record-q25-series"></a>

## Checklist items (Q25 series)

Keep outstanding items here. Put each leaf's estimate, range and class after
its title, as in `· 12 h, range 8–16 · I`. Use `I` for implementation and `X`
for investigation.
Keep a parent open until its acceptance conditions pass.

When an item lands or is struck, remove it from the checklist and record one
[completion-log](docs/assurance/completion-log.md) entry headed with its exact
`Q25* · Title`. Enter a landed leaf's estimate and range in the
[completed calibration](docs/assurance/completion-log.md#completed-calibration-q25-series).
Retain its class and enter `n/a` for unattributable hours. Record a struck leaf's
reason for withdrawal in its entry.

### Shared foundation and retained route

Use the same reviewed step, observation and authority relations from
machine adequacy through final admission. Prove framing once at the byte
interface, then specialize it for the validator and the service with each
client's own bounds, initialization and exit proofs. Keep the proposed
automation below conditional on [locked tool qualification](docs/assurance/verification-strategy.md#existing-tooling-and-implementation-owners).
Q35m's refusal includes Katamaran. Keep using the existing Rocq route for
independent lemmas. Revisit the refused dependency with changed inputs at
its shared owner, leaving the concrete Q35 obligations open.
[First-slice inventory](tools/toolchain/first_slice.py#build_foundation_inventory)

<a id="q25am"></a>

- [ ] **Q25am · Establish the selected machine-logic interpretation and adequacy** · 440 h, range 240–640 · X
  - **Owner** `machine-logic`
  - **Start** Use the canonical Sail term and Q35 compatibility evidence supplied by the external producers.
  - **Check** Provide a checked operational and resource interpretation, adequacy and observation interfaces for the selected synchronous subset over that exact term. Replay inhabited byte and invalid-operation cases. The budget covers residual work beyond the booked Q35 slices.
  - Accelerate Sail instruction semantics and separation-logic plumbing via BSD-2-Clause `Katamaran` verified symbolic execution, BSD-3-Clause `Diaframe` bi-abduction, and the [Q25fp agentic loop](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).

<a id="q25an"></a>

- [ ] **Q25an · Establish concrete byte and scoped-resource laws** · 58 h, range 29–87 · X
  - Apply the [reader and owner handoff](docs/assurance/completion-log.md#q25pq-carry-interrupted-packet-returns-through-shared-reads-and-owner-reuse) to installed memory and authenticated holder tables. Enforce the last close even on an empty view.
  - Bind the [owner gate](docs/assurance/completion-log.md#q25nl-connect-packet-loan-closure-to-register-cleanup-and-owner-writes), [reader dispatcher](docs/assurance/completion-log.md#q25nt-enforce-packet-reader-retirement-and-isolation-across-bounded-schedules) and [successive calls](docs/assurance/completion-log.md#q25oa-enforce-fresh-packet-reader-identities-across-successive-calls) to the installed consumer. Establish persistent counter and register bank protection, handle authentication and last-close enforcement on the admitted machine.
  - **Owner** `concrete-resources`
  - **Start** Use the [machine interpretation](#q25am) and the existing byte-instance and scoped-resource producers.
  - **Check** Prove CHERI read, write, frame, initialization, split/join, nested loan, restoration and returned-view laws over the admitted machine carrier. Reuse the source-level `Span` and `Slots` laws from Q25af, Q25ag, Q25ak and Q25al.
  - Discharge repetitive framing, invariant-opening, and memory-split VCs using `Katamaran` Sail VC generation, `Diaframe` bi-abduction, and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).

<a id="q25ao"></a>

- [ ] **Q25ao · Close the retained source-to-target compiler refinement** · 82 h, range 43–121 · X
  - Transport the [host publication](docs/assurance/completion-log.md#q25ua-prove-host-verdict-publication-after-packet-switches) proof to the actual trap policy and final machine semantics, including the last store after release.
  - Apply [bounded progress transport](docs/assurance/completion-log.md#q25ry-bound-extra-steps-and-rule-out-aborts-in-packet-progress-transport) to [each packet instruction](docs/assurance/completion-log.md#q25rx-prove-progress-at-every-instruction-of-a-switched-packet-call) on the admitted execution relation. Establish progress and the extra step budget for every trap path. Repeat the [immediate abort control](docs/assurance/completion-log.md#packet-progress-with-an-extra-abort) and the uncharged loop with the successful run, image and resource premises fixed. Require both to fail progress.
  - Use [constructive switch insertion](docs/assurance/completion-log.md#q25rc-construct-switched-packet-execution-from-public-callback-runs), [schedule decisions](docs/assurance/completion-log.md#q25rd-decide-packet-callback-schedules-and-recover-their-exact-observations) and the [two-phase execution](docs/assurance/completion-log.md#q25re-compose-interrupted-packet-entry-and-return-across-the-metadata-boundary) to relate the actual trap policy and compiler to the observed packet entry, return and callback effects. Account for trap work outside the modeled switch.
  - Transport [callback memory effects](docs/assurance/completion-log.md#q25qj-relate-callback-instructions-to-packet-context-effects), [switcher resumption](docs/assurance/completion-log.md#q25qk-resume-packet-execution-across-admitted-callback-programs) and [interleaved execution](docs/assurance/completion-log.md#q25ql-compare-callback-order-at-every-linked-packet-instruction-boundary) to the admitted instruction semantics, trap policy and installed code.
  - Establish the [resumed scalar footprints](docs/assurance/completion-log.md#q25pp-replay-packet-abi-loads-and-owner-selection-on-resumed-memory) for the deployed reader and owner routines, including the saved argument registers.
  - Carry the [guard execution proof](docs/assurance/completion-log.md#q25oc-derive-both-packet-entry-outcomes-from-linked-guard-instructions) from the local instruction model to the qualified compiler and canonical machine.
  - Relate the [linked instruction model](docs/assurance/completion-log.md#q25ng-derive-linked-packet-execution-and-returned-memory-from-instruction-words) and [progress proof](docs/assurance/completion-log.md#q25nh-prove-packet-progress-and-independence-from-prior-register-and-stack-contents) to canonical Sail for arbitrary admitted inputs and link them to the compiler theorem.
  - **Owner** `retained-compiler`
  - Bind the [concrete Clight instance](docs/assurance/completion-log.md#q25mj-instantiate-the-packet-dispatcher-in-q39-clight) to the qualified compiler and show that the target instructions realize the selected calls.
  - **Start** Use the [machine interpretation](#q25am), [concrete resource laws](#q25an) and retained Q35d, M1.2g and Q35j compiler producers.
  - **Check** Prove refinement from the selected Clight representation and purecap ABI through the retained compiler to canonical Sail execution. Cover calls, loops, failure exits and composition. The budget covers residual proof and compatibility work beyond the booked compiler slices.
  - Use PLDI 2025 omnisemantics, OOPSLA 2026 spatial/temporal translation-validation slicing, [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness), and [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) reflective replay.

<a id="q25ap"></a>

- [ ] **Q25ap · Establish contextual security preservation for the release closure** · 18 h, range 10–26 · X
  - Derive the complete [callback inventory](docs/assurance/completion-log.md#q25qh-derive-callback-access-from-live-registers-and-tagged-memory) from the installed switcher. Extend [stack privacy](docs/assurance/completion-log.md#q25qi-keep-private-packet-saves-invisible-to-callback-programs) to the deployed observation policy.
  - Transport [handle retirement and restart](docs/assurance/completion-log.md#q25pr-retire-packet-handles-across-ordinary-and-resumed-calls) across installed callbacks. Protect the allocation counter, saved roots and switcher state governing each new call.
  - Connect the [startup proof](docs/assurance/completion-log.md#q25oy-derive-packet-descriptors-at-the-first-validator-instruction) and [interrupted return](docs/assurance/completion-log.md#q25oz-compose-interrupted-packet-startup-and-validator-return) to the installed caller. Supply the actual switcher policy and exclude every route around the sentry.
  - Bind the [argument checks](docs/assurance/completion-log.md#q25od-refuse-scalar-and-sealed-packet-arguments-before-inspecting-hidden-fields), [sentry setup](docs/assurance/completion-log.md#q25oe-prove-packet-sentry-progress-through-the-first-outgoing-instruction-address) and [interrupted entry](docs/assurance/completion-log.md#q25of-preserve-packet-entry-decisions-through-repeated-callbacks) to the installed sentry. Establish both descriptor decodes and exclude bypasses of the first sentry word.
  - Bind the [register save, cleanup and resume proof](docs/assurance/completion-log.md#q25ns-erase-saved-packet-capabilities-before-resuming-each-interrupted-validator) and [consumer privacy proof](docs/assurance/completion-log.md#q25nk-prove-packet-consumer-privacy-for-arbitrary-instruction-prefixes) to the installed switcher. Establish the complete [authority inventory](docs/assurance/completion-log.md#q25nf-derive-packet-callback-isolation-and-register-restoration-from-reachable-authority), trap policy, tag selection and timing observations.
  - Derive the [caller inputs](docs/assurance/completion-log.md#q25mw-derive-packet-arguments-and-initialization-from-linked-caller-words) and [exact accesses](docs/assurance/completion-log.md#q25mz-check-packet-access-coverage-and-preservation-at-every-prefix) from admitted machine steps for arbitrary installed callers. Prove that the switcher isolates the complete [context authority](docs/assurance/completion-log.md#q25mx-prove-context-separation-through-callbacks-and-restoration), including dormant aliases. Relate [re-entry](docs/assurance/completion-log.md#q25my-prove-joint-publication-for-two-interleaved-packet-calls) to the installed policy. Account for timing and register and stack observations.
  - **Owner** `context-preservation`
  - Bind the [result layout and protected framing observations](docs/assurance/completion-log.md#q25ku-check-result-publication-and-protected-framing-observations) to the installed entry and all corresponding caller observations. Prove the guard premises and raw-entry exclusion on that image.
  - **Start** Use the [machine interpretation](#q25am), [retained compiler theorem](#q25ao) and an independently reviewed contract for observations and adversarial contexts.
  - **Check** Prove authority, confidentiality and contextual preservation at the selected endpoint, including linking, callbacks, leakage and resource assumptions.
  - Accelerate arbitrary-context capability encapsulation and leakage proofs via PLDI 2026 BSD-3-Clause `Cerisier` Iris/Rocq logical relations, single-copy omnisemantics leakage integration, and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).
  - For the packet entry point, identify who establishes descriptor validity before the first metadata read. Prove the calling mechanism excludes invalid descriptors from untrusted linked callers, or qualify an adapter that checks them and charge its runtime costs. In the adapter case, supply an invalid descriptor and check the specified refusal or isolation outcome. [Validator entry contract](docs/language/first-release.md#foreign-entry)
  - The packet layout proof relates framing to backing-byte disjointness for descriptors whose cursor and logical base agree within the arena. Development replay checks the full scalar argument extents, including tail padding. The deployed caller still owes the live capability and initialization premises before metadata loads. [Layout and entry evidence](docs/assurance/completion-log.md#q25ap-establish-contextual-security-preservation-for-the-release-closure)
  - The abstract descriptor law establishes readable fields from the stated entry premises. A truncated bound excludes the required write-permission field. The protected caller or adapter still needs to establish the premises on the exact image. [Descriptor proof](tools/rocq/packet_span_layout.v) · [Foreign entry](docs/language/first-release.md#foreign-entry)
  - The abstract guard proof derives pairwise object separation from the guard's ordered checks under an explicit address limit. The compiled replay distinguishes full guard execution from the bounded refusal path. Connect the guard projections, live caller initialization and decoded spans to the installed sentry, IDL layout and exact linked image, and prove raw-entry exclusion. [Entry evidence](docs/assurance/completion-log.md#q25ap-establish-contextual-security-preservation-for-the-release-closure)
  - The [entry bridge](tools/rocq/packet_entry_bridge.v) derives initialization and span representation from the caller's last writes when both descriptors decode successfully. Bind the store history, decoded capabilities, guard outcome and address bounds to the installed caller before its first metadata read. [Entry evidence](docs/assurance/completion-log.md#q25ap-establish-contextual-security-preservation-for-the-release-closure)
  - `tools/rocq/packet_span_layout.v` now proves 19 zero-axiom theorems under `rocqchk` (adding result-object disjoint write safety, returned-view narrowing authority, writable/packet-origin view refusals, truncated result bounds, misaligned/shifted/writable-packet guard refusals, and the packet `usize` addition bound), and `verify_guard_elf` checks the exact guard and refusal encodings in the linked ELF (`tools/tests/test_holdfast_packet_protected.py`); deployed installation, raw-entry exclusion and exact-image admission remain open. [Layout and guard evidence](docs/assurance/completion-log.md#q25ap-establish-contextual-security-preservation-for-the-release-closure)
  - The compiled development replay checks each retired guard instruction's scalar effects against the caller layout, including role permissions and object ends. It checks the capability call and that both entry outcomes return through its original link. [Guard effect replay](docs/assurance/completion-log.md#q25ap-establish-contextual-security-preservation-for-the-release-closure)
  - `tools/rocq/packet_entry_exclusion.v` (`PacketEntryExclusion`, 9 zero-axiom theorems under `rocqchk`) and `tools/toolchain/packet_entry_audit.py` (`holdfast-parser audit-packet-entry`, [Entry audit controls](tools/tests/test_holdfast_packet_entry_audit.py)) check the 10-case adversarial protected-entry guard matrix in RV64 CHERI ELFs and Sail, `.symtab` raw-entry exclusion (`__holdfast_packet_checked_entry` global, `__holdfast_packet_raw_entry` local) with a `.globl` refusal control, and open deployed installation / `Q35*` / `Q39` / `Q25am`–`Q25aq` blockers. `localize_component_exports` strips CompCert component `.globl` exports before linking behind `__holdfast_packet_checked_entry`, so `audit-packet-entry --ccomp` also passes on FreeHold's Q39 qualified `qual-v2-1` compiler (`72f7895dafb...`, `ccomp_used: true`, `rocq_verified: true`, `sail_executed: true`). [Entry exclusion evidence](docs/assurance/completion-log.md#q25ap-establish-contextual-security-preservation-for-the-release-closure)

<a id="q25aq"></a>

- [ ] **Q25aq · Close TAL and exact-artifact admission for the release closure** · 144 h, range 80–208 · X
  - Check [live allocation](docs/assurance/completion-log.md#q25ub-check-live-packet-allocations-through-caller-teardown) and [spill recovery](docs/assurance/completion-log.md#q25uc-preserve-tagged-packet-spills-across-callback-schedules) with the installed stack capability, caller and switcher.
  - Carry the [decoded control and argument checks](docs/assurance/completion-log.md#q25sf-derive-packet-control-flow-and-frame-limits-from-decoded-instructions) and [resumed frame bound](docs/assurance/completion-log.md#q25sg-recover-protected-packet-frames-after-interrupted-prefixes) to installed sentries, stack authority and trap handling.
  - Establish the [control-flow projection](docs/assurance/completion-log.md#q25mu-prove-control-flow-confinement-in-the-linked-packet-images) and [indirect transfers and tagged saves](docs/assurance/completion-log.md#q25ne-prove-indirect-stack-access-and-spill-integrity-on-every-linked-packet-path) from the admitted instruction semantics and installed sentries. Relate [frame reservations](docs/assurance/completion-log.md#q25mv-bound-simultaneous-packet-stack-frame-reservations) to the installed allocation and trap policy.
  - **Owner** `artifact-admission`
  - **Start** Use the [compiler](#q25ao) and [contextual preservation](#q25ap) theorem interfaces and the existing TAL and image-validation producers.
  - **Check** For each client, compose the TAL/checker soundness proofs with assembly, link and image validation and applicable binary constant-time and resource evidence. Reject stale, changed and malformed artifacts. Publish the validator's independently checked admission receipt as soon as it passes. Close after both clients have exact-source-to-final-byte admission.
  - Pair CCS 2025 Octal/SecSep stack-partitioning TAL rules with `Katamaran` Sail decoding and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness) proof automation.
  - On the release image, exercise an out-of-profile instruction in a reachable error branch that the passing input skips. Require the image checker to identify its address and encoding even when the passing trace agrees with the original. The [local control regression](docs/assurance/compiler-route-contract.md#equivalent-artifact-endpoint) exercises this case on the handwritten scalar controls.
  - The handwritten control's mutated ELF and matching Sail trace are bound in the development receipt. [Local binding evidence](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts)
  - `packet_entry_audit.py` (`holdfast-parser audit-packet-entry`, [Entry audit controls](tools/tests/test_holdfast_packet_entry_audit.py)) and `PacketEntryExclusion.cold_branch_out_of_profile_detected` also verify whole-image scalar-profile compliance on the protected-entry ELF and reject `0x022180d7` (`SCALAR_COLD_BRANCH_WORD`) injected into an untaken refusal branch with exact PC address and encoding while keeping the passing Sail trace identical; full release TAL and exact-image admission remain open. [Cold-branch audit evidence](docs/assurance/completion-log.md#q25aq-close-tal-and-exact-artifact-admission-for-the-release-closure)

<a id="q25ar"></a>

- [ ] **Q25ar · Integrate and recheck prerequisite producer receipts** · 28 h, range 16–40 · X
  - Apply the [protected history replay](docs/assurance/completion-log.md#q25ml-reconstruct-protected-packet-evidence-from-retained-simulator-records) to the installed image when the caller, target and admission evidence are available. Keep the three-case FreeHold handoff at its reviewed scope.
  - **Owner** `producer-receipts`
  - **Start** Identify the revisions of the local and externally supplied producers.
  - **Check** Bind each independently checked receipt to its source closure, canonical model, assumptions, tool versions and target. Replay locally and review applicable user-supplied Host CI and Guest CI verdicts. Missing receipts and skipped or canceled runs leave their guarantees pending. Publish the validator's receipts before the second-client trial. Close when every declared producer and client is covered.
  - Apply the [deployed-claim evidence](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim) at both client endpoints. Substitute a host packet run for deployed evidence. The report must identify missing proofs of descriptor validity before the first metadata read, the packet result and returned-view authority.
  - Regenerate the compiler-backed packet receipt and protected-entry report at the committed pilot revision. Verify the handoff against the tracked source, proof inputs, tools, linked images and replay records. The [handoff commands](tools/README.md#freehold-packet-pilot-replay) describe which inputs each check needs.
  - Before selecting a new pin, obtain independent consumer review of the changed proofs and protected bundle. Recheck the committed producer census, compiler and simulator identities, packet erasure and copy-service law bindings against the [producer receipts](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts).
  - Obtain the pending Q39 and Q43 hosted compiler verdicts. For M7.1, bind the measured switcher, import sentry and caller authority to the installed packet image, prove raw-entry exclusion and obtain exact-image admission. [Development replay](#current-execution)

### Type system and verifier metatheory

[Replay the source rules](docs/assurance/source-theory.md) together with
`holdfast-parser check-source-theory`. Keep the fragment boundaries and
assumptions attached to each theorem when composing them.

**Source soundness.** For the [synchronous release](docs/language/first-release.md#qualification),
prove that every accepted, fully discharged package runs safely and meets its
contract from every represented entry satisfying its preconditions. Include
the stated termination requirements. For each accepted theorem, prove that
its authored conclusion follows from its declared hypotheses in the source
interpretation.

**Completeness.** Prove that the checker recognizes every derivation in each
specified fragment. For contracts, show when semantic validity implies that
a derivation exists. A safe program can fall outside the typing rules.
A valid contract can require a supplied lemma.
[Proof techniques and limits](docs/assurance/verification-strategy.md#meta-proofs-for-typing-and-verification)

For each result, fix the syntax, inputs, independent judgment or semantics,
allowed premises and exclusions before checking the implementation. Prove it
in Rocq for all inputs in scope. Connect the shipping checker to the proved
function or validate its output for each run. Per-run validation establishes
only the direction checked. For a decision claim, also prove termination and
both answers correct. At any budget, distinguish an open goal, ambiguity,
unsupported input and exhaustion from a definitive answer. Prove that each
in-scope decision has a finite sufficient budget and agrees at all larger
budgets. A rejected proof term says nothing about other proofs of its goal.

Replay the exact theorem statements and transitive dependencies with
[search disabled](docs/assurance/workflow-contract.md#proof-search-and-replay-under-change),
`Print Assumptions` and [`rocqchk`](docs/tooling/elaboration-prototype.md#commands-and-acceptance).
Require zero axioms for the source metatheory. Expose primitive and environment
laws as parameters and discharge them for the selected instance. Reject
changed statements, added assumptions and stale evidence. These estimates
cover general proofs beyond the existing instance and correspondence work.

<a id="q25ta"></a>

- [ ] **Q25ta · Decide explicit dependent typing and conversion** · 30 h, range 15–45 · X
  - Extend [scoped equality paths](docs/assurance/completion-log.md#q25wh-validate-scoped-transports-in-elaborated-indexed-branches), [dependent calls](docs/assurance/completion-log.md#q25wi-recover-generic-vector-indices-and-check-dependent-branch-calls) and [simultaneous substitution](docs/assurance/completion-log.md#q25wj-preserve-transported-applications-under-simultaneous-substitution) to the remaining indexed eliminations and polymorphic binders. Prove general open normalization and elaborator correspondence beyond the projected vector fragment.
  - Connect [mixed typing](docs/assurance/completion-log.md#q25vk-decide-mixed-value-and-natural-binders-with-structural-recursion) and [annotation recovery](docs/assurance/completion-log.md#q25vn-recover-nested-annotations-from-an-expected-type) to the elaborator. Extend the proofs to remaining polymorphic binders, indexed data, conversion and normalization of open terms.
  - **Owner** `core-frontend`
  - **Start** Give the [pure core](docs/tooling/elaboration-prototype.md#types-calls-and-proofs) declarative rules for well-formed contexts, exact universe levels, stable indices, opacity, guarded recursion and explicit equality transport. Start with dependent functions and natural indices. Extend the [MiniCore results](docs/extensions/proof-automation-kernel-diversity.md#what-the-verified-checker-proves) only where their premises apply.
  - **Check** Prove substitution, subject reduction, constructor disjointness and injectivity, normalization and uniqueness of normal forms up to binder renaming. Prove canonicity for closed data with transparent computational dependencies, including proofs used in transports. Interpret the rules in the locked foundation and exclude a closed proof of falsehood in the empty theory.
  - Prove bidirectional checking accepts an explicit term at a given type exactly when the declarative judgment holds. Decide definitional equality on well-typed inputs. Cover open terms blocked on variables and opaque heads. Keep the [resident kernel](#q25dk) separate.
  - For [contextual inference](docs/language/first-release.md#contextual-inference), specify which annotations may be removed and prove recovery on that fragment. Show accepted elaborations agree on types up to conversion, obligations and represented behavior. Allow different erased proofs of the same proposition. Replay an indexed match with transport, then change the index, hide the defining equation, supply a conflicting width and exhaust reduction separately.

<a id="q25tb"></a>

- [ ] **Q25tb · Derive execution safety from resource typing** · 8 h, range 4–12 · X
  - Connect [mixed ranges](docs/assurance/completion-log.md#q25xx-decide-mixed-range-acquisition-and-restore-the-original-loan-state), [prefix protection](docs/assurance/completion-log.md#q25xy-protect-caller-loans-through-original-and-erased-call-prefixes) and [recursive exits](docs/assurance/completion-log.md#q25xz-restore-mixed-loans-or-transfer-a-shared-child-on-five-recursive-call-exits) to resolved source spans. Lift [exclusive child access](docs/assurance/completion-log.md#q25yy-decide-access-through-an-exclusive-child-in-a-mixed-loan-table) to typed commands under closing substitutions, fresh handles and opaque calls.
  - Connect [provider execution](docs/assurance/completion-log.md#q25vo-execute-decreasing-opaque-calls-through-compatible-providers), [call grades](docs/assurance/completion-log.md#q25vp-bound-weighted-call-prefixes-and-erase-unused-returns) and [shared chains](docs/assurance/completion-log.md#q25vq-account-for-shared-reborrow-chains-across-opaque-calls) to source derivations. Cover mixed loan modes, overlapping subranges, general dependent demand and the remaining primitives.
  - **Owner** `core-soundness`
  - **Start** Relate [typed configurations](docs/language/core-design.md#judgments-and-interpretations) to values, stores, loan ancestry, unique duties and a disjoint frame. Begin with `CRead` in the [command model](tools/rocq/sync_core.v#cmd_judg_sound). Exhibit a represented read and show why an initialized location missing its backing fails the entry relation.
  - **Check** Prove every typing rule semantically valid under closing substitutions and compatible calls. Derive progress and preservation for every reachable configuration without assuming successful evaluation. Exclude stuck states and unexpected traps. Prove typed results, postconditions, frame preservation, trace bounds and [restoration or transfer on each exit](docs/language/core-design.md#loans-and-control-flow). Derive totality of bounded calls separately from decreasing measures and total primitives.
  - For [natural grades](#q25be), bound consumption on every prefix and account for every exact use or transfer on obligated exits. Keep type demand separate. Prove erasure preserves and reflects observable behavior including writes, errors and cleanup when result demand is zero. Exercise a returned reborrow through an opaque call and block overlapping writes until the last reader closes.

<a id="q25tc"></a>

- [ ] **Q25tc · Prove exact loan, effect and grade analyses on finite inputs** · 4 h, range 2–6 · X
  - Prove graph extraction for the [checked region tables and answers](docs/assurance/completion-log.md#q25yl-replay-raw-region-constraints-and-detect-escapes-through-rebound-locals). Bind intermediate explanation paths and source locations. Connect finite effect facts and [graded core demand](docs/assurance/completion-log.md#q25vr-recover-graded-core-demand-and-check-open-allowances) to the resolved graph and production answers, including all substitutions and type uses.
  - **Owner** `core-frontend`
  - **Start** Fix the [finite graph](docs/language/loan-analysis.md#input-and-composition), edges, issues, subset, kill and liveness facts. Check their correspondence to the resolved program separately. Start with [closure](tools/rocq/loan_semantics.v#polonius_closure_sound), which proves every derivable loan fact is present.
  - **Check** Prove saturation terminates and returns exactly the facts with finite [flow derivations](tools/rocq/loan_semantics.v#polonius_flow). Reject both a missing consequence and a cycle with no issuing event. Show the abstraction covers every concrete path. Precision is relative to the graph rules, including any infeasible paths.
  - Derive the least [helper footprints](docs/language/first-release.md#package-effect-contracts) under the supported call and place substitutions. Prove [natural demand reconstruction](docs/language/first-release.md#default-graded-checking) agrees in both directions with the computation and type rows for explicit allowances. Check a callback write restored before return and an index used only by a later type.

<a id="q25td"></a>

- [ ] **Q25td · Prove that generated obligations suffice for source contracts** · 14 h, range 7–21 · X
  - Extend the [finite caller and provider replay](docs/assurance/completion-log.md#q25wg-bind-bounded-contract-proofs-to-emitted-boolean-functions-and-public-calls) beyond Boolean functions and countdown loops. Prove the source projection and bind resource exits, cleanup and modular obligations to all emitted package goals.
  - Identify [finite evidence](docs/assurance/completion-log.md#q25vs-reconstruct-finite-contract-evidence-in-execution-order) and [provider obligations](docs/assurance/completion-log.md#q25vt-generate-modular-client-obligations-for-ranked-providers) with the actual emitted package goals and their proofs. Check branch coverage against the resolved graph.
  - **Owner** `core-soundness`
  - **Start** Define weakest preconditions over [resource-indexed exits](docs/language/core-design.md#loans-and-control-flow) and the execution semantics of [Q25tb](#q25tb). Start with a guarded access, a call and `Result` propagation. Preserve [clause order](docs/language/reference.md#contracts), snapshots and evaluation order.
  - **Check** Prove the contract for all allowed executions when the declared precondition entails the generated entry condition and every verification condition holds. Include definedness of specifications, guarded arithmetic, calls through public summaries, frames, every exit, loop entry and maintenance, and decreases on each back edge. Separate safety and correctness on return from termination. Derive the contract without assuming the postcondition or a successful run.
  - Bind the actual emitted goals and proofs to the [independent contract and core graph](docs/language/core-design.md#source-and-compiler-boundary). Remove the cleanup goal on an error path, swap a guard and reuse a stale snapshot. Reject each even if every remaining term checks.

<a id="q25tf"></a>

- [ ] **Q25tf · Decide the arithmetic refinement fragment** · 10 h, range 5–15 · X
  - Extend [scoped coverage](docs/assurance/completion-log.md#q25vw-prove-arithmetic-coverage-from-scoped-bounds-and-defined-premises) and [per-clause replay](docs/assurance/completion-log.md#q25vx-replay-emitted-word-equations-and-residual-scalar-clauses) to the complete production refinement and certificate vocabulary. Prove the projection from resolved terms and hypotheses.
  - **Owner** `core-frontend`
  - **Start** Freeze separate [linear arithmetic](docs/language/core-design.md#refinement-effects-and-staging) and fixed-width fragments. Give source semantics to scoped premises, natural bounds, static congruences, casts, signedness and partial-operation guards.
  - **Check** Prove translation preserves and reflects satisfaction. Give each fragment a terminating reference decision procedure producing a checked proof or a countervaluation validated against the original formula. Cover integer rounding, signed overflow and a changed width. A countervaluation to a condition alone need not describe a reachable input.
  - Prove [certificate replay](docs/assurance/verification-strategy.md#certificate-producing-smt) sound for the original goal even with untrusted preprocessing. Check a malformed certificate and an exhausted search. Keep bounded tactics, mixed theories and optional [solver distribution](#q25ff) outside the completeness claim.

<a id="language-core-proposals"></a>

### Supported-release implementation

<a id="q25as"></a>

- [ ] **Q25as · Prove the synchronous core interpretation and composition laws** · 48 h, range 29–67 · X
  - **Owner** `core-soundness`
  - Instantiate [execution safety](#q25tb) and [contract soundness](#q25td) with the same inhabited carrier, call laws and exit predicates. Supply these laws to the [composed fixture](#q25av) and release library proofs. Keep the narrower packet proof available independently.
  - The [guarded source replay](docs/assurance/completion-log.md#q25kt-derive-erased-packet-execution-and-caller-access-from-stored-inputs) derives the validator inputs from one write history. The [Clight entry](tools/toolchain/PacketClightEntry.v#guarded_validator) constructs both spans and descriptors from that history. Obtain the history from the installed caller and interpret the returned rights in the admitted carrier.
  - **Start** Use the [concrete resource laws](#q25an) and the admitted interpretation of the elaborated image.
  - **Check** Prove substitution, preservation, phase separation, authority and effect composition, and loan restoration on every exit. Show which facts survive a write. [Core obligation matrix](docs/language/core-design.md#proof-obligations-and-proposed-work-packages) and [borrow-analysis rules](docs/language/core-design.md#borrow-analysis-promotion).
  - Discharge residual machine-connected core lemmas with `Diaframe`, [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness), and [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations).
  - Prove [inline proof isolation](docs/language/core-design.md#inline-proofs-and-runtime-state) with initialization, ownership, loan and verdict duties in the judgment. Replay a caller with a real initializer and its proof-only neighbor. An independently checked postcondition of the initializer must confer no runtime write on the second caller.
  - In the synchronous core, erasing a proof-only prefix preserves evaluation. Rocq compares the original and proof-instrumented returned-view commands for every initial signature, store and duty state. An extra runtime read refuses even when the final store matches. Connect these model terms to the deployed interpretation. [Erasure controls](docs/assurance/completion-log.md#q25as-prove-the-synchronous-core-interpretation-and-composition-laws)
  - The [span proof](docs/assurance/completion-log.md#q25ii-relate-elaborated-packet-spans-to-arena-bytes-and-caller-loans) relates each elaborated exit to its destination writes, preserved packet backing and caller actions in the abstract byte bank. Supply the bank laws and initialization from the admitted machine.
  - The successful packet model transfers the shared loan's restoration duty to the caller. Connect the returned loan, the caller's read and close, and subsequent owner write to the concrete returned capability. [Caller restoration evidence](docs/assurance/completion-log.md#q25as-prove-the-synchronous-core-interpretation-and-composition-laws)
  - Rocq audits 18 [core theorems](tools/rocq/sync_core.v) with zero axioms, covering phase separation, inline proof isolation and erasure, initialization, authority, effects, restoration, write frames, snapshot invalidation, substitution and access through a returned shared loan. The [caller proof](tools/rocq/packet_caller.v) connects the five authored exits to immediate destination reuse on refusal or reuse after the last loan closes on success. Instantiate its byte and authority projections on [Q25am](#q25am) and [Q25an](#q25an). [Packet controls](tools/tests/test_holdfast_core_soundness.py)

<a id="q25at"></a>

- [ ] **Q25at · Qualify checked synchronous frontend correspondence** · 8 h, range 5–11 · I
  - **Owner** `core-frontend`
  - For release coverage, compose [typed elaboration](#q25ta), [resource analyses](#q25tc), [obligation generation](#q25td) and [arithmetic](#q25tf) on one source closure. Bridge the [token parser](docs/tooling/parser.md#checked-parser-boundary) to the actual bytes, resolved declarations and checked core, including every inserted proof and erased step.
  - Prove that the checker accepts a fully annotated command with supplied evidence exactly when the corresponding judgment is derivable. Relate each checked theorem to its authored hypotheses and conclusion. Reject a well-typed term for a different contract.
  - **Start** Use the [core-law interfaces](#q25as) and existing checked parser and elaborator, including mathematical elaboration, owned loans and effects.
  - **Check** Implement and independently qualify correspondence between the exact `SourcePackage`, its interpreted core and frontend erasure. Check resolution, reconstruction and arithmetic, loan, capture and effect derivations. For every partial word operation in the qualified subset, bind the guard proof to its source span, checked operand representation and emitted primitive. Report unknown facts and exhausted analysis budgets. Publish the checked validator subset as soon as it passes. For release qualification, compare inferred and explicit clients at the same interpretation and artifact endpoint, covering literal boundaries, ambiguous instances and unstable indices. [Contextual inference](docs/language/first-release.md#contextual-inference).
  - Use [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) clean-room reflective SMT replay and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness) for whole-frontend correspondence obligations.
  - The packet C lowerer checks the public borrowed entry and result ABI and fixed error discriminants. Kernel-checked source correspondence remains open. [Packet ABI controls](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The packet receipt checks the five emitted result returns against checked control-flow paths. The successful path projects a read-only slice of the destination, and the four error paths export no borrowed view. [Return evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The packet receipt binds an independent classifier of the elaborated validator, framing preservation and the accepted view's extent and permissions. The parser-to-core and erased implementation correspondence remains due. [Source proof evidence](docs/language/first-release.md#qualification-and-receipt-binding)
  - The packet C lowerer checks scalar operator representations and refuses unsupported operators and structural equality. The validator and all seven control C sources are byte-identical to the prior emission. [Scalar operator controls](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Packet lowering refuses repeated runtime binding names before incompatible scalar widths can share a C local. The sibling-branch control and its renamed neighbor check the refusal and passing behavior. [Binding control](tools/tests/test_holdfast_first_slice.py#_packet_sibling_bindings_keep_representations)
  - The [word-equation replay](docs/tooling/elaboration-prototype.md#commands-and-acceptance) covers guarded operations on wider symbolic operands. Fifteen independent consumer equations replay against their source-span theorems, including signed addition and subtraction with symbolic bounds. Whole-frontend correspondence remains open. [Arithmetic evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence).
  - Constructor index equalities remain available through contextual lambda bodies, conditionals and nested matches. Indexed branches transport values in either direction. The composed Span replays check exact-graded calls over borrowed bytes, branch-specific indexed selection and the caller's post-state. [Mathematical replay](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Under the constructor equality `stored == n`, the frontend transports length `n + (stored + stored)` to `stored + (n + n)`, including inside nested callbacks. The same conversion fails for independently chosen indices. [Indexed elimination](docs/tooling/elaboration-prototype.md#values-and-control-flow) · [Index transport controls](tools/tests/test_holdfast_index_transport.py)
  - All 23 word operations in the [copy service](examples/copy_service.hf) replay without axioms [at both word widths](docs/assurance/completion-log.md#arithmetic-replay-at-both-word-widths). Bind the selected width to the target and emitted operations.
  - Across a locked interface, instantiate public guarantees at their declared arguments, discharge each premise with a proof in scope, and replay the resulting term with the implementation opaque. Cover a result that is itself callable. Changing an argument to that returned function cannot supply evidence for the producer's precondition. [Package proof composition](docs/tooling/elaboration-prototype.md#client-upgrade-replay) The locked mathematical fixture replays both opaque calls and the returned callable. Its isolated control refuses when the returned callable's argument meets a premise that the producer's argument violates. [Locked-client evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence).
  - [Pattern test scope](docs/language/surface-grammar.md#pattern-test-scope) in implications replays the consequent under successful antecedent bindings. The native controls refuse a binding under disjunction and a reference outside the implication. [Pattern scope evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence).
  - Extend inline proof reconstruction over the release arithmetic fragment. Replay a bound that follows from a branch guard and its negated neighbor against that exact path, including strict comparisons. When reconstruction runs out of evidence, report the outstanding proposition at the assertion and allow an explicit lemma to supply it. [Kernel boundary](docs/tooling/elaboration-prototype.md#commands-and-acceptance)
  - Inline assertions replay ordinary `Nat` comparison guards on their branches, join scoped bounds by transitivity and preserve the order under common addends. The controls refuse a changed guard, different addends and a fact reused past a join. An exhausted search reports the outstanding proposition, and an explicit proof replays under the same limit. Wider release arithmetic remains open. [Arithmetic evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence).
  - Scoped `Nat` comparisons also cancel shared offsets on either side of addition, including bounds obtained from false guards. [Cancellation replay](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Inline `Nat` assertions can also replay exact weighted combinations of scoped inequalities. [Affine reconstruction](docs/tooling/elaboration-prototype.md#commands-and-acceptance) · [Qualification evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Scoped Boolean facts from stable match aliases and explicit equality-driven match specialization replay in the supported assertion fragment. [Refinement evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The packet binding joins all three `usize` additions and their operands and C expressions to six checked source equations. The [Clight replay](docs/assurance/completion-log.md#q25ih-prove-packet-guard-evaluation-and-checksum-byte-addressing-in-clight) also covers the length and checksum guards and selected byte address. The [typed declarations](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence) supply the temporary identifiers. The [conditional call proof](tools/README.md#packet-clight-call) returns the selected byte to the caller. The validator calls the loop and branches on the result under the guard and external operation premises. The [successful return](docs/assurance/completion-log.md#executing-the-packet-copy-and-successful-return) now covers the payload copy and publication. Bind the [observed program and operation model](docs/assurance/completion-log.md#packet-entry-and-typed-operation-semantics) to the qualified compiler and the history to the installed caller. [Q25ix](docs/assurance/completion-log.md#q25ix-prove-the-clight-checksum-call-and-validator-decision)
  - `tools/rocq/frontend_correspondence.v` (`FrontendCorrespondence`, 11 audited theorems / 18 total theorem/lemma declarations, 0 axioms under `rocqchk`) and `tools/toolchain/frontend_correspondence.py` (`holdfast-parser check-frontend-correspondence`, [Frontend correspondence tests](tools/tests/test_holdfast_frontend_correspondence.py)) check `SourcePackage` digest binding, inferred-vs-explicit client equivalence at C11/CompCert endpoints, partial word guard coverage, and 10 negative controls; whole-frontend and target machine correspondence remain open. [Frontend correspondence evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - `tools/rocq/packet_authored_core.v` (`PacketAuthoredCore`, 9 zero-axiom theorems) and `tools/toolchain/packet_source_core.py` (`holdfast-parser check-packet-source-core`, [Packet source-core controls](tools/tests/test_holdfast_packet_source_core.py)) mechanically extract [first_slice.hf](examples/first_slice.hf), check all 5 exit paths, protocol scrubbing, proof-erased C11 equivalence, and all 3 `usize` addition guard sites via generated `PacketAuthoredBinding` (8 zero-axiom theorems under `rocqchk`) with 14 refusal controls. Constructive minimal-CIC prelude lemmas (`holdfast_int_min_le`, `holdfast_int_le_max`, `holdfast_int_le_antisym`, `holdfast_int_from_le_mono`, `holdfast_int_from_lt_mono`, `holdfast_int_from_le_max` in `tools/toolchain/elaborate_types.py`) and extended `FixedWidthIntOrderProver` (`tools/toolchain/proof_certificates.py`, [Fixed-width inline arithmetic controls](tools/tests/test_holdfast_fixed_width_inline_arith.py)) discharge concrete literal chaining, width min/max bounds, unsigned widening bounds/monotonicity, and `!=` contradictions with zero-axiom Rocq 9.3.0 + `rocqchk` replay. [Source-core and fixed-width evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The bounded source projection validates the four packet classifier guards and the successful returned view before replaying the generated binding. [Packet projection evidence](docs/assurance/completion-log.md#q25ft-qualify-packet-classifier-guard-and-returned-view-projection)
  - The success-path projection checks the ordered header assignments and the payload helper's call, slice bounds and copy extent. [Packet copy projection](docs/assurance/completion-log.md#q25fu-qualify-packet-header-and-payload-copy-projection)
  - The checksum projection checks the authored seed, loop range, strict payload guard, byte read, XOR update and accumulator return. [Packet checksum projection](docs/assurance/completion-log.md#q25gc-qualify-packet-checksum-helper-projection)
  - The authored core derives the checksum decision from the packet bytes. Rocq checks the payload extent and relates the elaborated checksum helper to the independent classifier's fold. Whole-frontend and deployed correspondence remain open. [Packet checksum evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The authored core derives the length decision from the packet byte widened to `usize` and checks the payload limit and both span extents. Rocq establishes agreement with the bounded classifier and read and payload bounds. The projection refuses checksum evaluation before the length guard. [Packet length evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The authored core derives the magic and flag decisions from packet bytes and the checked source comparisons. Rocq proves that their offsets are in bounds after framing, given the represented packet extent. The readiness handoff binds the projected sites and refuses changed or omitted header evidence. [Packet header evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The authored core projects the framing guard's destination and packet length limits and the disjointness call. Rocq relates that decision to the reference framing test and proves that admitted spans have disjoint backing bytes under the arena representation premises. The handoff binds the three source sites. [Packet framing evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The authored core binds the destination fill's offset, extent and byte. Rocq checks the zeroed work area and unchanged destination suffix on protocol refusal. [Packet scrub evidence](docs/assurance/completion-log.md#q25gm-qualify-the-authored-packet-work-area-scrub)
  - The authored core projects the four header writes and exact payload copy from eight source sites. Rocq checks the accepted destination against the reference bytes, including padding and the unchanged suffix, and proves the extent bounds. [Packet copy evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The authored core binds the successful return's slice and read-only conversion. Rocq checks that the view covers the copied payload from the destination at offset four, reads exactly the copied bytes, and exposes no bytes beyond its extent. Every rejected path returns no view. [Packet returned-view evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The projected packet instructions and the elaborated validator agree on the full return value and destination state. The five-exit classifier consumes this equality. General erasure and target correspondence remain open. [Composed source proof](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The packet erasure audit compares operands, arguments and control structure for the validator and its three helpers. For the neighbor with six inserted proof statements, Rocq proves equality of all four elaborated functions and all three mutable-argument post-states. Same-shape runtime edits refuse. Parser correspondence and general erasure remain open. [Erasure evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Rocq parses the four byte reads and the length conversion that feed the packet guards. Their names and offsets must agree with the validator projection. [Guard input evidence](docs/assurance/completion-log.md#q25hg-qualify-parsing-of-the-packet-guard-input-bindings)
  - Rocq parses the exact authored destination scrub and four ordered header assignments and checks equality with the projected writes, resolving header values through the checked guard input offsets. The handoff binds all five statement spans and byte sequences and the theorem inventory. [Destination write evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Rocq parses all five validator return statements in source order and checks the four error constructors, the copied count and the read-only destination view against the bounded projection. The handoff binds their ordered statement spans, bytes and theorem inventory. [Return syntax evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Rocq parses the complete checksum and payload-copy helper bodies and the two validator call statements. The proof checks seed, loop guard and read offset, copy slices and count, borrow modes and the call order against the projected operations. [Helper syntax evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Rocq checks the complete validator body against 21 ordered source fragments and parses the error union, returned record and three function signatures through their declared effects. It parses all 15 entry requirements for those functions, recognizes the validator's ten ordered guarantees and proves that the entry permissions and checked guards supply the two helpers' requirements. [Validator source evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The file proof resolves the validator and its helpers before and after theorem erasure. The [contract proof](tools/rocq/packet_contract.v) checks the ten guarantees on the surviving execution. Reducing the specification's payload limit alone breaks [outcome agreement](tools/rocq/packet_outcome_syntax.v). The [loop and scenario proofs](docs/assurance/completion-log.md#q25hr-reconstruct-packet-loop-annotations-and-scenario-assertions) establish progress, write coverage, destination agreement and view assertions. Connect the checked operations to lowering semantics. [File evidence](docs/assurance/completion-log.md#q25hv-join-the-checked-packet-file-to-execution-after-theorem-erasure)
  - The complete Clight checksum function agrees with the extracted source and the elaborated helper under the recorded memory, argument and external operation premises. The [validator decision](tools/README.md#packet-clight-decision) connects the call result to its checksum test. [Q25ip](docs/assurance/completion-log.md#q25ip-prove-the-complete-packet-checksum-loop-in-clight)

<a id="q25cd"></a>

- [ ] **Q25cd · Qualify two-phase receiver borrowing for the first release** · 24 h, range 12–36 · X
  - **Owner** `two-phase-borrow`
  - **Start** Use the [core loan laws](#q25as), [checked frontend](#q25at) and [retained lowering interfaces](#q25az) as their relevant results become available.
  - **Check** Interpret and lower the [receiver phases](docs/language/core-design.md#two-phase-receiver-borrows). Run the [receiver qualification cases](docs/language/loan-analysis.md#two-phase-receiver-trial) through checked source correspondence and lowering. Replay argument order, activation, cancellation and restoration, including the first conflicting access in nearby invalid cases.
  - CFG reservation/activation analysis (`tools/toolchain/loans.py`) and mathematical Rocq replay cover computed receivers, side-effecting argument evaluation, failure before activation, and conflicting-mutation negatives ([Two-phase receiver replay](tools/tests/test_holdfast_loan_returns.py#_two_phase_receiver_replay)).
  - The [receiver replay](docs/assurance/completion-log.md#q25ko-replay-receiver-activation-and-cancellation-through-checked-lowering) links the checked source paths to C11 and CompCert emission. Establish the resource interpretation and machine correspondence for these paths on the selected target.
  - Fixed-field compound receiver views preserve a disjoint loan and update only the selected fields. Qualify indexed and mixed-mode footprints on an independent client when required. [Compound receiver evidence](docs/assurance/completion-log.md#q25cd-qualify-two-phase-receiver-borrowing-for-the-first-release)
  - `tools/rocq/two_phase_lowering.v` (`TwoPhaseLowering`, 8 zero-axiom theorems under `rocqchk`), `tools/toolchain/two_phase_lowering.py` (`holdfast-parser check-two-phase-lowering`), `tools/toolchain/sync_lowering.py` two-phase lowering with `two_phase_calls` receipts, 4 negative conflict controls, `-O0`/`-O2` C11 and FreeHold CompCert 3.17 assembly (`188` lines without `-fstruct-passing`), plus [Two-phase lowering controls](tools/tests/test_holdfast_two_phase_lowering.py) pass locally; external [Q25am](#q25am)–[Q25aq](#q25aq) remain open. [Lowering evidence](docs/assurance/completion-log.md#q25cd-qualify-two-phase-receiver-borrowing-for-the-first-release).

<a id="q25av"></a>

- [ ] **Q25av · Qualify the composed synchronous fixture and repair protocol** · 48 h, range 32–64 · X
  - **Owner** `core-repair-trial`
  - **Start** Use the [core laws](#q25as), [checked frontend](#q25at) and [concrete resources](#q25an).
  - **Check** Use the supplied primitive laws to construct an inhabited `PreparationOpen` fixture and its total `finish` transition. Run the independently reviewed invalid neighbors. Measure replay, review and repair after a semantic change, a preserving refactor and a representation change. [Composed fixture](docs/language/core-design.md#composed-qualification-fixture).
  - `tools/rocq/prepare_and_inspect.v` (`PrepareAndInspect`, 7 zero-axiom theorems under `rocqchk`), `tools/toolchain/core_repair_trial.py` (`holdfast-parser run-repair-trial`) with an independent behavioral oracle, 13 intended negative neighbors, 3-scenario repair measurements, and compiled Rocq scenario replay, plus [Repair trial controls](tools/tests/test_holdfast_core_repair_trial.py) pass locally; concrete CHERI target admission remains open. [Partial evidence](docs/assurance/completion-log.md#q25av-qualify-the-composed-synchronous-fixture-and-repair-protocol).

<a id="q25aw"></a>

- [ ] **Q25aw · Qualify represented scalar and text library behavior** · 10 h, range 8–12 · I
  - **Owner** `runtime-primitives`
  - **Start** Use the [accepted validator](#q25ba), [checked frontend](#q25at), [concrete resource interfaces](#q25an) and fixed target and ABI.
  - **Check** Publish representations and laws for the existing integer, UTF-8, raw-string, `TextBuilder` and `Format` definitions for [general lowering](#q25az). Join its per-operation receipts for runtime acceptance. Verify alias identity, arithmetic and conversions, malformed text, exact fit and exhaustion, instance selection, receiver-loan conflicts and static/runtime agreement. [Primitive semantics](docs/language/first-release.md#primitive-semantics) and [bytes and text](docs/language/first-release.md#bytes-and-text).
  - Automate fixed-width bitvector/arithmetic primitive replay via [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) certificates and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).
  - The [span-backed counter](examples/systems/WordCountSpans.hf) exercises the [mathematical example](examples/systems/WordCount.hf) with overwritten inputs, zero-copy hits at capacity and unchanged storage on refusal. Join the [represented ownership libraries](#q25ay) and bind the [split-input UTF-8 check](docs/assurance/completion-log.md#ordered-utf-8-summaries) to the installed caller and its immutable loan. [Q25jc](docs/assurance/completion-log.md#q25jc-check-a-span-backed-word-counter-against-an-ordered-dictionary)
  - The [primitive checks](tools/tests/test_holdfast_runtime_primitives.py) cover the scalar and text models and their C11 boundary cases, including exact decimal output for every `u8`. Release qualification still requires [Q25ba](#q25ba), [Q25an](#q25an) and [Q25ao](#q25ao). [Kernel and C11 evidence](docs/assurance/completion-log.md#q25aw-qualify-represented-scalar-and-text-library-behavior)
  - Local TextBuilder replay checks malformed UTF-8 refusal with full state preservation, followed by an exact-fit append of valid text. [UTF-8 append evidence](docs/assurance/completion-log.md#q25ge-qualify-malformed-utf-8-refusal-in-the-local-text-builder)
  - The C11 lowerer commits a complete formatted append only after it fits. A late capacity refusal preserves the represented backing bytes and length. [Interpolation evidence](docs/assurance/completion-log.md#q25gj-qualify-backing-rollback-for-lowered-text-interpolation)
  - Lowered interpolation evaluates each hole once in source order, including after capacity exhaustion, and preserves the builder's bytes and length on refusal. [Hole evaluation evidence](docs/assurance/completion-log.md#q25gn-qualify-interpolation-hole-evaluation-on-capacity-refusal)
  - C11 interpolation follows checked resolution when a local scalar shadows a module string constant. The replay checks the raw UTF-8 prefix, exact fit and capacity refusal. [Binding evidence](docs/assurance/completion-log.md#q25gt-qualify-checked-name-resolution-in-lowered-text-interpolation)
  - Symbolic bytes use default or explicit decimal formatting. Checked terms and compiled output agree at digit-count and capacity boundaries. [Decimal interpolation evidence](docs/assurance/completion-log.md#q25hb-qualify-symbolic-byte-decimal-interpolation-across-proof-and-c11)
  - Binary byte formatting preserves the builder on exhaustion and agrees with the checked text at every digit-count boundary. [Binary interpolation evidence](docs/assurance/completion-log.md#q25hi-qualify-symbolic-binary-byte-interpolation-across-proof-and-c11)
  - Lowercase and uppercase hexadecimal byte interpolation agree with independent output at every `u8` value, including padding, exact fit and capacity refusal. [Q25jk](docs/assurance/completion-log.md#q25jk-qualify-symbolic-byte-hexadecimal-interpolation)
  - Symbolic `i32` and `i64` interpolate in decimal, including both signed minima. The checked text and C11 agree at digit boundaries and on exact fit and backing preservation. [Q25jq](docs/assurance/completion-log.md#q25jq-qualify-symbolic-signed-decimal-interpolation)
  - Symbolic `u16`, `u32`, `u64` and `usize` interpolate in decimal, including digit transitions and maxima. The checked text and C11 agree on exact fit and backing preservation. [Q25ju](docs/assurance/completion-log.md#q25ju-qualify-symbolic-unsigned-decimal-interpolation)
  - Symbolic `i8` and `i16` interpolate in decimal, and `u16`, `u32`, `u64` and `usize` interpolate in binary (`:b`) and hexadecimal (`:x`/`X`) with exact fit, rollback and signed non-decimal refusals. [Q25jy](docs/assurance/completion-log.md#q25jy-qualify-symbolic-small-signed-decimal-and-unsigned-radix-interpolation)
  - C11 construction uses the elaborated builder capacity and refuses capacities outside its inline layout. The local replay checks fit, length and the emitted initializer receipt. [Q25kk](docs/assurance/completion-log.md#q25kk-preserve-checked-textbuilder-capacity-in-c11-lowering)

<a id="q25ay"></a>

- [ ] **Q25ay · Qualify represented sequence and ownership libraries** · 78 h, range 52–104 · I
  - **Owner** `runtime-ownership`
  - **Start** Use the [accepted validator](#q25ba) and published [primitive](#q25aw), [concrete resource](#q25an) and [core-law](#q25as) interfaces.
  - **Check** Reuse `Seq`, `Slots`, iterators and selective invariant lifting. Publish represented laws and generic clients covering initialized and vacant ranges, restoration on every exit, bounded iteration and tag-preserving copy into vacant slots followed by ownership transfer. At capacities 4 and 10⁹, require equal obligation counts and the same proof and certificate structure after substituting the capacity literal. Reject per-element unfolding or certificates. Replay both within the declared time and output budgets. Join [general lowering](#q25az) receipts per operation for runtime acceptance. [Ownership libraries](docs/language/first-release.md#ownership-libraries) and [capacity qualification](docs/language/first-release.md#qualification).
  - Discharge machine-connected container/relocation joins with `Diaframe`, [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations), and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).
  - Candidate for a conditional held-out library trial: the [packed bitset](docs/assurance/workflow-contract.md#packed-bitset-qualification-trial) exercises dependent domain bounds, selective invariant lifting, an erased extensional set model and one-pass mutable union with an exact change result. If commissioned, use [scalar laws](#q25aw), [checked frontend facts](#q25at) and [represented lowering](#q25az); use [Q25cf](#q25cf) for a selected carried-loan shape and [Q25dg](#q25dg) if redundant-check elimination is selected. Compare indexed and idiomatic paired iteration at the same evidence endpoint. Freeze the consumer, scope, budget and stop threshold before opening the trial; price missing rules separately. This is not a new first-release acceptance gate.
  - Replay [the element-loan and relocation pair](docs/language/first-release.md#ownership-libraries) against the represented slots. Identify both access sites when a live element loan blocks the move, and preserve the value copied before relocation in the accepted case.
  - The [streaming checksum example](docs/language/first-release.md#sequence-models-and-iteration) checks history erasure and native chunk partitions against an independent oracle. Its general partition law replays on the Rocq model. [Sequence-library evidence](docs/assurance/completion-log.md#q25ay-qualify-represented-sequence-and-ownership-libraries)
  - The [bounded paired sort](docs/language/first-release.md#bounded-paired-sort) exercises sortedness and pair preservation with duplicate keys. A key-only sort passes the ordering check and fails the pair check. [Sequence-library evidence](docs/assurance/completion-log.md#q25ay-qualify-represented-sequence-and-ownership-libraries)
  - The [represented settings caller](docs/assurance/completion-log.md#represented-settings-and-provider-replacement) checks both spans, returned access, comparison counts and named locals on two host builds. Establish the target ABI, stack and backing-store bounds against the [public specification](docs/language/first-release.md#public-standard-library).
  - Lowered slot and span disjointness agrees with the half-open range model for empty, touching and high-address extents. Slot receipts identify the emitted specialization and its disjointness theorem. [Extent qualification](docs/assurance/completion-log.md#q25hf-qualify-represented-slot-and-span-disjointness)
  - The ownership producer audits 14 theorems without axioms and compares the proof structure at capacities 4 and 10⁹. Its element-loan and relocation cases include C11 execution and three fault controls. Represented release qualification still requires [Q25ba](#q25ba), [Q25an](#q25an) and [Q25ao](#q25ao). [Ownership controls](tools/tests/test_holdfast_runtime_ownership.py) · [Capacity and relocation evidence](docs/assurance/completion-log.md#q25ay-qualify-represented-sequence-and-ownership-libraries)

<a id="q25az"></a>

- [ ] **Q25az · Qualify general synchronous lowering through the retained route** · 112 h, range 64–160 · I
  - **Owner** `runtime-lowering`
  - **Start** Use the [accepted validator](#q25ba), [frontend correspondence](#q25at), published [primitive](#q25aw) and [ownership](#q25ay) representation laws and the [retained compiler theorem interface](#q25ao).
  - **Check** Extend validator-specific lowering to the declared synchronous release subset. Check the represented-core-to-Clight mapping and source maps for calls, branches, loops, errors and resource exits against independent outputs. Reuse frontend and backend theorems, refuse unsupported constructs explicitly and publish a runtime receipt for each library operation.
  - `tools/toolchain/sync_lowering.py` (`holdfast-parser lower-sync`) and [Sync lowering CLI controls](tools/tests/test_holdfast_sync_cli.py) implement general synchronous C11/Clight lowering over checked `CheckedElaboration` representations, `source_map`, schema-1 per-operation receipts, `using` reverse-order cleanup, `assert`/`proof` erasure, and explicit refusals; external [Q25ba](#q25ba), [Q25an](#q25an), and [Q25ao](#q25ao) remain open. [Partial evidence](docs/assurance/completion-log.md#q25az-qualify-general-synchronous-lowering-through-the-retained-route).

<a id="q25ba"></a>

- [ ] **Q25ba · Accept the synchronous component at the exact-artifact endpoint** · 72 h, range 36–108 · X
  - **Owner** `holdfast-first-slice`
  - **Start** Use the [authored validator](examples/first_slice.hf), its existing narrow lowering and independently checked first-client core, machine, compiler, security and admission receipts.
  - **Check** Bind the exact source, source correspondence, existing proof and deployed image bytes to those receipts. Require deployed evidence for the packet result and bytes on each exit, descriptor validity before the first metadata read, and returned-view authority. Check independent expected outputs, aliasing and restoration, wrong operations, stale inputs and corruption. [First-slice qualification](docs/language/first-release.md#first-slice-qualification) · [Deployed claims](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
  - Establish the premises of the [Clight proofs for all five exits](#current-execution). Connect the [opaque caller's outcome law](tools/tests/test_holdfast_packet_outcome.py), destination and suffix guarantees and restored caller permissions to the deployed image.
  - Recheck the nine frozen calls against the [entry and return contract](docs/language/first-release.md#qualification-and-receipt-binding). Cover error precedence, descriptor reads before backing access, complete byte footprints, live stack and register transfers, and return through the original tagged sentry. [Development evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)

<a id="q25bb"></a>

- [ ] **Q25bb · Run the independent package and developer-value trial** · 80 h, range 48–112 · X
  - **Owner** `holdfast-package-trial`
  - **Start** Use the independently selected copy-service client and its frozen public observations. Run the trial once the [validator](#q25ba), [packages](docs/assurance/completion-log.md#q25ax-implement-locked-package-and-build-closure), represented-library runtime receipts and [general lowering](#q25az) are ready.
  - **Check** Exercise imports, instances, receiver snapshots, partial initialization, exhaustion and resource-returning success and error exits. At the same endpoint, measure annotations, first useful diagnostic, checking latency, review, repair and target costs for a contract change, a preserving refactor and a representation change using explicit Rocq relations. Obtain this client's own admission receipt before acceptance. [Adoption protocol](docs/assurance/workflow-contract.md#first-release-qualification-and-adoption).
  - **Before adapting the client** Obtain the hosted Q39 compiler and Q43-ii reuse verdicts. Authenticate the installed baseline image and its capability wiring, and obtain exact-image admission evidence including Q2c. Freeze the qualified image, producer, benefit thresholds and per-class resource and timing envelopes. These include qualified per-case cycles and installed per-class storage peaks. [Copy-service admission](https://github.com/symbiogenesis/FreeHold/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/docs/implementation/contracts/production-admission.md#first-case-eligibility-and-consumer-disposition)
  - **Frozen source baseline** Use the existing serialized FreeHold copy-service client at [`498127d6`](https://github.com/symbiogenesis/FreeHold/tree/498127d6be3d1a70581ba4a9cc025c2d923e66f7). Its [public C interface](https://github.com/symbiogenesis/FreeHold/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/copy-service/include/vos_copy_service.h) supplies quiescent generation initialization, submit and take. Use the [Gallina reference](https://github.com/symbiogenesis/FreeHold/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/proofs/CopyRingService.v), [ring declaration](https://github.com/symbiogenesis/FreeHold/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/interfaces/ring-reference.json) and [fixed controls](https://github.com/symbiogenesis/FreeHold/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/copy-service/test/fixed_controls.h) to freeze FIFO order, the staged source snapshot, initialized output prefix and untouched suffix, and unchanged caller outputs for empty, full, stale-generation, duplicate and too-small refusals. Keep the 64-slot capacity, 256-position wire index and declared operation payload bounds. Preserve the caller's two disjoint views across submit and take. The overlapping sibling must fail the caller check because the existing C contract requires disjoint extents.
  - Use the same [scalar purecap adapter and layout](https://github.com/symbiogenesis/FreeHold/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/copy-service/README.md#scalar-target-comparison) on both routes. Hold the existing concurrency and notification adapters fixed outside the serialized trial. Apply the [predeclared accounting and decision thresholds](docs/assurance/workflow-contract.md#accounting-and-decision-thresholds) at the matched endpoint. The target campaign gives finite comparison evidence.
  - The [independent caller](tools/tests/fixtures/q25bb-copy-client.c) freezes the public observations and the disjoint and overlapping caller inputs. The native replay at the frozen FreeHold revision passes and rejects changes to the payload boundary, staged prefix, untouched suffix and refusal output. [Partial evidence](docs/assurance/completion-log.md#q25bb-run-the-independent-package-and-developer-value-trial).
  - The [copy-service acceptance cases](examples/copy_service.cases.toml) group local native observations, cold proof replay and the overlapping-loan refusal. Use the [package case runner](docs/tooling/tooling-protocols.md#package-owned-acceptance-cases) from the same checkout as the package inputs.
  - Use rule-qualified reject cases for checked loan and contract controls where the producer publishes a stable identifier. Require a wrong-rule neighbor at the same site to fail the case. [Rule matching evidence](docs/assurance/completion-log.md#q25ke-match-package-reject-cases-to-checker-rules)
  - Repeat the [copy-service replay](tools/README.md#copy-service-trial-replay) against the [reviewed baseline](docs/assurance/completion-log.md#q25bb-run-the-independent-package-and-developer-value-trial). Check live request IDs across wrap and reuse, transfer of only the accepted payload, and preservation of staging and caller buffers on refusal. Compare the target exits, executable bytes and public ABI offsets at both placements.
  - Run the [public-contract trial](docs/assurance/workflow-contract.md#what-a-caller-can-prove-from-the-public-contract) on the independent client. Check what the caller loses when a required law is weakened and whether its original proof survives a private representation change. Trace [proof erasure and remaining runtime costs](docs/assurance/workflow-contract.md#cost-of-the-verified-abstraction) through the admitted image and compare with the matched baseline on success and error paths.
  - Keep a previously legal boundary input when testing a tightened provider precondition. A compatible version must cover the frozen caller domain and return its promised resources on every reachable exit. Replay both the unchanged caller and the input that distinguishes the two contracts.
  - Exercise two disjoint views retained through one public call sequence and an invalid sibling whose views overlap. Replay the same importing proof after a private layout change. Freeze and cost the equivalent Rust client where the ABI and checked claims allow direct comparison. [Systems costs](docs/language/systems-profile.md#runtime-costs-and-reproducibility)
  - Apply the [contract and assumption review](docs/assurance/workflow-contract.md#reviewing-a-public-contract-change). Replace one discharged library law with a transitive foreign premise and require old-policy failure and the responsible dependency path. Compare cold and incremental proof checking for the preserving refactor and changed dependency.
  - Measured friction can open the [borrow-checker comparison](docs/language/loan-analysis.md#conditional-borrowing-comparison) or [proof-transfer experiment](docs/assurance/workflow-contract.md#representation-transfer-comparison).
    For a loop rewrite forced by borrowing, replay the client's original loop and a neighbor with a live conflicting view. Compare the alias decision, remaining restoration duties and author edits on that pair.

<a id="q25bc"></a>

- [ ] **Q25bc · Publish a supported and reproducible release closure** · 27 h, range 19–35 · I
  - **Owner** `holdfast-release`
  - Require [Q25ta](#q25ta) through [Q25tf](#q25tf) at their stated scopes. Replay the composite source theorem from [Q25at](#q25at) and [Q25as](#q25as) and join it to [lowering](#q25az) on the same package. Publish a rule-by-rule coverage table with theorem, fragment, assumptions, checker version and independent replay. Fail on a missing rule, a weakened statement or a completeness claim beyond its proved fragment. Include the [relative completeness](docs/assurance/completion-log.md#q25te-establish-relative-completeness-of-the-contract-rules) witness and the limits of automated search.
  - **Start** Use the [accepted validator](#q25ba), [independent package trial](#q25bb), qualified [receiver borrowing](#q25cd) and [package effect inference](docs/assurance/completion-log.md#q25em-qualify-closed-effect-inference-within-release-packages), and all required [producer receipts](#q25ar). Use the selected default grading evidence from [Q25be](#q25be), [Q25bj](docs/assurance/completion-log.md#q25bj-reconstruct-checked-graded-domain-evidence) and [Q25by](docs/assurance/completion-log.md#q25by-compare-fixed-modes-with-a-bounded-grading-increment), and default borrowing evidence from [Q25cc](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients) and [Q25cf](#q25cf).
  - **Check** Publish the versioned language and libraries, conformance and refusal corpus, compatibility policy, installation guide, tutorial, reference, dependency notices and reproducible Windows and Linux artifacts. Verify cold installation, build and proof replay, and obtain independent release review. Name each published guarantee's endpoint. Assess feasibility, recurring developer value and adoption separately, including setup, maintenance and per-case target tradeoffs within hard limits. [Adoption protocol](docs/assurance/workflow-contract.md#first-release-qualification-and-adoption).
  - Include the [public library and its checked examples](docs/tooling/authoring-tools.md#offline-library-reference) in the candidate bundle. Require the [installed developer trial](#q25hn) to pass on those exact contents before publication.
  - Repeat the [installed walkthrough](docs/assurance/completion-log.md#q25mf-install-the-offline-tool-bundle-and-replay-the-packet-walkthrough) on both supported release configurations with the final dependency inventory.
  - Publish the [replayable claim inventory](docs/extensions/assurance-profiles.md#evidence-beside-the-declaration) for each locked package at its evidenced endpoint. Check coverage from the locked declarations, including exports unused by the acceptance clients.
  - The offline mathematical bundle publishes and cold-replays source claim inventories for both example packages. Apply the release coverage check to the admitted client closures when they are available. [Package claim evidence](docs/assurance/completion-log.md#q25fh-publish-and-replay-locked-release-package-claims)
  - The offline verifier checks the full artifact and conformance inventories and replays the packet walkthrough from the bundled inputs. Cold installation of the supported release remains due. [Bundle replay evidence](docs/assurance/completion-log.md#q25fl-verify-the-offline-release-artifact-inventory-and-packet-walkthrough)
  - The offline verifier recomputes the locked Rocq identities and packet proof report. Diagnostic bundles record a diagnostic-only source endpoint and refuse a forged proof verdict. [Q25js](docs/assurance/completion-log.md#q25js-replay-the-offline-release-proof-and-tcb-report) · [Q25jt](docs/assurance/completion-log.md#q25jt-bind-offline-release-endpoints-to-the-replay-mode)
  - `tools/toolchain/release_closure.py` (`holdfast-parser qualify-release-closure`, [Release closure tests](tools/tests/test_holdfast_release_maintenance.py)) builds and verifies a deterministic offline release closure (`manifest.json`, cold reproducibility across clean builds, packet walkthrough C11 traces, explicit guarantee endpoints, and negative verifier controls); external FreeHold exact-image admission and independent release review remain open. [Partial evidence](docs/assurance/completion-log.md#q25bc-publish-a-supported-and-reproducible-release-closure)

<a id="q25bd"></a>

- [ ] **Q25bd · Rehearse one supported-release maintenance cycle** · 64 h, range 32–96 · I
  - **Owner** `release-maintenance`
  - **Start** Use the [supported release](#q25bc) and its pinned compiler, kernel and dependencies.
  - **Check** Rehearse one coordinated tool and dependency upgrade, including semantic cache invalidation, compatibility and migration, security response, prover critical-bug applicability register triage against upstream Rocq advisories, rollback, and full proof and conformance replay across the upgraded prover snapshot. Record actual human effort, agent time and machine time separately.
  - Use the [evidence-aware package comparison](#q25eg) at the maintenance boundary and measure [replay under change](docs/assurance/workflow-contract.md#proof-search-and-replay-under-change), including failed searches and the first useful diagnosis.
  - `tools/toolchain/maintenance_rehearsal.py` (`holdfast-parser rehearse-maintenance`, [Maintenance rehearsal tests](tools/tests/test_holdfast_release_maintenance.py)) rehearses upstream Rocq advisory triage against `solver_ledger.verify_critical_bug_register`, `rocq_cache` invalidation on lock/source changes, `compare-package-evidence` upgrade attribution, and lock rollback in isolated temp directories; production upgrade telemetry (human/agent hours) remains open. [Partial evidence](docs/assurance/completion-log.md#q25bd-rehearse-one-supported-release-maintenance-cycle)

<a id="q25nc"></a>

- [ ] **Q25nc · Adopt released jsonschema-rs features and retire the local workarounds** · 4 h, range 2–6 · I
  - **Owner** `release-maintenance`
  - **Start** Track the three upstream PRs. As each feature ships on PyPI, [audit, pin and lock the release](tools/README.md#dependency-and-version-policy) under the normal cooldown. This work does not block the HoldFast release.
  - [#2538](https://github.com/Stranger6667/jsonschema/pull/2538) Use `ValidationError.json_path` in place of `_json_path`.
  - [#2539](https://github.com/Stranger6667/jsonschema/pull/2539) Load schema text with `reject_duplicate_keys=True` and remove the separate JSON parse and string guard.
  - [#2540](https://github.com/Stranger6667/jsonschema/pull/2540) Replace `_PythonType` with a `type_checks` predicate requiring `type(value) is int` for the integer alternative.
  - **Check** Retire each workaround in the [schema validator](tools/toolchain/schema.py) only after the [schema tests](tools/tests/test_schema.py) pass on Windows and Linux. Preserve sorted paths, rejection of duplicate keys and string schemas, offline references and strict integers in unions.

### First-release standard library and developer experience

The first systems release ships a [public standard library](docs/language/first-release.md#public-standard-library)
for programs that use caller-supplied storage. These estimates cover the public
APIs, their proofs and their use from another package. Reuse the representation,
lowering and tooling work already assigned. The [hosted profile](docs/language/application-profile.md#shared-language-and-hosted-libraries)
owns growable collections, host I/O and task management.

Prove traversal, prefix and restoration laws against the public
[sequence model](docs/language/first-release.md#sequence-models-and-iteration).
Instantiate them for spans, vectors and the ring at the declared capacities.
For the FIFO's pure model, reuse the [checked ring transfer](docs/assurance/workflow-contract.md#bounded-fifo-ring-trial-and-disposition)
for order, count and refusal at capacity. Keep the explicit Rocq relation
as the comparison baseline. Each layout still needs its own slot ownership,
loan, wraparound, cost and lowering proofs.

Keep the [lower bound searches](stdlib/sequences/word-search/WordSearch.hf) and their overflow,
off-by-one and stalled loop variants as controls for the
[range lemmas](docs/assurance/completion-log.md#q25hp-qualify-sequential-contract-well-formedness-and-bounded-range-quantifier-lemmas),
[diagnostics](docs/assurance/completion-log.md#q25hq-qualify-clause-attributed-refuted-vs-unproved-diagnostics)
and search library. Reuse the [frozen settings cases](examples/library-clients/settings/lookup.toml)
for the independent caller and installed repair exercise.

<a id="q25hk"></a>

- [ ] **Q25hk · Ship bounded collections with public model and ownership laws** · 14 h, range 10–18 · I
  - **Owner** `runtime-ownership`
  - [Moving occupied FIFO slots](docs/assurance/completion-log.md#moving-occupied-fifo-slots) covers initialized byte spans with occupancy derived from head and count. The [generic relocation proof](docs/assurance/completion-log.md#relocating-occupied-fifo-slots) covers vacant slots and exclusive movement. Supply the release element representations and their relocation laws.
  - The [byte collection trial](docs/assurance/completion-log.md#q25in-qualify-bounded-byte-collections-and-locked-callers) covers initialized spans. The general FIFO proof covers order and draining at every `usize` capacity. The byte client checks slot ownership, iteration and relocation up to capacity 256. Join the release representations and lowering receipts. [Q25jb](docs/assurance/completion-log.md#q25jb-connect-collection-models-to-slot-moves-and-iteration) [Q25iq](docs/assurance/completion-log.md#q25iq-prove-byte-fifo-order-and-draining-at-every-usize-capacity)
  - **Start** Use [represented slots, spans and iteration](#q25ay), the core comparison contracts and the [standard-library catalog](docs/language/first-release.md#public-standard-library). The systems caller supplies the backing storage.
  - **Check** Qualify a bounded vector, ring FIFO, map and set. Use their public interfaces to append and remove elements, drain a wrapped queue in order, update an existing key in a full map and reinsert a member in a full set. A new key at capacity must report exhaustion and preserve contents and ownership. Exercise empty and zero-capacity instances, a live element loan that blocks relocation, and reuse after the loan ends. Replay the public model laws, check the documented operation and storage bounds and join the [lowering receipts](#q25az).

<a id="q25hn"></a>

- [ ] **Q25hn · Qualify the first hour with the installed developer tools** · 36 h, range 24–48 · I
  - **Owner** `holdfast-release`
  - The [installed rehearsal](docs/assurance/completion-log.md#q25mg-rehearse-installed-lookup-diagnosis-and-offline-recovery) checks the editor and CLI against the same requirement and compares fresh recovery. Reserve new participants and the full unpublished candidate for the timed trial.
  - **Start** Install an unpublished candidate with the [offline reference](docs/tooling/authoring-tools.md#offline-library-reference), [locked starter](examples/lookup/README.md#install-the-starter), [test and verification commands](docs/tooling/testing.md) and the qualified [editor features](docs/tooling/lsp-prototype.md#acceptance-and-remaining-qualification) advertised for this task.
  - **Check** On each supported host (Windows and Linux), give a developer familiar with C# or Rust but new to HoldFast an empty directory and the candidate. Using only the shipped guide, install it, create a package, find and import the lookup operation and its law, build, run a native test and replay a caller proof. Remove the evidence that the input is sorted, locate the failing call in the editor and CLI, repair it and rerun the selected case. Exercise a [breaking dependency change](#q25eg), restore the working lock and rebuild offline in a fresh directory. Compare the recovered test and proof results.
  - Use the [offline search exercise](examples/lookup/README.md) to distinguish the length sentinel from an insertion point among the three matching signatures. Check that removing the sortedness filter brings back the unsorted operation.
  - Allow 60 minutes per developer from opening the guide through the first passing native test, proof and repair on a declared host configuration. Record setup time, time to each result, diagnostic locations, commands and requests for help. Require both hosts to pass without maintainer intervention or a source checkout. Feed any failure back to its owning milestone and rerun on the revised candidate. The [coordinated release upgrade](#q25bd) follows publication.

### Remaining HoldFast ergonomics

Carry the [indexed borrowing and bounded library clients](docs/assurance/completion-log.md#indexed-borrowing-and-bounded-library-clients)
through [represented iteration](#q25ay) and [collection checks](#q25hk). Keep the
[diagnostic examples](docs/assurance/completion-log.md#replayed-diagnostics-and-field-inspection)
in the editor and installation trials.

Qualify the [authoring surface](docs/language/surface-grammar.md#ergonomic-authoring-and-bounded-collection-iteration)
on its actual clients. Checked inference belongs to [Q25as](#q25as) and [Q25at](#q25at),
represented scalars and formatting to [Q25aw](#q25aw), and iteration and relocation
to [Q25ay](#q25ay) and [Q25az](#q25az).
For borrow diagnostics, show both conflicting accesses and check that versioned suggestions
preserve evaluation order, effects, lifetimes and exit obligations. Formatting and lint
previews must preserve tokens and comments, reparse equivalently, be idempotent where
applicable and refuse stale edits. [Diagnostics](docs/assurance/completion-log.md#q25au-qualify-contextual-diagnostics-and-invalidation) · [Inspection](#q25ch) ·
[LSP clients](#q25ci) · [Authoring checks](docs/tooling/authoring-tools.md#qualification) ·
[Formatting and previews](docs/assurance/completion-log.md#q25ck-extend-canonical-formatting-lints-and-checked-previews)

[Concise syntax qualification](docs/assurance/completion-log.md#q25gw-qualify-concise-syntax-refinements-on-their-semantic-consumers)
compares the selected forms with their explicit equivalents. Contextual literal
inference still needs the release correspondence checks under [Q25at](#q25at).

<a id="q25eg"></a>

- [ ] **Q25eg · Compare locked package guarantees and transitive assumptions** · 28 h, range 14–42 · I
  - **Owner** `package-evidence`
  - Use the [test client isolation check](docs/assurance/completion-log.md#test-client-isolation) for production inputs shared with a test build. Carry the comparison through linking at the artifact endpoint.
  - [Statement and clause review](docs/assurance/completion-log.md#checked-statement-and-clause-review) exposes checked definitions, scoped assumptions and named clause changes. Retain these identities when comparing the two release clients.
  - **Start** Use the locked interfaces and checked evidence of the two release clients and the [authored contract comparison](docs/assurance/completion-log.md#q25ec-compare-authored-public-contracts-and-effect-clauses).
  - **Check** Review public types, caller domains, outcomes, permissions, resource limits, progress and leakage to the extent each interface promises them. Show old and new assumption owners and dependency paths, including an unchanged signature with changed trust. Replay a frozen client against both releases and report the strongest compatibility verdict justified at the claimed endpoint. [Workflow contract](docs/assurance/workflow-contract.md#reviewing-a-public-contract-change)
  - `tools/toolchain/package_evidence.py` (`holdfast-parser compare-package-evidence`) implements locked-package comparison at `source-verified` with dependency-DAG assumption attribution (`unchanged_signature_trust_expanded`), frozen opaque-client Rocq 9.3.0 + `rocqchk` replay, and `DomainWitness` caller-domain/vacuity checks ([Package evidence controls](tools/tests/test_holdfast_package_evidence.py)); artifact/binary comparison remains open. [Partial evidence](docs/assurance/completion-log.md#q25eg-compare-locked-package-guarantees-and-transitive-assumptions).
  - The [settings replacement](docs/assurance/completion-log.md#represented-settings-and-provider-replacement) checks frozen queries and four linked calls on the host. General artifact comparison and the two release clients remain open.
  - Opt-in theorem matching replays both directions between closed equality statements for review. [Statement comparison evidence](docs/assurance/completion-log.md#q25eg-compare-locked-package-guarantees-and-transitive-assumptions)
  - Source comparisons bind the common frozen caller bytes and expose incomplete kernel replay in their verdict. [Frozen caller evidence](docs/assurance/completion-log.md#q25fx-qualify-frozen-caller-identity-and-replay-verdicts-in-locked-package-comparisons)
  - A checked witness must call the exact declaration whose precondition changed. A replay for an unrelated API leaves that change uncovered. [Caller-domain evidence](docs/assurance/completion-log.md#q25gg-qualify-declaration-bound-package-domain-witnesses)
  - The locked comparison checks an expected-rejection witness against both versions. Admission on either side exposes an expectation mismatch. [Negative witness evidence](docs/assurance/completion-log.md#q25gi-qualify-negative-caller-domain-witness-expectations-in-locked-package-comparisons)
  - A frozen caller can reuse a locked module when its bytes match that module. The comparison refuses a caller that would replace committed module bytes in either build. [Locked caller evidence](docs/assurance/completion-log.md#q25gk-qualify-frozen-caller-replay-against-locked-module-bytes)
  - The comparison binds solver assumptions to their owning declaration. A changed trusted body under the same exported contract and obligation label appears as a trust change. [Assumption evidence](docs/assurance/completion-log.md#q25go-qualify-source-bound-solver-assumption-comparison-in-locked-packages)
  - A new assumption on an unchanged public declaration remains visible when another export changes. [Declaration trust evidence](docs/assurance/completion-log.md#q25gv-qualify-trust-expansion-under-unrelated-public-contract-changes)
  - The comparison reports prior postconditions left uncovered by replay of the frozen caller's authored obligations. A successful call without use of the opaque declaration's changed proof leaves the review incomplete. [Postcondition evidence](docs/assurance/completion-log.md#q25gs-qualify-declaration-bound-postcondition-replay-in-locked-package-comparisons)
  - The [retained caller trial](docs/tooling/elaboration-prototype.md#retained-caller-proof-trial) cold-replays one saved caller proof with two separately locked providers. The source-level report binds the unchanged contract, caller unit and each provider. Exact native realization remains part of the artifact comparison.
  - The host-native trial binds both provider source locks and reuses the same frozen copy-service caller object across both private layouts. Once the [exact-artifact endpoint](#q25aq) is available, hold both the caller proof and object fixed across two purecap provider links. Check the public ABI and resolved destinations, and admit each image independently. [Host-native evidence](docs/assurance/completion-log.md#q25fm-bind-the-retained-native-caller-to-locked-provider-layouts) · [Compiled caller acceptance](docs/assurance/workflow-contract.md#reusing-a-compiled-caller)
  - A locked comparison reports a provably empty public caller domain at the declaration that owns the contradictory precondition. An unreachable private helper or postcondition antecedent leaves the public domain intact. [Caller-domain evidence](docs/assurance/completion-log.md#q25ha-qualify-public-caller-domain-vacuity-in-locked-package-comparisons)
  - Locked comparisons report declared foreign premises, their provenance, declaration scope and transitive owner paths on both sides of an upgrade. [Foreign assumption evidence](docs/assurance/completion-log.md#q25he-compare-declared-foreign-assumptions-across-locked-package-releases)
  - Directional per-clause weakening/strengthening verdicts and contract-freeze checks compose with [Q25ho](docs/assurance/completion-log.md#q25ho-qualify-directional-semantic-contract-diffs-and-contract-freeze-audit).

### Language extensions

Commission each extension for a named client when its own inputs are ready.
Teach the fixed modes first and compare them and checked trace libraries with
a grading increment on the selected client. Qualify the first-release portion
of [Q25be](#q25be) separately so the wider handler and cell proofs can follow.
[Grading trial](docs/assurance/completion-log.md#q25by-compare-fixed-modes-with-a-bounded-grading-increment)

| Available input | Shared result and next consumers |
| --- | --- |
| Accepted synchronous release and [first bounded service](docs/extensions/handlers-async.md#first-async-service-qualification) | Freeze the R-08-046 inventory, prose and manifests before runtime implementation. Apply the required [control laws](#q25bf), [lowering](#q25bk) and [storage laws](#q25bt) to the direct helper and one child first. Use the same reaction graph for [Q25bw](#q25bw), target transport, cost and schedule checks. Qualify this service before adding cloning or the shared counter. |
| Wider clients and their machine laws | Develop the [handler embedding](#q25bg) alongside the [cell protocols](#q25bh) that use Q25bt's atomicity and publication laws. Use the [checked cell frontend](docs/assurance/completion-log.md#q25bl-check-selected-cell-protocols-and-snapshot-invalidation) in the [counter trial](#q25bi). Join the selected grade, handler and cell derivations in [Q25bm](#q25bm). Require the [combined client](docs/extensions/full-language-review.md#composed-client-and-inhabited-entry) on the concrete carrier, with its own paths and refusals. |
| Each selected combination | Extend [target transport](#q25bu) and [security and admission](#q25bv) from the shared theorems. Recheck cross-feature interactions, leakage and resource limits. Keep the service and combined verdicts separate. |
| Device or allocation client | Share generation, quiescence and backing-reuse lemmas where their premises match. The [arena](#q25bs) needs the [driver's](#q25ej) DMA and ordering evidence. The [pool](#q25bx) supplies allocation laws to the [private queue](#q25ea). Each client still proves its release condition and accounts for its full reservation. |

Run the [hosted application trial](#q25ei), [secret-processing](#q25ek) and
[device](#q25ej) trials independently as their own prerequisites pass.
Share checked source laws across profiles. Check each foreign boundary,
observation model and executable at its declared endpoint.

<a id="q25ei"></a>

- [ ] **Q25ei · Trial hosted application usability and recovery** · 48 h, range 24–72 · X
  - **Owner** `hosted-client`
  - **Start** Use the [qualified hosted runtime](docs/assurance/completion-log.md#q25eh-qualify-a-hosted-application-runtime-and-foreign-bindings), the independently chosen app, and the frozen workload, C# or TypeScript baseline and thresholds.
  - **Check** Run and debug the selected application across its qualified foreign boundary. Replay helper extraction and a library upgrade. Evaluate the specified progress assumptions and measure application repair, edit-to-run, binding and runtime costs. [Application acceptance](docs/language/application-profile.md#application-acceptance) · [Progress claims](docs/assurance/verification-strategy.md#progress-at-a-component-boundary)
  - The [maintenance comparison](docs/assurance/completion-log.md#q25kl-replay-rain-gauge-maintenance-and-recovery-across-blocking-calls) covers helper extraction, the library change and cancellation while SQLite holds the write lock. Complete independent setup, authoring, debugging and review measurements for both implementations.
  - Keep [foreign result validation](docs/language/application-profile.md#refined-foreign-results) on callbacks. Check [blocking calls](docs/language/application-profile.md#blocking-foreign-calls) and bounded [typed error context](docs/language/application-profile.md#typed-error-context) on the failure route.

<a id="q25ej"></a>

- [ ] **Q25ej · Qualify device ownership and portable low-level operations** · 136 h, range 71–201 · X
  - Carry the [register writes](docs/assurance/completion-log.md#q25rt-bind-search-submission-and-cancellation-to-aarch64-register-writes) and [latched completions](docs/assurance/completion-log.md#q25ru-consume-one-latched-completion-per-status-read-through-backing-reuse) into the selected driver's actual MMIO mapping. Apply the [scalar fallback proof](docs/assurance/completion-log.md#q25rv-check-scalar-cheri-risc-v-search-and-unavailable-vector-requests) and [Sail replay](docs/assurance/completion-log.md#q25rw-replay-scalar-search-on-bounded-read-only-capabilities-in-sail) on the admitted second target. [Development device contract](docs/assurance/device-replay.md)
  - Adapt the [AArch64 search checks](docs/language/systems-profile.md#aarch64-search-replay) to each selected target. Bind the [doorbell and staged bytes](docs/assurance/completion-log.md#q25ra-carry-the-search-bound-across-staged-device-submission) and [completion reads](docs/assurance/completion-log.md#q25rb-consume-device-completions-through-cancellation-and-backing-reuse) to real device mappings, barriers and quiescence.
  - **Owner** `system-device-client`
  - **Start** Use the admitted first target and select one independent third-party driver, a second target, a frozen public interface and actual device, ordering, representation and compiler producers.
  - **Check** Qualify buffer grants through completion, cancellation and reuse. Replay stale completion and stale backing, confirm publication ordering, and exercise device, atomic and vector operations used by the client. Report missing target laws or qualify the selected fallback; retain exact-image cost and rebuild evidence. [Systems profile](docs/language/systems-profile.md)
  - Discharge MMIO/device register contracts and buffer-grant obligations with `Katamaran`, [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness), and [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations).
  - For a selected SIMD operation, use [bounded byte search](docs/language/systems-profile.md#bounded-byte-search) to compare the scalar and vector paths. Reject a widened tail read even when it preserves the returned index.
  - Force the [portable baseline in the same artifact](docs/language/systems-profile.md#qualified-target-variants). Exercise feature selection and unsupported forced routes. Run the [emitted-code audit](docs/language/systems-profile.md#emitted-code-audits) for the selected cost claims and retain decoded sites and explicit inconclusive outcomes.

<a id="q25ek"></a>

- [ ] **Q25ek · Qualify functional and target leakage claims for tag verification** · 160 h, range 90–230 · X
  - **Owner** `system-secret-client`
  - **Start** Freeze the client, target, declassification and attacker observations. Use the relevant machine, compiler and exact-image producers.
  - **Check** Replay independent equal and unequal tag cases and reject an early-exit implementation through its differing trace. Report every claimed observation at the target endpoint. If the interface promises erasure, qualify the covered storage and copies on every exit. [Secret-processing client](docs/language/systems-profile.md#secret-processing-client)
  - Unify functional and constant-time proofs via PLDI 2025 single-copy omnisemantics, CCS 2025 Octal stack separation, and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).
  - `examples/systems/TagVerify.hf` ([TagVerify.hf](examples/systems/TagVerify.hf)), `tools/rocq/secret_tag_verify.v` (`SecretTagVerify`, 7 zero-axiom theorems under Rocq 9.3.0 + `rocqchk`), and `tools/toolchain/secret_tag_trial.py` (`holdfast-parser check-secret-tag`, [Secret tag controls](tools/tests/test_holdfast_secret_tag_trial.py)) qualify `VerifyTag` and `ZeroizeTag` across Rocq, `sync_lowering`, freestanding C11 (`-O0`/`-O2`), FreeHold CompCert 3.17, and 3 negative controls (`early_exit_comparator_refused`, `incomplete_zeroization_refused`, `policy_undeclared_declassification_refused`); target microarchitectural/speculative leakage and exact-image admission (`Q25aq`) remain open. [Tag verification evidence](docs/assurance/completion-log.md#q25ek-qualify-functional-and-target-leakage-claims-for-tag-verification)

<a id="q25be"></a>

- [ ] **Q25be · Qualify the six graded-foundation law packages** · 66 h, range 40–92 · X
  - Carry [nested choice demand and frame costs](docs/assurance/completion-log.md#q25oq-relate-callback-grades-to-nested-choice-execution-and-private-frames) through the general handler and mutation interpretations.

  - **Owner:** `graded-laws`. **Start:** Exercise the pure GF-domain and GF-substitution rules with exact natural grades and a dependent function fixture. Use the qualified synchronous resources and independent graded client as they become available. **Check:** Discharge GF-domain, GF-substitution, GF-elimination, GF-cbv, GF-control-mutation and GF-erasure-source under the [reviewed extension predicates](docs/extensions/full-language-review.md#reviewed-implementation-pricing). Publish the separate law qualification for the [selected first-release fragment](docs/language/first-release.md#default-graded-checking), including source and representation erasure. The combined handler and cell laws retain their wider scope.

  - Automate residual target/handler-cell integration proofs with [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness) and [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations).

  - In the pure investigation, reconstruct separate computation and type demand through binding and elimination. Substitute a stable witness and check the result and every retained dependent declaration row. Replay a binder with zero computation demand and nonzero type demand. Reject an incorrect computation allowance and a stale type-demand certificate. Connect the executable checks to declarative rules in Rocq. [Substitution rules](docs/extensions/graded-foundation.md#substitution-and-structural-rules) · [Pure dependent identity](docs/extensions/graded-foundation.md#pure-dependent-identity)

  - Pure Rocq replay covers exact natural demand, dependent value and type telescopes, universe levels, structural laws, symbolic semirings and call-by-value erasure. Target lowering correspondence remains open. [Checked laws](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)

  - The [graded client replay](docs/assurance/completion-log.md#q25nq-prove-graded-application-and-erasure-through-represented-byte-histories) reconstructs exact and bounded use and erasure. [Successive exchanges](docs/assurance/completion-log.md#q25kp-check-graded-byte-exchanges-through-restoration-and-cancellation) preserve writeback and owner reuse across finite byte histories. General representation and target correspondence, costs and the handler and cell laws remain open.

  - Opt-in bounded inference propagates natural offsets through grade holes and replays source constraints against the inferred assignments. The certificate verifier checks the assignment, original constraints and theorem inventory before Rocq replay. [Inference evidence](docs/assurance/completion-log.md#q25bj-reconstruct-checked-graded-domain-evidence)

  - Rocq checks the erasure fixtures below. The scoped cases use the emitted mathematical `Span<byte>` model with exact and bounded grades. The strict fold now replays through represented byte execution. Target cost and admission remain open. [Q25iy](docs/assurance/completion-log.md#q25iy-check-strict-fold-demand-through-represented-byte-execution) [Fixture evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)

    | Fixture | What the replay checks | Failure or distinguishing case |
    | --- | --- | --- |
    | Strict natural fold | The replay checks demand at each recursion depth and matches the erased result to the authored fold. | It distinguishes reading one recursive result twice from making two calls with the same result. |
    | Source telescope | Call-by-value erasure preserves scoped writeback and the frame. | An unused argument can still fail. |
    | Box after a scoped write | With zero or repeated payload demand, erasure preserves the checked result, writeback, restoration and frame. | The argument can fail before the box opens. |
    | Record with a zero-use field | Erasure removes the field whose extent indexes two callback types. Writeback, ordered restoration and the frame survive zero or repeated payload use. | The same guarantees hold on argument failure. |
    | Box with two nested exclusive slices | Erasure preserves writeback in owner coordinates and restores both loans on success and failure. | An inner range outside its immediate parent is refused. |
    | Record with a later reborrow | A later argument reborrows the same owner coordinate after a nested write. Erasure preserves writeback, the frame and restoration. | Either argument can fail. |
    | Sum with a boxed payload | Erasure keeps the selected tag and removes a payload used only in the vector callback's parameter and result types. Rocq checks both results, scoped writeback, owner restoration and the frame. | The same guarantees hold on argument failure. |
    | Sum after a scoped write | Overwriting two different erased payloads gives the same final descriptor, byte reads, trace and outcome. | Changing a retained sample changes the result. |
    | Record with an overlapping reborrow after a nested write | Runs with different type-only extents agree on the final descriptor, byte reads, trace and outcome, even if either argument fails. | A changed frame byte remains observable. |
    | Record in a bounded lending loop | Erasure preserves the returned view, trace and owner state. | Writeback and the frame hold on view return, break, exhaustion, an empty range and refusal. |
    | Lending loop with a changed type-only record extent | The final owner, writes, exit and read-only view agree. | A changed runtime byte remains visible through the returned view. |
    | Lending loop with a reborrow | Two nested loans close before a read-only view reborrows the written byte. Erasure preserves the frame across both phases. | The replay covers failure in the prefix and in a loop step. |

  - Extend the checked ordered domains and modal semirings with target cost and handler/cell interpretations. Extend indexed record and box rules to broader indexed data and connect demand, evaluation and erasure. Carry the scoped-span and box results, including frame restoration and failure effects, through source correspondence to admitted resource exits. [Domain laws](docs/extensions/graded-foundation.md#dimensions-and-lawful-domains) · [Source and model replay](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)

  - `tools/rocq/graded_lowering_erasure.v` (`GradedLoweringErasure`, 17 audited theorems/lemmas across 19 declarations, 0 axioms under `rocqchk`) and `tools/toolchain/graded_lowering_erasure.py` (`holdfast-parser check-graded-erasure`, [Graded lowering erasure tests](tools/tests/test_holdfast_graded_lowering_erasure.py)) connect graded erasure to freestanding C11/CompCert execution, byte-identical witness erasure, and negative controls; CHERI target admission and handler/cell integration remain open. [Lowered erasure evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)

<a id="q25bf"></a>

- [ ] **Q25bf · Qualify capture, resumption, suspension and cancellation laws** · 18 h, range 12–24 · X
  - Bind the [two-rotation cancellation bound](docs/assurance/completion-log.md#q25yn-bound-paired-cancellation-and-collection-after-arbitrary-earlier-offers) to the selected service's actual delivery delay, cleanup results, readout costs and gap limits. Prove that the owner controls both keys and release gates.
  - Use the [ordered scope proof](docs/assurance/completion-log.md#q25pd-prove-ordered-child-collection-and-release-across-scope-failures) and [helper and child protocol](docs/assurance/completion-log.md#q25pe-check-direct-helper-and-child-exits-through-cancellation-and-commit) to check the service's own progress and terminal resources. Supply bounds for every pending visit.
  - Bind [checkpoint distances](docs/assurance/completion-log.md#q25op-certify-cancellation-checkpoint-distances-and-terminal-bounds) and [ordered continuation lifetimes](docs/assurance/completion-log.md#q25ou-enforce-continuation-lifetimes-in-interleaved-handler-traces) to the selected service graph, helper costs, scheduling bounds and terminal resources.
  - **Owner:** `handler-laws`. **Start:** Concrete scoped resources and a named control/service client. **Check:** Discharge HA-capture-substitution, HA-resume-dispose, HA-suspend-scope and HA-cancel-progress under the [control contract](docs/extensions/handlers-async.md), including fresh clone frames, typed incarnation exhaustion, terminal resources, cancellation at an immediately ready helper's entry and finite masked distance. This aggregates four existing review rows.
  - Automate concrete frame/continuation separation-logic joins using `Diaframe` and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).
  - `tools/rocq/handler_async_laws.v` (`HandlerAsyncLaws`, 13 zero-axiom theorems under `rocqchk`), `tools/toolchain/handler_laws.py` (`holdfast-parser check-handlers`) with compiled trace/bound Rocq replay, and [Handler law controls](tools/tests/test_holdfast_handler_laws.py) pass locally; concrete CHERI lowering/service integration remains open. [Partial evidence](docs/assurance/completion-log.md#q25bf-qualify-capture-resumption-suspension-and-cancellation-laws).
  - The handler trace checker requires the entry checkpoint for direct helper awaits, including ready and pending paths without a latched cancellation. [Checkpoint controls](tools/tests/test_holdfast_handler_laws.py)
  - Nested handler frame capture, commit/cancel arbitration, masked-distance monotonicity, and freestanding C11/CompCert state-machine replay pass with 19 zero-axiom theorems and 6 caught fault controls. [Q25kb](docs/assurance/completion-log.md#q25kb-qualify-nested-handler-frames-cancel-arbitration-and-c11-state-machine-replay)

<a id="q25bg"></a>

- [ ] **Q25bg · Qualify the combined handler embedding** · 22 h, range 12–32 · X
  - Connect [child retirement and exhaustion](docs/assurance/completion-log.md#q25pn-check-completion-identities-and-prevent-reuse-of-retired-child-tickets) to the protected slot and completion inventories, including across teardown.
  - **Owner:** `handler-embedding`. **Start:** handler-laws and its selected frontend/lowering. **Check:** Discharge HA-combined-embedding over the actual carrier and returned resources; reject adapter-only capture checks and unsupported-feature substitutes. Preserve the existing reviewed range.
  - `tools/rocq/extension_clients.v` (`ExtensionClients`, 4 handler-embedding zero-axiom theorems under `rocqchk`) and `tools/toolchain/extension_clients.py` (`holdfast-parser check-extension-clients`, [Extension client controls](tools/tests/test_holdfast_extension_clients.py)) check `HA-combined-embedding` over the carrier and returned resources and refuse adapter-only capture and unsupported-substitute controls locally; CHERI target lowering ([Q25bu](#q25bu)) remains open. [Partial evidence](docs/assurance/completion-log.md#q25bg-qualify-the-combined-handler-embedding).
  - The local checker binds the claimed capture, resumption or disposal, and reply resources to the checked service trace. Rocq replay audits the fixture continuation laws. A bounded production service and its lowering remain pending. [Trace evidence](docs/assurance/completion-log.md#q25bg-qualify-the-combined-handler-embedding)

<a id="q25bh"></a>

- [ ] **Q25bh · Qualify the five cell and interference law packages** · 12 h, range 7–17 · X
  - Apply the [collection protocol](docs/assurance/completion-log.md#q25pc-collect-a-charged-packet-through-its-private-receipt-and-last-reader) to the protected pending ledger. Establish ownership of the actual receipt and final reader.
  - Bind the [packet and device protocol](docs/assurance/completion-log.md#q25nx-compose-packet-publication-and-arena-grants-through-confirmed-completion) to machine ordering, capability separation and authentic device confirmation. Discharge the five packages on the shared resource interpretation.
  - **Owner:** `mutation-laws`. **Start:** Concrete resources, supplied atomic/publication laws, interference/observation contract and a named mutation client. **Check:** Discharge MUT-CELL, MUT-BORROW, MUT-SNAPSHOT, MUT-SHARE and MUT-EXIT under the [mutation contract](docs/extensions/interior-mutability.md), using the supplied atomic commit laws for snapshot validity, scoped invariant opening and safe backing reuse. Aggregate the five existing review rows once; machine atomicity/publication construction has a separate extension-machine-laws allocation.
  - Automate invariant-opening and atomic-commit bi-abduction with `Diaframe` and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).
  - `tools/rocq/mutation_cell_laws.v` (`MutationCellLaws`, 16 zero-axiom theorems under `rocqchk`), `tools/toolchain/mutation_laws.py` (`holdfast-parser check-cells`) with compiled `MutationProtocol_*` Rocq replay, and [Mutation law controls](tools/tests/test_holdfast_mutation_laws.py) pass locally; Ztso/Sail machine atomicity and publication transport ([Q25bt](#q25bt)) remain open. [Partial evidence](docs/assurance/completion-log.md#q25bh-qualify-the-five-cell-and-interference-law-packages).
  - Unlifted-write and wrong-debt close refusals, forged/duplicate guard rejection, cancel-precommit budget release, exit closure, and freestanding C11/CompCert state-machine replay pass with 22 zero-axiom theorems and 6 caught fault controls. [Q25kc](docs/assurance/completion-log.md#q25kc-qualify-cell-protocol-invariants-budget-release-and-c11-state-machine-replay)

<a id="q25bi"></a>

- [ ] **Q25bi · Qualify the combined mutation client** · 8 h, range 4–12 · I
  - **Owner:** `mutation-client`. **Start:** mutation-laws and its actual frontend/runtime support. **Check:** Run the existing MUT-CLIENT predicate with independent scalar-counter behavior, interference, commit/reuse and negative neighbors; source syntax alone earns no verdict.
  - `tools/rocq/extension_clients.v` (`mut_client_linearization_sound`, `mut_client_double_add_refused`, `mut_client_pre_join_reuse_refused`, 0 axioms under `rocqchk`) and `tools/toolchain/extension_clients.py` (`holdfast-parser check-extension-clients`, [Extension client controls](tools/tests/test_holdfast_extension_clients.py)) execute the freestanding C11 (`-O0`/`-O2`) and FreeHold CompCert 3.17 scalar-counter `MUT-CLIENT` oracle with 3 caught fault controls locally; CHERI/Ztso target transport ([Q25bt](#q25bt)) remains open. [Partial evidence](docs/assurance/completion-log.md#q25bi-qualify-the-combined-mutation-client).
  - The local C11 counter now checks exact `AddOnce` allowance identity and preserves the cell and token on refusal. [Allowance replay](docs/assurance/completion-log.md#q25fw-qualify-exact-addonce-allowance-consumption-in-the-local-counter)
  - The local counter refuses retirement at the generation limit and checks that the preceding generation's handle expires after successful retirement. [Generation boundary replay](docs/assurance/completion-log.md#q25gb-qualify-generation-exhaustion-in-the-local-counter)
  - The local counter commits an allowance that reaches the exact `u64` limit and preserves the cell and output on overflow. The bounded request ledger checks exhaustion, joined retirement and reuse under a new generation. [Q25jm](docs/assurance/completion-log.md#q25jm-qualify-the-local-counter-allowance-at-the-u64-limit) · [Q25jn](docs/assurance/completion-log.md#q25jn-qualify-local-counter-request-ledger-exhaustion-and-reuse)
  - Cross-cell handle and token isolation, duplicate request-ID refusal across pending, committed and cancelled lifecycles, and precommit-join and post-cancel guards replay in Rocq and C11. [Q25jx](docs/assurance/completion-log.md#q25jx-qualify-cross-cell-isolation-and-duplicate-request-guards-in-the-local-counter)

<a id="q25bk"></a>

- [ ] **Q25bk · Check and lower the selected handler and async constructs** · 18 h, range 11–25 · X
  - Extend the [branching reaction proof](docs/assurance/completion-log.md#q25pf-simulate-branching-request-tables-from-every-instruction-boundary) to the selected runtime graph and its actual poll and cleanup sites.
  - Extend the [snapshot bytecode simulation](docs/assurance/completion-log.md#q25or-simulate-lowered-snapshot-choices-at-every-instruction-boundary) and [C replay](docs/assurance/completion-log.md#q25ot-replay-compiled-snapshot-handlers-from-every-saved-machine-state) to the selected service, including pending and failure exits. Relate the compiled frame storage to the simulated slots.
  - **Owner:** `handler-lowering`. **Start:** handler-laws, core-frontend and a supplied runtime graph interpretation. **Check:** Complete the existing reviewed handler/async frontend row and selected HA-lowering-erasure join with checked capture boundaries, frame/state/reaction graphs and indexed exits. Retained/native backend producers supply their target theorem once.

<a id="q25bm"></a>

- [ ] **Q25bm · Prove correspondence for the selected extension combination** · 26 h, range 13–39 · X
  - Extend the [source metatheory](#type-system-and-verifier-metatheory) for each added rule and its interactions. Show old judgments and observations are preserved on the shared fragment. Recheck the limits of each decision procedure before extending a completeness claim.
  - Connect the [parsed async request](docs/assurance/completion-log.md#q25ph-bind-direct-await-scoped-spawn-and-commit-to-a-parsed-request) to the checked frontend and the actual helper and child contracts.
  - Extend the [closed handler client](docs/assurance/completion-log.md#q25os-bind-parsed-snapshot-handlers-and-grades-to-the-choice-machine) beyond its checked source shape and prove parser correspondence for the combined extension terms.
  - **Owner:** `extension-correspondence`. **Start:** Selected graded/handler/cell frontend rows and their interpretation laws. **Check:** Complete the reviewed extension SourcePackage row across source binding, insertion, erasure and combined terms; no generated term is accepted solely because it kernel-checks.

<a id="q25bp"></a>

- [ ] **Q25bp · Qualify mixed-assurance linking and closure declarations** · 28 h, range 18–38 · I
  - **Owner:** `preset-linking`. **Start:** preset-policy, packages and applicable artifact/context evidence. **Check:** Complete the reviewed mixed-linking row over reachable implementations, instances, dependencies, generated code and runtime components; downgrade and foreign-boundary changes invalidate dependent guarantees.
  - `evaluate_package_assurance` in `tools/toolchain/assurance_presets.py` qualifies mixed-preset dependency graphs, `checked-on-success` validating wrappers, transitive per-declaration assumption paths, and foreign-boundary invalidation at `source-verified` ([Assurance preset controls](tools/tests/test_holdfast_assurance_presets.py)); artifact/runtime linking remains open. [Partial evidence](docs/assurance/completion-log.md#q25bp-qualify-mixed-assurance-linking-and-closure-declarations).
  - Checked declaration references carry scoped assumptions through private helpers to public callers and distinguish same-named declarations in different locked modules. [Private helper qualification](docs/assurance/completion-log.md#q25fz-qualify-scoped-assumptions-through-private-package-helpers)
  - Each scoped assumption must resolve its declaration selectors inside the package that owns it. An unknown selector refuses the closure. [Selector ownership evidence](docs/assurance/completion-log.md#q25gz-qualify-declaration-selector-ownership-for-scoped-package-assumptions)

<a id="q25bs"></a>

- [ ] **Q25bs · Qualify the asynchronous systems-resource boundary** · 4 h, range 1–7 · I
  - **Owner:** `systems-extension-trial`. **Start:** handler-laws, mutation-laws, selected runtime and concrete resources. **Check:** Run the [fixed-capacity arena trial](docs/language/systems-profile.md#fixed-capacity-arena-trial) with an asynchronous operation. Exercise alignment-induced exhaustion with state preserved, cancellation with a live grant, reset refusal, quiescence, release-gate backing reuse and a late completion. Record peak live payload and peak backing consumed, and account for the reservation in the admitted memory budget.
  - Use the [lifecycle model and trace controls](docs/assurance/completion-log.md#bounded-holdfast-machine-model-checking) for implementation replay. Measure [frontier widths and costs](docs/tooling/model-checking.md#profiling-reachability) on representative workloads before selecting GPU expansion. Compare against the [compact CPU search](docs/assurance/completion-log.md#compact-reachability-frontiers), including setup, transfers, memory and replay. Require identical budgets, checks on duplicate edges, transition coverage and shortest traces in declaration order.
  - Include the [equal-state-count comparison](docs/assurance/completion-log.md#wide-and-narrow-reachability-frontiers) as a control for width, work charges and partial layers.
  - Require reachable witnesses for every declared lifecycle transition after a complete search. [Transition reachability evidence](docs/assurance/completion-log.md#q25kd-refuse-unreachable-machine-transitions)
  - Replay the [combined six-step history](docs/tooling/model-checking.md#finding-states-and-deadlocks) on the selected device. Compare its observable grant and refusal changes with the model, including stale completion after reissue. Check progress under the device's scheduling assumptions separately.
  - Use the [event contract](docs/assurance/arena-lifetimes.md) and [layout checks](docs/assurance/arena-placement.md) for a static backing comparison. Show that the contract covers every admitted execution of the actual client, including late completion. Relate the emitted storage, access guards and caller ownership to the deployed bytes before counting reuse or claiming a target bound.
  - The [local arena lifecycle replay](docs/assurance/completion-log.md#q25fs-qualify-local-arena-grant-and-refusal-replay) checks the modeled submission, refusal and reuse cases. Qualify the selected device binding, extent and DMA ownership with [Q25ej](#q25ej), and bind the full backing reservation to the target admission receipt.
  - The modeled device grant records its exact extent and refuses overlap with a live allocation, while allowing touching intervals. [Grant extent replay](docs/assurance/completion-log.md#q25fy-qualify-disjoint-extents-for-local-arena-grants)
  - The local arena reaches the final grant generation, preserves the new grant on a stale completion and refuses generation exhaustion after release-gated reset. [Generation replay](docs/assurance/completion-log.md#q25gf-qualify-generation-exhaustion-for-local-arena-device-grants)
  - Local accounting charges live grants to payload and to the union of occupied backing. It measures the full reservation separately and preserves usage on overlap and stale-completion refusals. [Q25jo](docs/assurance/completion-log.md#q25jo-measure-live-grant-footprints-in-the-local-arena)
  - Post-reset backing reuse, live-grant allocation refusal, release-gate quiescence guards and slot-table exhaustion replay in Rocq, C11 and CompCert. [Q25jw](docs/assurance/completion-log.md#q25jw-qualify-post-reset-arena-reuse-and-live-grant-allocation-guards)

<a id="q25bt"></a>

- [ ] **Q25bt · Establish concrete resource laws required by selected extensions** · 22 h, range 12–32 · X
  - Supply all roots and translations for the [mapped grant proof](docs/assurance/completion-log.md#q25ps-derive-physical-counter-grants-from-mapped-cpu-and-device-ranges). Protect [slot generations](docs/assurance/completion-log.md#q25py-prove-generation-and-receipt-isolation-through-numerical-request-reuse) and authenticate each [device confirmation](docs/assurance/completion-log.md#q25pv-keep-charged-packet-and-arena-grants-live-until-confirmed-device-completion) before releasing backing.
  - Derive the [physical grant inventory](docs/assurance/completion-log.md#q25pa-exclude-overlapping-physical-grants-from-the-counter-and-private-completion-slot) from protected capabilities. Relate the [pending record](docs/assurance/completion-log.md#q25pb-preserve-represented-completion-records-throughout-pending-packet-histories) and [compiled charge](docs/assurance/completion-log.md#q25pj-execute-the-compiled-rv64-charge-and-private-receipt-stores) to the admitted machine, its ordering rules and authentic device observations.
  - Establish the [atomic step](docs/assurance/completion-log.md#q25og-check-represented-counter-updates-against-a-compiled-rv64-atomic-add), [counter order and ledger](docs/assurance/completion-log.md#q25oh-relate-finite-counter-histories-to-returned-values-and-joined-reset) and [publication order](docs/assurance/completion-log.md#q25oi-prove-packet-visibility-and-reuse-under-ordered-store-buffering) on the admitted machine, including purecap authority, overlapping aliases and device completion.
  - **Owner:** `extension-machine-laws`. **Start:** Shared machine/resource interfaces and frozen selected grade/control/mutation clients. **Check:** Supply additional GF-resource, MUT-ATOMIC and MUT-PUBLISH machine-connected laws, including atomic counter linearization, publication ordering, frame/address stability, capability invariants and service backing reuse. These are beyond the synchronous concrete-resources baseline and outside the 27 parameterized review ranges.
  - Discharge machine-connected atomic/publication VCs using `Katamaran`, `Diaframe`, and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).

<a id="q25bu"></a>

- [ ] **Q25bu · Prove target transport for the selected language extensions** · 64 h, range 34–94 · X
  - Establish the [paired dispatch field interpretation](docs/assurance/completion-log.md#q25rk-relate-paired-service-counters-and-flags-to-numerical-dispatch-and-recovery) from the installed service's generated loads, stores and terminal resource protocol.
  - Establish the [dispatch table interpretation](docs/assurance/completion-log.md#q25qm-check-numerical-request-dispatch-through-each-control-decision) and control boundaries for the installed service and its generated instructions.
  - Relate the [interleaved charge](docs/assurance/completion-log.md#q25pt-interleave-peer-traffic-with-every-compiled-charge-instruction-after-the-atomic-add) and [numerical request visitor](docs/assurance/completion-log.md#q25pw-simulate-the-numerical-request-visitor-from-its-encoded-rows) to the compiled service, installed execution model and protected reservations.
  - Connect the [request frame layout](docs/assurance/completion-log.md#q25pg-preserve-request-frame-contents-through-pending-visits-and-held-exits) and [C11 execution](docs/assurance/completion-log.md#q25pl-replay-the-compiled-request-at-every-saved-state-against-independent-outcomes) to the target. Prove that the [masked charge and receipt stores](docs/assurance/completion-log.md#q25pk-check-cancellation-and-the-private-marker-at-every-charge-instruction-boundary) use the admitted calling convention and commit protocol.
  - **Owner:** `extension-target-transport`. **Start:** Selected extension interpretations/frontend and extension-machine-laws. **Check:** Close GF-target, HA-lowering-erasure and added source/IR representation-to-target simulation for the chosen graded/handler/cell/service constructs. Reuse shared retained-compiler and native interfaces; this is incremental extension transport, separate from source graph reconstruction and original synchronous compilation.
  - Use verified translation validation, single-copy omnisemantics, and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).

<a id="q25bv"></a>

- [ ] **Q25bv · Qualify extension security, cost and admission joins** · 16 h, range 9–23 · X
  - Price the [full campaign through collection and restart](docs/assurance/completion-log.md#q25rm-bound-service-campaigns-through-collection-and-restart) on the installed target, including actual gap bounds.
  - Establish target bounds for the [two-slot work and gap charges](docs/assurance/completion-log.md#q25qn-bound-paired-service-work-under-changing-offers) including collection. Record measurements separately.
  - Check [adaptive counter observations](docs/assurance/completion-log.md#q25pu-prove-public-counter-observations-independent-of-private-packet-contents) on the executable. Price the [activation gaps](docs/assurance/completion-log.md#q25px-account-for-interleaved-request-work-and-activation-gaps) and [exit bounds](docs/assurance/completion-log.md#q25qa-bound-completed-and-quarantined-request-batches-by-their-actual-exits) using the installed service and target.
  - Bind the [decision costs](docs/assurance/completion-log.md#q25pm-cover-adaptive-delivery-and-elapsed-charges-for-bounded-request-paths) and [per-slot rotation bound](docs/assurance/completion-log.md#q25po-isolate-interleaved-request-slots-and-prove-a-tight-rotation-bound) to the installed service's timing and separation guarantees. Account for actual gaps between activations.
  - **Owner:** `extension-security-admission`. **Start:** extension-target-transport and shared contextual-security/admission laws. **Check:** Close MUT-OBSERVE and selected extension leakage, cost/schedule, attribute/TAL and exact-artifact admission joins over real clients. Prove added premises and counterexamples without rebuilding the shared base theorems or inventing new attribute authority.
  - Combine single-copy omnisemantics, `Cerisier` capability logical relations, Octal TAL rules, and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).

<a id="q25bw"></a>

- [ ] **Q25bw · Implement and qualify one bounded asynchronous service runtime** · 43 h, range 21–65 · I
  - Repeat the [cancellation and turnover campaign](docs/assurance/completion-log.md#q25yo-carry-cancellation-through-service-turnover-and-generation-exhaustion) on the frozen service. Establish protected storage, serialized dispatch, delivery by the next boundary and the recovery policy for quarantined slots.
  - Apply [paired admission and collection](docs/assurance/completion-log.md#q25rj-admit-and-collect-two-service-requests-without-partial-consumption) and the [served-prefix proof](docs/assurance/completion-log.md#q25rl-prove-consecutive-service-identities-and-the-exact-served-prefix) to protected counters, the service's recovery policy and its real storage limits. Establish the exclusive owner and disjoint buffer premises.
  - Bind the [C11 dispatcher](docs/assurance/completion-log.md#q25qo-dispatch-paired-requests-and-order-cancellation-against-commit), [restart gate](docs/assurance/completion-log.md#q25qp-protect-service-identities-across-cooperative-restart) and [slot lifetimes](docs/assurance/completion-log.md#q25qq-check-service-storage-and-exhaust-both-request-slots) to protected storage and the production service's recovery policy.
  - Carry the [two-slot development replay](docs/assurance/completion-log.md#q25pz-exercise-paired-request-slots-through-exhaustion-and-held-exits) into the selected production service after its freeze. Qualify the restart policy and actual runtime limits.
  - **Owner:** `holdfast-service`. **Start:** Accepted synchronous release, handler-laws/lowering and service-specific storage/control laws. **Check:** Implement one named service with direct helper await and one explicit child, capacity failure, ready/pending outcomes, commit/cancel races and cleanup failure. Supply required lifecycle/manifest/register acts and cost/schedule joins before acceptance; this adds runtime implementation, not a second budget for general HA proofs.

<a id="q25bx"></a>

- [ ] **Q25bx · Qualify an explicit bounded-pool library** · 24 h, range 10–38 · I
  - **Owner:** `bounded-pool`. **Start:** Concrete ownership laws and the release or service client needing allocation. **Check:** Supply allocator/free-list representation, manifests, capacity/exhaustion, initialization, cancellation/quiescence and reuse proofs under the [bounded-pool boundary](docs/language/first-release.md#release-boundary). Reuse shared backing laws; no implicit allocation, retry or new OS allocator is assumed.
  - Reject reclamation while a surviving list points to backing acquired after the checkpoint. Accept the [owned-copy case](docs/language/first-release.md#ownership-libraries) and verify its retained bytes after the reclaimed storage is reused.
  - For the named client, record peak live payload and peak pool backing occupied or awaiting reclamation. Account for the pool reservation and metadata in its [admitted memory budget](docs/extensions/assurance-profiles.md#what-complete-coverage-must-mean).
  - `tools/rocq/bounded_pool.v` (`BoundedPool`, 20 zero-axiom theorems under `rocqchk`), `tools/toolchain/bounded_pool.py` (`holdfast-parser check-pool`) with compiled restore-hazard and owned-copy Rocq trace replay, and [Bounded pool controls](tools/tests/test_holdfast_bounded_pool.py) pass locally. Concrete CHERI memory lowering and release-client integration remain open. [Partial evidence](docs/assurance/completion-log.md#q25bx-qualify-an-explicit-bounded-pool-library).
  - The modeled pool now distinguishes peak payload from backing awaiting reclamation and checks the full reservation. Reader cleanup and reuse replay after release. The fixed C11 arrays match the modeled reservation. Carry these checks through actual client cancellation, stack usage and target layout. [Q25jg](docs/assurance/completion-log.md#q25jg-prove-pool-cleanup-and-reuse-after-outstanding-loans-drain) [Q25jh](docs/assurance/completion-log.md#q25jh-measure-fixed-c11-pool-storage-and-replay-usage-at-each-step) [Q25iw](docs/assurance/completion-log.md#q25iw-check-bounded-pool-peaks-and-reservation-budgets)
  - Mixed-epoch restoration preserves older and quarantined slots, accounts for the backing released, and refuses atomically when a scratch reader blocks restoration. [Q25jj](docs/assurance/completion-log.md#q25jj-qualify-mixed-epoch-pool-restore-and-refusal)
  - Nested checkpoint restoration, cross-pool handle isolation and monotonic slot generations replay in Rocq and C11 across 28 traces and 15 mutation controls. [Q25ka](docs/assurance/completion-log.md#q25ka-qualify-nested-checkpoints-cross-pool-isolation-and-generation-monotonicity)
  - Apply the [typed link and replacement proofs](docs/assurance/completion-log.md#q25nw-bind-typed-node-loans-to-allocator-steps-and-prove-expiry-across-pool-replacement) to the protected allocator metadata. Establish exclusive control of the identity sequence and each reader's close duty. Charge backing, metadata and stack at the target layout.

<a id="q25ea"></a>

- [ ] **Q25ea · Trial a private linked queue behind a safe package interface** · 96 h, range 48–144 · X
  - **Owner** `linked-queue-trial`
  - **Start** After the [supported release](#q25bc), select an independent consumer that needs a bounded FIFO with a borrowed front element. Use the [bounded pool](#q25bx) and checked private capability load/store and layout laws. Freeze the public behavior, manual baseline, target, evidence endpoint and acceptable caller and target costs before implementation.
  - **Check** Run the [linked-queue trial](docs/assurance/workflow-contract.md#private-linked-queue-trial). Verify the private link and reclamation invariant, replay the importing client's FIFO proof, and obtain the queue client's own final-image receipt. Record every representation detail the caller had to supply and the measured cost per operation. If the released rules cannot express the queue, record the smallest missing law and price its implementation separately. The estimate covers the sequential trial using existing producers.

<a id="q25cf"></a>

- [ ] **Q25cf · Trial selected loop-carried borrowing**
  - **Owner:** `loop-borrow`. **Start:** Use the symbolic view and lending clients and the borrow comparison. **Check:** Qualify the default lending checker and one selected loop-carried loan shape with loop/exit invariants, termination, initialization and borrow restoration. Replay held-out valid and invalid neighbors using general flow and concrete laws.
  - Check that a loan ending before the back edge allows the next element to be lent. Retain the old loan past the next overlapping grant in a neighbor and require a located refusal. Check restoration at normal completion and early exit, including the empty range.
  - The source loan graph evaluates a `while` guard before both outcomes, carrying its failure facts to normal exit and its executed effects to either outcome. An explicit `break` retains its own path's facts. [Guard-exit controls](docs/assurance/completion-log.md#q25cf-trial-selected-loop-carried-borrowing)
  - Symbolic `Span<byte>` lending checks paired `break` and `continue` branches. The bounded source graph replay checks both break exits and both back edges, with a refusal when any restoration is removed. [Mixed-exit evidence](docs/assurance/completion-log.md#q25cf-trial-selected-loop-carried-borrowing)
  - [ ] **Q25fa · Qualify carried loans and represented lending exits** · 32 h, range 16–48 · X
    - Extend the [core store proof](docs/assurance/completion-log.md#q25yw-prove-exact-lending-filter-access-and-loan-restoration-in-the-core-store), [emitted filter comparison](docs/assurance/completion-log.md#q25yx-replay-emitted-lending-filters-against-core-and-c-observations) and [mutable field execution](docs/assurance/completion-log.md#q25yz-carry-a-mutable-field-loan-through-represented-loop-execution) to a held-out carried-loan shape. Bind source invariants and exit derivations to represented resources through installed target execution. [Current lending replay](docs/language/loan-analysis.md#lending-filtering-loops-with-borrowed-returns).
    - Returning ranges check exhaustive Boolean matches with `continue` and `break` in either arm order. Replay checks subsequent writeback and returned-view, descriptor and frame observations on all four exits. An opposite surviving-branch assertion refuses. [Match exit replay](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits).
    - A symbolic `while` carries an exclusive loan of a fixed nested field. Rocq checks writeback, frame and caller reuse on empty, early and ordinary exits. Rebinding to a different place is refused at the assignment. [Partial evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits).
    - The lending filter checks a borrowed-view return alongside `out` initialization. Rocq checks the selected index, view and owner at a hit, exhaustion and the empty range. Removing an assignment refuses at the corresponding return. [Exit evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - A shared input borrow carried through `while` retains its declared region. Rocq checks the returned byte, owner writeback and frame on early, ordinary and zero-iteration exits. Returning a reference from an unrelated region is refused at that return. [Region replay](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - Returning `while` loops check positive measures on active iterations, preservation of invariants and strict progress on continuing paths. Rocq replay checks descriptor restoration and caller reuse for a carried mutable `Span<byte>`. [Returning-loop evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - A nonzero-start lending range checks invariants at break and on continuing paths, strict progress on continuation, and same-iteration write history at a borrowed-view return. Rocq checks writeback, frame and restoration across the four exits. [Returning-range evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - A conditional `continue` skips a following break and carries its byte writeback to the next iteration. Rocq checks the hit, break, exhaustion and empty-range observations and descriptor restoration. [Conditional continuation evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - Separate `continue` and `break` guards before a borrowed return preserve byte writeback and check the remaining body under each false guard. Rocq checks the four exits and a proof obligation that uses the surviving path fact. [Guarded exit evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - An explicit branch pair in a returning lending range carries the surviving guard and owner writeback into the borrowed return after branch-local disposal. Rocq checks both arm orders across all four exits. An opposite guard assertion and a reference to an expired branch name refuse at source. [Branch exit evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - A guarded early error return restores the owner with its own byte write. The borrowed-view continuation retains the false guard, and an opposite assertion refuses at its source location. [Early error evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - A nested conditional can break or return an error while the surviving path carries its guard and byte writes into the borrowed-view return. Rocq checks explicit and implicit fallthrough, and source controls reject an invalid guard, a newly reachable path and an expired branch binding. [Nested exit evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - Symbolic break and continue refuse at an iteration-local `using` declaration they would cross. With the scope around the loop, Rocq checks returned view, writeback, frame and restoration across all four exits. [Scoped exit evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)
    - `tools/rocq/lending_loop_lowering.v` (`LendingLoopLowering`, 13 audited theorems across 25 theorem/lemma declarations, 0 axioms under `rocqchk`) and `tools/toolchain/lending_loop_lowering.py` (`holdfast-parser check-lending-loops`, [Lending loop lowering tests](tools/tests/test_holdfast_lending_loop_lowering.py)) lower carried-loan and lending-loop patterns to freestanding C11/CompCert across hit, break, exhaustion, empty, and error exits with negative source and C fault controls; concrete CHERI target admission remains open. [Represented lowering evidence](docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits)

#### Next-generation type-system, verification, and kernel-diversity extensions

<a id="q25eq"></a>

- [ ] **Q25eq · Qualify relational and constant-time information-flow contracts** · 20 h, range 12–28 · I
  - **Owner:** `relational-ifc`. **Start:** Closed effects and TAL constant-time requirements. **Check:** Prove low-equivalence noninterference, constant-time leakage-trace equivalence, and self-composed product-program soundness under the [relational IFC contract](docs/extensions/quotients-relational-sessions.md#relational-and-information-flow-contracts).
  - Relate the [typed blocks and split slots](docs/assurance/completion-log.md#q25rz-prove-stateful-information-flow-through-typed-blocks-and-split-stack-slots) to the admitted target instructions, memory faults and leakage trace. Join TAL constant-time obligations via PLDI 2025 single-copy omnisemantics and CCS 2025 Octal stack partitioning.
  - `tools/rocq/relational_ifc.v` (`RelationalIFC`, 9 zero-axiom theorems bridged to `GradedDomains.SecurityBase` under `rocqchk`), `tools/toolchain/relational_ifc.py` (`holdfast-parser check-ifc`), compiled product replay, and [Relational IFC controls](tools/tests/test_holdfast_relational_ifc.py) pass locally; TAL lowering joins remain open. [Partial evidence](docs/assurance/completion-log.md#q25eq-qualify-relational-and-constant-time-information-flow-contracts).
  - Stateful memory IFC, bounded-repeat loop noninterference, delimited program declassification, and freestanding C11/CompCert constant-time trace replay pass with 15 zero-axiom theorems and 4 caught fault controls. [Q25jz](docs/assurance/completion-log.md#q25jz-qualify-stateful-memory-ifc-loop-noninterference-and-c11-constant-time-replay)

### Certificate-producing SMT and agentic proof engineering

The Rocq proof harness and SMT trial are qualified for their recorded WSL
workloads. Optional host distribution remains deferred.
[Proof harness](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness) ·
[SMT trial results](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations)

<a id="q25ff"></a>

- [ ] **Q25ff · Qualify optional host SMT distribution** · 48 h, range 24–72 · I
  - **Owner** `smt-distribution`
  - **Start** Resume packaging when the selected cross-platform tools and their transitive dependencies meet the [licensing](COPYRIGHT.md) and [dependency](tools/README.md#dependency-and-version-policy) rules. Keep CLN and GLPK disabled in cvc5. In WSL, Ethos accepted all 12 CPC proofs. Carcara refused the two bit-vector Alethe proofs at `bv_bitblast_step_const`, and its default build linked LGPL dependencies. [Trial builds and licenses](THIRD-PARTY.md#q25fp-and-q25fe-local-wsl-development-tools)
  - **Check** Package the qualified upstream executable and Apache-2.0 adapter as an opt-in host tool. Pin and record the solver, format, reconstruction, checker and supported theory rules. Qualify fresh installs and upgrades on supported hosts, bound discovery and replay, and reproduce acceptance from retained evidence with search disabled. Record the exact use and redistribution terms in [THIRD-PARTY.md](THIRD-PARTY.md).

### Deferred numerical workload selection

The e-means candidate is outside the priced portfolio. Revisit it when an independent
search-index or quantization-codebook consumer has a frozen contract and the required
arithmetic, sequence libraries and compiler joins are qualified. The
`numerical-client-selection` owner can then price one bounded assignment-and-update
pilot and any additional numerical semantics. Acceptance requires an independent oracle,
checked source, artifact and resource evidence, and separate measurements of numerical
quality and target cost. [Bounded pilot contract](docs/extensions/numerical-workloads.md#bounded-pilot-acceptance)
Freeze the [numerical guarantee](docs/extensions/numerical-workloads.md#portability-and-numerical-guarantees)
before target selection. Review reproducibility and qualified error bounds against the
selected scalar, vector or device operations.

<a id="owner-to-budget-allocation"></a>

### HoldFast whole-system authoring proposal

Whole-system authorship is conditional on the selected inventory. HoldFast sources define
the software, contracts, proofs, ISA and authored hardware. Software and its proofs
share one implementation. Generated Clight, Rocq terms, binaries, simulators and RTL
remain valid outputs. [Authoring contract](docs/extensions/unified-source-contract.md#authoring-end-state)

Select proof, compiler and hardware work independently as their inputs arrive. Reuse the
qualified Menhir grammar and extracted pure parser. Wider source correspondence belongs
to the checked frontend, HoldFast-authored parsing to the native compiler, and seed
retirement to bootstrap. Adopt a replacement machine model in one generation across its
consumers, including both sides of hardware refinement.
[Parser qualification](docs/tooling/parser.md) · [Frontend](#q25at) · [Bootstrap](#q25dk) ·
[Migration gate](docs/extensions/unified-source-contract.md#migration-and-retirement)

Full self-hosting is the long-term goal. Beyond the native compiler bootstrap,
qualify a HoldFast proof kernel as the default and implement in HoldFast any
SMT solver the self-hosted toolchain uses. Maintain Gallina emission and Rocq
replay as an opt-in backend for independent checking.
[Proof backend contract](docs/extensions/unified-source-contract.md#software-and-proof-boundary)

#### Tooling and metaprogramming

Start with the existing compiler facts and a named consumer. Indexing takes resolved
package identities, BSP takes the locked build graph, and native DAP takes exact-image
debug information and a qualified simulator. For code generation, the reviewed descriptor protocol lets
hygienic construction start before the codec is finished. Its checked constructors then
unblock the codec. [Protocol contracts](docs/tooling/tooling-protocols.md) ·
[Descriptor protocol](docs/assurance/completion-log.md#q25cx-qualify-opt-in-descriptions-and-one-codec-derivation) · [Construction](docs/assurance/completion-log.md#q25cy-qualify-hygienic-typed-construction-and-generated-evidence)

<a id="q25ch"></a>

- [ ] **Q25ch · Publish qualified compiler inspection services**
  - **Owner:** `holdfast-compiler-services`. **Start:** Qualified frontend/diagnostic producers; backend for lowering views. **Check:** Meet the [inspection contract](docs/tooling/tooling-protocols.md#compiler-inspection-api) with versioned schemas, bounded snapshots/queries, origins, source reconstruction and stale-handle/input refusal in an independent consumer. Shared identities and producer semantics are charged once here and at their existing producers.
  - The pure producer supplies schema-7 source, token, trivia and syntax-tree snapshots bound to the interpreter identity. It records lexical scopes, memberships and structured identifier and expression types for bounded queries. [Partial evidence](docs/assurance/completion-log.md#q25ch-publish-qualified-compiler-inspection-services) retains wider views and their producer prerequisites.
  - The standalone reader consumes the existing pure producer. Wider views require their own qualified producers.
  - Qualify [mapped definitions](docs/tooling/lsp-prototype.md#locked-mathematical-package-navigation) in independent clients. Check escaped keys, shared origins, ambiguous reverse queries and stale overlays against the original input bytes.
  - `holdfast inspect-diff` compares signatures and resolved module dependencies between two checked revisions. It publishes the source and producer identities and the authored uses supporting changed edges. [Fact comparison evidence](docs/assurance/completion-log.md#q25kf-compare-checked-pure-compiler-facts)
  - [ ] **Q25dt · Complete the remaining compiler inspection qualification** · 1 h, range 1–1 · I
    - Retain qualified wider-language/import/generated/proof/lowering producers and all Q25ch acceptance duties beyond the independently consumed pure snapshots.
    - `holdfast-parser inspect-math` exports bounded mathematical snapshots with locked multi-module resolution and `open-goals` obligation views. Its offline reader finds a generated proof's source operation and declaration from the exact standalone or locked-module Gallina output. [Generated-origin evidence](docs/assurance/completion-log.md#q25dt-complete-the-remaining-compiler-inspection-qualification)
    - The offline mathematical reader rechecks workspace and lock identities against the retained package snapshot. Stale imports, mismatched locks, unrelated source paths and foreign handles refuse. [Locked query evidence](docs/assurance/completion-log.md#q25dt-complete-the-remaining-compiler-inspection-qualification)
    - Given the generated proof text, the reader rechecks the solver ledger and restricts it to an authored declaration or obligation. [Q25jf](docs/assurance/completion-log.md#q25jf-verify-and-filter-solver-assumptions-against-generated-proofs)
    - Offline symbol queries check declared modules, unique declaration references and byte boundaries in the selected source. [Q25jl](docs/assurance/completion-log.md#q25jl-check-offline-mathematical-reference-spans-and-ownership)
    - With the workspace and lock supplied, the reader binds the selected module and checks ranges for declarations, references and specializations against each module's locked bytes. [Q25jp](docs/assurance/completion-log.md#q25jp-check-locked-dependency-spans-in-offline-mathematical-inspection)
    - The offline reader checks each concrete piece's kind against its retained spelling before verification and token lookup. [Q25kj](docs/assurance/completion-log.md#q25kj-check-concrete-piece-kinds-in-offline-mathematical-inspection)
    - `holdfast-parser inspect-lowering` publishes schema-2 snapshots and resolves bounded queries offline against exact retained HoldFast and C bytes. The offline checks refuse stale inputs and inconsistent receipts. Target-image views and the remaining wider producers are pending. [Lowering inspection evidence](docs/assurance/completion-log.md#q25dt-complete-the-remaining-compiler-inspection-qualification)
    - The offline lowering reader checks authored lines and Unicode columns against byte spans for source maps, erased proofs and operation receipts. [Coordinate controls](docs/assurance/completion-log.md#q25dt-complete-the-remaining-compiler-inspection-qualification)
    - An authored byte offset selects its enclosing C mapping or erased proof, even when the two share a source line. [Offline byte lookup](docs/assurance/completion-log.md#q25fv-qualify-byte-precise-offline-source-to-c-inspection)
    - The offline reader checks that each inline proof or assertion erasure has one receipt for its authored span and declaration. [Erasure identity evidence](docs/assurance/completion-log.md#q25ga-qualify-inline-proof-erasure-in-retained-lowering-inspection)
    - Offline verification checks standalone `theorem`, `lemma` and `definition` erased proof entries against their authored spans, keywords, declaration names, uniqueness and absence from emitted C headers. [Q25jv](docs/assurance/completion-log.md#q25jv-qualify-top-level-erased-proof-checks-in-offline-lowering-inspection)
    - Offline queries cover recorded direct statement calls and two-phase receiver calls at the C11/Clight endpoint. [Call inspection evidence](docs/assurance/completion-log.md#q25fi-qualify-offline-synchronous-call-inspection)
    - The offline signature query locates matching C prototypes and definition headers for authored runtime declarations and reports hidden backing and result parameters. [Signature inspection evidence](docs/assurance/completion-log.md#q25fo-qualify-offline-inspection-of-emitted-c-signatures)
    - The offline C-line query finds the enclosing authored function even on lines without a statement source map. [Function lookup evidence](docs/assurance/completion-log.md#q25fr-qualify-offline-lookup-of-authored-functions-from-emitted-c-lines)
    - The offline reader checks each operation receipt against the authored span, declaration and C range of its mapped statement. [Operation origin evidence](docs/assurance/completion-log.md#q25gd-qualify-operation-receipt-origins-in-retained-lowering-inspection)
    - Snapshot verification and every offline query check each mapped runtime statement against its owning C function body. [Function ownership evidence](docs/assurance/completion-log.md#q25gh-qualify-c-function-ownership-for-retained-lowering-origins)
    - Resolved and receiver calls require a matching call symbol in emitted code. A comment or literal containing the symbol cannot supply that evidence. [Call evidence](docs/assurance/completion-log.md#q25gl-qualify-emitted-c-call-tokens-in-retained-lowering-inspection)
    - Every recorded call requires a distinct emitted C token. The offline reader refuses duplicate authored sites and reuse of one C token for two nested receivers. [Call site evidence](docs/assurance/completion-log.md#q25gq-qualify-distinct-emitted-call-sites-in-retained-lowering-inspection)
    - Offline signature and function queries require headers in emitted C code. [Function header evidence](docs/assurance/completion-log.md#q25gu-qualify-emitted-function-headers-in-retained-lowering-inspection)
    - The offline expansion reader checks source spans and declaration ownership in the selected module. Combined handle and position queries respect both selectors. [Expansion lookup evidence](docs/assurance/completion-log.md#q25gy-qualify-module-scoped-mathematical-expansion-inspection)
    - Offline inspection resolves nested and imported generic calls to their declarations and inferred or explicit scalar type arguments. [Specialization evidence](docs/assurance/completion-log.md#q25hc-qualify-offline-inspection-of-scalar-generic-call-specializations)

<a id="q25ci"></a>

- [ ] **Q25ci · Extend semantic editor services beyond the pure prototype**
  - **Owner:** `holdfast-lsp`. **Start:** Compiler services and qualified wider-language facts. **Check:** Meet the [LSP contract](docs/tooling/tooling-protocols.md#language-server-protocol) for selected workspace navigation, completion/signatures, rename, checked actions, token deltas and read-only proof inspection in two clients. Reuse Q25n/o/u and refuse stale or capturing edits.
  - Compiler-backed callable/value/literal discovery, signatures, token deltas and bounded single-expression recovery invalidate stale producer generations. Pinned Neovim and Vim qualify discovery, recovery and deltas. Neovim and Emacs/Eglot both apply checked local renames and reject stale versions. [Editor evidence](docs/assurance/completion-log.md#q25ci-extend-semantic-editor-services-beyond-the-pure-prototype).
  - [ ] **Q25dp · Complete the remaining semantic editor qualification**
    - Retain Q25ci's wider-producer, workspace, proof/action, incomplete-source and client acceptance duties. Reuse the qualified pure discovery, deltas and two-client local rename.
    - [ ] **Q25dv · Complete the wider semantic editor and client qualification** · 10 h, range 7–13 · I
      - [Read-only proof attempts](docs/assurance/completion-log.md#read-only-proof-attempts) cover direct named justifications in standalone modules through MCP and LSP. [Two editors](docs/assurance/completion-log.md#restoring-a-locked-package-justification) now inspect and repair a direct imported justification. Extend this to wider proof forms and clients.
      - Two independent editors qualify versioned local rename and the checked Boolean comparison edit against an unsaved overlay. Wider producers, workspace services, general incomplete-source support and wider actions remain open. [Semantic-edit evidence](docs/assurance/completion-log.md#q25dv-complete-the-wider-semantic-editor-and-client-qualification)
      - `holdfast-lsp --proof-hover` projects named term-hole goals and scoped inline assertion facts from unsaved standalone mathematical buffers. The stdio trial checks Unicode locations, proof repair and changed guards. [Proof-hover evidence](docs/assurance/completion-log.md#q25dv-complete-the-wider-semantic-editor-and-client-qualification)
      - `holdfast-lsp --qualify-proof-hover` checks the standalone hover flow in pinned Neovim and Eglot, including proof repair, hole removal and unchanged disk bytes. [Client proof-hover evidence](docs/assurance/completion-log.md#q25dv-complete-the-wider-semantic-editor-and-client-qualification)
      - Locked mathematical package [definitions](docs/assurance/completion-log.md#q25fq-qualify-locked-mathematical-package-definitions-in-two-editors), [references](docs/assurance/completion-log.md#q25gp-qualify-locked-mathematical-package-references-in-two-editors) and [workspace symbols](docs/assurance/completion-log.md#q25gr-qualify-locked-mathematical-workspace-symbols-in-two-editors) have two-client qualification in the checked scalar closure. Two editors also check hover, parameter selection and document symbols. [Q25is](docs/assurance/completion-log.md#q25is-qualify-locked-package-hover-signatures-and-document-symbols)
      - The editor offers [checked alternatives](docs/assurance/completion-log.md#checked-call-and-proof-alternatives) for one unfinished argument or direct proof call in the locked package. Two editors also rename across locked modules and repair missing arguments. Qualify general incomplete-source handling, wider actions and other producers. [Q25jd](docs/assurance/completion-log.md#q25jd-qualify-versioned-rename-across-locked-modules) [Q25je](docs/assurance/completion-log.md#q25je-repair-missing-call-arguments-in-two-editors) [Q25it](docs/assurance/completion-log.md#q25it-restore-unfinished-imported-calls-in-two-editors)
      - A versioned fix restores a missing call delimiter in the checked scalar closure. Neovim and Emacs/Eglot apply the closing-parenthesis fix before resuming package operations. [Q25ki](docs/assurance/completion-log.md#q25ki-qualify-missing-call-delimiter-repair-in-locked-packages)
      - Compare cold, repeated and post-edit requests in both clients with the [call index](docs/assurance/completion-log.md#signature-lookup-and-package-edit-replay) and [request-local provider reuse](docs/assurance/completion-log.md#provider-reuse-for-locked-edits). Include invalidation, retained memory, time to first useful answer and exact ordered edits.

<a id="q25cq"></a>

- [ ] **Q25cq · Emit and qualify exact-image native debug information** · 128 h, range 72–184 · I
  - **Owner:** `holdfast-dwarf`. **Start:** Executable backend, fixed purecap ABI and compiler-owned maps. **Check:** Meet the [DWARF contract](docs/tooling/tooling-protocols.md#dwarf-native-debug-information) for scopes/types/locations/inlining/unwind and capability metadata in independent readers, including optimized-away values, malformed sections and stale-image refusal.
  - `tools/toolchain/dwarf_debug.py` (`holdfast-parser emit-dwarf` / `verify-dwarf`) emits ELF64 RISC-V DWARF v4 sidecars (`0x8048` user language code, `SHF_ALLOC == 0`, `.note.gnu.build-id` SHA-256 binding, CIE/FDE unwind, locationless erased ghost terms) verified by `/usr/bin/readelf` and [DWARF/DAP controls](tools/tests/test_holdfast_dwarf_dap.py) across the packet assembly controls; general C/Clight backend DWARF emission remains open. [Partial evidence](docs/assurance/completion-log.md#q25cq-emit-and-qualify-exact-image-native-debug-information).
  - `tools/toolchain/sync_dwarf.py` (`holdfast-parser emit-sync-dwarf`) emits ELF64 RISC-V DWARF v4 sidecars (`holdfast-sync-dwarf-sidecar-v1`) for general `sync_lowering` modules with optional FreeHold `ccomp` metadata, `/usr/bin/readelf` checks, and stale/malformed/`SHF_ALLOC` refusals verified in [Sync DWARF and inspection controls](tools/tests/test_holdfast_sync_dwarf_inspect.py); external target-image [Q25am](#q25am)–[Q25aq](#q25aq) remain open. [Sync DWARF evidence](docs/assurance/completion-log.md#q25cq-emit-and-qualify-exact-image-native-debug-information).
  - The control ELF and sidecar are checked against fresh lowering, including proof scopes and source coordinates. Bind these mappings to the final instructions and recover optimized locations under the purecap ABI. [Q25iu](docs/assurance/completion-log.md#q25iu-recheck-synchronous-dwarf-maps-and-proof-scopes)

<a id="q25cz"></a>

- [ ] **Q25cz · Qualify selected cross-feature metaprogramming clients** · 116 h, range 56–176 · X
  - **Owner:** `meta-composition`. **Start:** Selected meta and graded/resource/control laws plus the actual backend endpoint. **Check:** Run the [meta qualification](docs/extensions/metaprogramming.md#qualification) on independently specified clients, well-formed negatives, stale dependency edits and runtime/code-growth controls. This funds client composition, not the other extensions' underlying proofs.
  - Exercise [locked external inputs](docs/extensions/metaprogramming.md#locked-external-inputs-and-replay) on a client that replays with its original input source unavailable. Refuse changed bytes and missing inputs. Include [explicit dictionary selection](docs/extensions/metaprogramming.md#named-dictionaries-and-explicit-selection) when the client uses multiple lawful implementations of one interface. An unrelated import must preserve implicit selection.
  - Use the [FreeHold interface client](docs/tooling/elaboration-prototype.md#checking-a-freehold-export) for the host comparison. Independently review decoder correspondence, measure change and replay costs, and check erasure and code growth at the selected backend. Keep the [copy-service trial](#independent-copy-service-trial) independent.

#### Whole-system delivery

Split the frozen inventory by actual dependencies. Keep mutually dependent
components together. For each repeated proof or block pattern, qualify one
instance and its consumer, then give independent groups the checked theorem
and its exact premises. Discharge the remaining instances in parallel. Check
coverage against every frozen subject, including generated inputs and foreign
dependencies. Keep independent expected outcomes and [fault cases](docs/extensions/unified-source-contract.md#qualification-cases).

- **Software and proofs.** Prioritize [proof rules](#q25db) needed by both
  migrated components and bootstrap. Start [software migration](#q25dc) on
  the accepted retained route as each contract passes. Carry the same
  implementation and caller proofs to the direct backend with fresh
  representation, link and final-image evidence.
- **Native compiler.** After [IR review](#q25dd), [implementation](#q25de)
  and [representation proofs](#q25df), qualify the unoptimized path through
  [image construction](#q25dh), [preservation](#q25di) and [held-out trials](#q25dj).
  Use that qualified path for [bootstrap](#q25dk) once proof authorship is
  sufficient. In parallel, validate the frozen [optimizations](#q25dg).
  Replay every affected pass and repeat preservation and qualification on
  the optimized images. Keep the full pipeline open until both pass.
  [Bootstrap criteria](docs/extensions/unified-source-contract.md#bootstrap-and-qualification)
- **Machine and hardware.** Prove [block refinement](#q25dm) against the
  pinned Sail interface as block contracts arrive. Keep it authoritative
  while [machine agreement](#q25dl) is proved. Generate the list of affected
  consumers from their dependencies, then recheck them in parallel against
  one candidate generation. [Retirement](#q25dn) waits for every consumer,
  both sides of hardware refinement, rebuilt images and the required amendments.
  [Replacement admission](docs/extensions/unified-source-contract.md#replacement-admission)

<a id="q25db"></a>

- [ ] **Q25db · Qualify complete proof authorship for the frozen proof inventory** · 62 h, range 38–86 · X
  - Extend [structural induction](docs/assurance/completion-log.md#q25mm-check-structural-induction-across-locked-proof-packages) beyond direct uniform recursion. The 58 inventory statements include [evaluation and progress](docs/assurance/completion-log.md#q25ny-replay-graded-evaluation-and-pure-value-progress-through-a-locked-importer) and [typing and demand](docs/assurance/completion-log.md#q25nz-check-typing-demand-widths-and-conversion-refusal-through-a-locked-importer). Replace the [remaining proof scripts](docs/assurance/completion-log.md#q25ob-replay-the-graded-core-with-the-authored-laws-and-check-proof-dependencies) and handwritten adapters. Qualify the full inventory, including typing preservation, evaluation safety and erasure.
  - **Owner:** `holdfast-proofs`. **Start:** Checked frontend and independently reviewed proof subjects. **Check:** Meet the [proof-authorship boundary](docs/extensions/unified-source-contract.md#software-and-proof-boundary) for the frozen package inventory, including universes, inductive/coinductive reasoning and logical relations; reconstruct/audit kernel terms with no mandatory handwritten fallback. The underlying machine/security theorems retain their shared owners.
  - [Nested induction](docs/assurance/completion-log.md#q25kq-prove-lexicographic-descent-across-locked-mathematical-packages), [guarded quantifier instantiation](docs/assurance/completion-log.md#q25kr-reconstruct-quantified-proofs-from-shared-arguments-and-guarded-rules) and [polymorphic simulation](docs/assurance/completion-log.md#q25ks-specialize-an-imported-simulation-theorem-across-two-representations) now have importing clients. Apply them to matching inventory proofs. Retain the existing proof for each uncovered subject.
  - Accelerate inventory proof synthesis and arithmetic/congruence reconstruction via [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness) and [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) clean-room reflective SMT.
  - When an inventory theorem exceeds the [mathematical fragment](docs/tooling/elaboration-prototype.md), retain the first missing rule and an importing client that needs it. Qualify the rule by replaying the original statement and its client and auditing both for added assumptions. Reject a case that violates the new rule, such as an inconsistent universe constraint for a polymorphic theorem or an invalid decrease for well-founded recursion.
  - [Induction, quantified premises, existential proofs and modular arithmetic](docs/assurance/completion-log.md#q25db-qualify-complete-proof-authorship-for-the-frozen-proof-inventory) have local examples and refusal controls. Replay the frozen inventory and its importers before assessing full coverage.

<a id="q25dc"></a>

- [ ] **Q25dc · Migrate the frozen operational software inventory** · 760 h, range 400–1,120 · X
  - **Owner:** `holdfast-software`. **Start:** Accepted release, its retained target route and supplied component contracts. **Check:** Meet the software-authoring boundary beyond the two release clients: every frozen first-party component, exit, resource/security contract and exact final-byte join uses the same HoldFast-authored implementation, without a separate optimized rewrite. Existing OS functionality/algorithm construction is not repriced as migration.
  - Automate component proof migration using [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness), [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations), `Diaframe`, and `Katamaran`.

<a id="q25dd"></a>

- [ ] **Q25dd · Define and admit the native compiler interpretations** · 1 h, range 0.5–1.5 · X
  - The [checked projection](docs/assurance/completion-log.md#q25nu-check-stage-0-client-and-optimizer-projections-from-canonical-json-bytes) covers all 25 client functions. Connect the canonical export to the frontend derivations and the entry state to the admitted machine.
  - The [optimizer proof](docs/assurance/completion-log.md#q25np-preserve-stage-0-access-order-and-frame-budgets-across-scalar-rewrites) covers the selected scalar rewrites. General pass correspondence remains open.
  - **Owner:** `native-ir`. **Start:** Accepted source interpretation, target contract and reviewed replacement duties. **Check:** Define the selected native IRs, source/IR meanings, pass interfaces and admission subjects under the [native compiler contract](docs/extensions/unified-source-contract.md#native-verified-compiler-and-self-hosting); independently review the complete pipeline scope before implementation.
  - Use PLDI 2025 first-class semantic IR dialects, single-copy omnisemantics, and a minimal unoptimized Stage-0 bootstrap IR.
  - FreeHold selected the direct backend for resident distribution. Independent Stage 0 review covered both client exports, static calls, borrow modes and frame slots. The abstract evaluator has eight zero-axiom theorems. [Stage 0 evidence and frozen reports](docs/assurance/completion-log.md#q25dd-define-and-admit-the-native-compiler-interpretations)
  - Use the [independent schema 2 replay](docs/assurance/completion-log.md#q25dd-define-and-admit-the-native-compiler-interpretations) of both clients to check the interpretation proof against the frozen observations. The Stage 0 replay checks slot transitions, reclamation, ring arithmetic, copy limits and little-endian word access. It also checks publication and clearing of metadata between the payload copy and ring update. Extend these checks to the remaining service terms. [Q25iv](docs/assurance/completion-log.md#q25iv-prove-stage-0-copy-service-slot-transitions-and-reclamation-checks) [Q25iz](docs/assurance/completion-log.md#q25iz-check-stage-0-ring-indexing-and-scalar-copy-limits) [Q25ja](docs/assurance/completion-log.md#q25ja-prove-stage-0-little-endian-metadata-round-trips) [Q25ji](docs/assurance/completion-log.md#q25ji-prove-stage-0-metadata-publication-clearing-and-record-isolation) [Instruction selection and linkage](#q25dh) also require qualified Q35p and Q35b machine inputs. M1.10 qualification and [resident rebuilding](#q25dk) remain open.

<a id="q25de"></a>

- [ ] **Q25de · Author the selected native parser and compiler in HoldFast** · 6 h, range 4–8 · X
  - Extend the [control expression trees](docs/assurance/completion-log.md#q25ym-parse-located-control-expressions-in-holdfast-and-compare-their-trees-with-menhir), [generic applications and chains](docs/assurance/completion-log.md#q25zg-disambiguate-generic-applications-and-comparison-chains-in-holdfast) and [statement trees](docs/assurance/completion-log.md#q25zh-recover-statement-trees-and-nearest-else-bindings-in-holdfast) through block lambdas, typed callbacks and grouped interiors. Retain the independent comparison for [iteration binders](docs/assurance/completion-log.md#q25ya-parse-iteration-modes-element-types-grades-and-positions-in-holdfast), [grade boundaries](docs/assurance/completion-log.md#q25zi-preserve-generic-arguments-inside-parameter-and-iteration-grades), [template interiors](docs/assurance/completion-log.md#q25yb-index-nested-template-holes-and-replay-their-expression-tokens-against-menhir) and [nested control boundaries](docs/assurance/completion-log.md#q25yc-locate-control-operands-and-nested-exit-boundaries-in-the-holdfast-surface-index), including malformed input.
  - The [span checks](docs/assurance/completion-log.md#q25wk-preserve-span-descriptors-across-symbolic-parser-loops) support the [pure parser driver](docs/assurance/completion-log.md#q25wl-drive-the-complete-pure-parser-and-bounded-event-output-in-holdfast), [surface scan](docs/assurance/completion-log.md#q25wm-scan-complete-surface-inputs-and-compare-token-and-comment-extents) and [module and import recognition](docs/assurance/completion-log.md#q25wn-index-surface-module-and-import-paths-in-holdfast) in HoldFast.
  - Extend the [declaration index](docs/assurance/completion-log.md#q25xb-index-nested-surface-declarations-and-members-in-holdfast), [binders](docs/assurance/completion-log.md#q25xc-recover-generic-and-parameter-binders-from-surface-signatures), [type and grade sites](docs/assurance/completion-log.md#q25xf-distinguish-binder-type-grade-and-mode-sites-in-the-surface-index) and [clause boundaries](docs/assurance/completion-log.md#q25xd-locate-contract-proof-and-cancellation-boundaries-in-surface-declarations) through expressions, statements and full tree construction. Extend the [type parser](docs/assurance/completion-log.md#q25xo-parse-nested-type-arguments-and-callable-signatures-in-holdfast) and [local annotations](docs/assurance/completion-log.md#q25xp-index-explicitly-typed-local-bindings-in-holdfast-bodies) through expression and statement construction. Replace the bootstrap dependencies on host name resolution, semantic adaptation and I/O.
  - Extend [token windows](docs/assurance/completion-log.md#q25vy-drive-scanning-and-token-windows-from-holdfast-spans), [stack transitions](docs/assurance/completion-log.md#q25vz-schedule-predictive-stack-operations-in-holdfast), [tree events](docs/assurance/completion-log.md#q25wa-select-located-tree-fields-and-reduction-events-in-holdfast) and [delimiter indexing](docs/assurance/completion-log.md#q25wb-maintain-the-surface-delimiter-stack-in-holdfast) through the remaining surface grammar and compiler closure.
  - Apply the [complete-build publication rule](docs/assurance/completion-log.md#q25rr-withhold-rocq-support-outputs-until-all-dependency-jobs-finish) and [three-policy scheduling comparison](docs/assurance/completion-log.md#q25rs-compare-three-schedules-on-real-rocq-support-builds) to the HoldFast compiler's own body and proof jobs on the frozen compiler closure.
  - **Owner:** `native-implementation`. **Start:** native-ir and sufficient supported HoldFast implementation/proof facilities. **Check:** Implement the declared compiler/parser closure in HoldFast, preserving grammar/source identities and explicit unsupported diagnostics. Reuse the qualified frontend specification and corpus; seed/development dependency retirement waits for bootstrap.
  - Implement a minimal unoptimized Stage-0 direct CHERI-RISC-V backend and declarative ISLE-style selection rules first; keep optimizations as untrusted heuristics gated by a verified validator.
  - Use [compiler latency and storage trials](docs/extensions/unified-source-contract.md#compiler-latency-and-storage-trials) to compare bounded dense storage, header indexing, parallel body checking and proof/code generation overlap on the frozen compiler closure.
  - Check the [nested lookahead controls](docs/assurance/completion-log.md#surface-parenthesis-lookup) in complete surface parses, including malformed input and interpolation boundaries.
  - Compare size-aware scheduling against serial order and static partitions. Exercise uneven dependency chains and multiple failures using the [support build controls](docs/assurance/completion-log.md#scheduling-independent-rocq-units). Check that an unfinished or failed job cannot authorize publication.

<a id="q25df"></a>

- [ ] **Q25df · Prove native representation and erasure preservation** · 158 h, range 86–230 · X
  - Connect the checked [signatures](docs/assurance/completion-log.md#q25wv-check-complete-stage-0-signatures-and-parameter-placement), [input protection](docs/assurance/completion-log.md#q25ww-derive-stage-0-input-protection-from-typed-arguments) and [four register routes](docs/assurance/completion-log.md#q25wx-check-represented-calls-on-four-stage-0-register-routes) to frontend derivations for all annotated exports and the concrete ABI.
  - Authenticate the arena, tagged parents and runtime loan table used for [caller admission](docs/assurance/completion-log.md#q25xg-derive-stage-0-entry-from-installed-grants-and-indexed-loans). Connect [reentry](docs/assurance/completion-log.md#q25xh-preserve-stage-0-entry-decisions-across-completed-calls) and [four-route execution](docs/assurance/completion-log.md#q25wd-relate-four-stage-0-register-routes-to-annotated-exports) to source ownership and installed memory.
  - Establish source derivations and target representations for the [optimized stack and publication proof](docs/assurance/completion-log.md#q25qe-carry-annotated-stage-0-exports-through-optimized-stack-allocation-and-publication).
  - Supply source and target correspondence for the [checked optimization and erasure pipeline](docs/assurance/completion-log.md#q25pi-compose-stage-0-erasure-dispatch-and-guarded-invocation-at-checked-depths) across all 25 exported functions.
  - Carry the [guarded execution](docs/assurance/completion-log.md#q25ok-enforce-caller-loans-before-stage-0-accesses-through-nested-calls), [entry checks](docs/assurance/completion-log.md#q25ol-construct-stage-0-entries-and-preserve-loaned-bytes-through-publication) and [erasure checks](docs/assurance/completion-log.md#q25oo-check-annotated-stage-0-erasure-against-complete-client-exports) to source lowering and the target. Establish the authenticity of the root capabilities, address origin, initialization and complete loan inventory.
  - **Owner:** `native-representation`. **Start:** native-ir, native-implementation and concrete target resource laws. **Check:** Prove each selected source/IR representation and erasure pass, including ownership, dependent/static information and authority; compose checked pass theorems over actual emitted terms.
  - Use POPL 2027 reflective verified e-graphs inside Rocq, first-class semantic IR dialects, and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).

<a id="q25dg"></a>

- [ ] **Q25dg · Qualify the selected native optimization families** · 160 h, range 91–229 · X
  - Check the [copy temporary permutation](docs/assurance/completion-log.md#q25qt-compact-sparse-stage-0-copy-temporaries) on the held-out workloads and compare actual target costs.
  - Extend [short loop expansion](docs/assurance/completion-log.md#q25ov-expand-short-stage-0-loops-with-checked-frame-and-access-bounds), [scalar specialization](docs/assurance/completion-log.md#q25ow-propagate-scalar-facts-and-remove-proved-stage-0-bounds-checks) and [static inlining](docs/assurance/completion-log.md#q25ox-inline-checked-scalar-stage-0-calls-through-static-dispatch) to the selected workload families. Measure the held-out cases and missed transformations at the target.
  - Extend the [control-flow proof](docs/assurance/completion-log.md#q25om-preserve-guarded-traces-and-bound-frames-through-stage-0-control-rewrites) to the remaining pass families. Measure resource and target effects separately.
  - **Owner:** `native-optimization`. **Start:** native-ir, native-representation and frozen held-out workloads, retained-route baselines, thresholds and hard envelopes. **Check:** Meet the [optimization evidence contract](docs/extensions/unified-source-contract.md#optimization-stages-and-evidence) for selected specialization, inlining, redundant-check elimination and scoped loop/layout/vector families where the target supports them; freeze the chosen list before dispatch. Qualify independent behavior, relational/resource preservation and measured applied/missed cases. No LLVM parity or blanket performance saving is assumed.
  - Replace per-pass simulation proofs with a clean-room Apache-2.0 BTL block symbolic-execution validator, OOPSLA 2026 spatial/temporal TV decomposition, and reflective verified e-graphs.
  - Extend [guarded mask specialization](docs/assurance/completion-log.md#q25sc-replay-guarded-mask-specialization-at-the-source-and-all-five-call-sites) to held-out code. Compare applied and missed decisions at [each source site](docs/tooling/tooling-protocols.md#verification-at-a-source-site) against the deployed operations, including every specialized copy and a reachable failure.
  - Qualify the [opt-in rewrite lemma](docs/extensions/proof-automation-kernel-diversity.md#opt-in-rewrite-lemmas) through the public pass interface. Replay the equality and guard for each application and hold the rewrite when the guard is absent.

<a id="q25dh"></a>

- [ ] **Q25dh · Prove native selection, allocation and final image construction** · 44 h, range 23–65 · X
  - Connect [direct relocations](docs/assurance/completion-log.md#q25wo-check-stage-0-direct-relocations-against-lowered-dispatch-bodies) and [linked transfer execution](docs/assurance/completion-log.md#q25wp-execute-relocated-stage-0-argument-and-result-blocks-on-one-call-trace) to complete client instruction bodies.
  - Apply the [link and cursor saves](docs/assurance/completion-log.md#q25wy-save-and-restore-the-stage-0-link-and-frame-cursor) and [fetched call proof](docs/assurance/completion-log.md#q25wz-compose-stage-0-control-frames-with-fetched-calls) to the selected client bodies. Extend the [low byte selection](docs/assurance/completion-log.md#q25xi-select-and-execute-the-stage-0-low-byte-operation), [complete call](docs/assurance/completion-log.md#q25xj-discharge-the-child-execution-for-a-linked-low-byte-call) and [four relocated sites](docs/assurance/completion-log.md#q25xk-place-the-four-low-byte-calls-at-their-stage-0-relocations) beyond the [guarded word writer](docs/assurance/completion-log.md#q25xl-derive-the-guarded-stage-0-word-writer-from-the-optimized-export), [selected operations](docs/assurance/completion-log.md#q25xm-select-the-shifts-and-stores-around-the-four-stage-0-byte-calls) and [complete trace](docs/assurance/completion-log.md#q25xn-execute-the-complete-stage-0-word-writer-in-one-linked-image). Extend the [loan checks before stores](docs/assurance/completion-log.md#q25ze-enforce-caller-loans-before-the-first-relocated-stage-0-word-store) to the remaining callees. Prove table authenticity, prevent entry past the checks and supply installed stack authority and the final ABI.
  - Realize [nested frame placement](docs/assurance/completion-log.md#q25wc-place-nested-stage-0-frames-along-dynamic-call-paths) with installed stack authority and the final ABI.
  - Carry the [argument loads](docs/assurance/completion-log.md#q25ug-permute-stage-0-arguments-from-caller-saves-and-overflow) and [result stores](docs/assurance/completion-log.md#q25uh-write-stage-0-results-to-registers-and-tagged-overflow) through the final ABI, including capability setup, call branches and relocations.
  - Implement the [tagged bank](docs/assurance/completion-log.md#q25qr-preserve-tagged-stage-0-spills-and-saved-registers) and [bounded register window](docs/assurance/completion-log.md#q25qs-execute-guarded-stage-0-calls-in-a-bounded-register-window) at the final ABI. Carry the [transfer encodings](docs/assurance/completion-log.md#q25rf-select-encoded-stage-0-caller-transfers-for-both-register-assignments), [return simulation](docs/assurance/completion-log.md#q25rg-execute-tagged-saves-and-restore-stage-0-returns-through-decoded-loads), [cleanup sweep](docs/assurance/completion-log.md#q25rh-clear-restored-stage-0-caller-slots-and-preserve-the-surrounding-frame) and [callee overflow and result handling](docs/assurance/completion-log.md#q25sa-execute-stage-0-callee-overflow-transfers-and-result-selection) through whole-function selection, relocation and installed stack authority.
  - Realize the [aligned frame layout](docs/assurance/completion-log.md#q25qb-allocate-aligned-stage-0-spill-banks-and-separate-suspended-frames), [spill and call simulation](docs/assurance/completion-log.md#q25qc-preserve-stage-0-capabilities-and-traces-across-spill-allocation-and-static-calls) and [placement checks](docs/assurance/completion-log.md#q25qg-check-every-stage-0-spill-placement-and-exclude-accesses-to-padding) with instruction selection, register allocation and tagged stack stores.
  - **Owner:** `native-target`. **Start:** Admitted IRs, exact purecap ABI, canonical machine semantics and qualified passes. **Check:** Construct/prove selection, register/stack allocation, calling convention, assembly, relocations, linkage and image formation to exact target bytes; preserve calls, failures, resources and tag-bearing authority. Interim compiler evidence remains required until replacement acceptance.
  - Pair a proved `regalloc2`-style linear-time allocation checker with VeriISLE-style declarative CHERI-RISC-V instruction selection emitting Rocq certificates against pinned Sail.

<a id="q25di"></a>

- [ ] **Q25di · Compose native security, resource and artifact preservation** · 168 h, range 92–244 · X
  - Join the [control frame and branch costs](docs/assurance/completion-log.md#q25xa-bound-stage-0-control-storage-and-instruction-costs-through-denial), [word writer observations and frame bound](docs/assurance/completion-log.md#q25zf-recover-every-fetched-stage-0-writer-address-and-the-first-conflict-from-its-cost) and [nested branches and interrupted returns](docs/assurance/completion-log.md#q25wq-bound-nested-stage-0-call-and-return-branches-through-denial) to whole-body selection and the installed stack, trap and timing laws.
  - Transport [joint bounds](docs/assurance/completion-log.md#q25we-combine-stage-0-visit-and-transfer-bounds-with-register-and-stack-limits) and [exit charges](docs/assurance/completion-log.md#q25wf-account-for-stage-0-trap-and-refusal-unwinding) to complete target bodies, machine observations, physical trap costs and latency.
  - Connect the [nested caller footprints](docs/assurance/completion-log.md#q25ri-account-for-decoded-caller-footprints-in-nested-stage-0-frame-budgets) and [nested transfer bounds](docs/assurance/completion-log.md#q25sb-bound-nested-stage-0-transfers-across-both-register-assignments) to the full physical stack and target observations, including overflow storage and trap charges.
  - Carry [publication and refusal under bounded allocation](docs/assurance/completion-log.md#q25qv-preserve-guarded-publication-and-denial-through-bounded-allocation) through final linkage, including physical memory and timing observations.
  - Relate the [statement bounds](docs/assurance/completion-log.md#q25qd-bound-guarded-stage-0-statement-visits-through-loops-and-nested-calls) to target costs and the [first refused access](docs/assurance/completion-log.md#q25qf-identify-the-first-denied-access-across-both-stage-0-pipelines) to security and publication in the native executable.
  - Transport the [Stage 0 progress and refusal result](docs/assurance/completion-log.md#q25on-distinguish-stage-0-policy-denial-from-evaluation-depth-exhaustion) to the native pipelines. Obtain real resource and timing bounds independently of interpreter recursion.
  - **Owner:** `native-preservation`. **Start:** Use native representation and target proofs for the complete unoptimized pipeline, plus the shared semantic, security and admission interfaces. Require the optimization proofs for the optimized pipeline. **Check:** Transport the shared contextual-security, leakage and hard-resource theorems through both pipelines and compose final-byte/source correspondence for each. The budget covers native transport. Reuse the shared machine logic and security property.
  - Unify functional and constant-time pass transport via PLDI 2025 omnisemantics, `Cerisier` logical relations, and Octal TAL rules.

<a id="q25dj"></a>

- [ ] **Q25dj · Qualify the native compiler closure on held-out consumers** · 220 h, range 120–320 · X
  - **Owner:** `native-qualification`. **Start:** Use each complete native pipeline and separately frozen systems and compute consumers. **Check:** For each pipeline, run independent positive, negative and change trials at the required source and artifact endpoints, measure target envelopes and audit commercial redistribution and rebuild rights for the exact helper and runtime dependency closure. Missing rights or evidence block adoption.
  - Use OOPSLA 2026 spatial/temporal TV slicing, [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness), and a clean Apache-2.0/permissive dependency closure from day one.

<a id="q25dk"></a>

- [ ] **Q25dk · Qualify verified self-hosting and resident rebuilding** · 224 h, range 124–324 · X
  - Connect [arithmetic recognition](docs/assurance/completion-log.md#q25uj-recognize-minicic-arithmetic-on-resident-terms-with-bounded-visits), [bounded conversion](docs/assurance/completion-log.md#q25uk-derive-bounded-ordinary-conversions-for-resident-arithmetic) and [map transcripts](docs/assurance/completion-log.md#q25ul-check-captured-minicic-arithmetic-calls-against-the-conversion-proof) to every admitted executable strategy and its total work budget.
  - **Owner:** `holdfast-bootstrap`. **Start:** Qualified native compiler definition and sufficient HoldFast proof authorship. **Check:** Under the [bootstrap contract](docs/extensions/unified-source-contract.md#bootstrap-and-qualification), connect the proved definition, reviewed seed and successive exact binaries. Qualify self-compilation of the declared closure, reproducibility, runtime/helper/licence closure and resident rebuilding with Menhir unavailable after the seed stage. Reproducibility alone is not the compiler theorem.
  - Bootstrap the resident compiler with the unoptimized direct backend. Self-host the compact `minicic_checker` and clean-room Apache-2.0 reflective certificate checker. Qualify the replacement and audit the full rebuild closure before claiming a CompCert-independent resident build. Host CI dual-kernel replay pairs `rocqchk` with `minicic_checker` (`check-minicic --dual`) alongside resident bootstrap qualification.
  - If resident rebuilding needs new proof automation, compare a bounded HoldFast certificate checker or arithmetic procedure against retained-evidence replay before selecting a helper.
  - Extend the [verified proof fragment](docs/extensions/proof-automation-kernel-diversity.md#what-the-verified-checker-proves) to the full admitted kernel. Under the [bootstrap contract](docs/extensions/unified-source-contract.md#bootstrap-and-qualification), prove typing and conversion sound and complete, optimization equivalence, consistency under explicit assumptions and exact source-to-file-to-executable correspondence. Retain the [guard disagreement](docs/extensions/proof-automation-kernel-diversity.md#rocq4all-trial) as a refusal control for any replacement. Require independent reconstruction of the same statements and dependencies, including rejection of a well-typed substitution.
  - Extend [the MiniCore results](docs/assurance/completion-log.md#q25ky-check-minicic-optimizations-and-export-correspondence-on-locked-maps) to the resident term representation. Prove dependent inversion before relying on normalization. Connect [cached substitution](docs/assurance/completion-log.md#q25se-prove-cached-beta-substitution-for-all-minicic-term-constructors) and [ordered worker results](docs/assurance/completion-log.md#q25sh-check-ordered-publication-and-first-refusal-for-minicic-workers) to the executable, including exhaustion, stale environments and changed dependencies. Repeat the [export mutations](docs/tooling/map-replay.md#export-mutations) across the admitted declaration forms.
  - Carry the [measured replay](docs/tooling/map-replay.md#measuring-checker-work) and [checked-prefix transfer comparison](docs/assurance/completion-log.md#sharing-checked-declarations-in-minicic) through resident startup and input delivery. Bind the exact executable to the reviewed statement for each optimization and preserve decisions, coverage and resource limits across the admitted corpus.

<a id="q25dl"></a>

- [ ] **Q25dl · Qualify the frozen HoldFast machine-model replacement** · 332 h, range 172–492 · X
  - Extend [packed startup](docs/assurance/completion-log.md#q25yd-establish-packed-packet-arguments-and-descriptor-readiness-before-the-first-metadata-read), [reader confinement](docs/assurance/completion-log.md#q25ye-prove-payload-reads-and-confinement-for-packed-packet-consumers) and [owner reuse](docs/assurance/completion-log.md#q25yf-carry-packed-packet-returns-through-owner-denial-and-exact-byte-reuse) through installed interrupt handling and protected context storage. Check [interrupted wipes](docs/assurance/completion-log.md#q25za-resume-packed-packet-execution-and-interrupted-register-wipes), [interleaved readers](docs/assurance/completion-log.md#q25zb-prove-reply-agreement-and-privacy-for-simultaneous-packed-packet-readers), [any-order closure](docs/assurance/completion-log.md#q25zc-drain-packed-readers-in-any-order-and-recover-the-exact-owner-write) and [register restoration](docs/assurance/completion-log.md#q25zd-restore-simultaneous-packed-consumers-from-32-saved-register-words) against the canonical machine.
  - **Owner:** `holdfast-machine`. **Start:** Admitted interpretation and the pinned canonical Sail/profile contract. **Check:** Meet the [machine-model contract](docs/extensions/unified-source-contract.md#machine-model) for every frozen operation/configuration with behavior/progress and relational leakage/cost agreement, independent executable cases and malformed/stale refusals. Original machine-logic construction remains in the shared prerequisite cells.
  - Extend [prefix reconstruction](docs/assurance/completion-log.md#q25wr-reconstruct-packet-machine-state-at-every-retired-prefix), [instruction coverage](docs/assurance/completion-log.md#q25ws-check-packet-instruction-counts-and-retain-the-first-disagreement), [guard refusal replay](docs/assurance/completion-log.md#q25wt-exercise-every-conditional-packet-guard-refusal-in-sail-and-rocq), [capability decoding](docs/assurance/completion-log.md#q25wu-recover-supported-packet-capabilities-from-a-tag-and-a-word) and [guard control-flow observations](docs/assurance/completion-log.md#q25xe-characterize-packet-guard-control-flow-by-the-first-failed-predicate) beyond the development packet profile. Carry the [stored representation](docs/assurance/completion-log.md#q25xq-recover-packet-registers-and-spills-from-words-and-tag-bits) and [replay agreement](docs/assurance/completion-log.md#q25xr-prove-packed-packet-replay-agreement-at-every-retired-prefix) through inexact bounds, traps, interrupts, other initial states and every remaining frozen encoding.
  - Keep the same linked bytes and architectural inputs on both sides of the [instruction comparison](docs/assurance/completion-log.md#independent-packet-statements-and-instruction-replay). Require checked coverage and retain the first disagreement with its state and effects.
  - Mechanically emit the HoldFast machine model and per-instruction bisimulation skeletons from the pinned Sail AST, discharging them via `Katamaran`, [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness), and [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations).

<a id="q25dm"></a>

- [ ] **Q25dm · Qualify hardware interpretation and migrate the frozen blocks** · 960 h, range 520–1,400 · X
  - **Owner:** `holdfast-hardware`. **Start:** Reviewed cycle/register meaning, block contracts and canonical machine interface. **Check:** Meet the [hardware contract](docs/extensions/unified-source-contract.md#hardware) for every frozen authored block with checked generation to exact synthesis inputs, cycle/commit/progress/refinement evidence and its existing artifact tier. Reuse supplied original block theorems; physical fabrication/lab work is outside language migration.
  - Pair `CHERIoT-Ibex`-style unbounded observational-equivalence flows with MIT `Kami` modular refinement patterns in a clean-room Apache-2.0 rule HDL (LGPL-2.1 `Kôika` excluded), discharged via [Q25fe](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) and [Q25fp](docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness).

<a id="q25dn"></a>

- [ ] **Q25dn · Adopt the shared model and retire legacy authoring dependencies** · 400 h, range 220–580 · X
  - **Owner:** `holdfast-retirement`. **Start:** Accepted machine agreement and complete affected-consumer inventory. **Check:** Meet the [migration gate](docs/extensions/unified-source-contract.md#migration-and-retirement) by rebinding every frozen compiler, logic, TAL, constant-time, timing and hardware consumer in one admitted generation, with explicit amendments and historical evidence retention. No private model or missing consumer is permitted.
  - Sail-generated bisimulation artifacts and the clean permissive closure simplify consumer rebinding.

### Comparative research trials

Commission these investigations independently for named clients. Each estimate
covers one bounded experiment, a prototype and an independent replay. Reuse
existing proofs and measurements at their recorded scope. Price any missing
platform, general implementation or wider rollout separately.

1. **Select the comparison.** Refresh the [research survey](docs/assurance/verification-strategy.md#research-landscape)
   at entry. The peers below are starting points. Identify the strongest
   applicable published result and a maintained implementation for each claim.
   Record revisions, prior guarantees and reasons for exclusions. Have an
   [independent reviewer](docs/assurance/workflow-contract.md#freeze-and-independence)
   freeze the task, oracle, held-out change, primary measure, useful margin,
   uncertainty rule and limits on regressions before adaptation.
2. **Test the proposed advance.** Compare an idiomatic peer solution, current
   HoldFast and the prototype on the common task. Run each available artifact.
   Include safe rewrites and failed attempts. Compare like [evidence endpoints](docs/assurance/workflow-contract.md#review-and-evidence-endpoints)
   with the same assumptions and resource limits. Report stronger guarantees
   separately. A paper alone supports a comparison of theorem statements.
   Keep inputs, proof subjects, commands, [raw measurements](docs/assurance/workflow-contract.md#measurement-record-and-sampling)
   and minimized counterexamples for independent reproduction.
3. **Decide per claim.** Require a checked stronger result with a distinguishing
   case, or a gain over the strongest matched baseline beyond the frozen margin
   and uncertainty. Reproduce it on the held-out case with all mandatory
   guarantees and regression limits intact. Record ties, losses and tradeoffs.
   Missing comparable evidence leaves the claim open. A negative finding can
   complete the investigation. For a gain, add the case to regression coverage
   and price adoption with the owning milestone. For a gap, retain the smallest
   witness and price the next change. Limit claims to the tested workloads
   and revisions. Refresh stale comparisons before renewing a claim.

<a id="q25hy"></a>

- [ ] **Q25hy · Infer ownership and dependent usage across package boundaries** · 24 h, range 12–36 · X
  - **Owner** `borrow-comparison`
  - **Start** Combine [held-out borrowing](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients), [opaque loan summaries](docs/assurance/completion-log.md#q25fg-evaluate-opaque-loan-interfaces-in-separate-checked-packages) and [graded checking](#q25be) on a new library returning two length-indexed views with a shared backing store. Compare borrowing with Rust and Ante, and erased indices and exact use with [Idris 2](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html) or Granule on their shared fragments.
  - **Check** Infer the caller's restoration order and [type dependencies](docs/extensions/graded-foundation.md#extension-selection-and-qualification) from public evidence alone. Change a private alias path and a type-only index independently. Preserve valid disjoint writes, reject premature reuse and invalidate stale proofs. Measure direct acceptance, annotations, repair effort, descriptor bytes and residual runtime checks.
  - The [paired-window replay](docs/assurance/completion-log.md#q25kn-check-paired-indexed-views-across-locked-package-boundaries) covers two layouts, checked witnesses and borrowing comparisons. Complete the graded peer run, independent matched reproduction and review. Keep native descriptor measurements separate from the handwritten ABI probe.

<a id="q25hz"></a>

- [ ] **Q25hz · Build and reuse a mathematical library with independently checked automation** · 48 h, range 24–72 · X
  - **Owner** `holdfast-proofs`
  - **Start** Alongside [proof authorship](#q25db), freeze a finite map library and an independent client proving that a range update preserves unrelated entries. Use the quantified frame from the [SMT trial](docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) for development. Compare lemma discovery, automation and maintenance with [Lean and Mathlib](https://lean-lang.org/learn/) and handwritten Rocq.
  - **Check** Generate reusable proof terms from [locked HoldFast packages](docs/tooling/elaboration-prototype.md#locked-mathematical-packages). Replay the same emitted closure through [both checkers](docs/extensions/proof-automation-kernel-diversity.md#local-gallina-packages) without hand translation, search or added assumptions. Reject a false lemma and a stale import. Report unsupported declarations, goals closed, lemma reuse, review and [repair cost](docs/assurance/workflow-contract.md#proof-search-and-replay-under-change) after changing a representation.
  - The [finite map and roster packages](docs/tooling/elaboration-prototype.md#finite-maps) supply the library and client for the trial. [Rocq replay and controls](docs/assurance/completion-log.md#q25hz-build-and-reuse-a-mathematical-library-with-independently-checked-automation) cover both fills. [Both kernels](docs/assurance/completion-log.md#q25km-replay-locked-finite-maps-and-a-retained-roster-across-both-kernels) replay the retained roster through a private representation change. Complete the Lean and Mathlib comparison, independent reproduction and review accounting.
  - Use the [packed representation contract](docs/extensions/quotients-relational-sessions.md#packed-representations) if a finite Boolean sequence is selected for the representation change. Replay both inverse laws, transport an operation, and reject a noncanonical tail independently of the public mathematical equality.

<a id="q25ia"></a>

- [ ] **Q25ia · Infer effect and cleanup bounds for separately compiled callbacks** · 96 h, range 48–144 · X
  - **Owner** `handler-laws`
  - **Start** After the [bounded service](#q25bw), use the [capture and disposal laws](#q25bf) with nested [lexical handlers](docs/extensions/handlers-async.md#handler-lookup-capture-and-return) for the same operation. Compare with explicit contracts and the common control flow in [Koka](https://koka-lang.github.io/koka/doc/book.html) or Effekt.
  - **Check** Infer internal effects, captures and work bounds under fixed exports. Compare ready, suspended, cancelled and abandoned executions to the resource model. Detect wrong-handler interception, an escaped loan, missed disposal and a stale bound after a callback edit. Measure annotations, inference time, peak frame storage and cancellation latency.

<a id="q25ib"></a>

- [ ] **Q25ib · Preserve distributed service guarantees across failures and upgrades** · 36 h, range 18–54 · X
  - Carry [forwarding sessions](docs/assurance/completion-log.md#q25yg-project-forwarding-sessions-and-prove-completion-after-every-message-prefix) and [process recovery](docs/assurance/completion-log.md#q25yh-recover-separate-append-roles-across-sender-exits-and-a-rolling-worker-upgrade) to separate hosts. Bind the [service clock](docs/assurance/completion-log.md#q25yi-bind-replay-expiry-and-recovery-to-the-durable-service-clock) to deployed time and the [transaction laws](docs/assurance/completion-log.md#q25yj-prove-durable-effect-uniqueness-and-reconciliation-through-arbitrary-transaction-histories) to durable implementation steps. Apply [kernel coverage](docs/assurance/completion-log.md#q25yk-certify-observed-paths-and-exact-reachable-edge-coverage-in-rocq) to the held-out upgrade and independently reproduce the peer comparison and measurements.
  - **Owner** `distributed-protocols`
  - Use the [finite-machine decision proofs](docs/assurance/completion-log.md#q25tg-decide-safety-and-progress-on-finite-source-machines) for model verdicts. The [typed projection](docs/assurance/completion-log.md#q25xs-check-finite-machine-refinement-against-typed-projections), [hidden steps and fairness](docs/assurance/completion-log.md#q25xt-preserve-fair-responses-through-bounded-hidden-steps) and [response replay](docs/assurance/completion-log.md#q25xu-replay-a-projected-response-and-its-concrete-trigger-in-one-kernel-audit) cover finite models. Establish the same progress premises on the actual implementation and scheduler.
  - [Recorded prefixes](docs/tooling/model-checking.md#checking-every-event) and [overlapping calls](docs/tooling/model-checking.md#checking-overlapping-calls) cover finite source machines. Bind the selected protocol events, clocks and result projections to the implementation that produced the recording.
  - Carry [local ownership migration](docs/assurance/completion-log.md#q25xv-replay-durable-append-and-ownership-migration-at-every-reachable-cut), [two-copy delivery](docs/assurance/completion-log.md#q25xw-check-reordered-append-delivery-and-recovery-through-a-bounded-partition) and [scheduler restart](docs/assurance/completion-log.md#q25yp-recover-a-durable-append-scheduler-across-connection-loss-and-process-exits) through a partition between independent hosts. Relate the [per-key proof](docs/assurance/completion-log.md#q25yq-prove-scheduler-recovery-and-durable-results-without-consuming-append-retries) to durable queue order, attempt allocation and coordinator acknowledgements. Establish the [reconnect and evidence fairness assumptions](docs/assurance/completion-log.md#q25yr-check-scheduler-progress-through-reconnect-and-competing-reconciliation-inputs) on that deployment.
  - **Start** Extend [binary sessions](docs/extensions/quotients-relational-sessions.md#dependent-linear-session-types-and-choreographies) and [hosted recovery](#q25ei) to a client, coordinator and worker with bounded queues. Freeze message versions, authority, durable storage, retry limits and fairness assumptions. Compare an Erlang/OTP service or a [Unison](https://www.unison-lang.org/docs/tour/_big-technical-idea/) deployment on the same protocol.
  - **Check** Generate role implementations from one protocol and check their traces against an independent model. Inject duplicate, reordered and lost messages, queue saturation, partition, restart after commit and a rolling upgrade. Reject a stale worker and incompatible peers. Prove at most one durable effect per key within the [replay window](docs/language/application-profile.md#cancellation-and-transactions). Require reconciliation for unresolved keys after expiry. Prove progress under explicit recovery assumptions. Measure recovery time, backlog, upgrade edits and operator intervention on separate nodes.
  - Use the [consuming migration contract](docs/extensions/quotients-relational-sessions.md#consuming-state-migration) and replay old and new participants across every selected migration cut point. Bind the implementation transitions and fairness assumptions to the model used for the trial. [Temporal model contract](docs/tooling/model-checking.md#extension-contract)

<a id="q25ic"></a>

- [ ] **Q25ic · Compare verified systems programming on an evolving binary format** · 120 h, range 60–180 · X
  - **Owner** `systems-comparison`
  - Apply the [successive packet laws](docs/assurance/completion-log.md#successive-packets) to the new format. Preserve the unused suffix, advance even on an empty payload and reject a discarded read into the next message.
  - **Start** After the [packet](#q25ba) and [independent package](#q25bb) trials, select an unrelated format with nested lengths and optional fields. Compare with [EverParse3D](https://www.microsoft.com/en-us/research/publication/hardening-attack-surfaces-with-formally-proven-binary-format-parsers/) for generation and Verus for hand-authored ownership proofs.
  - **Check** Derive bounds, framing and view proofs from a reusable format description. Add a field while preserving old messages. Challenge all implementations with inconsistent lengths, wrong error precedence and excess read authority. Measure handwritten obligations, repair time, throughput and copies. Separately prove [exact-image authority](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim) against [untrusted linked callers](#q25ap).

<a id="q25id"></a>

- [ ] **Q25id · Reuse verified compilation evidence after a local optimization** · 80 h, range 40–120 · X
  - **Owner** `native-qualification`
  - Connect [Stage 0 caller reuse](docs/assurance/completion-log.md#reusing-optimized-callers) and the [two-pass provider model](docs/assurance/completion-log.md#q25sd-track-provider-paths-across-re-exports-and-two-inlining-passes) to the package resolver and final image. Repeat the changed-body and opaque-caller comparison across re-exports after the last call relocation disappears.
  - **Start** Use a qualified [native pass](#q25dg), its [consumer](#q25dj) and a full clean rebuild. Map the corresponding preservation theorem and trusted steps in [CakeML or Pancake](docs/assurance/verification-strategy.md#compilation-and-executable-models) for a common explicit-memory loop.
  - **Check** Track proof dependencies through changed code and relocations. Replay unaffected proofs, regenerate affected ones and require the same [final-image verdict](docs/assurance/compiler-route-contract.md#equivalent-artifact-endpoint) as a full check. Reject stale evidence for a changed call target and an altered cold branch. Measure rechecked obligations, rebuild time, peak memory, code bytes and cycles. Compare peer timings only on matched targets.

<a id="q25ie"></a>

- [ ] **Q25ie · Carry one observable service guarantee through processor refinement** · 160 h, range 80–240 · X
  - **Owner** `holdfast-hardware`
  - **Start** Select a [device client](#q25ej), admitted image and [hardware proof](#q25dm) for the same machine configuration. Compare the proof boundary with the [Bedrock2 and Kami controller](https://samuelgruetter.net/assets/lightbulb_pldi21.pdf).
  - **Check** Compose one theorem from incoming bytes to device writes. Require the specified output for valid requests, isolation on refusal and progress under explicit device assumptions. Change a device mapping and reuse unaffected proofs. Reject disagreement between software and hardware maps and a missing completion event under the progress premises. Measure assumptions, proof reuse and repair effort. Identify the exact [hardware artifact](docs/extensions/unified-source-contract.md#hardware) covered.

<a id="q25if"></a>

- [ ] **Q25if · Measure portable parallel speedups under a fixed result contract** · 76 h, range 38–114 · X
  - **Owner** `compute-comparison`
  - **Start** Select an independent reduction workload with qualified scalar and parallel operations. Freeze [numerical guarantees](docs/extensions/numerical-workloads.md#portability-and-numerical-guarantees), input sizes and two supported configurations. Use a scalar reference and a tuned Rust or C++ implementation on each.
  - **Check** Derive a checked parallel schedule from the same source. Verify disjoint writes, synchronization, partial final blocks and reduction order or error bounds. Reject a missing barrier and a dropped tail. Report crossover sizes, total latency including setup and transfers, throughput, peak storage, code growth and porting effort under the [target cost protocol](docs/language/systems-profile.md#runtime-costs-and-reproducibility).
  - Exercise the [baseline selector](docs/language/systems-profile.md#qualified-target-variants) and record automatic versus forced routes before comparing throughput.
  - Use the [ordered UTF-8 summaries](docs/assurance/completion-log.md#ordered-utf-8-summaries) to test reductions across partial characters. Account for table storage and compare the scalar validator with independent chunk processing on each target.
  - Use the [ordered checksum scan](docs/language/first-release.md#ordered-checksum-scan) as an exact integer control. Preserve prefix order on empty chunks and uneven tails. Reject reversed composition. Reproduce the [generated tables](docs/assurance/completion-log.md#q25rn-verify-byte-and-worker-partitions-for-generated-checksum-scans), [completion checks](docs/assurance/completion-log.md#q25ro-check-ordered-worker-carries-and-publication-after-both-joins) and [column reduction](docs/assurance/completion-log.md#q25rp-preserve-every-checksum-summary-through-sixteen-column-reduction) on both targets. Extend the [host comparison](docs/assurance/completion-log.md#q25rq-compare-generated-checksum-routes-with-a-tuned-cpp-loop-on-one-host) to an independent frozen workload with a second platform, full runtime storage, transfer costs and review.

<a id="q25ig"></a>

- [ ] **Q25ig · Measure sustained productivity across a maintainer handoff** · 120 h, range 60–180 · X
  - **Owner** `authoring-tools`
  - For the dependency review, give the next maintainer only the published interface, examples, locks and [offline upgrade review](docs/language/first-release.md#offline-upgrade-reviews). Include a private change that preserves the caller proof and an unchanged signature that adds a trusted premise. Track requests for provider help and whether the reviewer identifies the responsible dependency.
  - **Start** Follow the [first hour](#q25hn) and [hosted application](#q25ei) with independent teams maintaining unfamiliar packages. Match prior experience, rotate tool order and assign distinct unseen tasks against Rust or the host-native baseline. Compare proof repairs with Verus or Dafny at matching evidence endpoints.
  - **Check** Prototype a diagnostic or library improvement for the costliest observed repair. Have another maintainer diagnose a failure, change an API and upgrade a dependency. Independently review fixes against seeded contract weakenings and hidden tests. Report completion, missed defects, abandoned attempts, time to reviewed fix, edit latency and learning costs across rounds. Preserve [public guarantees](docs/assurance/workflow-contract.md#reviewing-a-public-contract-change) throughout.

## Planning basis and scope

- **Effort.** Estimates and ranges are judgments in attended engineering hours,
  including design, implementation, proofs, review preparation, tests,
  documentation and initial qualification. Count each shared producer once.
  Keep human effort, summed agent-session wall time and machine time
  separate. Research estimates use no multiplier
  from historical actuals or person-month comparisons. Each repriced entry identifies
  the verification-architecture substitutions and preserves every guarantee.
- **Release scope.** One canonical CHERI-RISC-V profile/ABI, one retained
  compiler route, the packet validator and the independent copy-service
  client. The [public standard library and installed developer workflow](#first-release-standard-library-and-developer-experience)
  ship with the Windows and Linux host tools. Resident protocol
  endpoints and resident compiler rebuilding have separate scopes.
- **Shared work.** FreeHold retains its machine-logic, byte-instance,
  scoped-resource, compiler, security and admission owners. The
  [foundation cells](#shared-foundation-and-retained-route) price only residual
  HoldFast needs beyond the booked Q35/M1/TAL slices. Summing both projects'
  estimates would double count shared work. OS algorithms, device design and
  other whole-system proofs remain with their owners.
- **Conditional scope.** Optional migrations use the first-party software,
  proofs, configuration and authored hardware at
  [FreeHold revision 3529ecd](https://github.com/symbiogenesis/FreeHold/tree/3529ecd08b8288b004d71766066b0c3367b9cb40)
  and the HoldFast implementation at `0354004` as the reuse baseline. Freeze the
  selected paths, theorem subjects, target features and permitted generated or
  imported artifacts at entry. Reprice additions. The estimates exclude a new
  processor, open-ended language growth, a public package registry, interactive
  proof admission and fabrication or laboratory work.
- **Stopping and maintenance.** A missing law or exhausted investigation
  budget stops the dependent slice. Record the result and reprice any remaining
  work. Proof acceptance requires checked terms and independent review of the
  intended behavior. Review an upstream's licence at the milestone that would
  incorporate it under the [licensing rules](COPYRIGHT.md#terms-this-tree-does-not-carry).
  Release and optional-portfolio maintenance each price one requalification
  cycle. Record its actual cost and estimate each later cycle separately.

### Elapsed time and staffing

The 73 open leaves total **6,910 engineering hours**. This example schedules
every leaf once, assuming all conditional work is selected. It gives three
teams equal capacity of one
engineering hour per working hour. It assumes independent review is available,
dependencies arrive on time and coordination adds no delay. It credits no
savings from automation.

| Allocation | Included work | Midpoint hours |
| --- | --- | ---: |
| Work counted in series | Foundation, synchronous metatheory (Q25ta through Q25tf), supported release, public library, ergonomics and the full estimates for Q25be, Q25fa, Q25dt and Q25dv | 1,598 |
| Compiler team | Q25dd through Q25dk, native debugging and SMT packaging (Q25cq, Q25ff), and trials Q25hy, Q25id and Q25if | 1,337 |
| Migration team | Proofs and software (Q25db, Q25dc), machine and hardware (Q25dl, Q25dm), information flow and tag verification (Q25eq, Q25ek), and trials Q25hz, Q25ic and Q25ie | 2,622 |
| Applications and extensions team | Remaining [language extensions](#language-extensions), metaprogramming (Q25cz) and trials Q25ia, Q25ib and Q25ig | 953 |
| Final shared step | Model adoption and retirement (Q25dn) | 400 |

Running the three teams concurrently gives
`1,598 + max(1,337, 2,622, 953) + 400 = 4,620` elapsed working hours,
**33% shorter than fully serial execution**. The serial allowance counts
shared work wherever it occurs. It adds no release prerequisites. For example,
the wider Q25be proofs still follow their clients.

Recalculate from the open leaves at each handoff. Assign ready work to the
team that can finish it soonest, prioritizing inputs on the longest remaining
dependency chain. Start a task at the later of team availability and its last
required input, including reviews and external verdicts. If a date is unknown,
report the blocked milestone and leave its delivery date open. With one
engineer, use unattended build and replay time for independent work and
count no overlap between attended tasks.

Track actual waiting, integration and proof repair alongside accepted work.
Compare the second use of a law with the matched baseline at the same
endpoint, charging setup, maintenance, discarded attempts and review once.
Only measured savings justify repricing. Keep the [effort summary](#current-summary)
separate from this staffing example.
[Measurement](docs/assurance/workflow-contract.md#measurement-record-and-sampling) ·
[Accounting](docs/assurance/workflow-contract.md#accounting-and-decision-thresholds)

## Current Summary

The estimate covers the supported release, shared prerequisites and conditional
options. The percentage measures the share of estimated effort attributed to
completed work. See the [release milestones](#current-execution) for readiness.

<!-- estimate-summary:start -->
| Measure | Value |
| --- | --- |
| Total estimate midpoint h | 19,865.9 |
| Total estimate range h | 16,689.4–23,042.4 |
| Completed scope h | 12,955.9 |
| Complete by estimate % | 65.2 |
| Remaining h | 6,910 |
| Open class I h | 695 |
| Open class X h | 6,215 |
| Retained completion estimate h | 12,952.5 |
| Unmeasured completed items | 527 |
<!-- estimate-summary:end -->

The table combines the [open checklist estimates](#calibration-record-q25-series) with the
[completed calibration](docs/assurance/completion-log.md#completed-calibration-q25-series).
Completed work contributes actual hours where known and its retained estimate
otherwise. Open estimates and their bounds determine the remaining hours and
total range. After a status or estimate changes, refresh the table with
`python tools/run.py prepare plan`.
