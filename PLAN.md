# HoldFast Plan and Backlog

## Current execution

**First VerifiedOS pilot: accept the packet validator's exact executable
([Q25ba](#q25ba)).** Advance it alongside VerifiedOS scalar bring-up through the
existing C/Clight lowering, contained CHERI-CompCert and validated Sail simulator.
The validator's source proofs cover byte values and the returned view with zero
solver-trusted obligations. Acceptance still requires checked source
correspondence and deployed proofs of the packet result, descriptor validity
before the first metadata read, and returned-view authority.
[VerifiedOS sequencing](https://github.com/symbiogenesis/VerifiedOS/blob/main/PLAN.md#sequencing) ·
[Authored validator](examples/first_slice.hf) ·
[Deployed claims](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)

1. **While the shared inputs qualify**, prepare the validator-specific core and
   frontend checks ([Q25as](#q25as), [Q25at](#q25at)), review the foreign entry
   contract ([Q25ap](#q25ap)), and replay the packet evidence and frozen
   copy-service baseline. VerifiedOS has checked the private tag-outcome replay
   and frozen emitter inputs. Repeat emulator isolation after any input
   revision. Use `inventory.blocking_dependencies` from the retained
   `holdfast-parser first-slice` result to track missing producers.
   [Producer receipts](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts) ·
   [Emulator isolation](https://github.com/symbiogenesis/VerifiedOS/blob/314bd47d6e5ab398afe9f4af636a54b1a58502dd/docs/implementation/contracts/canonical-tag-outcomes.md#emulator-isolation-check) ·
   [First-slice qualification](docs/language/first-release.md#first-slice-qualification)
2. **Qualify the canonical machine and byte laws.** VerifiedOS owes Q35o hosted
   emitter qualification and Q35n and Q35q production support qualification,
   including census, controls and cold re-import. On that support, Q35p must
   qualify the bindings and Q35b must supply strict whole-term replay, size and
   exact assumption closure. F-480 (R-05-164) owns disposition of the 31
   floating-point axioms. With those inputs, `machine-logic` closes
   [Q25am](#q25am), then `concrete-resources` establishes [Q25an](#q25an).
   [Q35 emission requirements](https://github.com/symbiogenesis/VerifiedOS/blob/fd6e2ba3fd862bc3c6baba08bcc772dbf3507ccd/docs/assurance/sail-rocq-emission.md#remaining-acceptance) ·
   [Q35p binding requirements](https://github.com/symbiogenesis/VerifiedOS/blob/314bd47d6e5ab398afe9f4af636a54b1a58502dd/docs/assurance/sail-memory-bindings.md#bound-and-remaining-acceptance)
3. **Join the validator proofs at the deployed image.** Close the
   validator-specific core and frontend evidence in parallel with the retained
   compiler refinement ([Q25ao](#q25ao)) as their inputs pass. The compiler
   refinement joins M1.2g, Q35j and Q35d. Q35d requires the qualified Q39
   compiler and laws from Q35k and Q35l, with dependency refusals tracked under
   Q35m. Establish contextual preservation ([Q25ap](#q25ap)), obtain
   exact-image admission ([Q25aq](#q25aq)), and bind each checked receipt to the
   exact inputs as it arrives ([Q25ar](#q25ar)). Publish the validator receipts
   for Q25ba as soon as they pass.

**Broader VerifiedOS adoption: run the independent copy-service trial
([Q25bb](#q25bb)).** Before adapting the client, obtain the qualified Q39
producer, authenticated installed image and capability wiring (M7.1a/d), and
exact-image baseline evidence (M7.1c/e and the artifact-admission owners).
Freeze the target envelopes, including qualified per-case cycles and installed
per-class storage peaks, and the benefit thresholds. Run the trial after Q25ba
with [locked packages](#q25ax), [qualified represented libraries](#q25ay) and
[checked lowering receipts](#q25az). Require the client's own admission receipt
and decide broader adoption from matched workflow and target evidence under
the frozen limits.
[Copy-service admission handoff](https://github.com/symbiogenesis/VerifiedOS/blob/main/docs/implementation/contracts/production-admission.md#first-case-eligibility-and-consumer-disposition) ·
[Adoption criteria](docs/assurance/workflow-contract.md#first-release-qualification-and-adoption)

VerifiedOS selects a distributable resident backend in M1.10 after M8a.
The [direct HoldFast backend](#q25dd) and [self-hosting](#q25dk) are a candidate
for that decision. The [whole-system migration](#holdfast-whole-system-authoring-proposal)
has its own acceptance gates. [Resident backend screening](https://github.com/symbiogenesis/VerifiedOS/blob/main/docs/implementation/comparisons/resident-backend-distribution.md)

### HoldFast first-release delivery

Prioritize the pilot and the independent trial above. Start wider release work
as its required interfaces pass. Record missing inputs with their owners and
the evidence needed to resume.

| Available input | Work it unlocks |
| --- | --- |
| Accepted validator | Publish the scalar and text representations ([Q25aw](#q25aw)). Use the required primitive laws to build the ownership libraries ([Q25ay](#q25ay)). General lowering consumes published representation laws and returns a checked receipt for each operation, so each library can finish qualification ([Q25az](#q25az)). |
| Checked frontend results | Feed checked derivations to diagnostics ([Q25au](#q25au)). Combine the frontend and core laws with concrete resources for the repair trial ([Q25av](#q25av)). Reuse the landed [locked mathematical package build](#q25ax) for release qualification. |
| Core loan and effect derivations, locked package graph | Qualify implicit `ref` receiver reservations ([Q25cd](#q25cd)) and inference for package-internal effects ([Q25em](#q25em)) before the supported release. |
| Natural grade derivations, checked source and resource interpretations | Qualify [default graded checking](docs/language/first-release.md#default-graded-checking) through [Q25be](#q25be), [Q25bj](#q25bj) and the [graded client replay](#q25by). |
| Checked loan derivations, concrete resource laws and frozen comparison inputs | Qualify [default borrow checking](docs/language/first-release.md#default-borrow-checking) through the [held-out comparison](#q25cc) and [loop borrowing](#q25cf). |
| Both clients admitted and required language checks qualified | Close shared evidence coverage across both clients, publish the reproducible release, then rehearse one upgrade ([Q25bc](#q25bc), [Q25bd](#q25bd)). |
| Independent hosted application and pinned host | Freeze the application, ABI and baseline ([Q25eh](#q25eh)). Use the common language rules and qualify the hosted runtime and bindings through their own evidence endpoint. Exercise the actual application workflow and recovery once those interfaces qualify ([Q25ei](#q25ei)). |

**Start** and **Check** give each item's inputs and acceptance criteria.
Parser, mathematics and editor qualification may proceed within frozen scopes.
Broader language and adapter support requires the synchronous component and an
eligible named consumer.
[Release boundary](docs/language/first-release.md#release-boundary) ·
[Qualification criteria](docs/language/first-release.md#qualification)

### Feedback while implementing a slice

Reproduce bugs with a minimal case through the affected entry point. For
contract changes, exercise the consumer with an independent success oracle and a
nearby case reaching the intended refusal. Keep minimized generated failures as
replayable fixtures.

Run commands with `python tools/run.py` (`python3 tools/run.py` on Linux).

| Question | Command and evidence |
| --- | --- |
| Does the changed behavior pass its regression cases? | `test --only <module-substring>` runs matching modules, for example `test --only first_slice`. |
| Which inputs or edit sequences break the parser or editor? | `holdfast-parser syntax-campaigns` compares generated pure syntax with independent expected trees. `holdfast generated-tests` shrinks editor-state and formatter failures. Use `holdfast-lsp --qualify-clients` for a change to real-client behavior. [Parser campaigns](docs/tooling/parser.md#generated-syntax-campaigns) · [Generated tests](docs/tooling/tooling-protocols.md#generated-development-tests) · [LSP clients](docs/tooling/lsp-prototype.md#acceptance-and-remaining-qualification) |
| Do the proofs still hold? | `holdfast-parser elaborate-qualify` replays the elaboration fixtures in Rocq. For the validator itself, `holdfast-parser first-slice` produces fresh local proof and execution evidence. [Elaboration replay](docs/tooling/elaboration-prototype.md#commands-and-acceptance) · [First-slice qualification](docs/language/first-release.md#first-slice-qualification) |
| Does a retained validator receipt still match? | `holdfast-parser first-slice-bindings <receipt.json>` checks identities. A changed proof, compiler or artifact needs fresh evidence from the producer responsible for that claim. [Receipt checks](docs/language/first-release.md#first-slice-qualification) |

Reuse library laws, generators and compiler facts. Profile slow checks before
optimizing. Trial tools on the actual case, such as a solver emitting a kernel
proof. Compare feedback time, repeated work and defect coverage at the same
acceptance boundary. Account for setup, review and upkeep, then pin and qualify
new dependencies. The [SMT trial](#q25fe) can run as source obligations become
available. First-release delivery uses the existing proof route.
[Tool reuse criteria](docs/assurance/verification-strategy.md#where-time-might-be-saved) ·
[Dependency policy](tools/README.md#dependency-and-version-policy)

Check skips against the guarantee at issue. Run its native or independent-client
qualification when the guarantee changes. Require artifact evidence for each
client. [Validation profiles](tools/README.md#validation-profiles) ·
[Local handoff](AGENTS.md#tool-execution-and-validation)

<a id="checklist-conventions"></a>

## Checklist items (Q25 series)

Record status here. Each leaf has one [calibration row](#calibration-record-q25-series)
with estimate, range, class (`I` implementation, `X` investigation) and actual
hours. Completed batches used parallel agent sessions. Enter `n/a` for
unattributable hours.

Link each landed or struck item to one [completion-log](docs/assurance/completion-log.md)
entry headed with its exact `Q25* · Title`. Keep a parent open until its acceptance
conditions pass.

### Shared foundation and retained route

<a id="q25am"></a>

- [ ] **Q25am · Establish the selected machine-logic interpretation and adequacy**
  - **Owner** `machine-logic`
  - **Start** Use the canonical Sail term and Q35 compatibility evidence supplied by the external producers.
  - **Check** Provide a checked operational and resource interpretation, adequacy and observation interfaces for the selected synchronous subset over that exact term. Replay inhabited byte and invalid-operation cases. The budget covers residual work beyond the booked Q35 slices.

<a id="q25an"></a>

- [ ] **Q25an · Establish concrete byte and scoped-resource laws**
  - **Owner** `concrete-resources`
  - **Start** Use the [machine interpretation](#q25am) and the existing byte-instance and scoped-resource producers.
  - **Check** Prove CHERI read, write, frame, initialization, split/join, nested loan, restoration and returned-view laws over the admitted machine carrier. Reuse the source-level `Span` and `Slots` laws from Q25af, Q25ag, Q25ak and Q25al.

<a id="q25ao"></a>

- [ ] **Q25ao · Close the retained source-to-target compiler refinement**
  - **Owner** `retained-compiler`
  - **Start** Use the [machine interpretation](#q25am), [concrete resource laws](#q25an) and retained Q35d, M1.2g and Q35j compiler producers.
  - **Check** Prove refinement from the selected Clight representation and purecap ABI through the retained compiler to canonical Sail execution. Cover calls, loops, failure exits and composition. The budget covers residual proof and compatibility work beyond the booked compiler slices.

<a id="q25ap"></a>

- [ ] **Q25ap · Establish contextual security preservation for the release closure**
  - **Owner** `context-preservation`
  - **Start** Use the [machine interpretation](#q25am), [retained compiler theorem](#q25ao) and an independently reviewed contract for observations and adversarial contexts.
  - **Check** Prove authority, confidentiality and contextual preservation at the selected endpoint, including linking, callbacks, leakage and resource assumptions.
  - For the packet entry point, identify who establishes descriptor validity before the first metadata read. Prove the calling mechanism excludes invalid descriptors from untrusted linked callers, or qualify an adapter that checks them and charge its runtime costs. In the adapter case, supply an invalid descriptor and check the specified refusal or isolation outcome. [Validator entry contract](docs/language/first-release.md#foreign-entry)
  - The packet layout proof relates framing to backing-byte disjointness for descriptors whose cursor and logical base agree within the arena. Development replay checks the full scalar argument extents, including tail padding. The deployed caller still owes the live capability and initialization premises before metadata loads. [Layout and entry evidence](docs/assurance/completion-log.md#q25ap-establish-contextual-security-preservation-for-the-release-closure)
  - The abstract descriptor law establishes readable fields from the stated entry premises. A truncated bound excludes the required write-permission field. The protected caller or adapter still needs to establish the premises on the exact image. [Descriptor proof](tools/rocq/packet_span_layout.v) · [Foreign entry](docs/language/first-release.md#foreign-entry)

<a id="q25aq"></a>

- [ ] **Q25aq · Close TAL and exact-artifact admission for the release closure**
  - **Owner** `artifact-admission`
  - **Start** Use the [compiler](#q25ao) and [contextual preservation](#q25ap) theorem interfaces and the existing TAL and image-validation producers.
  - **Check** For each client, compose the TAL/checker soundness proofs with assembly, link and image validation and applicable binary constant-time and resource evidence. Reject stale, changed and malformed artifacts. Publish the validator's independently checked admission receipt as soon as it passes. Close after both clients have exact-source-to-final-byte admission.
  - On the release image, exercise an out-of-profile instruction in a reachable error branch that the passing input skips. Require the image checker to identify its address and encoding even when the passing trace agrees with the original. The [local control regression](docs/assurance/compiler-route-contract.md#equivalent-artifact-endpoint) exercises this case on the handwritten scalar controls.
  - The handwritten control's mutated ELF and matching Sail trace are bound in the development receipt. [Local binding evidence](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts)

<a id="q25ar"></a>

- [ ] **Q25ar · Integrate and recheck prerequisite producer receipts**
  - **Owner** `producer-receipts`
  - **Start** Identify the revisions of the local and externally supplied producers.
  - **Check** Bind each independently checked receipt to its source closure, canonical model, assumptions, tool versions and target. Replay locally and review applicable user-supplied Host CI and Guest CI verdicts. Missing receipts and skipped or canceled runs leave their guarantees pending. Publish the validator's receipts before the second-client trial. Close when every declared producer and client is covered.
  - Apply the [deployed-claim evidence](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim) binding at both client endpoints. Track descriptor validity before the first metadata read as its own deployed claim. Substitute a host packet run for deployed evidence and require the report to identify the missing entry, packet-result and returned-view claims.
  - Local bindings check the capacity and control sources, proof-corruption refusal, Sail capability images and complete simulator traces, and optional CompCert processes, effective inputs and images. The packet binding result names all three missing deployed claims. External producer receipts and artifact admission remain open. [Partial evidence](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts).
  - The VerifiedOS packet development receipts at HoldFast `1f844b42`, `587f4f3`, `d96368a` and `317936a` match their manifests, pinned source closures and retained binding records. The `317936a` machine handoff confirms the private replay and names the remaining qualification owners. [Producer replay checks](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts)
  - Local receipt binding checks the whole foundation inventory, including the blocking producers and pending checks. Removing the blockers from a retained CompCert and Sail receipt refuses at binding. [Foundation inventory evidence](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts)
  - The VerifiedOS development packet replay and Q35 handoff at HoldFast `9cdf5ce` match their manifests and pinned HoldFast inputs. Production support and binding qualification remain open. [Producer replay checks](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts)
  - The VerifiedOS packet replay and Q35 handoff at HoldFast `6e26b92` match their manifests, pinned inputs and retained binding and kernel records. The replay confirms the nine development call observations. Q35 production qualification remains open. [Producer replay checks](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts)
  - The VerifiedOS packet replay and Q35 handoff at its current HoldFast pilot pin `5c8482e` match their manifests, pinned inputs and retained binding and kernel records. The replay covers nine baseline and 25 perturbed calls after the lowering change. All three deployed claims remain pending. [Producer replay checks](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts)
  - Local receipts name the outstanding validator obligations and producer roles alongside the shared prerequisites. Entry observations check descriptor and result alignment before reading fixture metadata. Production entry and admission evidence remain open. [Receipt controls](docs/assurance/completion-log.md#q25ar-integrate-and-recheck-prerequisite-producer-receipts)
  - First-slice receipts now include the abstract layout proof and its statement and kernel audits. The binding check requires the proof source and retained process records. [Qualification and receipt binding](docs/language/first-release.md#qualification-and-receipt-binding)

<a id="language-core-proposals"></a>

### Supported-release implementation

<a id="q25as"></a>

- [ ] **Q25as · Prove the synchronous core interpretation and composition laws**
  - **Owner** `core-soundness`
  - **Start** Use the [concrete resource laws](#q25an) and the admitted interpretation of the elaborated image.
  - **Check** Prove substitution, preservation, phase separation, authority and effect composition, and loan restoration on every exit. Show which facts survive a write. [Core obligation matrix](docs/language/core-design.md#proof-obligations-and-proposed-work-packages) and [borrow-analysis rules](docs/language/core-design.md#borrow-analysis-promotion).
  - Prove [inline proof isolation](docs/language/core-design.md#inline-proofs-and-runtime-state) with initialization, ownership, loan and verdict duties in the judgment. Replay a caller with a real initializer and its proof-only neighbor. An independently checked postcondition of the initializer must confer no runtime write on the second caller.
  - `tools/rocq/sync_core.v` (`SyncCore`, 11 zero-axiom theorems under `rocqchk` covering phase separation, inline proof isolation, real-vs-proof-only `out` initialization, kinded authority separation, effect composition, all-exit loan restoration, write frame/snapshot invalidation, and substitution), `tools/toolchain/core_soundness.py` (`holdfast-parser check-core-soundness`), and [Core soundness controls](tools/tests/test_holdfast_core_soundness.py) pass locally; concrete Sail/CHERI machine integration ([Q25am](#q25am)–[Q25an](#q25an)) remains open. [Partial evidence](docs/assurance/completion-log.md#q25as-prove-the-synchronous-core-interpretation-and-composition-laws).

<a id="q25at"></a>

- [ ] **Q25at · Qualify checked synchronous frontend correspondence**
  - **Owner** `core-frontend`
  - **Start** Use the [core-law interfaces](#q25as) and existing checked parser and elaborator, including mathematical elaboration, owned loans and effects.
  - **Check** Implement and independently qualify correspondence between the exact `SourcePackage`, its interpreted core and frontend erasure. Check resolution, reconstruction and arithmetic, loan, capture and effect derivations. For every partial word operation in the qualified subset, bind the guard proof to its source span, checked operand representation and emitted primitive. Report unknown facts and exhausted analysis budgets. Publish the checked validator subset as soon as it passes. For release qualification, compare inferred and explicit clients at the same interpretation and artifact endpoint, covering literal boundaries, ambiguous instances and unstable indices. [Contextual inference](docs/language/first-release.md#contextual-inference).
  - The packet C lowerer checks the public borrowed entry and result ABI and fixed error discriminants. Kernel-checked source correspondence remains open. [Packet ABI controls](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - The packet C lowerer checks scalar operator representations and refuses unsupported operators and structural equality. The validator and all seven control C sources are byte-identical to the prior emission. [Scalar operator controls](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Packet lowering refuses repeated runtime binding names before incompatible scalar widths can share a C local. The sibling-branch control and its renamed neighbor check the refusal and passing behavior. [Binding control](tools/tests/test_holdfast_first_slice.py#_packet_sibling_bindings_keep_representations)
  - The [word-equation replay](docs/tooling/elaboration-prototype.md#commands-and-acceptance) covers guarded operations on wider symbolic operands. Fifteen independent consumer equations replay against their source-span theorems, including signed addition and subtraction with symbolic bounds. Whole-frontend correspondence remains open. [Arithmetic evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence).
  - Constructor index equalities remain available through contextual lambda bodies, conditionals and nested matches. The composed Span replay checks a live view across a disjoint update, a graded length-preserving call and both bounded index selections. [Mathematical replay](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Across a locked interface, instantiate public guarantees at their declared arguments, discharge each premise with a proof in scope, and replay the resulting term with the implementation opaque. Cover a result that is itself callable. Changing an argument to that returned function cannot supply evidence for the producer's precondition. [Package proof composition](docs/tooling/elaboration-prototype.md#client-upgrade-replay) The locked mathematical fixture replays both opaque calls and the returned callable. Its isolated control refuses when the returned callable's argument meets a premise that the producer's argument violates. [Locked-client evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence).
  - [Pattern test scope](docs/language/surface-grammar.md#pattern-test-scope) in implications replays the consequent under successful antecedent bindings. The native controls refuse a binding under disjunction and a reference outside the implication. [Pattern scope evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence).
  - Extend inline proof reconstruction over the release arithmetic fragment. Replay a bound that follows from a branch guard and its negated neighbor against that exact path, including strict comparisons. When reconstruction runs out of evidence, report the outstanding proposition at the assertion and allow an explicit lemma to supply it. [Kernel boundary](docs/tooling/elaboration-prototype.md#commands-and-acceptance)
  - Inline assertions replay ordinary `Nat` comparison guards on their branches, join scoped bounds by transitivity and preserve the order under common addends. The controls refuse a changed guard, different addends and a fact reused past a join. An exhausted search reports the outstanding proposition, and an explicit proof replays under the same limit. Wider release arithmetic remains open. [Arithmetic evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence).
  - Scoped `Nat` comparisons also cancel shared offsets on either side of addition, including bounds obtained from false guards. [Cancellation replay](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Inline `Nat` assertions can also replay exact weighted combinations of scoped inequalities. [Affine reconstruction](docs/tooling/elaboration-prototype.md#commands-and-acceptance) · [Qualification evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)
  - Scoped Boolean facts from stable match aliases and explicit equality-driven match specialization replay in the supported assertion fragment. [Refinement evidence](docs/assurance/completion-log.md#q25at-qualify-checked-synchronous-frontend-correspondence)

<a id="q25cd"></a>

- [ ] **Q25cd · Qualify two-phase receiver borrowing for the first release**
  - **Owner** `two-phase-borrow`
  - **Start** Use the [core loan laws](#q25as), [checked frontend](#q25at) and [retained lowering interfaces](#q25az) as their relevant results become available.
  - **Check** Interpret and lower the [receiver phases](docs/language/core-design.md#two-phase-receiver-borrows). Run the [receiver qualification cases](docs/language/loan-analysis.md#two-phase-receiver-trial) through checked source correspondence and lowering. Replay argument order, activation, cancellation and restoration, including the first conflicting access in nearby invalid cases.
  - CFG reservation/activation analysis (`tools/toolchain/loans.py`) and mathematical Rocq replay cover computed receivers, side-effecting argument evaluation, failure before activation, and conflicting-mutation negatives ([Two-phase receiver replay](tools/tests/test_holdfast_loan_returns.py#_two_phase_receiver_replay)); target lowering remains open.
  - Fixed-field compound receiver views preserve a disjoint loan and update only the selected fields. Qualify indexed and mixed-mode footprints on an independent client when required. [Compound receiver evidence](docs/assurance/completion-log.md#q25cd-qualify-two-phase-receiver-borrowing-for-the-first-release)

<a id="q25au"></a>

- [ ] **Q25au · Qualify contextual diagnostics and invalidation**
  - **Owner** `core-diagnostics`
  - **Start** Use [checked frontend derivations](#q25at) as they become available.
  - **Check** In the existing interaction path, show each typed hole's location, exact outstanding proposition and status. A dependency change or invalid edit withdraws stale evidence, including late results from the previous generation. [Typed holes and invalidation](docs/language/core-design.md#typed-holes-and-invalidation).
  - The local mathematical playground shows named goals from the elaborator and withdraws them after source or compiler changes. The copy guard, cleanup and post-match loan diagnostics still need the checked release fixture. [Partial evidence](docs/assurance/completion-log.md#q25au-qualify-contextual-diagnostics-and-invalidation).
  - Replay a goal with sufficient and exhausted budgets. Preserve its pending status when exhaustion occurs and withdraw reused evidence after a consumed fact changes. [Proof search and replay](docs/assurance/workflow-contract.md#proof-search-and-replay-under-change)
  - The native playground reports an outstanding inline assertion with its proposition, branch facts and unresolved status. The same assertion replays with enough search or an explicit proof. A premise edit withdraws the previous result even when the assertion text stays fixed. [Interaction evidence](docs/assurance/completion-log.md#q25au-qualify-contextual-diagnostics-and-invalidation).
  - The local playground compares a checked assertion with its unresolved counterpart after one guard edit and shows the lost branch facts. The example restores the proof with a named lemma and replays the saved certificate in Rocq with search off. [Proof repair exercise](docs/tooling/playground.md#repair-an-inline-assertion).
  - `tools/toolchain/diagnostic_session.py` (`holdfast-parser diagnose-session`) adds generation-tracked `DiagnosticSession` orchestration across typed holes, budget-exhausted residuals, copy-guard/cleanup/post-match loan conflicts (`conflict_spans` and exit obligations), late stale-generation reply rejection, search-off Rocq 9.3.0 + `rocqchk` certificate replay, and opaque-provider refactor checks ([Diagnostic session controls](tools/tests/test_holdfast_diagnostic_session.py)). [Partial evidence](docs/assurance/completion-log.md#q25au-qualify-contextual-diagnostics-and-invalidation).
  - Opaque-provider replay compares remapped witnesses before invoking Rocq. Changed witnesses still require compilation, assumption auditing and `rocqchk` for the rediscovered proof. [Replay measurements](docs/assurance/completion-log.md#q25au-qualify-contextual-diagnostics-and-invalidation).
  - The Boolean motive preview checks one source-bound insertion through the native elaborator and Rocq. [Preview evidence](docs/assurance/completion-log.md#q25au-qualify-contextual-diagnostics-and-invalidation)

<a id="q25av"></a>

- [ ] **Q25av · Qualify the composed synchronous fixture and repair protocol**
  - **Owner** `core-repair-trial`
  - **Start** Use the [core laws](#q25as), [checked frontend](#q25at) and [concrete resources](#q25an).
  - **Check** Use the supplied primitive laws to construct an inhabited `PreparationOpen` fixture and its total `finish` transition. Run the independently reviewed invalid neighbors. Measure replay, review and repair after a semantic change, a preserving refactor and a representation change. [Composed fixture](docs/language/core-design.md#composed-qualification-fixture).
  - `tools/rocq/prepare_and_inspect.v` (`PrepareAndInspect`, 7 zero-axiom theorems under `rocqchk`), `tools/toolchain/core_repair_trial.py` (`holdfast-parser run-repair-trial`) with an independent behavioral oracle, 13 intended negative neighbors, 3-scenario repair measurements, and compiled Rocq scenario replay, plus [Repair trial controls](tools/tests/test_holdfast_core_repair_trial.py) pass locally; concrete CHERI target admission remains open. [Partial evidence](docs/assurance/completion-log.md#q25av-qualify-the-composed-synchronous-fixture-and-repair-protocol).

<a id="q25aw"></a>

- [ ] **Q25aw · Qualify represented scalar and text library behavior**
  - **Owner** `runtime-primitives`
  - **Start** Use the [accepted validator](#q25ba), [checked frontend](#q25at), [concrete resource interfaces](#q25an) and fixed target and ABI.
  - **Check** Publish representations and laws for the existing integer, UTF-8, raw-string, `TextBuilder` and `Format` definitions for [general lowering](#q25az). Join its per-operation receipts for runtime acceptance. Verify alias identity, arithmetic and conversions, malformed text, exact fit and exhaustion, instance selection, receiver-loan conflicts and static/runtime agreement. [Primitive semantics](docs/language/first-release.md#primitive-semantics) and [bytes and text](docs/language/first-release.md#bytes-and-text).
  - Run the [bounded word counter](examples/word_count.hf) with the [represented ownership libraries](#q25ay). Overwrite the borrowed input between calls. Check that a full key buffer still permits a hit with zero additional key bytes, and that a failed insertion preserves all key bytes and counts. The [mathematical example](docs/tooling/elaboration-prototype.md#try-the-mathematical-fragment) supplies expected outcomes.

<a id="q25ax"></a>

- [x] **Q25ax · Implement locked package and build closure**
  - **Owner** `packages`
  - **Start** Use the [checked frontend](#q25at) once the first-release module and instance semantics are frozen.
  - **Check** Build two independently authored packages with manifests, lockfiles and a reproducible batch graph of dependencies and target inputs. Check nominal identity, instance coherence and import-order independence. Exercise cycles, missing dependencies and stale configurations. A diamond requiring incompatible revisions of one canonical package must fail with both requirements. Replay an importing client across a local parameter rename with a stable external label and across an external-label change. [Module and package contract](docs/language/first-release.md#modules-and-packages).
  - The [locked mathematical build](docs/tooling/elaboration-prototype.md#locked-mathematical-packages) reproduces the provider and importing client from declared inputs. [Landing evidence](docs/assurance/completion-log.md#q25ax-implement-locked-package-and-build-closure).

<a id="q25em"></a>

- [ ] **Q25em · Qualify closed effect inference within release packages**
  - **Owner** `package-effects`
  - **Start** Reuse the existing [closed footprint elaboration](docs/assurance/completion-log.md#q25al-elaborate-consuming-ownership-owned-parameters-and-move-transfers-general-in-ref-runtime-value-loans-and-closed-effects-footprints-reads-writes-calls) and [locked package closure](#q25ax). Bind the inferred summaries through [checked frontend correspondence](#q25at).
  - **Check** Exercise [package effect contracts](docs/language/first-release.md#package-effect-contracts) through a locked package and an independent importing client. Infer read, write and named call bounds for eligible direct helpers across sibling modules. Verify effect identity under import aliases and distinguish same-spelled callables from different modules. Reject omitted export bounds, out-of-package access to an `internal` helper, and recursive and indirect calls without explicit bounds.
  - Replay a provider that reads one `ref` input and writes another. Move the work into unannotated sibling helpers, keep the exported bound fixed and replay the unchanged client with the provider implementation opaque. Require the old lock and receipts to fail freshness against the revised closure. In the neighboring revision, write and restore the input covered only by `reads`. Reject that body under the old bound. Widen the provider's bound and refuse the unchanged client's call at its effect check. Replay a client whose bound covers the new write.
  - [x] **Q25ex · Qualify locked mathematical package effect inference**
    - The locked build checks sibling-helper inference, aliased callable identities, opaque client replay across the provider refactor and record receiver footprints. Opt-in package policy checks exported functions and public record methods, including methods reached through a factory. [Landing evidence](docs/assurance/completion-log.md#q25ex-qualify-locked-mathematical-package-effect-inference).
  - [ ] **Q25ey · Bind mandatory release effects to checked frontend evidence**
    - Require explicit export bounds in the release build and bind the inferred and explicit footprints to checked frontend correspondence for the independent release client. [Frontend qualification](#q25at).

<a id="q25ay"></a>

- [ ] **Q25ay · Qualify represented sequence and ownership libraries**
  - **Owner** `runtime-ownership`
  - **Start** Use the [accepted validator](#q25ba) and published [primitive](#q25aw), [concrete resource](#q25an) and [core-law](#q25as) interfaces.
  - **Check** Reuse `Seq`, `Slots`, iterators and selective invariant lifting. Publish represented laws and generic clients covering initialized and vacant ranges, restoration on every exit, bounded iteration and tag-preserving copy into vacant slots followed by ownership transfer. At capacities 4 and 10⁹, require equal obligation counts and the same proof and certificate structure after substituting the capacity literal. Reject per-element unfolding or certificates. Replay both within the declared time and output budgets. Join [general lowering](#q25az) receipts per operation for runtime acceptance. [Ownership libraries](docs/language/first-release.md#ownership-libraries) and [capacity qualification](docs/language/first-release.md#qualification).
  - Replay [the element-loan and relocation pair](docs/language/first-release.md#ownership-libraries) against the represented slots. Identify both access sites when a live element loan blocks the move, and preserve the value copied before relocation in the accepted case.

<a id="q25az"></a>

- [ ] **Q25az · Qualify general synchronous lowering through the retained route**
  - **Owner** `runtime-lowering`
  - **Start** Use the [accepted validator](#q25ba), [frontend correspondence](#q25at), published [primitive](#q25aw) and [ownership](#q25ay) representation laws and the [retained compiler theorem interface](#q25ao).
  - **Check** Extend validator-specific lowering to the declared synchronous release subset. Check the represented-core-to-Clight mapping and source maps for calls, branches, loops, errors and resource exits against independent outputs. Reuse frontend and backend theorems, refuse unsupported constructs explicitly and publish a runtime receipt for each library operation.

<a id="q25ba"></a>

- [ ] **Q25ba · Accept the synchronous component at the exact-artifact endpoint**
  - **Owner** `holdfast-first-slice`
  - **Start** Use the [authored validator](examples/first_slice.hf), its existing narrow lowering and independently checked first-client core, machine, compiler, security and admission receipts.
  - **Check** Bind the exact source, source correspondence, existing proof and deployed image bytes to those receipts. Require deployed evidence for the packet result and bytes on each exit, descriptor validity before the first metadata read, and returned-view authority. Check independent expected outputs, aliasing and restoration, wrong operations, stale inputs and corruption. [First-slice qualification](docs/language/first-release.md#first-slice-qualification) · [Deployed claims](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
  - The [opaque caller](tools/tests/test_holdfast_packet_outcome.py) consumes the public error and copied-count law. The [compiled development observer](tools/toolchain/packet_entry.py) checks all nine calls at entry and return, including bad flags with an oversized length, zeroed work area and preserved suffix. It distinguishes altered cursor and write-permission fields at return. Production acceptance still requires checked source correspondence, authority evidence and admission for the exact image. [Partial evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint).
  - Qualification and receipt binding check recorded reads against preceding writes and require each frozen call's complete backing byte footprint, including empty footprints on framing refusal. The first backing access follows the reads of both descriptors' framing fields, and the shared packet descriptor remains read-only. [Compiled replay](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)
  - Compiled replay checks that stores stay in the callee stack or writable arguments and that return restores the tagged stack capability. [Caller-frame evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)
  - Compiled replay requires the scalar ABI return instruction to use the original tagged sentry. A changed tag, changed bits with the same cursor, or a jump through another register refuses. [Return evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)
  - Compiled replay bounds each read to the callee frame or a declared argument, checks scalar accesses for untagged values, and requires result bytes to be initialized before they are read. [Memory-access evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)
  - Compiled replay checks that frame bytes were written during the call and that capability reloads recover the bytes and tag recorded by prior stores. [Frame-spill evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)
  - Compiled replay checks each capability spill and reload against the tag and value of the register encoded in the instruction. [Register transfer evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)
  - Compiled replay also checks the memory address of each capability spill and reload against the tagged base cursor and signed offset encoded in the instruction. [Address evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)
  - Compiled replay bounds stack accesses by the current tagged stack cursor and requires fresh writes when a nested call reuses released storage. [Live stack evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)
  - Compiled replay checks each scalar load and store against its encoded direction, width and tagged base plus signed offset. It checks load extension and destination tags, and compares stored bytes with the encoded source register. [Scalar access evidence](docs/assurance/completion-log.md#q25ba-accept-the-synchronous-component-at-the-exact-artifact-endpoint)

<a id="q25bb"></a>

- [ ] **Q25bb · Run the independent package and developer-value trial**
  - **Owner** `holdfast-package-trial`
  - **Start** Use the independently selected copy-service client and its frozen public observations. Freeze the qualified baseline image, target envelope and benefit thresholds before adapting the client. Run the trial once the [validator](#q25ba), [packages](#q25ax), represented-library runtime receipts and [general lowering](#q25az) are ready.
  - **Frozen source baseline** Use the existing serialized VerifiedOS copy-service client at [`498127d6`](https://github.com/symbiogenesis/VerifiedOS/tree/498127d6be3d1a70581ba4a9cc025c2d923e66f7). Its [public C interface](https://github.com/symbiogenesis/VerifiedOS/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/copy-service/include/vos_copy_service.h) supplies quiescent generation initialization, submit and take. Use the [Gallina reference](https://github.com/symbiogenesis/VerifiedOS/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/proofs/CopyRingService.v), [ring declaration](https://github.com/symbiogenesis/VerifiedOS/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/interfaces/ring-reference.json) and [fixed controls](https://github.com/symbiogenesis/VerifiedOS/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/copy-service/test/fixed_controls.h) to freeze FIFO order, the staged source snapshot, initialized output prefix and untouched suffix, and unchanged caller outputs for empty, full, stale-generation, duplicate and too-small refusals. Keep the 64-slot capacity, 256-position wire index and declared operation payload bounds. Preserve the caller's two disjoint views across submit and take. The overlapping sibling must fail the caller check because the existing C contract requires disjoint extents.
  - Use the same [scalar purecap adapter and layout](https://github.com/symbiogenesis/VerifiedOS/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/copy-service/README.md#scalar-target-comparison) on both routes. Hold the existing concurrency and notification adapters fixed outside the serialized trial. Freeze the exact baseline image, producer and per-class resource and timing envelopes before adaptation, then apply the [predeclared accounting and decision thresholds](docs/assurance/workflow-contract.md#accounting-and-decision-thresholds) at the matched endpoint. The target campaign gives finite comparison evidence. The [copy-service admission entry](https://github.com/symbiogenesis/VerifiedOS/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/docs/implementation/contracts/production-admission.md#first-case-eligibility-and-consumer-disposition) still requires a qualified, installed and image-bound baseline.
  - The [independent caller](tools/tests/fixtures/q25bb-copy-client.c) freezes the public observations and the disjoint and overlapping caller inputs. The native replay at the frozen VerifiedOS revision passes and rejects changes to the payload boundary, staged prefix, untouched suffix and refusal output. The qualified producer, installed baseline image and target envelopes remain pending. [Partial evidence](docs/assurance/completion-log.md#q25bb-run-the-independent-package-and-developer-value-trial).
  - VerifiedOS replays a retained service artifact at two fixed package placements with matching public ABI observations. A bounded development caller checks the handoff and two refused capability configurations. The trial still needs authenticated installed wiring, target envelopes and admission for its frozen baseline and caller. [Producer record check](docs/assurance/completion-log.md#q25bb-run-the-independent-package-and-developer-value-trial)
  - The VerifiedOS `6e26b92` replay binds the frozen baseline sources and preparation outputs, both development placements and the resource inventory. Qualified per-case cycles, installed per-class storage peaks and exact-image admission remain due. [Producer replay check](docs/assurance/completion-log.md#q25bb-run-the-independent-package-and-developer-value-trial)
  - The VerifiedOS `5c8482e` replay binds the frozen preparation outputs, both placement replays and the archived activation footprints. The resource record still lacks qualified target cycles and installed per-class storage peaks. [Producer replay check](docs/assurance/completion-log.md#q25bb-run-the-independent-package-and-developer-value-trial)
  - A retained comparison matches the standalone copy-service executable extent and all eight public ABI offsets with both fixed placements in the development images. [Extent and ABI comparison](docs/assurance/completion-log.md#q25bb-run-the-independent-package-and-developer-value-trial)
  - **Check** Exercise imports, instances, receiver snapshots, partial initialization, exhaustion and resource-returning success and error exits. At the same endpoint, measure annotations, first useful diagnostic, checking latency, review, repair and target costs for a contract change, a preserving refactor and a representation change using explicit Rocq relations. Obtain this client's own admission receipt before acceptance. [Adoption protocol](docs/assurance/workflow-contract.md#first-release-qualification-and-adoption).
  - Run the [public-contract trial](docs/assurance/workflow-contract.md#what-a-caller-can-prove-from-the-public-contract) on the independent client. Check what the caller loses when a required law is weakened and whether its original proof survives a private representation change. Trace [proof erasure and remaining runtime costs](docs/assurance/workflow-contract.md#cost-of-the-verified-abstraction) through the admitted image and compare with the matched baseline on success and error paths.
  - Keep a previously legal boundary input when testing a tightened provider precondition. A compatible version must cover the frozen caller domain and return its promised resources on every reachable exit. Replay both the unchanged caller and the input that distinguishes the two contracts.
  - Exercise two disjoint views retained through one public call sequence and an invalid sibling whose views overlap. Replay the same importing proof after a private layout change. Freeze and cost the equivalent Rust client where the ABI and checked claims allow direct comparison. [Systems costs](docs/language/systems-profile.md#runtime-costs-and-reproducibility)
  - Apply the [contract and assumption review](docs/assurance/workflow-contract.md#reviewing-a-public-contract-change). Replace one discharged library law with a transitive foreign premise and require old-policy failure and the responsible dependency path. Compare cold and incremental proof checking for the preserving refactor and changed dependency.
  - Measured friction can open the [borrow-checker comparison](docs/language/loan-analysis.md#conditional-borrowing-comparison) or [proof-transfer experiment](docs/assurance/workflow-contract.md#representation-transfer-comparison).
    For a loop rewrite forced by borrowing, replay the client's original loop and a neighbor with a live conflicting view. Compare the alias decision, remaining restoration duties and author edits on that pair.

<a id="q25bc"></a>

- [ ] **Q25bc · Publish a supported and reproducible release closure**
  - **Owner** `holdfast-release`
  - **Start** Use the [accepted validator](#q25ba), [independent package trial](#q25bb), qualified [receiver borrowing](#q25cd) and [package effect inference](#q25em), and all required [producer receipts](#q25ar). Use the selected default grading evidence from [Q25be](#q25be), [Q25bj](#q25bj) and [Q25by](#q25by), and default borrowing evidence from [Q25cc](#q25cc) and [Q25cf](#q25cf).
  - **Check** Publish the versioned language and libraries, conformance and refusal corpus, compatibility policy, installation guide, tutorial, reference, dependency notices and reproducible Windows and Linux artifacts. Verify cold installation, build and proof replay, and obtain independent release review. Name each published guarantee's endpoint. Assess feasibility, recurring developer value and adoption separately, including setup, maintenance and per-case target tradeoffs within hard limits. [Adoption protocol](docs/assurance/workflow-contract.md#first-release-qualification-and-adoption).
  - Run the [packet walkthrough](docs/tooling/packet-walkthrough.md) from the release installation. Check the three published byte traces and the diagnostic for each edited program.

<a id="q25bd"></a>

- [ ] **Q25bd · Rehearse one supported-release maintenance cycle**
  - **Owner** `release-maintenance`
  - **Start** Use the [supported release](#q25bc) and its pinned compiler, kernel and dependencies.
  - **Check** Rehearse one coordinated tool and dependency upgrade, including semantic cache invalidation, compatibility and migration, security response, prover critical-bug applicability register triage against upstream Rocq advisories, rollback, and full proof and conformance replay across the upgraded prover snapshot. Record actual human effort, agent time and machine time separately.
  - Use the [evidence-aware package comparison](#q25eg) at the maintenance boundary and measure [replay under change](docs/assurance/workflow-contract.md#proof-search-and-replay-under-change), including failed searches and the first useful diagnosis.

### Remaining HoldFast ergonomics

Qualify the [authoring surface](docs/language/surface-grammar.md#ergonomic-authoring-and-bounded-collection-iteration)
on its actual clients. Checked inference belongs to [Q25as](#q25as) and [Q25at](#q25at),
represented scalars and formatting to [Q25aw](#q25aw), and iteration and relocation
to [Q25ay](#q25ay) and [Q25az](#q25az).
For borrow diagnostics, show both conflicting accesses and check that versioned suggestions
preserve evaluation order, effects, lifetimes and exit obligations. Formatting and lint
previews must preserve tokens and comments, reparse equivalently, be idempotent where
applicable and refuse stale edits. [Diagnostics](#q25au) · [Inspection](#q25ch) ·
[LSP clients](#q25ci) · [Authoring checks](docs/tooling/authoring-tools.md#qualification) ·
[Formatting and previews](#q25ck)

<a id="q25eb"></a>

- [x] **Q25eb · Offer syntax-checked formatting during semantic repair**
  - [Landing evidence](docs/assurance/completion-log.md#q25eb-offer-syntax-checked-formatting-during-semantic-repair).

<a id="q25ec"></a>

- [x] **Q25ec · Compare authored public contracts and effect clauses**
  - [Landing evidence](docs/assurance/completion-log.md#q25ec-compare-authored-public-contracts-and-effect-clauses).

<a id="q25ed"></a>

- [x] **Q25ed · Check marked documentation examples in the repository gate**
  - [Landing evidence](docs/assurance/completion-log.md#q25ed-check-marked-documentation-examples-in-the-repository-gate).

<a id="q25ee"></a>

- [x] **Q25ee · Reject confusable catch-all constructor patterns**
  - [Landing evidence](docs/assurance/completion-log.md#q25ee-reject-confusable-catch-all-constructor-patterns).

<a id="q25ef"></a>

- [x] **Q25ef · Default to qualified imports in the new mathematical edition**
  - [Landing evidence](docs/assurance/completion-log.md#q25ef-default-to-qualified-imports-in-the-new-mathematical-edition).

<a id="q25eg"></a>

- [ ] **Q25eg · Compare locked package guarantees and transitive assumptions**
  - **Owner** `package-evidence`
  - **Start** Use the locked interfaces and checked evidence of the two release clients and the [authored contract comparison](#q25ec).
  - **Check** Review public types, caller domains, outcomes, permissions, resource limits, progress and leakage to the extent each interface promises them. Show old and new assumption owners and dependency paths, including an unchanged signature with changed trust. Replay a frozen client against both releases and report the strongest compatibility verdict justified at the claimed endpoint. [Workflow contract](docs/assurance/workflow-contract.md#reviewing-a-public-contract-change)
  - `tools/toolchain/package_evidence.py` (`holdfast-parser compare-package-evidence`) implements locked-package comparison at `source-verified` with dependency-DAG assumption attribution (`unchanged_signature_trust_expanded`), frozen opaque-client Rocq 9.3.0 + `rocqchk` replay, and `DomainWitness` caller-domain/vacuity checks ([Package evidence controls](tools/tests/test_holdfast_package_evidence.py)); artifact/binary comparison remains open. [Partial evidence](docs/assurance/completion-log.md#q25eg-compare-locked-package-guarantees-and-transitive-assumptions).
  - Opt-in theorem matching replays both directions between closed equality statements for review. [Statement comparison evidence](docs/assurance/completion-log.md#q25eg-compare-locked-package-guarantees-and-transitive-assumptions)

<a id="q25el"></a>

- [x] **Q25el · Publish canonical authoring defaults for new packages**
  - **Owner** `package-authoring`
  - **Start** Qualify canonical layout and relevant lints on an independent multi-module package in the selected edition.
  - **Check** Use one canonical formatter in the package's default release checks and explicit editor formatting path. Report layout differences with a single repair command and keep build checks source-preserving. Exercise marked docs, the minimized fixture from a generated failure, and an upgrade that changes a public declaration. Apply the same checks on fresh Windows and Linux installations. [Authoring contract](docs/tooling/authoring-tools.md#qualification)
  - `math-2` root package builds use the canonical formatter and package-context advisory lints. The locked trial passes from fresh Windows and Linux tool environments. [Landing evidence](docs/assurance/completion-log.md#q25el-publish-canonical-authoring-defaults-for-new-packages).

### Language extensions

Commission an extension for a named client when its own inputs are ready. After the
synchronous release, the first bounded async service needs its R-08-046 inventory,
prose and manifests before runtime implementation. Teach the fixed modes first and
compare them and checked trace libraries with a grading increment on the selected
client. [Async service qualification](docs/extensions/handlers-async.md#first-async-service-qualification) ·
[Grading trial](#q25by)

<a id="q25eh"></a>

- [ ] **Q25eh · Qualify a hosted application runtime and foreign bindings**
  - **Owner** `hosted-runtime`
  - **Start** Select one independent application, pinned host and ABI, capability policy and executable semantics. Use checked shared language and resource rules as the relevant producers qualify.
  - **Check** Qualify the shared operations on both profiles and the hosted collection, allocation and cleanup behavior. Exercise validation, retained or moving foreign state, reentry, expired handles, exhaustion and exception translation. State the runtime and binding trust base under the selected assurance policy. [Hosted allocation](docs/language/application-profile.md#shared-language-and-hosted-libraries) · [Foreign calls and callbacks](docs/language/application-profile.md#foreign-calls-and-callbacks)

<a id="q25ei"></a>

- [ ] **Q25ei · Trial hosted application usability and recovery**
  - **Owner** `hosted-client`
  - **Start** Use the [qualified hosted runtime](#q25eh), the independently chosen app, and the frozen workload, C# or TypeScript baseline and thresholds.
  - **Check** Run and debug the real application across the host boundary. Replay helper extraction and a library upgrade, exercise late cancellation and durable commit with a lost acknowledgement, and retry after restart. Evaluate the specified progress assumptions and measure application repair, edit-to-run, binding and runtime costs. [Application acceptance](docs/language/application-profile.md#application-acceptance) · [Progress claims](docs/assurance/verification-strategy.md#progress-at-a-component-boundary)

<a id="q25ej"></a>

- [ ] **Q25ej · Qualify device ownership and portable low-level operations**
  - **Owner** `system-device-client`
  - **Start** Use the admitted first target and select one independent third-party driver, a second target, a frozen public interface and actual device, ordering, representation and compiler producers.
  - **Check** Qualify buffer grants through completion, cancellation and reuse. Replay stale completion and stale backing, confirm publication ordering, and exercise device, atomic and vector operations used by the client. Report missing target laws or qualify the selected fallback; retain exact-image cost and rebuild evidence. [Systems profile](docs/language/systems-profile.md)

<a id="q25ek"></a>

- [ ] **Q25ek · Qualify functional and target leakage claims for tag verification**
  - **Owner** `system-secret-client`
  - **Start** Freeze the client, target, declassification and attacker observations. Use the relevant machine, compiler and exact-image producers.
  - **Check** Replay independent equal and unequal tag cases and reject an early-exit implementation through its differing trace. Report every claimed observation at the target endpoint. If the interface promises erasure, qualify the covered storage and copies on every exit. [Secret-processing client](docs/language/systems-profile.md#secret-processing-client)

<a id="q25be"></a>

- [ ] **Q25be · Qualify the six graded-foundation law packages**
  - **Owner:** `graded-laws`. **Start:** Exercise the pure GF-domain and GF-substitution rules with exact natural grades and a dependent function fixture. Use the qualified synchronous resources and independent graded client as they become available. **Check:** Discharge GF-domain, GF-substitution, GF-elimination, GF-cbv, GF-control-mutation and GF-erasure-source under the [reviewed extension predicates](docs/extensions/full-language-review.md#reviewed-implementation-pricing). Publish the separate law qualification for the [selected first-release fragment](docs/language/first-release.md#default-graded-checking), including source and representation erasure. The combined handler and cell laws retain their wider scope.
  - In the pure investigation, reconstruct separate computation and type demand through binding and elimination. Substitute a stable witness and check the result and every retained dependent declaration row. Replay a binder with zero computation demand and nonzero type demand. Reject an incorrect computation allowance and a stale type-demand certificate. Connect the executable checks to declarative rules in Rocq. [Substitution rules](docs/extensions/graded-foundation.md#substitution-and-structural-rules) · [Pure dependent identity](docs/extensions/graded-foundation.md#pure-dependent-identity)
  - Pure Rocq replay covers exact natural demand, dependent value and type telescopes, universe levels, structural laws, symbolic semirings and call-by-value erasure. Target lowering correspondence remains open. [Checked laws](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - The strict natural fold trial checks separate predecessor and accumulator reads and the depth-indexed capture recurrence. Qualify the recurrence through source admission and the represented execution endpoint. [Fold evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Exact and bounded source telescope replay connects call-by-value erasure to the emitted `Span<byte>` model and checks scoped writeback, frame preservation and failure of an unused argument. [Scoped erasure evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Checked box consumers replay zero and repeated payload demand after a scoped `Span<byte>` write. Erasure preserves the checked result, writeback, restoration and frame, including an argument failure before the box is opened. [Box erasure evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Exact and bounded consumers erase a zero-use record field whose extent still indexes two callback types. Scoped `Span<byte>` replay checks zero and repeated payload demand and preserves writeback, ordered restoration and the frame through success and argument failure. [Record erasure evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Nested `Span<byte>` replay checks graded box erasure through two exclusive slices. It proves writeback in owner coordinates and restoration on success and failure, and refuses an inner range outside its immediate parent. [Nested erasure evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Graded record erasure preserves nested `Span<byte>` writeback before a later argument reborrows the same owner coordinate. Rocq checks the frame and restoration through success and either argument failure. [Reborrow evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Exact and bounded sum consumers preserve the selected tag while erasing a box payload used only in a vector callback's parameter and result types. Rocq checks both results, scoped writeback, owner restoration and the frame, including argument failure. [Sum erasure evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Exact and bounded sum replay checks agreement of final descriptor, byte reads, trace and outcome when a scoped write overwrites two different erased payloads. Changing a retained sample changes the result. [Observation agreement](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Exact and bounded record replay extends observation agreement through an overlapping reborrow after a nested write. Rocq checks agreement for distinct type-only extents, including failure in either argument. A changed frame byte remains observable. [Reborrow observation agreement](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Exact and bounded record consumers preserve the returned view, trace and owner state through bounded lending loops in the mathematical `Span<byte>` model. Rocq checks writeback and the frame on view return, break, exhaustion, the empty range and refusal. [Lending loop erasure](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Exact and bounded lending loops agree on final owner, writes, exit and read-only view when a record's type-only extent changes. A changed runtime byte remains visible through the returned view. [Lending loop observations](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Exact and bounded lending replay restores two nested loans before reborrowing the written byte through a read-only view. Rocq checks erasure and the frame across both phases, including prefix failure and step failure. [Lending reborrow evidence](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)
  - Extend the checked ordered domains and modal semirings with target cost and handler/cell interpretations. Extend indexed record and box rules to broader indexed data and connect demand, evaluation and erasure. Carry the scoped-span and box results, including frame restoration and failure effects, through source correspondence to admitted resource exits. [Domain laws](docs/extensions/graded-foundation.md#dimensions-and-lawful-domains) · [Source and model replay](docs/assurance/completion-log.md#q25be-qualify-the-six-graded-foundation-law-packages)

<a id="q25fd"></a>

- [ ] **Q25fd · Close the mechanized graded core review limits**
  - **Owner** `graded-core-metatheory`
  - **Start** Use the zero-axiom unified graded core and its [review](docs/extensions/graded-foundation.md#mechanized-core-review).
  - **Check** Close every review row. Add index conversion and reprove substitution, irrelevance and erasure over it, then extend conversion to term computation or record the indexed boundary. Prove type safety with stuck states distinct from fuel exhaustion. State erasure's termination relationship in both directions. Replay every Rocq development from a clean tree with closed assumptions. Refuse a stuck typed term under a seeded evaluator fault, a conversion that changes either demand row, and a missing or altered generated carrier. Publish the theorem-level comparison with prior graded mechanizations.

<a id="q25bf"></a>

- [ ] **Q25bf · Qualify capture, resumption, suspension and cancellation laws**
  - **Owner:** `handler-laws`. **Start:** Concrete scoped resources and a named control/service client. **Check:** Discharge HA-capture-substitution, HA-resume-dispose, HA-suspend-scope and HA-cancel-progress under the [control contract](docs/extensions/handlers-async.md), including fresh clone frames, typed incarnation exhaustion, terminal resources, cancellation at an immediately ready helper's entry and finite masked distance. This aggregates four existing review rows.
  - `tools/rocq/handler_async_laws.v` (`HandlerAsyncLaws`, 13 zero-axiom theorems under `rocqchk`), `tools/toolchain/handler_laws.py` (`holdfast-parser check-handlers`) with compiled trace/bound Rocq replay, and [Handler law controls](tools/tests/test_holdfast_handler_laws.py) pass locally; concrete CHERI lowering/service integration remains open. [Partial evidence](docs/assurance/completion-log.md#q25bf-qualify-capture-resumption-suspension-and-cancellation-laws).

<a id="q25bg"></a>

- [ ] **Q25bg · Qualify the combined handler embedding**
  - **Owner:** `handler-embedding`. **Start:** handler-laws and its selected frontend/lowering. **Check:** Discharge HA-combined-embedding over the actual carrier and returned resources; reject adapter-only capture checks and unsupported-feature substitutes. Preserve the existing reviewed range.

<a id="q25bh"></a>

- [ ] **Q25bh · Qualify the five cell and interference law packages**
  - **Owner:** `mutation-laws`. **Start:** Concrete resources, supplied atomic/publication laws, interference/observation contract and a named mutation client. **Check:** Discharge MUT-CELL, MUT-BORROW, MUT-SNAPSHOT, MUT-SHARE and MUT-EXIT under the [mutation contract](docs/extensions/interior-mutability.md), using the supplied atomic commit laws for snapshot validity, scoped invariant opening and safe backing reuse. Aggregate the five existing review rows once; machine atomicity/publication construction has a separate extension-machine-laws allocation.
  - `tools/rocq/mutation_cell_laws.v` (`MutationCellLaws`, 16 zero-axiom theorems under `rocqchk`), `tools/toolchain/mutation_laws.py` (`holdfast-parser check-cells`) with compiled `MutationProtocol_*` Rocq replay, and [Mutation law controls](tools/tests/test_holdfast_mutation_laws.py) pass locally; Ztso/Sail machine atomicity and publication transport ([Q25bt](#q25bt)) remain open. [Partial evidence](docs/assurance/completion-log.md#q25bh-qualify-the-five-cell-and-interference-law-packages).

<a id="q25bi"></a>

- [ ] **Q25bi · Qualify the combined mutation client**
  - **Owner:** `mutation-client`. **Start:** mutation-laws and its actual frontend/runtime support. **Check:** Run the existing MUT-CLIENT predicate with independent scalar-counter behavior, interference, commit/reuse and negative neighbors; source syntax alone earns no verdict.

<a id="q25bj"></a>

- [ ] **Q25bj · Reconstruct checked graded-domain evidence**
  - **Owner:** `graded-frontend`. **Start:** Use the pure derivations as they become available to project a parsed dependent function and its applications into Rocq. Use the graded laws and checked core frontend for extension qualification. **Check:** Implement the existing reviewed elaboration/domain/grade reconstruction row, carrying dictionaries, substitutions and replayable certificates; unresolved or exhausted solver work remains an explicit goal.
  - Qualify grading on the ordinary source and locked-package build paths. Replay the selected exact and bounded dependent, modal and record forms, reject violated allowances and stale source or grade evidence, and check the default behavior under a dependency edit. Bind the grade derivation and emitted interpretation to the same resolved source.
  - Bounded grade inference propagates anchored natural constraints, retains the source of conflicts and replays original constraints for a solved assignment. Ambiguous inequalities remain open goals. [Solver evidence](docs/assurance/completion-log.md#q25bj-reconstruct-checked-graded-domain-evidence)
  - Rocq checks the maximum of symbolic bounded branch demands and equality of symbolic exact branch demands. An insufficient bound, unequal exact demands or exhausted comparison budget leaves a located refusal. [Branch replay](docs/assurance/completion-log.md#q25bj-reconstruct-checked-graded-domain-evidence)
  - Symbolic replay checks local and lambda binders below branches, computation and type allowances on box payloads, and computation allowances on product and record pattern fields. [Binder replay](docs/assurance/completion-log.md#q25bj-reconstruct-checked-graded-domain-evidence)
  - Carry checked allowances and type dependencies across local bindings and resolved callable interfaces. Replay a call with a zero-use index that specializes a later parameter and the result. Check both an allowance violation and a provider edit that changes a type-use row while preserving computation demand. Exercise imported declarations through the ordinary locked build. [Grade evidence criteria](docs/extensions/graded-foundation.md#extension-selection-and-qualification)
  - Start with `PreserveLength` in the [dependent example](examples/dependent.hf). Check a zero-use length binder, a once-used vector and partial application at `n + n` for an open index `n`. Bind the result function's domain, codomain and reconstructed dependency rows to the source. Exercise altered allowances and a changed argument or dependency.
  - Current replay covers exact and bounded domains, checked local and imported callable interfaces, dependent records, box constructors and projections, contextual lambdas and labeled arguments. Dependency edits can invalidate independent type-use rows and declared grade domains, with bundle preservation on refusal. Extend correspondence and domain reconstruction beyond these fragments. [Default support](docs/tooling/elaboration-prototype.md#default-grade-checking) · [Partial evidence](docs/assurance/completion-log.md#q25bj-reconstruct-checked-graded-domain-evidence)
  - [x] **Q25fb · Qualify contextual callbacks in indexed record results**
    - Exact and bounded locked builds check a dependent record match that returns a product of contextual callbacks. Rocq checks the returned functions and intervening value against the resolved provider. [Landing evidence](docs/assurance/completion-log.md#q25fb-qualify-contextual-callbacks-in-indexed-record-results).
  - [ ] **Q25fc · Complete checked graded frontend correspondence**
    - Bind the remaining projections and evidence to the checked source interpretation and release erasure. Qualify the exported dependent record interfaces, unresolved obligations and broader domain reconstruction under the parent checks.
    - Replace sampled grade-indexed type comparisons in the standalone replay with symbolic conversion and relevant subtyping evidence. Refuse a result returned at an unrelated box grade and replay valid weakening and dependent substitution. [Current standalone scope](docs/tooling/elaboration-prototype.md#general-modal-domains-sums-and-type-grade-replay)
    - Substitute grade arguments into generic record field allowances before checking their pattern demands. Extend nonzero sum-matching evidence to selected domains beyond the natural grades. [Graded elimination rules](docs/extensions/graded-foundation.md#dependent-data-and-elimination)
    - Natural sum matches replay the nonzero demand premise for every grade assignment, including bounded branch maxima. A demand that vanishes at zero refuses at the match in the standalone and ordinary source checks. [Symbolic sum evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked `NatExact` and `NatBound` clients bind a flat three-field product through `let` and `match`. Rocq checks the field order and dependent vector extent through an imported call. Reducing the third field's allowance refuses while preserving the bundle. [Tuple replay](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence).
    - Replay simultaneous substitutions of two indices into a locked dependent callable and check its independent result-type demand row. Refuse a provider edit that changes a type dependency while preserving the body. [Substitution evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Exact and bounded locked builds check an exported natural/vector record through qualified construction, a provider call and dependent elimination. Independent equations replay with zero assumptions. [Partial evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence).
    - Locked clients project boxes returned by imported callables and callbacks in both natural grade domains. Insufficient allowances and incompatible provider edits preserve the previous bundle. [Projection evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked clients construct and open an exported indexed record whose vector uses an explicit element type. Rocq checks the polymorphic round trip in both natural grade domains. [Polymorphic record evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked exact and bounded clients construct and match imported polymorphic indexed records using declaration-order labels. An incompatible provider field rename refuses while preserving the checked bundle. [Labeled record evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked exact and bounded clients project a declared natural index through a variable, constructor, imported function or callback. Replay keeps computation demand for the receiver and checks its separate type-use rows. [Index projection evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Ordinary addition retains the computation demand of a constructor's payload when using its projected natural index. Locked exact and bounded clients check the result and refuse a zero payload allowance. [Arithmetic projection evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked exact and bounded clients open labeled indexed records with irrefutable `let` bindings. Replay checks specialization of the expected result type, inferred nested bindings, and refusal for an incorrect label or type-use allowance. [Record binding evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked exact and bounded matches infer dependent motives from a stable record's expected result and infer independent result types for computed receivers. Reduced computation and type-use allowances refuse while preserving the checked bundle. [Match motive evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked exact and bounded Box matches and irrefutable bindings specialize the expected result type at a stable box's payload. Eliminating a computed box infers a result type independent of the payload binder. An insufficient type-use allowance refuses while preserving the previous bundle. [Box elimination evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked exact and bounded sum matches infer callback results for computed receivers and specialize declared or inferred motives at the constructors of stable sums. Specialization resolves nested matches on the same sum in index expressions. Invalid allowances and branch-local indices without a motive refuse while preserving the checked bundle. [Sum elimination evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked exact and bounded Box consumers specialize a natural payload in both arms of a sum index used by a returned callback. Rocq checks both callback results. A reduced type-use allowance refuses while preserving the checked bundle. [Box and sum evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Locked exact and bounded clients destructure a tuple and pass its fields to an imported callback that uses its argument twice. Rocq checks the doubled sum. Reducing the computation allowance refuses while preserving the checked bundle. [Tuple binding evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - A proxy-based match agrees with the ordinary dependent motive in the shared-length vector trial. Trial a case that needs equality transports before selecting a source elaboration rule. [Proxy match evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - The mathematical frontend replays constructor coverage and transport of named and computed vector results for a trailing `Nat` index. Contextual tuple results retain scalar width checking. Compare proxy and ordinary encodings on the transport case and qualify graded demand and represented lowering before extending the release fragment. [Indexed match evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Nested indexed matches compose constructor equalities for a computed vector whose result length combines two refined indices. Rocq checks the result, and the frontend locates mismatched indices and exhausted transport search. [Composed transport evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)
    - Standalone `check-grades` reconstructs and replays direct capture rows for leading local closures in both natural grade domains. Sparse propagation agrees with the checked parameter demand before and after a locked provider capture edit. Qualify broader source correspondence and costs before using propagation for admission. [Capture graph evidence](docs/assurance/completion-log.md#q25fc-complete-checked-graded-frontend-correspondence)

<a id="q25bk"></a>

- [ ] **Q25bk · Check and lower the selected handler and async constructs**
  - **Owner:** `handler-lowering`. **Start:** handler-laws, core-frontend and a supplied runtime graph interpretation. **Check:** Complete the existing reviewed handler/async frontend row and selected HA-lowering-erasure join with checked capture boundaries, frame/state/reaction graphs and indexed exits. Retained/native backend producers supply their target theorem once.

<a id="q25bl"></a>

- [ ] **Q25bl · Check selected cell protocols and snapshot invalidation**
  - **Owner:** `cell-frontend`. **Start:** mutation-laws and core-frontend. **Check:** Complete the existing reviewed cell frontend row, preserving ownership/interference identities, fresh snapshots and invalidation at writes; source-bound positives and well-formed negatives reach the intended rules.

<a id="q25bm"></a>

- [ ] **Q25bm · Prove correspondence for the selected extension combination**
  - **Owner:** `extension-correspondence`. **Start:** Selected graded/handler/cell frontend rows and their interpretation laws. **Check:** Complete the reviewed extension SourcePackage row across source binding, insertion, erasure and combined terms; no generated term is accepted solely because it kernel-checks.

<a id="q25bn"></a>

- [ ] **Q25bn · Qualify diagnostics for the added extension rules**
  - **Owner:** `extension-diagnostics`. **Start:** Selected extension derivations and core-diagnostics. **Check:** Complete the reviewed additional-diagnostics row with exact source goals, authority/effect traces and freshness after changes. Wider editor projection remains separately budgeted.

<a id="q25bo"></a>

- [ ] **Q25bo · Implement assurance-preset selection and evidence status**
  - **Owner:** `preset-policy`. **Start:** Checked frontend and the [assurance policy](docs/extensions/assurance-profiles.md). **Check:** Complete the reviewed selection/status-engine row with unchanged shared construct meaning, truthful missing-evidence/assumption status and no proof-dependent optimization after its proof is disabled.
  - `tools/toolchain/assurance_presets.py` (`holdfast-parser check-assurance`) implements `safe`/`contracted`/`complete` policy evaluation with Rocq 9.3.0 + `rocqchk` replay, all four claim statuses, freshness checking, and `licenses_optimization` gating ([Assurance preset controls](tools/tests/test_holdfast_assurance_presets.py)); deployed target evidence remains open. [Partial evidence](docs/assurance/completion-log.md#q25bo-implement-assurance-preset-selection-and-evidence-status).

<a id="q25bp"></a>

- [ ] **Q25bp · Qualify mixed-assurance linking and closure declarations**
  - **Owner:** `preset-linking`. **Start:** preset-policy, packages and applicable artifact/context evidence. **Check:** Complete the reviewed mixed-linking row over reachable implementations, instances, dependencies, generated code and runtime components; downgrade and foreign-boundary changes invalidate dependent guarantees.
  - `evaluate_package_assurance` in `tools/toolchain/assurance_presets.py` qualifies mixed-preset dependency graphs, `checked-on-success` validating wrappers, transitive per-declaration assumption paths, and foreign-boundary invalidation at `source-verified` ([Assurance preset controls](tools/tests/test_holdfast_assurance_presets.py)); artifact/runtime linking remains open. [Partial evidence](docs/assurance/completion-log.md#q25bp-qualify-mixed-assurance-linking-and-closure-declarations).

<a id="q25bq"></a>

- [ ] **Q25bq · Qualify assurance-policy refusals**
  - **Owner:** `preset-qualification`. **Start:** preset-policy and preset-linking. **Check:** Run the reviewed policy-semantics predicate against invented invariants, unresolved safety, hidden assumptions and retained theorem-dependent optimizations; reject at the actual policy rule.
  - `tools/tests/test_holdfast_assurance_presets.py` verifies source-level policy refusals for unproved exported `ensures` under `safe`, flag-only downgrades, open holes, unapproved transitive axioms, hidden assumptions, and disabled-proof optimization licensing; target-endpoint refusals remain open. [Partial evidence](docs/assurance/completion-log.md#q25bq-qualify-assurance-policy-refusals).

<a id="q25br"></a>

- [x] **Q25br · Qualify ordinary applications under increasing assurance**
  - The locked reply-reservation application adds a checked minimum slot guarantee with byte-identical parser, collection and caller sources. The opaque proof caller fails under Safe and replays under Contracted. [Landing evidence](docs/assurance/completion-log.md#q25br-qualify-ordinary-applications-under-increasing-assurance).

<a id="q25bs"></a>

- [ ] **Q25bs · Qualify the asynchronous systems-resource boundary**
  - **Owner:** `systems-extension-trial`. **Start:** handler-laws, mutation-laws, selected runtime and concrete resources. **Check:** Run the [fixed-capacity arena trial](docs/language/systems-profile.md#fixed-capacity-arena-trial) with an asynchronous operation. Exercise alignment-induced exhaustion with state preserved, cancellation with a live grant, reset refusal, quiescence, release-gate backing reuse and a late completion. Record peak live payload and peak backing consumed, and account for the reservation in the admitted memory budget.

<a id="q25bt"></a>

- [ ] **Q25bt · Establish concrete resource laws required by selected extensions**
  - **Owner:** `extension-machine-laws`. **Start:** Shared machine/resource interfaces and frozen selected grade/control/mutation clients. **Check:** Supply additional GF-resource, MUT-ATOMIC and MUT-PUBLISH machine-connected laws, including atomic counter linearization, publication ordering, frame/address stability, capability invariants and service backing reuse. These are beyond the synchronous concrete-resources baseline and outside the 27 parameterized review ranges.

<a id="q25bu"></a>

- [ ] **Q25bu · Prove target transport for the selected language extensions**
  - **Owner:** `extension-target-transport`. **Start:** Selected extension interpretations/frontend and extension-machine-laws. **Check:** Close GF-target, HA-lowering-erasure and added source/IR representation-to-target simulation for the chosen graded/handler/cell/service constructs. Reuse shared retained-compiler and native interfaces; this is incremental extension transport, separate from source graph reconstruction and original synchronous compilation.

<a id="q25bv"></a>

- [ ] **Q25bv · Qualify extension security, cost and admission joins**
  - **Owner:** `extension-security-admission`. **Start:** extension-target-transport and shared contextual-security/admission laws. **Check:** Close MUT-OBSERVE and selected extension leakage, cost/schedule, attribute/TAL and exact-artifact admission joins over real clients. Prove added premises and counterexamples without rebuilding the shared base theorems or inventing new attribute authority.

<a id="q25bw"></a>

- [ ] **Q25bw · Implement and qualify one bounded asynchronous service runtime**
  - **Owner:** `holdfast-service`. **Start:** Accepted synchronous release, handler-laws/lowering and service-specific storage/control laws. **Check:** Implement one named service with direct helper await and one explicit child, capacity failure, ready/pending outcomes, commit/cancel races and cleanup failure. Supply required lifecycle/manifest/register acts and cost/schedule joins before acceptance; this adds runtime implementation, not a second budget for general HA proofs.

<a id="q25bx"></a>

- [ ] **Q25bx · Qualify an explicit bounded-pool library**
  - **Owner:** `bounded-pool`. **Start:** Concrete ownership laws and the release or service client needing allocation. **Check:** Supply allocator/free-list representation, manifests, capacity/exhaustion, initialization, cancellation/quiescence and reuse proofs under the [bounded-pool boundary](docs/language/first-release.md#release-boundary). Reuse shared backing laws; no implicit allocation, retry or new OS allocator is assumed.
  - Reject reclamation while a surviving list points to backing acquired after the checkpoint. Accept the [owned-copy case](docs/language/first-release.md#ownership-libraries) and verify its retained bytes after the reclaimed storage is reused.
  - For the named client, record peak live payload and peak pool backing occupied or awaiting reclamation. Account for the pool reservation and metadata in its [admitted memory budget](docs/extensions/assurance-profiles.md#what-complete-coverage-must-mean).
  - `tools/rocq/bounded_pool.v` (`BoundedPool`, 10 zero-axiom theorems under `rocqchk`), `tools/toolchain/bounded_pool.py` (`holdfast-parser check-pool`) with compiled restore-hazard and owned-copy Rocq trace replay, and [Bounded pool controls](tools/tests/test_holdfast_bounded_pool.py) pass locally; concrete CHERI memory lowering and release-client integration remain open. [Partial evidence](docs/assurance/completion-log.md#q25bx-qualify-an-explicit-bounded-pool-library).

<a id="q25ea"></a>

- [ ] **Q25ea · Trial a private linked queue behind a safe package interface**
  - **Owner** `linked-queue-trial`
  - **Start** After the [supported release](#q25bc), select an independent consumer that needs a bounded FIFO with a borrowed front element. Use the [bounded pool](#q25bx) and checked private capability load/store and layout laws. Freeze the public behavior, manual baseline, target, evidence endpoint and acceptable caller and target costs before implementation.
  - **Check** Run the [linked-queue trial](docs/assurance/workflow-contract.md#private-linked-queue-trial). Verify the private link and reclamation invariant, replay the importing client's FIFO proof, and obtain the queue client's own final-image receipt. Record every representation detail the caller had to supply and the measured cost per operation. If the released rules cannot express the queue, record the smallest missing law and price its implementation separately. The estimate covers the sequential trial using existing producers.

<a id="q25by"></a>

- [ ] **Q25by · Compare fixed modes with a bounded grading increment**
  - **Owner:** `grading-trial`. **Start:** Prepare an independent client candidate, its baseline and benefit thresholds alongside the pure investigation. **Check:** Run the [graded qualification protocol](docs/extensions/graded-foundation.md#extension-selection-and-qualification) for the first-release natural grades and type-use accounting. Record the exact evidence endpoint and measured benefit. Use separate selection evidence for general domains.
  - The audio-routing candidate checks two independent type dependencies and an exact value-use allowance. Use the ordinary replay to establish the baseline behavior and select a common endpoint for measuring benefit. [Partial evidence](docs/assurance/completion-log.md#q25by-compare-fixed-modes-with-a-bounded-grading-increment)
  - Freeze a client contract that requires a computation allowance and independence of an exported result type from a designated input. Check the same obligations with fixed modes and explicit proofs, then with reconstructed grades. Compare the annotations, repair work and checking cost of one computation edit and one dependency edit at the shared endpoint.
  - The telemetry prototype exercises a header computation edit and a type-only change to an exported frame. Graded replay refuses both during elaboration. The fixed-mode build accepts both source edits, and its frozen Rocq checks refuse them. Both paths replay after restoring the original contract. [Paired edit replay](docs/assurance/completion-log.md#q25by-compare-fixed-modes-with-a-bounded-grading-increment)
  - The fallback comparison uses one exact box payload on the empty branch and checks agreement with an ordinary conditional. Use a client with recurring branch-dependent obligations to measure any benefit from surface grade expressions. [Fallback evidence](docs/assurance/completion-log.md#q25by-compare-fixed-modes-with-a-bounded-grading-increment)
  - A two-batch visitor checks one or two callback uses per branch with ordinary sum and box syntax. The exact-use checker and the fixed-mode behavioral proof detect a removed visit at different stages. Use an independent client to measure the remaining authoring cost of the library encoding. [Traversal comparison](docs/assurance/completion-log.md#q25by-compare-fixed-modes-with-a-bounded-grading-increment)

<a id="q25bz"></a>

- [x] **Q25bz · Trial derived modality combinators**
  - **Owner:** `grade-derivation`. **Start:** Selected lawful grades, measured boilerplate and checked generation services. **Check:** Qualify the derived-combinator branch of the [conditional usability producers](docs/extensions/graded-foundation.md#conditional-usability-producers) against independent intent and authority preservation. Reuse generic meta construction rather than reimplement it.
  - The locked telemetry counter trial checks a generated one-shot envelope conversion and its handwritten baseline against the same independent payload law. Changing the inner grade saves one handwritten conversion edit and adds certificate replay. [Landing evidence](docs/assurance/completion-log.md#q25bz-trial-derived-modality-combinators).

<a id="q25ca"></a>

- [x] **Q25ca · Trial grade-directed synthesis**
  - The locked scale client replay checks the generated calibration at the same source and kernel endpoint as the handwritten adapter. Regeneration saves one handwritten body edit and adds checking time, so the scale package retains its handwritten adapter. [Landing evidence](docs/assurance/completion-log.md#q25ca-trial-grade-directed-synthesis).

<a id="q25cb"></a>

- [x] **Q25cb · Trial zero-type-use substitution skipping**
  - **Owner:** `substitution-skipping`. **Start:** Proved selected type-use irrelevance and a measured substitution bottleneck. **Check:** Prove the selected skip transformation preserves elaborated meaning and compare total checking work, certificate size and replay cost; a toy speedup or zero annotation alone is insufficient.
  - Pure `NatExact` replay proves the skip for value and type binders. The implementation reduces substitution calls on the validator, word counter, synthetic telescope and locked package. All four retain identical Gallina and zero-axiom replay. [Measurements and proofs](docs/assurance/completion-log.md#q25cb-trial-zero-type-use-substitution-skipping)

<a id="q25cc"></a>

- [ ] **Q25cc · Compare borrow-checking alternatives on held-out clients**
  - **Owner:** `borrow-comparison`. **Start:** Compare proof-backed disjoint symbolic indices against pinned Rust modes on a paired source fixture. Select held-out clients with independent intended behavior and freeze their baseline before adaptation. **Check:** Run the [borrow comparison boundary](docs/language/loan-analysis.md#conditional-borrowing-comparison) on the default HoldFast build with fixed behavior and evidence endpoints. Include conditional returned borrows, lending iteration and higher-ranked or associated-item composition, comparing pinned default and experimental Rust modes and the implemented Ante subset on matched positives and invalid neighbors. Report unsupported cases and budget exhaustion.
  - Freeze a held-out shared-view client with an owner update after the view's last use on one path and a symbolically disjoint update while the view is live on another. Require the returned value, owner writeback, untouched frame and restoration on every exit. Move a use after a conflicting write and substitute an overlapping footprint in separate invalid edits. Replay both failures at the responsible access. Compare direct acceptance against each pinned Rust mode, and record the annotations, proof terms and dynamic checks required by passing rewrites.
  - Use the branch-view trial's access orders, writeback, frame and passing Rust rewrite in the independent trial. [Branch-view replay](docs/language/loan-analysis.md#branch-local-view-use)
  - Hold two exclusive element loans from one owner under scoped evidence that the indices differ. Write through both and check the restored owner contents. Force the second loan to reuse the first index and require rejection at the call. Report direct Rust acceptance and any safe rewrite separately, including its source edits and required runtime checks.
  - Reuse the symbolic-index, nested-row, local shared and exclusive borrow, mixed-loan and owner-coordinate trials. Carry their separation and restoration checks into held-out control-flow cases, including views valid across all prior write histories. [Nested row invalidation](docs/language/loan-analysis.md#nested-row-invalidation) · [Partial evidence](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients)
  - Source-lowered diagnostics keep positive index offsets on the establishing path. A sibling branch, an unproved incoming path or an intervening offset write leaves overlap unresolved. [Guard evidence](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients)
  - The source CFG carries strict index separation from false non-strict comparisons across short-circuit joins. It retains overlap on a path where an unrelated conjunct fails or a required offset fact becomes stale. [Failure-edge evidence](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients)
  - Nested field and index projections keep their originating loan live through the access. The default frontend accepts a new grant after the final projected use, and the diagnostic locates the new grant, original grant and remaining use when they overlap. [Projection and writeback replay](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients)
  - Extend checked source and restoration through conditional returns, lending filter-return loops and higher-ranked clients. Use branch-specific grants to test a joined handle whose write conflicts on one incoming path. Connect reported loan ends and conflicts to checked derivations. [Join controls](docs/language/loan-analysis.md#diagnostic-disposition) · [Lending comparison](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients)
  - Generated branch swaps compare enumerated CFG analysis with guarded loan and restoration witnesses. Fixed field projections and local origin transfer have separate differential trials. The locked build can report observed input roots on checked return paths, and Swift has a pinned lending comparison. Extend these trials to independent clients and measure replay at the represented endpoint. [Research trials](docs/language/loan-analysis.md#borrow-research-trials) · [Comparison evidence](docs/assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients)

<a id="q25ce"></a>

- [ ] **Q25ce · Trial a selected local borrowing-alias extension**
  - **Owner:** `borrow-alias`. **Start:** Measured alias need and borrow-comparison selection. **Check:** Qualify one selected local-alias rule with explicit identity/lifetime, restoration, interference and escape controls under the [borrowing promotion contract](docs/language/core-design.md#borrow-analysis-promotion). No general alias facility follows from this envelope.
  - The abstract movable-handle trial checks a unique release duty and fixed backing while a child loan stays live. A source client still needs checked capture, cleanup and represented lowering. [Resource replay](docs/assurance/completion-log.md#q25ce-trial-a-selected-local-borrowing-alias-extension)

<a id="q25cf"></a>

- [ ] **Q25cf · Trial selected loop-carried borrowing**
  - **Owner:** `loop-borrow`. **Start:** Use the symbolic view and lending clients and the borrow comparison. **Check:** Qualify the default lending checker and one selected loop-carried loan shape with loop/exit invariants, termination, initialization and borrow restoration. Replay held-out valid and invalid neighbors using general flow and concrete laws.
  - Check that a loan ending before the back edge allows the next element to be lent. Retain the old loan past the next overlapping grant in a neighbor and require a located refusal. Check restoration at normal completion and early exit, including the empty range.
  - Symbolic `Span<byte>` lending checks paired `break` and `continue` branches. The bounded source graph replay checks both break exits and both back edges, with a refusal when any restoration is removed. [Mixed-exit evidence](docs/assurance/completion-log.md#q25cf-trial-selected-loop-carried-borrowing)
  - [x] **Q25ez · Qualify scoped symbolic Span lending at the mathematical endpoint**
    - The default build replays guarded break and continue paths with element writeback and restoration. Connected loan certificates check regrant and exit on the bounded source graph projection. [Landing evidence](docs/assurance/completion-log.md#q25ez-qualify-scoped-symbolic-span-lending-at-the-mathematical-endpoint).
  - [ ] **Q25fa · Qualify carried loans and represented lending exits**
    - Select a held-out carried-loan shape. Bind the source loop invariants and exit derivations to concrete resources and represented lowering, including the existing early borrowed-view return. [Current lending replay](docs/language/loan-analysis.md#lending-filtering-loops-with-borrowed-returns).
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

<a id="q25cg"></a>

- [ ] **Q25cg · Trial representation-proof transfer automation**
  - **Owner:** `proof-transfer`. **Start:** Package-trial explicit-relation baseline exposes repeated work. **Check:** Run a bounded [CoqEAL/Trocq comparison](docs/assurance/workflow-contract.md#representation-transfer-comparison), including exact version/licence/assumption closure and maintenance measurement. Preserve the same client laws, preconditions and locked prover; the native baseline remains in the package trial.

#### Next-generation type-system, verification, and kernel-diversity extensions

<a id="q25en"></a>

- [ ] **Q25en · Unify modal and capture-reachability modes**
  - **Owner:** `modal-algebra`. **Start:** Graded core and synchronous loan modes. **Check:** Prove the five-axis modal semilattice, capture escape refusal, and mode-crossing soundness under the [modal unification contract](docs/extensions/modal-staged-polymorphism.md#modal-and-adjoint-unification), with full source lowering remaining open for target integration.
  - `tools/rocq/modal_adjoint.v` (`ModalAdjoint`, 22 zero-axiom theorems under `rocqchk` including `lock_unlock_galois` and `modal_typed_closure_valid`), `tools/toolchain/modal_algebra.py` (`holdfast-parser check-modal`), and [Modal algebra controls](tools/tests/test_holdfast_modal_algebra.py) pass locally; full parser/elaborator surface lowering and the core composition gap ([Q25am](#q25am)–[Q25as](#q25as)) remain open. [Partial evidence](docs/assurance/completion-log.md#q25en-unify-modal-and-capture-reachability-modes).
  - Direct propagation, a reduced decision diagram and saturated order bounds agree on a symbolic staged collection workload. The empty-elimination control preserves a disjunctive residual. Measure total solving and reconstruction on an independently authored client before selecting a mode-inference algorithm. [Solver comparison](docs/assurance/completion-log.md#q25en-unify-modal-and-capture-reachability-modes)

<a id="q25eo"></a>

- [ ] **Q25eo · Qualify compile-time mode and effect-row polymorphism**
  - **Owner:** `staged-polymorphism`. **Start:** Modal lattice and closed effect footprints. **Check:** Prove two-level stage erasure, specialization preservation, and unconstrained mutation refusal under the [staged polymorphism contract](docs/extensions/modal-staged-polymorphism.md#two-level-staged-polymorphism).
  - `tools/rocq/staged_polymorphism.v` (`StagedPolymorphism`, 7 zero-axiom theorems under `rocqchk`), `tools/toolchain/staged_poly.py` (`holdfast-parser specialize-staged`) with specialization memoization and reusable standard-library collection templates (`Span`, `Seq`, `Slots`, `Vec`), and [Staged polymorphism controls](tools/tests/test_holdfast_staged_poly.py) pass locally. Represented runtime lowering remains open. [Partial evidence and timings](docs/assurance/completion-log.md#q25eo-qualify-compile-time-mode-and-effect-row-polymorphism).

<a id="q25ep"></a>

- [ ] **Q25ep · Qualify surface PER quotients, AdapTT casts, and Trocq transfer**
  - **Owner:** `quotient-transfer`. **Start:** Minimal CIC profile and `Q25cg`. **Check:** Prove axiom-free PER quotients, functorial casts, and `R0`–`R4` Trocq parametricity transfer under the [quotient and transfer contract](docs/extensions/quotients-relational-sessions.md#surface-quotients-adaptt-and-trocq-transfer).
  - `tools/rocq/quotient_transfer.v` (`QuotientTransfer`, 9 zero-axiom theorems under `rocqchk`), `tools/toolchain/quotient_transfer.py` (`holdfast-parser check-quotient`), emitted Gallina replay, and [Quotient transfer controls](tools/tests/test_holdfast_quotient_transfer.py) pass locally; surface syntax lowering remains open. [Partial evidence](docs/assurance/completion-log.md#q25ep-qualify-surface-per-quotients-adaptt-casts-and-trocq-transfer).

<a id="q25eq"></a>

- [ ] **Q25eq · Qualify relational and constant-time information-flow contracts**
  - **Owner:** `relational-ifc`. **Start:** Closed effects and TAL constant-time requirements. **Check:** Prove low-equivalence noninterference, constant-time leakage-trace equivalence, and self-composed product-program soundness under the [relational IFC contract](docs/extensions/quotients-relational-sessions.md#relational-and-information-flow-contracts).
  - `tools/rocq/relational_ifc.v` (`RelationalIFC`, 9 zero-axiom theorems bridged to `GradedDomains.SecurityBase` under `rocqchk`), `tools/toolchain/relational_ifc.py` (`holdfast-parser check-ifc`), compiled product replay, and [Relational IFC controls](tools/tests/test_holdfast_relational_ifc.py) pass locally; TAL lowering joins remain open. [Partial evidence](docs/assurance/completion-log.md#q25eq-qualify-relational-and-constant-time-information-flow-contracts).

<a id="q25er"></a>

- [ ] **Q25er · Qualify priority-ordered linear session choreographies**
  - **Owner:** `session-choreography`. **Start:** Linear endpoints and `CopyRingService` state machines. **Check:** Prove involutive duality, binary choreography EPP duality, priority deadlock-freedom, and linear exit preservation under the [session choreography contract](docs/extensions/quotients-relational-sessions.md#dependent-session-types-and-choreographies).
  - `tools/rocq/session_choreography.v` (`SessionChoreography`, 11 zero-axiom theorems under `rocqchk`), `tools/toolchain/session_types.py` (`holdfast-parser check-session`), compiled choreography replay, and [Session choreography controls](tools/tests/test_holdfast_session_types.py) pass locally; runtime compartment codegen remains open. [Partial evidence](docs/assurance/completion-log.md#q25er-qualify-priority-ordered-linear-session-choreographies).

<a id="q25es"></a>

- [ ] **Q25es · Unify linear resource and amortized time credits in Delta**
  - **Owner:** `resource-credits`. **Start:** Graded resource context and cost instrumentation. **Check:** Prove credit conservation, frame preservation, finite-credit termination, and amortized potential accounting under the [resource credits contract](docs/extensions/credits-reactive-layouts.md#unified-linear-resource-credits).
  - `tools/rocq/resource_credits.v` (`ResourceCredits`, 11 zero-axiom theorems including `PotentialJudg` and two-stack amortized queue under `rocqchk`), `tools/toolchain/resource_credits.py` (`holdfast-parser check-credits`), compiled budget replay, and [Resource credit controls](tools/tests/test_holdfast_resource_credits.py) pass locally; WCET machine transport remains open. [Partial evidence](docs/assurance/completion-log.md#q25es-unify-linear-resource-and-amortized-time-credits-in-delta).
  - Affine potential inference replays both queue representations behind one FIFO and amortized work interface. Extend source accounting to other clients with checked resource and cost interpretations. [Locked cost trial](docs/assurance/completion-log.md#q25es-unify-linear-resource-and-amortized-time-credits-in-delta)

<a id="q25et"></a>

- [ ] **Q25et · Qualify cofixpoint-free guarded interaction trees**
  - **Owner:** `guarded-itrees`. **Start:** Minimal CIC ban on coinduction and async service loops. **Check:** Prove step-indexed ITree monad, handler, and productive loop laws strictly without coinduction under the [guarded ITree contract](docs/extensions/credits-reactive-layouts.md#guarded-interaction-trees).
  - `tools/rocq/guarded_itrees.v` (`GuardedITrees`, 11 zero-axiom theorems with zero `CoInductive`/`CoFixpoint` under `rocqchk`), `tools/toolchain/guarded_itrees.py` (`holdfast-parser check-itree`), compiled service replay, and [Guarded ITree controls](tools/tests/test_holdfast_guarded_itrees.py) pass locally; async service extraction remains open. [Partial evidence](docs/assurance/completion-log.md#q25et-qualify-cofixpoint-free-guarded-interaction-trees).

<a id="q25eu"></a>

- [ ] **Q25eu · Qualify declarative bit-level layouts and CHERI lens proofs**
  - **Owner:** `layout-lenses`. **Start:** CHERI 128-bit granule alignment and packet representations. **Check:** Prove bitwise lens roundtrip, overwrite, frame, padding-zeroization, and CHERI granule alignment laws under the [layout lens contract](docs/extensions/credits-reactive-layouts.md#declarative-bit-level-layouts).
  - `tools/rocq/layout_lenses.v` (`LayoutLenses`, 6 zero-axiom theorems under `rocqchk`), `tools/toolchain/layout_algebra.py` (`holdfast-parser check-layout`), emitted lens/disjointness replay, and [Layout lens controls](tools/tests/test_holdfast_layout_algebra.py) pass locally; C lowering synthesis remains open. [Partial evidence](docs/assurance/completion-log.md#q25eu-qualify-declarative-bit-level-layouts-and-cheri-lens-proofs).

<a id="q25ev"></a>

- [x] **Q25ev · Qualify binder-aware slotted e-graph equality saturation**
  - **Owner:** `slotted-egraphs`. **Start:** `VersionedEGraph` and proof-certificate pipeline. **Check:** Prove slotted certificate soundness and run canonical alpha/beta/under-binder saturation with capture-avoidance and rollback controls under the [slotted e-graph contract](docs/extensions/proof-automation-kernel-diversity.md#slotted-e-graphs-for-binders).
  - `tools/rocq/slotted_egraph_soundness.v` (`SlottedEGraphSoundness`, 7 zero-axiom theorems under `rocqchk`), `tools/toolchain/slotted_egraph.py` (`holdfast-parser saturate-slotted`) with O(N) congruence/best-node rebuilding and cached `SlottedExpr._hash` (cutting depth=80 saturation from 45.3ms to 0.89ms, 50.9x), default elaborator guarded binder/beta fallback in `tools/toolchain/elaborate_proofs.py` (`_prove_with_slotted_egraph`), `SlottedCert` Gallina replay, and [Slotted e-graph controls](tools/tests/test_holdfast_slotted_egraph.py) pass locally with zero axioms under Rocq 9.3.0 and `rocqchk`. [Landing evidence](docs/assurance/completion-log.md#q25ev-qualify-binder-aware-slotted-e-graph-equality-saturation).

<a id="q25ew"></a>

- [ ] **Q25ew · Qualify independent minimal-CIC second proof checker**
  - **Owner:** `kernel-diversity`. **Start:** Enforced minimal-CIC profile restrictions. **Check:** Run an independent non-OCaml kernel verifying predicative universes, strict positivity, structural fixpoint guards, conversion, and dual-kernel agreement with Rocq under the [independent checker contract](docs/extensions/proof-automation-kernel-diversity.md#independent-minimal-cic-second-checker).
  - The independent checker and Rocq replay the same closed, scoped minimal-CIC package bytes. Missing, extra, cyclic and unscoped dependencies are refused. Ordinary generated package bundles require a compatible minimal-CIC producer. [Partial evidence](docs/assurance/completion-log.md#q25ew-qualify-independent-minimal-cic-second-proof-checker).

### Certificate-producing SMT

<a id="q25fe"></a>

- [ ] **Q25fe · Trial certificate-producing SMT on release obligations**
  - **Owner** `smt-trial`
  - **Start** Freeze the available packet and independent package source obligations, existing local proof search and [trial settings](docs/assurance/workflow-contract.md#smt-solver-trial). Scope a typed encoding and checked correspondence for the selected refinement fragment.
  - **Check** Trial pinned upstream cvc5 Alethe and CPC output against the local baseline, with Z3 as a comparison. Qualify the exact reconstruction path in locked Rocq and replay with search disabled. For representative fixed-width residuals, compare certified bit-blasting and checked SAT certificates. Record qualified coverage, costs, failed controls and the supported fragment. Decide whether the results justify host packaging under the frozen thresholds. [SMT architecture](docs/assurance/verification-strategy.md#certificate-producing-smt)

<a id="q25ff"></a>

- [ ] **Q25ff · Qualify optional host SMT distribution**
  - **Owner** `smt-distribution`
  - **Start** Require a favorable [SMT trial](#q25fe) and review the selected upstream revision and distribution closure under the [licensing](COPYRIGHT.md) and [dependency](tools/README.md#dependency-and-version-policy) rules.
  - **Check** Package the qualified upstream executable and adapter as an opt-in host tool. Pin and record the solver, format, reconstruction, checker and supported theory rules. Qualify fresh installs and upgrades on supported hosts, bound discovery and replay, and reproduce acceptance from retained evidence with search disabled. Record the exact use and redistribution terms in [THIRD-PARTY.md](THIRD-PARTY.md).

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
retirement to bootstrap. Claim toolchain authorship once the native compiler and its
bootstrap qualify. Adopt a replacement machine model in one generation across its
consumers, including both sides of hardware refinement.
[Parser qualification](docs/tooling/parser.md) · [Frontend](#q25at) · [Bootstrap](#q25dk) ·
[Migration gate](docs/extensions/unified-source-contract.md#migration-and-retirement)

#### Tooling and metaprogramming

Start with the existing compiler facts and a named consumer. Indexing takes resolved
package identities, BSP takes the locked build graph, and native DAP takes exact-image
debug information and a qualified simulator. For code generation, the reviewed descriptor protocol lets
hygienic construction start before the codec is finished. Its checked constructors then
unblock the codec. [Protocol contracts](docs/tooling/tooling-protocols.md) ·
[Descriptor protocol](#q25cx) · [Construction](#q25cy)

<a id="q25ch"></a>

- [ ] **Q25ch · Publish qualified compiler inspection services**
  - **Owner:** `holdfast-compiler-services`. **Start:** Qualified frontend/diagnostic producers; backend for lowering views. **Check:** Meet the [inspection contract](docs/tooling/tooling-protocols.md#compiler-inspection-api) with versioned schemas, bounded snapshots/queries, origins, source reconstruction and stale-handle/input refusal in an independent consumer. Shared identities and producer semantics are charged once here and at their existing producers.
  - The pure producer supplies schema-7 source, token, trivia and syntax-tree snapshots bound to the interpreter identity. It records lexical scopes, memberships and structured identifier and expression types for bounded queries. [Partial evidence](docs/assurance/completion-log.md#q25ch-publish-qualified-compiler-inspection-services) retains wider views and their producer prerequisites.
  - The standalone reader consumes the existing pure producer. Wider views require their own qualified producers.
  - [x] **Q25ds · Qualify independent offline compiler inspection queries**
    - A serialized-snapshot reader independently checks schema, exact source/bindings, syntax/scope/declaration/reference inventories and bounded queries without invoking a parser worker. [Landing evidence](docs/assurance/completion-log.md#q25ds-qualify-independent-offline-compiler-inspection-queries).
  - [ ] **Q25dt · Complete the remaining compiler inspection qualification**
    - Retain qualified wider-language/import/generated/proof/lowering producers and all Q25ch acceptance duties beyond the independently consumed pure snapshots.
    - `holdfast-parser inspect-math` exports bounded mathematical snapshots with locked multi-module resolution and `open-goals` obligation views. Its offline reader finds a generated proof's source operation and declaration from the exact standalone or locked-module Gallina output. Lowering views remain open. [Partial evidence](docs/assurance/completion-log.md#q25dt-complete-the-remaining-compiler-inspection-qualification).

<a id="q25ci"></a>

- [ ] **Q25ci · Extend semantic editor services beyond the pure prototype**
  - **Owner:** `holdfast-lsp`. **Start:** Compiler services and qualified wider-language facts. **Check:** Meet the [LSP contract](docs/tooling/tooling-protocols.md#language-server-protocol) for selected workspace navigation, completion/signatures, rename, checked actions, token deltas and read-only proof inspection in two clients. Reuse Q25n/o/u and refuse stale or capturing edits.
  - Compiler-backed callable/value/literal discovery, signatures, token deltas and bounded single-expression recovery invalidate stale producer generations. Pinned Neovim and Vim qualify discovery, recovery and deltas. Neovim and Emacs/Eglot both apply checked local renames and reject stale versions. [Editor evidence](docs/assurance/completion-log.md#q25ci-extend-semantic-editor-services-beyond-the-pure-prototype).
  - [x] **Q25do · Qualify compiler-backed completion at checked literals**
    - The pure resolver supplies type- and scope-compatible whole-literal edits, narrows nested static arguments and shares bounded source-bound completion inventories; independent controls and an unsaved Unicode/CRLF stdio session pass. [Landing evidence](docs/assurance/completion-log.md#q25do-qualify-compiler-backed-completion-at-checked-literals).
  - [ ] **Q25dp · Complete the remaining semantic editor qualification**
    - Retain Q25ci's wider-producer, workspace, proof/action, incomplete-source and client acceptance duties. Reuse the qualified pure discovery, deltas and two-client local rename.
    - [x] **Q25du · Qualify completion at incomplete pure expression sites**
      - At a single empty or unfinished scalar expression, bounded compiler repairs recover current typed/static choices while preserving original diagnostics and source; ambiguous or unrelated failures refuse. [Landing evidence](docs/assurance/completion-log.md#q25du-qualify-completion-at-incomplete-pure-expression-sites).
    - [ ] **Q25dv · Complete the wider semantic editor and client qualification**
      - Two independent editors qualify versioned local rename and the checked Boolean comparison edit against an unsaved overlay. Wider producers, workspace and proof services, general incomplete-source support and wider actions remain open. [Semantic-edit evidence](docs/assurance/completion-log.md#q25dv-complete-the-wider-semantic-editor-and-client-qualification).

<a id="q25cj"></a>

- [x] **Q25cj · Distribute Tree-sitter and TextMate syntax assets**
  - **Owner:** `holdfast-highlight`. **Start:** Canonical Menhir grammar/corpus and named editor consumers. **Check:** Meet the [highlighting contract](docs/tooling/tooling-protocols.md#syntax-grammars-and-highlighting) with both asset formats, fresh/incremental agreement and malformed/Unicode cases; assets grant no semantic acceptance.
  - Generated Menhir-derived assets, pinned independent consumers, the complete canonical corpus with frozen recovery dispositions and eight fresh/incremental edit comparisons pass the [syntax-assets qualification](docs/tooling/highlighting.md#executable-qualification). [Landing evidence](docs/assurance/completion-log.md#q25cj-distribute-tree-sitter-and-textmate-syntax-assets) records the syntax-only boundary.

<a id="q25ck"></a>

- [x] **Q25ck · Extend canonical formatting, lints and checked previews**
  - **Owner:** `holdfast-authoring`. **Start:** Qualified wider syntax and semantic fact producers. **Check:** Meet the [authoring contract](docs/tooling/authoring-tools.md) with token/comment/documentation preservation, reparse equivalence, idempotence and source-bound explicit previews. Reuse Q25t/z/ah; default commands preserve source bytes.
  - The pure and standalone mathematical authoring commands check canonical bytes, lints and explicit previews against their respective compilers. [Landing evidence](docs/assurance/completion-log.md#q25ck-extend-canonical-formatting-lints-and-checked-previews).
  - [x] **Q25dy · Qualify checked Boolean comparison lint previews**
    - Explicit single-comparison previews recheck source and candidate, preserve operand evaluation and outside bytes, bind exact source/producer identities and refuse comments, malformed or stale edits. [Landing evidence](docs/assurance/completion-log.md#q25dy-qualify-checked-boolean-comparison-lint-previews).
  - [x] **Q25dz · Complete the remaining authoring qualification**
    - The mathematical CLI formats the checked replay corpus and preserves token spellings, comment attachment and syntax. Naming, documentation and expression lints use the current source, including the checked bitwise grouping preview. [Landing evidence](docs/assurance/completion-log.md#q25dz-complete-the-remaining-authoring-qualification).

<a id="q25cl"></a>

- [x] **Q25cl · Export qualified batch diagnostics as SARIF**
  - **Owner:** `holdfast-sarif`. **Start:** Diagnostic producers and compiler-service snapshots. **Check:** Meet the [diagnostic export contract](docs/tooling/tooling-protocols.md#diagnostic-and-semantic-index-exports) with a pinned schema and independent importer for Unicode/cross-file locations, fixes and incomplete status; partial analysis cannot appear clean.
  - The [qualified pure batch projection](docs/tooling/tooling-protocols.md#qualified-pure-batch-sarif) consumes the existing diagnostic/format producers, passes an exact-pinned schema and independent reader, and refuses stale, malformed or incomplete handoffs. [Landing evidence](docs/assurance/completion-log.md#q25cl-export-qualified-batch-diagnostics-as-sarif) preserves wider-producer and admission boundaries.

<a id="q25cm"></a>

- [x] **Q25cm · Export a qualified offline SCIP index**
  - **Owner:** `holdfast-scip`. **Start:** Resolved identities, package closure and compiler services. **Check:** Meet the semantic-index export contract with independent offline definition/reference/implementation queries across imports, shadowing, generation and rename; refuse stale bindings and incomplete absence claims.
  - A pinned reader recovers cross-package definitions, implementations, specializations and generated Gallina origins before and after a dependency rename. [Landing evidence](docs/assurance/completion-log.md#q25cm-export-a-qualified-offline-scip-index).

<a id="q25cn"></a>

- [x] **Q25cn · Expose the actual build graph through BSP**
  - **Owner:** `holdfast-build`. **Start:** The packages cell's real locked batch graph and a named client. **Check:** Meet the [build contract](docs/tooling/tooling-protocols.md#build-integration) for targets, dependencies, options and actual bridge commands; cancellation, stale graphs and failed builds preserve batch verdicts. This funds projection, not graph construction.
  - The Neovim BSP client consumes the locked mathematical build graph and its generated Gallina. Clang independently reads the packet bridge's compilation database. [Landing evidence](docs/assurance/completion-log.md#q25cn-expose-the-actual-build-graph-through-bsp).

<a id="q25co"></a>

- [x] **Q25co · Export optimization decisions and explanations**
  - **Owner:** `holdfast-remarks`. **Start:** An actual qualified optimization producer. **Check:** Meet the [remarks contract](docs/tooling/tooling-protocols.md#compiler-decisions-and-performance-traces) in an independent reader for applied/missed/refused cases and source origins; this funds export, not transformations or a speedup claim.
  - Stock LLVM reads the pure compiler's applied, deferred and refused static-call specializations and their authored and generated origins. [Landing evidence](docs/assurance/completion-log.md#q25co-export-optimization-decisions-and-explanations).

<a id="q25cp"></a>

- [x] **Q25cp · Expose bounded compiler performance traces**
  - **Owner:** `holdfast-traces`. **Start:** Named compiler phases and an independent trace consumer. **Check:** Meet the trace contract for clocks, nesting/workers, overhead and bounded recording; dropped events, truncation and cancellation remain explicit. Compiler timing supplies no emitted-program WCET proof.
  - The pure compiler and packet qualification export bounded, input-bound timings. The pinned Perfetto reader recovers phase order, nesting, worker tracks and counters. [Landing evidence](docs/assurance/completion-log.md#q25cp-expose-bounded-compiler-performance-traces).
  - [x] **Q25dq · Qualify parser trace attribution and retained viewer receipts**
    - Record the actual checked-parse/decode work and independently expected nested reader observations; strictly recheck exact reader/harness identities, controls and retained observations. Actual Windows and Linux Perfetto consumers pass. [Landing evidence](docs/assurance/completion-log.md#q25dq-qualify-parser-trace-attribution-and-retained-viewer-receipts).
  - [x] **Q25dr · Complete the remaining compiler trace qualification**
    - The offline browser renders the pure timeline. The two compiler routes bind their user-space inputs, and the pure benchmarks enforce a declared overhead budget. [Landing evidence](docs/assurance/completion-log.md#q25dr-complete-the-remaining-compiler-trace-qualification).
    - [x] **Q25dw · Qualify offline browser rendering of compiler traces**
      - A source-bound offline timeline displays phases, declarations and counters; an explicitly pinned real Chromium browser checks independent geometry, source details, focus and filtering. [Landing evidence](docs/assurance/completion-log.md#q25dw-qualify-offline-browser-rendering-of-compiler-traces).
    - [x] **Q25dx · Complete runtime and broader compiler trace qualification**
      - Trace the live checked parser and the packet compiler through proof replay and C lowering. Verify phase, clock, runtime, worker and benchmark bindings. [Landing evidence](docs/assurance/completion-log.md#q25dx-complete-runtime-and-broader-compiler-trace-qualification).

<a id="q25cq"></a>

- [ ] **Q25cq · Emit and qualify exact-image native debug information**
  - **Owner:** `holdfast-dwarf`. **Start:** Executable backend, fixed purecap ABI and compiler-owned maps. **Check:** Meet the [DWARF contract](docs/tooling/tooling-protocols.md#dwarf-native-debug-information) for scopes/types/locations/inlining/unwind and capability metadata in independent readers, including optimized-away values, malformed sections and stale-image refusal.
  - `tools/toolchain/dwarf_debug.py` (`holdfast-parser emit-dwarf` / `verify-dwarf`) emits ELF64 RISC-V DWARF v4 sidecars (`0x8048` user language code, `SHF_ALLOC == 0`, `.note.gnu.build-id` SHA-256 binding, CIE/FDE unwind, locationless erased ghost terms) verified by `/usr/bin/readelf` and [DWARF/DAP controls](tools/tests/test_holdfast_dwarf_dap.py) across the packet assembly controls; general C/Clight backend DWARF emission remains open. [Partial evidence](docs/assurance/completion-log.md#q25cq-emit-and-qualify-exact-image-native-debug-information).

<a id="q25cr"></a>

- [x] **Q25cr · Qualify a simulator execution and inspection backend**
  - **Owner:** `debug-runtime`. **Start:** An executable simulator route, exact images and debug maps. **Check:** Implement known stops/stepping, stack/register/capability inspection, reconnect and bounded read-only evaluation against independent expected states; no code patching or hardware trigger is needed. This is the producer missing from the former adapter-only plan.
  - Sail stops at assembler-mapped instructions in four packet control images. The passing run and three trap paths qualify stack frames, observed register and capability fields and handle expiry. [Landing evidence](docs/assurance/completion-log.md#q25cr-qualify-a-simulator-execution-and-inspection-backend).

<a id="q25cs"></a>

- [x] **Q25cs · Qualify a source debugger through DAP**
  - **Owner:** `holdfast-dap`. **Start:** debug-runtime and holdfast-dwarf. **Check:** Meet the [DAP contract](docs/tooling/tooling-protocols.md#debug-adapter-protocol) for lifecycle, source stepping, scopes/values and stale/unauthorized requests in two clients; reuse the execution producer.
  - Pinned Neovim nvim-dap and Emacs Dape independently exercise the packet-control Sail backend and exact-image DWARF sidecar. The clients check startup, source stepping, scopes and values, stale handles, refused writes and termination. [Landing evidence](docs/assurance/completion-log.md#q25cs-qualify-a-source-debugger-through-dap).

<a id="q25ct"></a>

- [ ] **Q25ct · Qualify conditional RSP and GDB-MI integration**
  - **Owner:** `holdfast-debug-backend`. **Start:** A separately selected debugger engine and its required packet/command subset. **Check:** Meet the [debugger backend contract](docs/tooling/tooling-protocols.md#debugger-backend-protocols) for registers/capabilities, malformed packets, reconnect and stale state in an independent engine. Direct DAP backends need not select this option.

<a id="q25cu"></a>

- [x] **Q25cu · Qualify a bounded web-output producer**
  - **Owner:** `web-output`. **Start:** A selected pure release subset and independently reviewed JavaScript/WebAssembly semantics. **Check:** Implement and check one bounded output route with exact-source correspondence, independent execution/refusals and fixed runtime/resource limits before offering source maps. The existing Gallina playground is reused as UI, not counted as this compiler backend.
  - The [Boolean exporter](docs/tooling/pure-prototype.md#boolean-web-output) checks every input tuple against the selected function's Gallina interpretation before publishing an ES module. [Landing evidence](docs/assurance/completion-log.md#q25cu-qualify-a-bounded-web-output-producer).

<a id="q25cv"></a>

- [x] **Q25cv · Export qualified generated-output source maps**
  - **Owner:** `holdfast-source-maps`. **Start:** web-output or an independently qualified compatible producer and a named consumer. **Check:** Meet the [source-map contract](docs/tooling/tooling-protocols.md#generated-source-maps) for composed/Unicode/unmapped sites and exact map/output/source identities; mismatches fail before handoff. This funds maps, not output generation.
  - The pinned Node.js reader locates mathematical Gallina declarations and generated arithmetic proofs in their authored HoldFast source. [Landing evidence](docs/assurance/completion-log.md#q25cv-export-qualified-generated-output-source-maps).

<a id="q25cw"></a>

- [x] **Q25cw · Qualify target-aware aggregate and text static evaluation**
  - **Owner:** `meta-evaluation`. **Start:** Selected static interpretation subject, target types and sealed dependency closure. **Check:** Construct the incremental phase/evaluation preservation laws and meet the [phase/evaluation contract](docs/extensions/metaprogramming.md#evaluation-and-phase-boundaries) for aggregate/table freezing, deterministic inputs and budgets; refuse runtime layout fallback and host-width substitution. Reuse Q25q's scalar constant functions and the fixed core laws without expanding their budget.
  - The mathematical compiler freezes bounded vectors and UTF-8 text using its declared integer widths. Rocq replays the initializer equations and a dependent consumer, and a locked importing package checks freshness. [Landing evidence](docs/assurance/completion-log.md#q25cw-qualify-target-aware-aggregate-and-text-static-evaluation).

<a id="q25cx"></a>

- [ ] **Q25cx · Qualify opt-in descriptions and one codec derivation**
  - **Owner:** `meta-descriptors`. **Start:** meta-evaluation interfaces, nominal declarations and an independently fixed wire-format intent. **Check:** First freeze the description protocol and prove its incremental privacy/coherence/interpretation laws under the [description contract](docs/extensions/metaprogramming.md#typed-introspection-and-derivation). That milestone unblocks meta-construction before this cell closes. Final codec acceptance consumes its checked construction interface, length checks and independently expected bytes; two mutually agreeing incorrect codecs fail.
  - `tools/rocq/meta_hygiene.v`, `tools/toolchain/meta_descriptors.py`, and `tools/toolchain/meta_construction.py` (`holdfast-parser derive-codec`) prove zero-axiom privacy/coherence/codec laws in Rocq 9.3.0 (`rocqchk`), derive and elaborate an indexed tagged-union codec with zero solver axioms, and verify wire bytes against an independent oracle ([Metaprogramming controls](tools/tests/test_holdfast_metaprogramming.py)); target lowering remains open. [Partial evidence](docs/assurance/completion-log.md#q25cx-qualify-opt-in-descriptions-and-one-codec-derivation).

<a id="q25cy"></a>

- [ ] **Q25cy · Qualify hygienic typed construction and generated evidence**
  - **Owner:** `meta-construction`. **Start:** Compiler services and the independently reviewed descriptor-protocol/law milestone from meta-descriptors, without waiting for its final codec. **Check:** Prove the incremental hygienic-substitution/construction preservation laws and meet the [construction contract](docs/extensions/metaprogramming.md#hygienic-construction-and-composition) for dependent binders, freshness, capture/effects/resources and exact source/output evidence. Publish its checked interface for codec acceptance; reject binder escape and duplicated authority without adding a proof-admission path or widening core-soundness's budget.
  - `tools/rocq/meta_hygiene.v` proves capture-avoiding renaming/substitution, single-eval CBV cursor binding, and zero-authority descriptor copying (`rocqchk`); `tools/toolchain/meta_construction.py` (`HygieneScope`, `bind_cbv_argument`, `DerivationReceipt`) enforces binder-escape, cross-stage, linear-duplication, and budget refusals ([Metaprogramming controls](tools/tests/test_holdfast_metaprogramming.py)). [Partial evidence](docs/assurance/completion-log.md#q25cy-qualify-hygienic-typed-construction-and-generated-evidence).

<a id="q25cz"></a>

- [ ] **Q25cz · Qualify selected cross-feature metaprogramming clients**
  - **Owner:** `meta-composition`. **Start:** Selected meta and graded/resource/control laws plus the actual backend endpoint. **Check:** Run the [meta qualification](docs/extensions/metaprogramming.md#qualification) on independently specified clients, well-formed negatives, stale dependency edits and runtime/code-growth controls. This funds client composition, not the other extensions' underlying proofs.

<a id="q25da"></a>

- [x] **Q25da · Rehearse one coordinated optional-portfolio refresh**
  - **Owner:** `tool-maintenance`. **Start:** The adopted tool/meta/native/model/hardware subset and pinned dependency/consumer closure. **Check:** Perform one finite coordinated schema/client/dependency or model-interface refresh, compatibility and security triage, regression/proof/consumer requalification and rollback across adopted options. Reuse release infrastructure and record actual recurring costs; stop and reprice an exhausted cycle, and budget each later cycle separately.
  - The inspection reader, checked Boolean edit preview and Eglot action completed a forward migration, rollback and restoration against the same source and proof fixture. [Landing evidence](docs/assurance/completion-log.md#q25da-rehearse-one-coordinated-optional-portfolio-refresh).

#### Whole-system delivery

<a id="q25db"></a>

- [ ] **Q25db · Qualify complete proof authorship for the frozen proof inventory**
  - **Owner:** `holdfast-proofs`. **Start:** Checked frontend and independently reviewed proof subjects. **Check:** Meet the [proof-authorship boundary](docs/extensions/unified-source-contract.md#software-and-proof-boundary) for the frozen package inventory, including universes, inductive/coinductive reasoning and logical relations; reconstruct/audit kernel terms with no mandatory handwritten fallback. The underlying machine/security theorems retain their shared owners.
  - When an inventory theorem exceeds the [mathematical fragment](docs/tooling/elaboration-prototype.md), retain the first missing rule and an importing client that needs it. Qualify the rule by replaying the original statement and its client and auditing both for added assumptions. Reject a case that violates the new rule, such as an inconsistent universe constraint for a polymorphic theorem or an invalid decrease for well-founded recursion.

<a id="q25dc"></a>

- [ ] **Q25dc · Migrate the frozen operational software inventory**
  - **Owner:** `holdfast-software`. **Start:** Accepted release, its retained target route and supplied component contracts. **Check:** Meet the software-authoring boundary beyond the two release clients: every frozen first-party component, exit, resource/security contract and exact final-byte join uses the same HoldFast-authored implementation, without a separate optimized rewrite. Existing OS functionality/algorithm construction is not repriced as migration.

<a id="q25dd"></a>

- [ ] **Q25dd · Define and admit the native compiler interpretations**
  - **Owner:** `native-ir`. **Start:** Accepted source interpretation, target contract and reviewed replacement duties. **Check:** Define the selected native IRs, source/IR meanings, pass interfaces and admission subjects under the [native compiler contract](docs/extensions/unified-source-contract.md#native-verified-compiler-and-self-hosting); independently review the complete pipeline scope before implementation.

<a id="q25de"></a>

- [ ] **Q25de · Author the selected native parser and compiler in HoldFast**
  - **Owner:** `native-implementation`. **Start:** native-ir and sufficient supported HoldFast implementation/proof facilities. **Check:** Implement the declared compiler/parser closure in HoldFast, preserving grammar/source identities and explicit unsupported diagnostics. Reuse the qualified frontend specification and corpus; seed/development dependency retirement waits for bootstrap.

<a id="q25df"></a>

- [ ] **Q25df · Prove native representation and erasure preservation**
  - **Owner:** `native-representation`. **Start:** native-ir, native-implementation and concrete target resource laws. **Check:** Prove each selected source/IR representation and erasure pass, including ownership, dependent/static information and authority; compose checked pass theorems over actual emitted terms.

<a id="q25dg"></a>

- [ ] **Q25dg · Qualify the selected native optimization families**
  - **Owner:** `native-optimization`. **Start:** native-ir, native-representation and frozen held-out workloads, retained-route baselines, thresholds and hard envelopes. **Check:** Meet the [optimization evidence contract](docs/extensions/unified-source-contract.md#optimization-stages-and-evidence) for selected specialization, inlining, redundant-check elimination and scoped loop/layout/vector families where the target supports them; freeze the chosen list before dispatch. Qualify independent behavior, relational/resource preservation and measured applied/missed cases. No LLVM parity or blanket performance saving is assumed.

<a id="q25dh"></a>

- [ ] **Q25dh · Prove native selection, allocation and final image construction**
  - **Owner:** `native-target`. **Start:** Admitted IRs, exact purecap ABI, canonical machine semantics and qualified passes. **Check:** Construct/prove selection, register/stack allocation, calling convention, assembly, relocations, linkage and image formation to exact target bytes; preserve calls, failures, resources and tag-bearing authority. Interim compiler evidence remains required until replacement acceptance.

<a id="q25di"></a>

- [ ] **Q25di · Compose native security, resource and artifact preservation**
  - **Owner:** `native-preservation`. **Start:** native-representation/optimization/target and the shared semantic/security/admission interfaces. **Check:** Transport the shared contextual-security, leakage and hard-resource theorems through this replacement pipeline and compose its final-byte/source correspondence. This funds native transport only, not a second construction of the shared machine logic or security property.

<a id="q25dj"></a>

- [ ] **Q25dj · Qualify the native compiler closure on held-out consumers**
  - **Owner:** `native-qualification`. **Start:** Complete native pipeline and separately frozen systems/compute consumers. **Check:** Run independent positive/negative/change trials at the required source/artifact endpoint, measure target envelopes, and audit commercial redistribution/rebuild rights for the exact helper/runtime dependency closure; missing rights/evidence blocks adoption.

<a id="q25dk"></a>

- [ ] **Q25dk · Qualify verified self-hosting and resident rebuilding**
  - **Owner:** `holdfast-bootstrap`. **Start:** Qualified native compiler definition and sufficient HoldFast proof authorship. **Check:** Under the [bootstrap contract](docs/extensions/unified-source-contract.md#bootstrap-and-qualification), connect the proved definition, reviewed seed and successive exact binaries. Qualify self-compilation of the declared closure, reproducibility, runtime/helper/licence closure and resident rebuilding with Menhir unavailable after the seed stage. Reproducibility alone is not the compiler theorem.
  - If resident rebuilding needs new proof automation, compare a bounded HoldFast certificate checker or arithmetic procedure against retained-evidence replay before selecting a helper.

<a id="q25dl"></a>

- [ ] **Q25dl · Qualify the frozen HoldFast machine-model replacement**
  - **Owner:** `holdfast-machine`. **Start:** Admitted interpretation and the pinned canonical Sail/profile contract. **Check:** Meet the [machine-model contract](docs/extensions/unified-source-contract.md#machine-model) for every frozen operation/configuration with behavior/progress and relational leakage/cost agreement, independent executable cases and malformed/stale refusals. Original machine-logic construction remains in the shared prerequisite cells.

<a id="q25dm"></a>

- [ ] **Q25dm · Qualify hardware interpretation and migrate the frozen blocks**
  - **Owner:** `holdfast-hardware`. **Start:** Reviewed cycle/register meaning, block contracts and canonical machine interface. **Check:** Meet the [hardware contract](docs/extensions/unified-source-contract.md#hardware) for every frozen authored block with checked generation to exact synthesis inputs, cycle/commit/progress/refinement evidence and its existing artifact tier. Reuse supplied original block theorems; physical fabrication/lab work is outside language migration.

<a id="q25dn"></a>

- [ ] **Q25dn · Adopt the shared model and retire legacy authoring dependencies**
  - **Owner:** `holdfast-retirement`. **Start:** Accepted machine agreement and complete affected-consumer inventory. **Check:** Meet the [migration gate](docs/extensions/unified-source-contract.md#migration-and-retirement) by rebinding every frozen compiler, logic, TAL, constant-time, timing and hardware consumer in one admitted generation, with explicit amendments and historical evidence retention. No private model or missing consumer is permitted.

<a id="q-assessment-actions"></a>

### Completed foundations and prototypes

- [x] **Q25 · Design the full graded dependent language and its control and mutation rules**
  [Evidence](docs/assurance/completion-log.md#q25-design-the-full-graded-dependent-language-and-its-control-and-mutation-rules)
  - [x] **Q25a · Specify the graded dependent foundation** [Evidence](docs/assurance/completion-log.md#q25a-specify-the-graded-dependent-foundation)
  - [x] **Q25b · Specify handlers and structured async lifecycles** [Evidence](docs/assurance/completion-log.md#q25b-specify-handlers-and-structured-async-lifecycles)
  - [x] **Q25c · Specify interior mutability and interference guardrails** [Evidence](docs/assurance/completion-log.md#q25c-specify-interior-mutability-and-interference-guardrails)
- [x] **Q25d · Review the combined calculus and price its implementation** [Evidence](docs/assurance/completion-log.md#q25d-review-the-combined-calculus-and-price-its-implementation)
- [x] **Q25e · Build a pure HoldFast-to-Gallina prototype** [Evidence](docs/assurance/completion-log.md#q25e-build-a-pure-holdfast-to-gallina-prototype)
- [x] **Q25f · Align the executable HoldFast subset with its proposed surface** [Evidence](docs/assurance/completion-log.md#q25f-align-the-executable-holdfast-subset-with-its-proposed-surface)
- [x] **Q25g · Build the Menhir development parser for pure HoldFast** [Evidence](docs/assurance/completion-log.md#q25g-build-the-menhir-development-parser-for-pure-holdfast)
- [x] **Q25h · Qualify checked HoldFast parsing and retire the Python parser** [Evidence](docs/assurance/completion-log.md#q25h-qualify-checked-holdfast-parsing-and-retire-the-python-parser)
- [x] **Q25i · Extend the Menhir grammar across the HoldFast authoring surface** [Evidence](docs/assurance/completion-log.md#q25i-extend-the-menhir-grammar-across-the-holdfast-authoring-surface)
- [x] **Q25j · Prototype path-sensitive loan-end inference over explicit flow facts** [Evidence](docs/assurance/completion-log.md#q25j-prototype-path-sensitive-loan-end-inference-over-explicit-flow-facts)
- [x] **Q25k · Elaborate generic dependent mathematics and first-class proofs** [Evidence](docs/assurance/completion-log.md#q25k-elaborate-generic-dependent-mathematics-and-first-class-proofs)
- [x] **Q25l · Clarify HoldFast borrowing, evidence and resource interfaces** [Evidence](docs/assurance/completion-log.md#q25l-clarify-holdfast-borrowing-evidence-and-resource-interfaces)
- [x] **Q25m · Specify staged HoldFast metaprogramming and compiler services** [Evidence](docs/assurance/completion-log.md#q25m-specify-staged-holdfast-metaprogramming-and-compiler-services)
- [x] **Q25n · Prototype and qualify HoldFast LSP lifecycle and pure diagnostics** [Evidence](docs/assurance/completion-log.md#q25n-prototype-and-qualify-holdfast-lsp-lifecycle-and-pure-diagnostics)
- [x] **Q25o · Add and qualify pure HoldFast LSP navigation** [Evidence](docs/assurance/completion-log.md#q25o-add-and-qualify-pure-holdfast-lsp-navigation)
- [x] **Q25p · Improve HoldFast authoring syntax and editor hints** [Evidence](docs/assurance/completion-log.md#q25p-improve-holdfast-authoring-syntax-and-editor-hints)
- [x] **Q25q · Implement compositional HoldFast constant functions and parameters** [Evidence](docs/assurance/completion-log.md#q25q-implement-compositional-holdfast-constant-functions-and-parameters)
- [x] **Q25r · Add HoldFast numeric digit separators** [Evidence](docs/assurance/completion-log.md#q25r-add-holdfast-numeric-digit-separators)
- [x] **Q25s · Attach HoldFast documentation comments to compiler facts** [Evidence](docs/assurance/completion-log.md#q25s-attach-holdfast-documentation-comments-to-compiler-facts)
- [x] **Q25t · Integrate default HoldFast formatting and lints** [Evidence](docs/assurance/completion-log.md#q25t-integrate-default-holdfast-formatting-and-lints)
- [x] **Q25u · Add pure HoldFast editor formatting and semantic tokens** [Evidence](docs/assurance/completion-log.md#q25u-add-pure-holdfast-editor-formatting-and-semantic-tokens)
- [x] **Q25v · Settle the bounded HoldFast release and practical language contracts** [Evidence](docs/assurance/completion-log.md#q25v-settle-the-bounded-holdfast-release-and-practical-language-contracts)
- [x] **Q25w · Investigate the concrete HoldFast buffer foundation within a fixed budget** [Evidence](docs/assurance/completion-log.md#q25w-investigate-the-concrete-holdfast-buffer-foundation-within-a-fixed-budget)
- [x] **Q25x · Qualify generated tests for existing HoldFast development tools** [Evidence](docs/assurance/completion-log.md#q25x-qualify-generated-tests-for-existing-holdfast-development-tools)
- [x] **Q25y · Qualify Menhir-generated syntax campaigns** [Evidence](docs/assurance/completion-log.md#q25y-qualify-menhir-generated-syntax-campaigns)
- [x] **Q25z · Qualify the familiar HoldFast authoring surface** [Evidence](docs/assurance/completion-log.md#q25z-qualify-the-familiar-holdfast-authoring-surface)
- [x] **Q25aa · Build a local HoldFast browser playground** [Evidence](docs/assurance/completion-log.md#q25aa-build-a-local-holdfast-browser-playground)
- [x] **Q25ab · Extend the HoldFast playground authoring and inspection controls** [Evidence](docs/assurance/completion-log.md#q25ab-extend-the-holdfast-playground-authoring-and-inspection-controls)
- [x] **Q25ac · Extend pure HoldFast expressions and playground examples** [Evidence](docs/assurance/completion-log.md#q25ac-extend-pure-holdfast-expressions-and-playground-examples)
- [x] **Q25ad · Add natural division and remainder to HoldFast and its playground** [Evidence](docs/assurance/completion-log.md#q25ad-add-natural-division-and-remainder-to-holdfast-and-its-playground)
- [x] **Q25ae · Bring dependent HoldFast mathematics into the playground** [Evidence](docs/assurance/completion-log.md#q25ae-bring-dependent-holdfast-mathematics-into-the-playground)
- [x] **Q25af · Make HoldFast elaboration evidence kernel-honest** [Evidence](docs/assurance/completion-log.md#q25af-make-holdfast-elaboration-evidence-kernel-honest)
- [x] **Q25ag · Conform the HoldFast first slice to the synchronous design** [Evidence](docs/assurance/completion-log.md#q25ag-conform-the-holdfast-first-slice-to-the-synchronous-design)
- [x] **Q25ah · Resolve HoldFast surface collisions and redundant spellings** [Evidence](docs/assurance/completion-log.md#q25ah-resolve-holdfast-surface-collisions-and-redundant-spellings)
- [x] **Q25ai · Publish the HoldFast language reference and separate extension research** [Evidence](docs/assurance/completion-log.md#q25ai-publish-the-holdfast-language-reference-and-separate-extension-research)
- [x] **Q25aj · Unify HoldFast playground assets, single-source grammar sync, and single-pass worker execution** [Evidence](docs/assurance/completion-log.md#q25aj-unify-holdfast-playground-assets-single-source-grammar-sync-and-single-pass-worker-execution)
- [x] **Q25ak · Close remaining elaboration solver axioms and promote source-bound borrow and mutation-invalidation checking** [Evidence](docs/assurance/completion-log.md#q25ak-close-remaining-elaboration-solver-axioms-and-promote-source-bound-borrow-and-mutation-invalidation-checking)
- [x] **Q25al · Elaborate consuming ownership (`owned` parameters and `move` transfers), general `in`/`ref` runtime value loans, and closed `effects` footprints (`reads`/`writes`/`calls`)** [Evidence](docs/assurance/completion-log.md#q25al-elaborate-consuming-ownership-owned-parameters-and-move-transfers-general-in-ref-runtime-value-loans-and-closed-effects-footprints-reads-writes-calls)

## Planning basis and scope

- **Effort.** Estimates and ranges are judgments in attended engineering hours,
  including design, implementation, proofs, review preparation, tests,
  documentation and initial qualification. The four core estimates and 27
  extension ranges are allocated once. Keep human effort, summed agent-session
  wall time and machine time separate. Research estimates use no multiplier
  from historical actuals or person-month comparisons.
- **Release scope.** One canonical CHERI-RISC-V profile/ABI, one retained
  compiler route, the packet validator and a second independently selected
  client. Windows and Linux host tools are in scope. Resident protocol
  endpoints and resident compiler rebuilding have separate scopes.
- **Shared work.** VerifiedOS retains its machine-logic, byte-instance,
  scoped-resource, compiler, security and admission owners. The
  [foundation cells](#shared-foundation-and-retained-route) price only residual
  HoldFast needs beyond the booked Q35/M1/TAL slices. Summing both projects'
  estimates would double count shared work. OS algorithms, device design and
  other whole-system proofs remain with their owners.
- **Conditional scope.** Optional migrations use the first-party software,
  proofs, configuration and authored hardware at
  [VerifiedOS revision 3529ecd](https://github.com/symbiogenesis/VerifiedOS/tree/3529ecd08b8288b004d71766066b0c3367b9cb40)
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

## Current Summary

The estimate covers the supported release, shared prerequisites and conditional
options. The percentage measures the share of estimated effort attributed to
completed work. See the [release milestones](#current-execution) for readiness.

<!-- estimate-summary:start -->
| Measure | Value |
| --- | --- |
| Total estimate midpoint h | 24,993.9 |
| Total estimate range h | 13,793.9–36,193.9 |
| Completed scope h | 1,973.9 |
| Complete by estimate % | 7.9 |
| Remaining h | 23,020 |
| Open class I h | 2,720 |
| Open class X h | 20,300 |
| Retained completion estimate h | 1,970.5 |
| Unmeasured completed items | 63 |
<!-- estimate-summary:end -->

The table counts each checklist leaf once. Completed work contributes actual
hours where known and its retained estimate otherwise. Open estimates and their
bounds determine the remaining hours and total range. After a status or estimate
changes, refresh the table with `python tools/run.py check --fix`.

## Calibration record (Q25 series)

| Item | Class | Estimate (h) | Range (h) | Actual (h) | Ratio |
| --- | --- | --- | --- | --- | --- |
| Q25a | X-authored | 10 | n/a | 0.2 | 0.02 |
| Q25b | X-authored | 12 | n/a | 0.2 | 0.02 |
| Q25c | X-authored | 10 | n/a | 0.2 | 0.02 |
| Q25d | X-authored | 10 | n/a | 0.9 | 0.09 |
| Q25e | I | 8 | n/a | 0.3 | 0.04 |
| Q25f | I | 2 | n/a | 0.1 | 0.05 |
| Q25g | I | 6 | 4–8 | n/a | n/a |
| Q25h | X | 16 | 8–24 | n/a | n/a |
| Q25i | I | 24 | 16–32 | n/a | n/a |
| Q25j | I | 12 | 8–16 | n/a | n/a |
| Q25k | I | 24 | 16–32 | n/a | n/a |
| Q25l | I | 2 | n/a | 0.3 | 0.15 |
| Q25m | n/a | n/a | n/a | 0.5 | n/a |
| Q25n | I | 6 | 4–8 | n/a | n/a |
| Q25o | I | 8 | 6–10 | n/a | n/a |
| Q25p | I | 8 | 6–10 | n/a | n/a |
| Q25q | I | 16 | 8–24 | n/a | n/a |
| Q25r | I | 12 | 8–16 | n/a | n/a |
| Q25s | I | 12 | 8–16 | n/a | n/a |
| Q25t | I | 24 | 16–32 | n/a | n/a |
| Q25u | I | 12 | 8–16 | n/a | n/a |
| Q25v | I | 4 | 2–6 | 0.7 | 0.18 |
| Q25w | X | 24 | 16–32 | n/a | n/a |
| Q25x | X | 6 | 4–8 | n/a | n/a |
| Q25y | X | 4.5 | 3–6 | n/a | n/a |
| Q25z | I | 32 | 24–40 | n/a | n/a |
| Q25aa | I | 12 | 8–16 | n/a | n/a |
| Q25ab | I | 8 | 6–10 | n/a | n/a |
| Q25ac | I | 8 | 6–10 | n/a | n/a |
| Q25ad | I | 6 | 4–8 | n/a | n/a |
| Q25ae | I | 16 | 12–20 | n/a | n/a |
| Q25af | I | 24 | 16–32 | n/a | n/a |
| Q25ag | I | 24 | 16–32 | n/a | n/a |
| Q25ah | I | 16 | 12–20 | n/a | n/a |
| Q25ai | I | 12 | 8–16 | n/a | n/a |
| Q25aj | I | 8 | 6–12 | n/a | n/a |
| Q25ak | I | 16 | 12–20 | n/a | n/a |
| Q25al | I | 12 | 8–16 | n/a | n/a |
| Q25am | X | 800 | 400–1,200 | n/a | n/a |
| Q25an | X | 400 | 200–600 | n/a | n/a |
| Q25ao | X | 800 | 400–1,200 | n/a | n/a |
| Q25ap | X | 1,200 | 600–1,800 | n/a | n/a |
| Q25aq | X | 800 | 400–1,200 | n/a | n/a |
| Q25ar | X | 40 | 24–56 | n/a | n/a |
| Q25as | X | 160 | 80–240 | n/a | n/a |
| Q25at | I | 140 | 80–200 | n/a | n/a |
| Q25au | I | 64 | 40–88 | n/a | n/a |
| Q25av | X | 48 | 32–64 | n/a | n/a |
| Q25aw | I | 96 | 64–128 | n/a | n/a |
| Q25ax | I | 96 | 64–128 | n/a | n/a |
| Q25ay | I | 120 | 80–160 | n/a | n/a |
| Q25az | I | 112 | 64–160 | n/a | n/a |
| Q25ba | X | 96 | 48–144 | n/a | n/a |
| Q25bb | X | 80 | 48–112 | n/a | n/a |
| Q25bc | I | 72 | 48–96 | n/a | n/a |
| Q25bd | I | 64 | 32–96 | n/a | n/a |
| Q25be | X | 296 | 168–424 | n/a | n/a |
| Q25fd | X | 200 | 120–280 | n/a | n/a |
| Q25fe | X | 96 | 48–144 | n/a | n/a |
| Q25ff | I | 48 | 24–72 | n/a | n/a |
| Q25bf | X | 176 | 96–256 | n/a | n/a |
| Q25bg | X | 40 | 22–58 | n/a | n/a |
| Q25bh | X | 200 | 110–290 | n/a | n/a |
| Q25bi | I | 32 | 18–46 | n/a | n/a |
| Q25fb | X | 8 | 4–12 | n/a | n/a |
| Q25fc | X | 64 | 36–92 | n/a | n/a |
| Q25bk | X | 64 | 36–92 | n/a | n/a |
| Q25bl | X | 40 | 22–58 | n/a | n/a |
| Q25bm | X | 48 | 26–70 | n/a | n/a |
| Q25bn | X | 40 | 22–58 | n/a | n/a |
| Q25bo | I | 48 | 26–70 | n/a | n/a |
| Q25bp | I | 40 | 24–56 | n/a | n/a |
| Q25bq | I | 24 | 14–34 | n/a | n/a |
| Q25br | I | 24 | 14–34 | n/a | n/a |
| Q25bs | I | 32 | 18–46 | n/a | n/a |
| Q25bt | X | 400 | 200–600 | n/a | n/a |
| Q25bu | X | 360 | 180–540 | n/a | n/a |
| Q25bv | X | 240 | 120–360 | n/a | n/a |
| Q25bw | I | 160 | 80–240 | n/a | n/a |
| Q25bx | I | 128 | 64–192 | n/a | n/a |
| Q25by | X | 32 | 16–48 | n/a | n/a |
| Q25bz | X | 64 | 32–96 | n/a | n/a |
| Q25ca | X | 48 | 24–72 | n/a | n/a |
| Q25cb | X | 32 | 16–48 | n/a | n/a |
| Q25cc | X | 32 | 16–48 | n/a | n/a |
| Q25cd | X | 96 | 48–144 | n/a | n/a |
| Q25ce | X | 96 | 48–144 | n/a | n/a |
| Q25ez | X | 24 | 12–36 | n/a | n/a |
| Q25fa | X | 72 | 36–108 | n/a | n/a |
| Q25cg | X | 32 | 16–48 | n/a | n/a |
| Q25ea | X | 96 | 48–144 | n/a | n/a |
| Q25ds | I | 24 | 12–36 | n/a | n/a |
| Q25dt | I | 88 | 52–124 | n/a | n/a |
| Q25do | I | 8 | 4–12 | n/a | n/a |
| Q25du | I | 16 | 8–24 | n/a | n/a |
| Q25dv | I | 88 | 52–124 | n/a | n/a |
| Q25cj | I | 56 | 32–80 | n/a | n/a |
| Q25dy | I | 8 | 4–12 | n/a | n/a |
| Q25dz | I | 64 | 36–92 | n/a | n/a |
| Q25cl | I | 28 | 16–40 | n/a | n/a |
| Q25cm | I | 44 | 24–64 | n/a | n/a |
| Q25cn | I | 44 | 24–64 | n/a | n/a |
| Q25co | I | 28 | 16–40 | n/a | n/a |
| Q25dq | I | 6 | 4–8 | n/a | n/a |
| Q25dw | I | 14 | 8–20 | n/a | n/a |
| Q25dx | I | 8 | 4–12 | n/a | n/a |
| Q25cq | I | 144 | 80–208 | n/a | n/a |
| Q25cr | I | 96 | 48–144 | n/a | n/a |
| Q25cs | I | 112 | 64–160 | n/a | n/a |
| Q25ct | I | 76 | 40–112 | n/a | n/a |
| Q25cu | I | 192 | 96–288 | n/a | n/a |
| Q25cv | I | 38 | 20–56 | n/a | n/a |
| Q25cw | I | 72 | 40–104 | n/a | n/a |
| Q25cx | I | 112 | 64–160 | n/a | n/a |
| Q25cy | I | 152 | 80–224 | n/a | n/a |
| Q25cz | X | 116 | 56–176 | n/a | n/a |
| Q25da | I | 192 | 96–288 | n/a | n/a |
| Q25db | X | 640 | 320–960 | n/a | n/a |
| Q25dc | X | 1,280 | 640–1,920 | n/a | n/a |
| Q25dd | X | 320 | 160–480 | n/a | n/a |
| Q25de | X | 480 | 240–720 | n/a | n/a |
| Q25df | X | 800 | 400–1,200 | n/a | n/a |
| Q25dg | X | 960 | 480–1,440 | n/a | n/a |
| Q25dh | X | 960 | 480–1,440 | n/a | n/a |
| Q25di | X | 800 | 400–1,200 | n/a | n/a |
| Q25dj | X | 320 | 160–480 | n/a | n/a |
| Q25dk | X | 640 | 320–960 | n/a | n/a |
| Q25dl | X | 1,280 | 640–1,920 | n/a | n/a |
| Q25dm | X | 1,920 | 960–2,880 | n/a | n/a |
| Q25dn | X | 640 | 320–960 | n/a | n/a |
| Q25eb | I | 12 | 8–16 | n/a | n/a |
| Q25ec | I | 12 | 8–16 | n/a | n/a |
| Q25ed | I | 8 | 4–12 | n/a | n/a |
| Q25ee | I | 8 | 4–12 | n/a | n/a |
| Q25ef | I | 16 | 8–24 | n/a | n/a |
| Q25eg | I | 96 | 56–136 | n/a | n/a |
| Q25eh | X | 960 | 480–1,440 | n/a | n/a |
| Q25ei | X | 240 | 120–360 | n/a | n/a |
| Q25ej | X | 480 | 240–720 | n/a | n/a |
| Q25ek | X | 320 | 160–480 | n/a | n/a |
| Q25el | I | 40 | 24–56 | n/a | n/a |
| Q25ex | I | 24 | 14–34 | n/a | n/a |
| Q25ey | I | 32 | 18–46 | n/a | n/a |
| Q25en | I | 64 | 40–88 | n/a | n/a |
| Q25eo | I | 72 | 44–100 | n/a | n/a |
| Q25ep | I | 88 | 56–120 | n/a | n/a |
| Q25eq | I | 88 | 56–120 | n/a | n/a |
| Q25er | I | 96 | 60–132 | n/a | n/a |
| Q25es | I | 72 | 44–100 | n/a | n/a |
| Q25et | I | 80 | 48–112 | n/a | n/a |
| Q25eu | I | 80 | 48–112 | n/a | n/a |
| Q25ev | I | 96 | 60–132 | n/a | n/a |
| Q25ew | I | 112 | 64–160 | n/a | n/a |
