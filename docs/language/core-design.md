# Bounded language core and qualification contract

> Design for the [first-release synchronous core](first-release.md#release-boundary).
> [Delivery plan](../../PLAN.md#holdfast-first-release-delivery)

## Decision and boundary

This synchronous core supplies the design boundary for the
[first supported software release](first-release.md#release-boundary): stable
dependent values, sequenced computations, resource-indexed exits, fixed
representations and a finite loan tree. It covers fallthrough/return, `Result`
propagation, branch-sensitive returned shared loans, bounded loops with
`break`/`continue`, disjoint fields and nested reborrowing. The synchronous slice
uses fixed ownership modes and erased proofs. [Extension designs](../extensions/README.md)
must preserve its contracts.

The [checked elaboration boundary](first-release.md#release-boundary) applies to
all core judgments. In particular, a returned view needs checked split,
suspension and restoration laws over the selected resource interpretation.

Runtime types are machine integers, bytes, fixed records, finite sums and statically sized buffers. Parameters are explicit and calls resolve statically. Capacities and layouts specialize before emission; runtime lengths and discriminants remain represented. A known total shared-call callback may specialize with its immutable environment and proved representation. General runtime higher-order functions, recursive heap data and dynamic dispatch are excluded.

Specifications and proofs may use dependent families and total pure functions under the accepted Rocq terms and assumptions. That expressiveness does not establish a runtime representation.

The fixture uses statically sized storage, terminating loops and loans scoped
to one service activation. Its sequential contract covers bounded execution.
Revocation, DMA, publication ordering and adversarial contexts require their own
platform theorems.

<a id="inputs-and-their-actual-subjects"></a>

## Fixture dependencies

Use the [foundation map](https://github.com/symbiogenesis/VerifiedOS/blob/main/docs/hardware/cheri-foundation-map.md)
to identify the concrete laws needed for the qualification fixture below.

| Input | Inspected subject | Design use and limit |
| --- | --- | --- |
| [DescriptorCheck.v](https://github.com/symbiogenesis/VerifiedOS/blob/main/tools/bedrock2-lowering/DescriptorCheck.v) | `Descriptor.descriptor_check`, `spec_of_descriptor_check`, `descriptor_check_br2fn_ok` | The header check reads bytes within declared length, returns a status word and preserves its byte-array footprint and frame. Its relation uses `BasicC64Semantics`; it neither copies bytes nor proves a CHERI memory rule. Request identifiers, offsets, lengths and session permissions remain validated at use. |
| [RingContract.v](https://github.com/symbiogenesis/VerifiedOS/blob/main/proofs/RingContract.v) | Generated layouts, operation declarations and status/lifecycle definitions | An extension evaluates layout constants from this owner. The core creates no competing wire enumeration or ring lifecycle. |
| [CopyRingService.v](https://github.com/symbiogenesis/VerifiedOS/blob/main/proofs/CopyRingService.v) | `svc_op_record`, `service_conjuncts`, `the_staging_buffer_holds_the_declared_payload`, `every_held_reference_is_released_at_cleanup` | These constrain declared capacity and released-reference accounting. The file supplies no byte copying, memory implementation or Ztso refinement. Private staging is a reserved independent consumer, not an implementation baseline. |

The proposed parser-derived extension initializes its fixed private destination whole, copies each admitted input byte once into it and validates that private copy. This development contract exercises [the initialization obligation](https://github.com/symbiogenesis/VerifiedOS/blob/main/docs/spec.md#r-05-124), with failure behavior specified below. It does not make the existing header check a complete decoder or make copying an atomic snapshot of a concurrently mutable source.

<a id="reuse-decisions"></a>

## Reusable techniques

See the [elaboration research comparison](../assurance/verification-strategy.md#type-theory-and-elaboration-reuse).

| Mechanism considered | Selected bounded use | Missing evidence |
| --- | --- | --- |
| Dependent value/computation separation and bidirectional elaboration | Stable pure indices; state change in computations; declared public signatures; 2LTT closure-free staging (Kovács, ICFP 2024) and AdapTT/Observational CIC functorial transport insights | Substitution, coherent elaboration, and interpretation in intensional CIC with checked transports |
| Aeneas/Creusot-style borrow-end reasoning and flow-sensitive analysis | Finite parent/child loan tree with restoration predicates; infer ends from uses within a control-flow region; ghost-safe prophecy encoding (Creusot HAL `hal-04816198`), local commutation diagrams (JFLA 2026), and OxCaml mode crossing (POPL 2025 / ICFP 2026) for deeply immutable values | Parent suspension, returned branches and loop joins over the actual logic; no inherited Rust/OCaml soundness claim |
| DeepSEA/Sepref representation and scoped refinement | One explicit entry/exit representation shared by implementation and functional contract | Rocq/CHERI interpretation and representation transport |
| Equations, Rocq-Elpi and binding generators | Generate and check dependent definitions and binding operations | Computation, equations and exact assumptions for the selected tuple; generated laws do not extend conversion |
| Modal effects and affine handlers | Closed synchronous summaries only, with one effect presentation | Polymorphism, scoped discharge and handlers remain later extensions |
| RefinedC/Flux-style refinements and Rocq arithmetic automation | Declared arithmetic fragment, checked reconstruction, Versioned/Slotted E-Graphs, Verified E-Graphs (Pyrosome), SMTCoq/Trakt/Sniper reflective/certificate reconstruction, Mizar/`mizar-rs`-inspired Equalizer (`NatPolyEqualizer` + `saturate_equalizer`) and `PropositionalPrechecker`, and visible residuals | Correct translation between words, logical integers and target representation |

## Judgments and interpretations

These judgments specify evidence about the elaborated computation in the
selected semantic anchor. Substitution, phase separation, loan and exit
preservation, and erasure require checked theorems about that computation and
its correspondence with source.

```text
Sigma ; Gamma |- A : Type(u)
Sigma ; Gamma ; Delta |- v : A [phase p, usage q, captures C, representation rho]
Sigma ; Gamma ; Delta |- c : Exit(A, Q) ! E
```

`Sigma` fixes resolution, primitive contracts, logic and representation. `Gamma` contains stable duplicable values, region identities and pure facts; identity grants no access. `Delta` contains represented owners, permissions, suspended parents and restoration duties. A shared descriptor in `Gamma` names a loan whose live permission remains in `Delta`; descriptor duplication creates no ownership or lifetime.

`Exit(A,Q)` maps each reachable exit of the interpreted image to a result and resource predicate, possibly indexed by a represented tag/scalar, relating the same entry, execution, exit and representation. `E` bounds footprints and named external events. The image evaluates left-to-right by value, short-circuiting is explicit control flow, and getters/conversions/callbacks remain inside the checked interpretation.

Splitting uses the selected separation logic's frame rule, separating conjunction and checked entailments. Duplicable Rocq propositions cannot enforce linearity through token fields; interpretation, context analysis and derivations must do so. `Own(region,contents)` needs concrete operation laws before it denotes accepted memory ownership.

| Dimension | Interpretation | Refused implicit conversion |
| --- | --- | --- |
| Phase | Runtime, specification and proof; compile-time generators emit checked terms | Specification data cannot supply an unspecialized runtime operand; proof scripts cannot execute target operations. |
| Usage | Unrestricted stable values, affine resources with proved discard, linear restoration/protocol obligations | Affine weakening cannot abandon a required restoration or terminal operation. |
| Capture | Kinded transitive identities; authorities used while evaluating are distinct from those retained by the result | Removing a direct free variable does not remove authority retained through another closure. |
| Representation | Explicit runtime layout or erased checked evidence, fixed at specialization | Erasure cannot remove a runtime length, result tag or represented handle needed by execution. |
| Dependence | Stable values and justified entry/exit snapshots | Mutable cell contents do not become stable type indices; mutation updates a resource predicate. |

Closures expose call mode (shared/exclusive/consuming), environment representation, transitive captures, effects and per-call contract. This fixture admits total immutable shared-call callbacks. A source invocation count licenses neither consuming-environment duplication nor optimized machine-call counts; mutable/escaping callbacks need further transition and representation rules.

### Kinded authority

| Authority | Required interpretation | Consequence |
| --- | --- | --- |
| Memory loan | Spatial access, exclusivity/sharing, lifetime and restoration under frame laws | A pointer alone does not permit access. |
| Hardware capability | Tag, bounds, permissions, provenance and applicable temporal state in the selected CHERI interpretation | A logical identity or flat integer cannot discharge the premise. |
| Effect permission | Permission to request a named operation under its actual contract | A write footprint does not create writable storage. |
| Security permission | Separately proved release/declassification or observation policy | Hardware permissions and effect allowances grant no declassification. |
| Resource budget | Named trace/cost interpretation and composition theorem | A loop count grants neither ownership nor target WCET. |

The fixture requests memory access, closed effects and an observation relation under public inputs. It has no declassification; a variant must supply a separate security-policy premise. Operation laws cannot replace a missing requested guarantee theorem.

### Dependency and joins

A pure dependent function has type `Pi x:A. B(x)` with Rocq-checked universes. A runtime result can have type `Sigma n:RuntimeLength. Payload(n)`, pairing a real scalar with erased evidence. A dependent match retains its discriminant while refining branch facts and resources. An erased existential witness cannot decide executable control flow.

A write transforms `Own(r,xs)` into `Own(r,update(xs,i,b))` at fixed capacity. A
shape change consumes the owner and returns a newly indexed owner through a
proved transition. The fixture uses fixed-size storage. For initialization and
bulk relocation, see the [ownership library contract](first-release.md#ownership-libraries).
Entry snapshots are immutable values justified by the entry representation and grant no access while ownership is lent.

Branches join by proving a common resource predicate or preserving the
alternatives in an indexed sum. For example, `Ready(view of dst)` keeps the
parent footprint suspended, while `Rejected(owner restored)` restores it.
Equality beyond conversion requires a checked transport. Runtime equality
requires a decision procedure and its correctness law. Erased witnesses must
fit the enforced minimal CIC profile and have a separate erasure theorem.
[Kernel profile and staging](../assurance/verification-strategy.md#layered-proof-and-staging)

## Loans and control flow

A loan records parent, footprint, mode, captures and restoration predicate. Exclusive loans suspend overlapping parent access; reborrows suspend overlapping ancestors until descendants end, while proved-disjoint fields stay accessible. All shared descendants end before exclusive access resumes. Ending a loan consumes its restoration duty once and restores the parent's final-content predicate.

Analysis infers last use within finite control-flow regions and explicit call contracts. Unknown overlap yields a disjointness goal or unsupported pattern. Each iteration closes loans created within it before the back edge. Borrowed parameters and stable enclosing permissions may persist under the loop invariant. Inference of loans created in one iteration and carried into the next belongs to the [loop-borrowing trial](../../PLAN.md#q25cf).

| Exit | Required result |
| --- | --- |
| Fallthrough or return | End nonescaping loans; return declared owners and linear tokens. |
| `Result` propagation | Elaborate to a match with the error exit's restoration/cleanup proof; no hidden escape rule. |
| Returned shared loan | Transfer the loan and restoration obligation to the caller and suspend overlapping owner access. The backing supplied by the caller must outlive the view. |
| Error beside returned-loan success | Return no loan and restore the owner on that branch. A runtime tag identifies its resource predicate. |
| `continue` or back edge | Close local loans, restore the invariant and decrease the termination measure. |
| `break` | Close local loans and establish the exit predicate and represented reason. |
| Cleanup | A cleanup step that guarantees restoration uses a total, non-failing operation that consumes the exact token and preserves the frame. Fallible cleanup requires an explicit result carrying the residual resources and error. |
| Abort, panic or target fault | No source abort/unwind primitive. Operations owe absence of unexpected traps under entry premises; environmental faults retain the target contract's classification. |

A builder library can share a checked, bounded rollback operation across failure
arms. Its input identifies the live initialized prefix and the cleanup tokens
owned at that point. Its result proves each token was consumed once, in the
specified order, and returns the restored storage and unrelated frame. A caller
may use `?` only after the corresponding error arm establishes its promised
state. An operation whose cleanup can fail uses explicit control flow and returns
the residual builder and error in a distinct case. A total cleanup interface
cannot advertise successful restoration on that path.

In this fixture, the only escaping local loan is a shared view into one statically named borrowed parameter or field. Local-stack loans, dynamically untracked owners, self-referential owners and cyclic captures are outside the fragment. The caller ends the view before resuming exclusive access; inference may insert that proof step at last use without source-level manual restoration.

The [ownership library contract](first-release.md#ownership-libraries) specifies
bounded iteration, `out` initialization, selective invariant lifting, bulk
relocation and fallible builders. Lifting an invariant introduces a linear
`CloseDebt` in `Delta` for the lifted clauses.

### Two-phase receiver borrows

An implicit initialized `ref` receiver acquires its exclusive loan in two
phases.

1. Evaluate the receiver place once. Reserve the resolved owner, parent grant,
   and whole-object or named-view footprint. Reservation requires an eligible
   exclusive parent and permits overlapping shared reads and loans during
   argument evaluation. It blocks overlapping writes, moves, exclusive grants,
   and other reservations. Unresolved overlap blocks checking.
2. Evaluate explicit arguments left to right. Before call entry, check that no
   competing loans remain, including in argument values and captures. Activate
   the exclusive loan, suspend the parent, and record the restoration duty.
   Check entry preconditions and invariants against the resulting state.

Disjoint permissions stay live in both phases. An exit before activation
cancels the reservation and cleans up any evaluated or transferred argument
resources. Shared and `out` receivers, explicit `ref` arguments, and
type-qualified calls with an explicit receiver use ordinary grant timing.
[Receiver qualification](loan-analysis.md#two-phase-receiver-trial) ·
[Borrow-analysis promotion](#borrow-analysis-promotion)

### Borrow-analysis promotion

The [loan diagnostic](loan-analysis.md) proposes ends over finite CFGs (including reducible loops); source checking additionally requires checked correspondence and resource derivations:

| Join | Evidence for the selected source fragment |
| --- | --- |
| Source facts | Relate resolved places, field partitions, control edges, call effects, and transitive captures to the elaborated computation (unknown overlap remains a goal; names, pointer inequality, and library spelling prove no separation). |
| Loan ends and exits | Discharge split, parent suspension, and restoration at every reachable exit across returned-view success vs restored-owner error, nested reborrows, moved captures, disjoint fields, and premature parent reuse; invalid neighbors parse with inhabited entry states and fail at the resource rule. |
| Receiver calls | Interpret and lower [reservation, activation, and cancellation](#two-phase-receiver-borrows) over one resolved footprint, preserving evaluation order and argument/entry/exit resource predicates. |
| Mutation and dependent facts | Writes/transitive effects update current predicates; reusing current-content facts needs preservation/re-establishment (historical snapshots stay stable; rereads observe writes, stale equalities fail, disjoint fields survive, and shortening length 3 -> 1 invalidates index 2). [Snapshots/invalidation](../extensions/interior-mutability.md#snapshots-and-dependent-indices) extends this to cells and Ante aliases. |
| Control and demand | Bounded loops prove invariants at entry and back edges and close local descendants; transitive captures respect usage modes ([default graded checker](first-release.md#default-graded-checking) covers natural domains; suspension, cyclic captures, broader loan escape, and general domains need own rules). |

In [first-release qualification](first-release.md#qualification), report unsupported patterns, open goals, and exhausted budgets separately from semantic rejection and checked acceptance.

## Refinement, effects and staging

Automatic refinement covers quantifier-free linear integer arithmetic over
bounded scalars, equality and disequality, finite discriminants, and congruence
to positive alignment constants known at specialization. Products of
variables, nonlinear mathematics, and open quantifiers need explicit proof.
Machine arithmetic uses checked representability laws. Resource rules govern
initialization and typestate.
[Primitive semantics](first-release.md#primitive-semantics)

Proved library lemmas cover finite `.Model` predicates with supported element
expressions, subranges, updates, content equality, and splits between live and
vacant ranges. Sparse ranges remain symbolic in the capacity. Qualification
compares proofs at capacities 4 and 1,000,000,000 to detect per-element unfolding.
[Capacity-invariance gate](first-release.md#qualification)

The checker tries conversion, resource and capture rules, reconstructed
arithmetic, domain lemmas, then explicit proof. A timeout, unsupported formula,
or failed reconstruction leaves an open goal.
[R-05-017](https://github.com/symbiogenesis/VerifiedOS/blob/main/docs/spec.md#r-05-017)

Effects are closed read, write, and call footprints without allocation.
Sequencing unions the footprints and adds event counts, or combines them under
proved bounds or indexed counts. Stack slots and specialized closure
environments retain size and layout obligations. Effect polymorphism and
handlers require their own rules.
[Extension designs](../extensions/README.md)

Generators record inputs, environment, and outputs for checking and source
correspondence. Only total pure definitions run in conversion. Required-static
values specialize layouts while runtime lengths remain represented. Erasure
must preserve results, effects, control flow, and declared observations.
Removing unused context or capability parameters and returning tuples directly
on the stack also need checked lowering, source correspondence, and CHERI
frame and tag preservation.
[Staging rules](../extensions/metaprogramming.md)

### Inline proofs and runtime state

Inline proofs export propositions about values, observations, and snapshots.
An erased logical snapshot adds no load. A snapshot that reads memory needs
read authority and contributes to the footprint. An inline proof cannot
initialize storage, move ownership, close a loan, consume a verdict, or run
cleanup. Using a transition theorem requires evidence that the operation ran on
that path.

For an `out` parameter, qualify a real store followed by a proof of
initialization. Moving the only initializer into the proof must be refused
even if the proof establishes the intended postcondition. Exercise the same
boundary with ownership transfer, loan closure, verdict consumption, receivers,
and calls to nested helpers.

With representation, specialization, operations, and optimization fixed,
swapping equivalent proofs must preserve results, exits, and traces for all
inputs. The qualification also changes a represented branch condition and
compares executable sections and the ABI with their build identities.
[Artifact cost protocol](../assurance/workflow-contract.md#cost-of-the-verified-abstraction)

## Composed qualification fixture

`PrepareAndInspect` exercises private copying, scoped inspection, and returned
views. It needs a concrete input format and an example with a valid header.
`Workspace` contains statically disjoint fields `bytes : Buffer(N)` and
`audit : Cell(word)`, with a representable capacity `N` fixed at specialization.
The caller supplies a represented request length `n` and an initialized,
immutable source of extent `s`. Check `n <= s` and `n <= N` before source access
or pointer arithmetic based on `n`. Permissions are sequential.

Compare the copy, inspection, cleanup, and returned view with an independently
written baseline. This fixture uses a total, non-failing `finish` operation to
consume `PreparationOpen` once and return `PreparationClosed`. Qualification
requires a concrete interpretation and implementation of that transition.

The local Rocq model proves the functional result, trace properties, and token
closure. `holdfast-parser run-repair-trial` exercises the behavioral oracle,
negative cases, and repair scenarios. Concrete CHERI qualification remains open.
[Repair trial evidence](../assurance/completion-log.md#q25av-qualify-the-composed-synchronous-fixture-and-repair-protocol)

```text
PrepareAndInspect(ref workspace, in input[s], runtime n, in controls[N],
                  runtime keep_view,
                  in total_shared_callback, tracked PreparationOpen)
  -> Ready(Sigma length. View(workspace.bytes, length), PreparationClosed)
   | Rejected(reason, PreparationClosed)

check n <= s and n <= N, retaining the represented validity result
initialize the entire fixed destination to zero in a bounded loop
  use the total repeatable zero-byte callback with its scoped destination loan
set the disjoint audit field to zero
if n > s: finish; return Rejected(source_too_short)
if n > N: finish; return Rejected(too_large)
copy input[0..n) once into destination[0..n)
  invoke the total shared callback once per copied byte
  callback captures disjoint immutable values; its result does not alter copying
check Descriptor.descriptor_check on the private prefix and represented n
if invalid: finish; return Rejected(invalid_header)

inspect the initialized private prefix in a bounded loop
  create an exclusive bytes-field loan, then a read reborrow
  let reader be a shared-call closure transitively retaining the read reborrow
  call reader; end its last use and the read reborrow
  update only the disjoint audit field under its own loan
  close local loans before continue, break or the next iteration
  loop choices use declared public inspection input

finish
if keep_view: return Ready(n, a shared prefix loan into the caller's workspace)
else: return Rejected(view_not_requested)
```

Both callbacks are total and effect-free, with disjoint captures. Filling and
copying finish before inspection. The inspection loop reads its control
decisions from the public immutable prefix `controls[0..n)`, independent of
the header verdict. It increments `audit` once per visited index, including
iterations that break or continue. The bound `n <= N` makes the count
representable.

The trace records `ReadInput(i,b)`, `WriteDestination(i,b)`,
`FillCallback(i)`, and `CopyCallback(i)`. For admitted `n`, read each input
byte below `n` once in order and finish all fill writes before the first copy
write. Validate and inspect only the private destination. A checked observation
projection relates these events to the machine trace when optimized code
removes helper calls.

A length refusal leaves the destination zeroed without reading input bytes.
If both bounds fail, return `source_too_short`. When both bounds pass, the
destination holds the copied prefix followed by zeros. `invalid_header` follows
`descriptor_check`. Both `Ready` and `view_not_requested` require a valid header.
The audit field is zero before inspection and reflects the number of visited
indices afterward. `Ready` returns the request length `n` and the prefix view.
All exits preserve the input and frame, return `PreparationClosed`, and restore
workspace access outside any returned view.

Prefix loans have logical footprints and represented bases and lengths. Exact
CHERI narrowing needs its representation theorem. Splitting restores disjoint
tail and audit access without creating authority when an empty loan ends.

| Point | Required resource predicate |
| --- | --- |
| Entry | Exclusive workspace, initialized immutable source of represented extent `s`, independent represented request `n`, disjoint repeatable callbacks, `PreparationOpen`, effect permissions and satisfiable representation |
| Fill loop | Prefix below cursor initialized to zero; remainder retains initial initialization state; audit/input frame preserved |
| Copy loop | Whole destination initialized; copied prefix equals input; remainder and tail zero; iteration-local loans closed at back edges |
| Inspection loop | Destination unchanged, initialized and header-valid; audit equals pure visited-index summary; no iteration-local loan at back edges |
| Rejected return | Restored workspace with branch-specific contents, no returned loan, preserved frame and `PreparationClosed` |
| Ready return | Shared prefix view, real length and valid-header evidence; parent prefix suspended, disjoint audit restored, frame preserved and `PreparationClosed` |
| Caller match | Use/end the view before prefix mutation on `Ready`; mutate immediately on `Rejected`. Retain branch distinction until checked restoration permits a common join. |

To exercise propagation, give header-result conversion the same two exit predicates and run an equivalent fixture with `Result` propagation at that site. Functional, resource and observation statements stay unchanged. A frontend supporting only explicit return reports propagation unavailable.

The independent behavior review freezes inhabited cases before proof or baseline adaptation: each length refusal (including both invalid bounds), empty and full spans, every declared valid/invalid header family, both final result alternatives, ordinary loop completion, `break`, `continue`, and explicit versus propagated errors. A valid `Ready` witness needs a capacity/source and declared encoding for which the header check succeeds; `n <= N` alone does not establish one. Include distinguishable source bytes, nonzero destination residue, adjacent disjoint fields and an unrelated initialized frame. Expected destination/audit bytes and status are computed from the declared format and specified control vector independently of the candidate. Unexecutable symbolic overflow cases retain proof obligations and no target-measurement claim.

### Intended negative neighbors

Each negative keeps accepted syntax, resolution, and unrelated premises and
reaches its stated obligation in a well-formed graph. Count a refusal only
when it identifies that obligation. The local repair trial checks modeled
negative cases. Release qualification must check the applicable cases again
through the represented implementation.

| Fixture change | First refusing obligation |
| --- | --- |
| Make the copy guard inclusive with the same invariant | Read/write bounds at index `n`; choose admitted `n = s = N` so both extents expose the offending index |
| Drop the source-extent guard but retain the capacity check | Source read at a request satisfying `s < n <= N`; the original `source_too_short` refusal remains required |
| Store into a neighboring location or omit tail initialization | Functional byte relation or initialized-whole exit predicate |
| Read external input again during validation | Copy-once trace contract and private-source refinement |
| Use overlapping parent while reborrow/reader remains live | Parent suspension and transitive capture liveness |
| Return a local-buffer view or mutate parent with returned view live | Capture lifetime or exclusive-access premise |
| Restore owner on `Ready` while retaining its view | Branch exit resource predicate |
| Retain an iteration-created shared view in an enclosing represented option at `continue`, or propagate error with `PreparationOpen` | The no-local-loan back-edge rule or error cleanup predicate; an automatically ended unused loan is not a failing case |
| Call `finish` twice or omit it on `too_large` | Linear consumption or required exit token |
| Repeatedly invoke a consuming callback or capture a mutable-output alias | Calling mode, disjointness or effects |
| Treat an entry content snapshot as current after a write | Updated spatial predicate and snapshot relation |
| Erase `n` or a result tag used by execution | Phase/representation and erasure preservation |
| Present hardware authority at an explicit security-policy premise | Kinded authority with its distinct interpretation |
| Remove an observation guarantee while retaining operation laws | Requested guarantee instantiation |
| Substitute an unchecked solver answer or global UIP axiom | Reconstruction or exact assumption audit |
| Alter desugaring/resolution while replaying the old core proof | Source correspondence and dependency identity |

The observation relation treats input bytes, lengths, inspection controls, `keep_view`, capture values used by the admitted callbacks, and status as public. Equal public inputs and related frames require equal specified branch/address/termination and external-event observations, including the callback's contract. Its concrete representation and observation projection state whether addresses are compared literally or through related region placements. This modest relation still needs proof; it supplies neither adversarial-context isolation nor target timing. The secret-dependence probe starts with an otherwise accepted, unused secret scalar parameter and equal public inputs, then uses that scalar to select an observable branch. It must fail the unchanged relation on two represented secret values producing different observations. Reclassifying it public changes the independently reviewed contract and invalidates the comparison.

## Source and compiler boundary

The retained compiler route and any direct-lowering comparison consume the
same interpreted operation graph and representation contract. They cover
branches, bounded loops, entry and exit predicates, calls, captures, effects,
layouts, traces, and requested guarantees. The contract classifies permitted
refusals and faults and excludes unexpected traps under its entry conditions.
[Common source boundary](../assurance/compiler-route-contract.md#fixed-consumers-and-common-source-boundary) ·
[Measurement contract](../assurance/workflow-contract.md#measurement-record-and-sampling)

`SourcePackage` binds source/generated-input contents, independent contract, parsed or validated syntax, resolved names/instances, implicits/transports, desugaring, core graph, derivations and locations. Interpretation and representation name that same graph/contract. Locations and a proof about another graph cannot establish current-source correspondence.

Lowering, capability-correct selection, optimization, stack/ABI relations, typed linkage and final-byte judgments over pinned Sail remain route obligations. Pointer-to-integer substitution needs its own correct relation; a flat array proof supplies no tag/provenance preservation. Erasing loan bookkeeping cannot erase machine authority. A route may abstract source helper-call events only under an explicit proved projection that preserves every requested externally visible observation and exact input-read/write relation. Functional simulation alone cannot transport relational observations or arbitrary-context guarantees. [Existing compiler duties](../assurance/verification-strategy.md#compiler-amendment-obligations) remain binding.

Use the [compiler route contract](../assurance/compiler-route-contract.md) for
artifact identity, lowering and admission evidence.

## Typed holes and invalidation

A hole records source expression, semantic environment, expected type/proposition, stable locals, snapshots, branch facts, active/suspended loan tree, kinded captures, call mode, representation, effects, reachable exit predicates and the first missing operation/guarantee premise. Show the source operation and failed rule before raw prover state; retain the full state for inspection.

At the inclusive copy guard, show `0 <= i <= n <= N` and `n <= s`, required `i < n`, `i < s` and `i < N`, destination loan and copy-prefix invariant. At failed error propagation, show outstanding `PreparationOpen` and expected `PreparationClosed`. At a post-match mutation, show retained `Ready` view and suspended parent. These are different diagnostics even if downstream search fails at one final theorem.

Statuses distinguish unresolved, checked refutation where available, unsupported, timeout, stale and fresh-batch acceptance. [R-05-018a](https://github.com/symbiogenesis/VerifiedOS/blob/main/docs/spec.md#r-05-018a) admits no interactive/rendered acceptance. Stable goal IDs aid navigation without preserving acceptance after semantic edits.

Every result carries its source/dependency generation and judgment scope. Open required goals block component acceptance. Semantic edits withdraw old acceptance before asynchronous replay; late old-generation successes stay stale. The diagnostic trial sends such a response after a bound change. Failed search is unresolved/timeout unless checked evidence refutes the claim. Report the first missing premise in the deterministic checking order; it may change after repair, and unrelated downstream failure does not count as the intended negative.

| Edit | Invalidated evidence |
| --- | --- |
| Rename/formatting | Rebuild source identity, correspondence and maps; reuse terms only after validating unchanged semantic dependencies |
| Bound, failure behavior or operation | Affected typing, termination, functional/resource/effect/observation derivations, then artifact evidence |
| Contract weakening or public/secret classification | Contract review, independent behavior check and dependent guarantees; replay alone cannot approve intent |
| Imported lemma, instance, hints or tool flags | Qualified environment, selected definitions/proofs and assumptions; withdraw stale feedback |
| Representation, layout, ABI or erasure | Instance/representation/erasure proofs and affected resource interpretation, linkage and bytes |
| Parsing, insertion or desugaring | Source correspondence even if the old core proof remains valid |
| Target, compiler flag, relocation or bytes | Affected transport/admission/measurements; host proof timing supplies no replacement |

Record semantic inputs, not filenames alone; conservatively invalidate the component closure until precise dependency analysis is qualified. Repair tools propose/replay; independent review approves contract changes. Measure semantic edits, preserving refactors and representation changes separately. Cache hits and generated proofs do not demonstrate review savings.

<a id="proof-obligations-and-proposed-work-packages"></a>

## Proof obligations

| Obligation | Required evidence |
| --- | --- |
| Core soundness | Checked substitution, universes, phase separation, resource preservation and all-exit interpretation. |
| Checked frontend | Exact `SourcePackage` correspondence for resolution, dependent insertion, specialization and erasure. |
| Concrete resources | Inhabited CHERI representation and laws for initialization, read/write/frame, borrowing and restoration. |
| Diagnostics | Locate the first missing premise and invalidate dependent judgments on edit. |
| Fixture | An inhabited `PreparationOpen` token with a checked total `finish` transition, independent expected behavior and a repair check. |
| Machine artifacts | Checked lowering, optimization, linkage, final-byte admission and any claimed observation, cost and contextual guarantees. |

See the [delivery plan](../../PLAN.md#holdfast-first-release-delivery) for owners and
implementation gates. The [packet validator qualification](first-release.md#first-slice-qualification)
describes the narrower source model and execution controls.

<a id="decision-and-reopening-evidence"></a>

## Fixture prerequisites

The concrete `Ready` exit must close nested readers, preserve copied bytes and
the frame, consume the preparation token once, and return the shared prefix with
its restoration duty. It restores disjoint audit and tail access while the
overlapping parent stays suspended. Rejected exits restore full ownership. These
entailments require checked resource laws over the selected CHERI representation.
Qualification also requires inhabited entry states and well-formed negative
cases that reach the intended obligations.
