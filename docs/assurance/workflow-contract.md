<!-- seo-title: HoldFast adoption criteria and proof reuse -->
<!-- description: See how HoldFast evaluates API changes, caller proof reuse, development effort, and target performance in trials with independent clients. -->

# Workflow and artifact comparison

Use this protocol to decide whether a verified component is worth adopting
at the [release boundary](../language/first-release.md#release-boundary).
It covers bounded copying, packed bitsets and private queues.
[PLAN.md](../../PLAN.md) tracks which trials are active.

<a id="commissioning-disposition"></a>

## Comparison prerequisites

Start a comparison only when a named consumer is blocked by the current
route. Require checked primitive and representation laws, reproducible
implementations, an independent baseline and an estimate with a stopping
threshold. Add a suffixed [checklist item](../../PLAN.md#checklist-conventions).
Use pinned Sail or qualify its replacement under the [whole-system contract](../extensions/unified-source-contract.md).

## First-release qualification and adoption

Assess the [bounded first release](../language/first-release.md#release-boundary) along three dimensions.

| Decision | Acceptance and stop rule |
| --- | --- |
| Technical feasibility | Prove the primitive and representation laws and connect a useful component to its source at the declared endpoint. If a law is missing, no legal entry state exists or the investigation runs out of budget, name the blocker and stop dependent work. A weaker endpoint cannot pass. |
| Recurring developer value | Freeze tasks, baseline and benefit criteria before the trial. Measure authoring, annotation, review and repair separately for an independent client, contract change, representation change and refactor. Count manual rewrites and repeated proof work. Record diagnostic and checking latency, resource costs and unsupported patterns. |
| Product adoption | Require an independently reviewed benefit and acceptable recurring costs within the target limits. Account for setup, shared maintenance and each client. State the workload and uncertainty behind projected savings. The first two clients need not recover every foundation cost. |

Preserve correctness, authority, confidentiality, promised termination and
progress, and hard admission limits. Compare performance on the same target
at the same endpoint. Trade size, cycles or reserved space only within a
separately reviewed budget. Report regressions for each case and measure.
No average can excuse a safety failure or an exceeded hard limit. Performance
decisions require target data.

Before the trial, freeze the workloads, evidence requirements, target limits
and benefit thresholds for release adoption. The bounded-copy trial has a separate
rule for **expansion beyond two clients**. Those clients must already show
[net savings](#accounting-and-decision-thresholds) after paying their share
of setup and maintenance.

### What a caller can prove from the public contract

Before building, the held-out client author records legal inputs and resource
permissions independently of the provider's preconditions. Also record
observable results on each exit, a distinguishing input and provider choices. Weaken one law so that two
outcomes become possible on a legal input. The independent expectation must
reject the wrong result and the original proof must lose its guarantee.
Restore the law and replay. [Wrong-store case](#change-and-weakening-probes)

To check compatibility, prove that every previously legal call still meets
the preconditions and every reachable exit preserves the promised values,
resources, effects and termination. Test a change that excludes an old
witness. For example, a new four-byte minimum would exclude a three-byte
packet with a disjoint writable eight-byte destination. The caller would
lose the guarantee of a framing error.

Build the caller using only published laws and computational definitions.
After a private representation change, renew the locks and artifact evidence.
Record [provider proof repairs](#representation-transfer-comparison),
caller edits and any private facts learned. Credit reuse only if the original
caller and proof still pass unchanged.

### Reviewing a public contract change

Diff locked interfaces and evidence by changed claim and affected caller. Record gained and lost premises, results, authority, effects, leakage,
progress and bounds. Show transitive assumption changes and paths, including trusted foreign dependencies added behind an unchanged signature.

The source comparison binds each solver-trusted obligation to the authored
declaration containing its source location. Changing that declaration's
syntax appears as a removed assumption and an introduced one, even when the
public contract and normalized obligation name still agree.
The ledger names the fully qualified authored declaration for assumptions
owned directly by a public declaration. Trust expansion on an unchanged
public declaration remains visible when the same comparison adds or changes
other public declarations.

The ledger also compares the foreign, environmental and project assumptions
declared in locked package inputs. It records each assumption's kind, name,
provenance, owning package, dependency path and declaration scope. A new
premise, a change of provenance or a broader scope counts as expanded trust,
even when the frozen caller replays against both releases. Narrowing a
package-wide premise to a declaration preserves its prior coverage there.
Selectors resolve against declarations in the owning package. An unresolved
selector or malformed assumption input refuses the comparison.
For declared assumptions the comparison retains every dependency path.
A new route, symbol, ABI, implementation digest, callback, owner or clause
requires review even when all public signatures stay fixed. Check the
candidate separately under the caller's
[foreign grants](../extensions/assurance-profiles.md#root-approval-for-foreign-dependencies).
The caller must renew grants for changed package instances even when the
declared premises themselves are unchanged.

Prove [prior caller obligations](#what-a-caller-can-prove-from-the-public-contract) at the claimed endpoint. Discharge new premises from prior
assumptions with checked evidence or leave them open. Apply [API evolution rules](../language/first-release.md#public-api-evolution) to intentional
changes, including directional semantic contract-diff verdicts and the
[`--freeze-contracts` audit gate](../tooling/authoring-tools.md#compiler-commands-and-publication)
when locking existing public specifications during implementation edits.
Independent review checks for weaker behavior even when compatibility checks pass.

The locked package comparison accepts frozen caller bytes through
`--client-source` or a module selected by `--client-module` whose exact bytes
agree in both locks. If the source names a locked module in either build, its
bytes must match that module. A `--client-rocq-check` needs either form of caller
input. The replay record identifies the common source and optional check by
digest. A source-verified compatibility verdict requires successful Rocq and
`rocqchk` replay of the selected caller or caller-domain witnesses. An authored
comparison without such a replay reports `review-incomplete` when it finds no invalid input,
breaking change or trust-policy violation. The verdict covers the obligations
exercised by the replay. [Package comparison command](../../tools/README.md#commands)

When an authored prior postcondition changes or disappears, the comparison
checks that the frozen caller's generated proof uses that clause from the
resolved opaque declaration. The candidate caller must replay against a
postcondition of the same declaration. A successful call or an unrelated
proof leaves review incomplete. The report identifies the used and uncovered
clauses by their one-based order within each declaration's `ensures` clauses.

For [named clauses](../language/reference.md#contracts), `diff-contract`
also lists `named_clauses` and the locked comparison includes them under
`contract_diff`. Each entry pairs a declaration, role and clause name with
its old and new one-based positions within that role. A missing position
marks an addition or removal. A moved clause retains its authored predicate.
An edited predicate appears as changed even if it also moved. The names
help locate changes while the full contract comparison and caller replay
still determine compatibility.

Each changed precondition needs an admitted caller-domain witness for its
declaration on both sides of the comparison. The witness makes a direct call
to the resolved public declaration, and the comparison records its module on
each side. A witness given as an expected refusal must be refused by both
versions. Admission by either version fails the expectation and blocks a
compatibility verdict.

The comparison reports the first contradictory entry requirement for each
affected public callable, with its declaration, source location and release.
A private helper's empty domain and an impossible postcondition antecedent
remain available as authoring diagnostics.

Exercise both kinds of change across two clients.

- Keep the valid short-packet input and test two changes to the validator's
  preconditions. Requiring four readable bytes removes the short-input witness.
  Contradictory entry bounds eliminate all legal inputs. Both changes fail
  compatibility with the old contract. [Packet validator](../language/first-release.md#first-slice-qualification)
- For the importing client, keep reachable exit witnesses and a wrong result
  that a weakened promise admits. Replay with the provider opaque. Replace
  one discharged premise with a declared external assumption and check that
  the review names the assumption, the affected claim, and the violated policy.
  Then restore the original proof and assumptions.

#### Reusing a retained caller proof

For an unchanged caller and contract, retain one caller proof and the pins of
its exact subject. Check each implementation under its own lock and supply its
conformance proof when instantiating the retained caller theorem. Replay the
same caller proof bytes for both bindings. Report the caller and contract
identities, each provider's lock and proof identity, and the kernel assumptions.
The [retained caller trial](../tooling/elaboration-prototype.md#retained-caller-proof-trial)
checks this at the source-verified endpoint. Deployment requires fresh
[exact-image evidence](compiler-route-contract.md#equivalent-artifact-endpoint)
for each new native realization.

#### Reusing a compiled caller

Freeze one caller object, its checked proof, and a public ABI that hides the
provider's private layout. Bind two separately checked providers to that ABI.
Record the unchanged caller object and proof identities, each provider's
object and evidence identities, and the resolved call destinations in both
images. Verify the ABI, layout and relocation obligations for each link under
its target and context premises. Refuse an incompatible ABI, a changed call
destination, and a receipt for the other image. Each installed image must earn
its own [exact-artifact admission](compiler-route-contract.md#equivalent-artifact-endpoint).

When specialization copies a provider into a caller, keep that dependency
even if no call relocation survives. Compare the resolved provider and the
body used at each site. A change can leave the opaque caller proof valid
while requiring fresh code for the caller that copied the body. The
[Stage 0 replay](../extensions/unified-source-contract.md#reusing-optimized-callers)
checks this distinction before machine code generation.

The [retained native caller trial](../../tools/README.md#retained-native-caller-trial)
checks the separate-compilation boundary on the host. It compiles the frozen
copy-service observation client once, cold-replays the HoldFast sources for
two `RingHeader` layouts, and runs the caller against both native links. The
report binds the objects and images and checks the direct calls against the
object relocations. The deployed proof and purecap ABI are obligations of the
target trial.

The [settings trial](../tooling/elaboration-prototype.md#settings-table)
uses the same host call checks for an independently authored HoldFast caller
and its lookup wrapper. It retains the caller proof and three host objects
while changing the private sorting network. Both links must resolve all
four imported calls at the original offsets and pass the same byte, access
and lookup observations.

### Cost of the verified abstraction

Match the handwritten baseline's behavior, guarantees, resource bounds, target, ABI and backend. Trace surviving checks, failure branches, copies and
allocation to lowering and the [admitted image](compiler-route-contract.md#equivalent-artifact-endpoint). Review lowered calls and inlined bodies. A
proof-only argument, stored witness or branch fails erasure.

Report code bytes, stack, peak storage, traffic and cycles on agreed exit paths using instruments or checked bounds. Charge proof checking to
developer effort. Apply frozen thresholds once equivalent baseline and target measurements exist.

For [verification at a source site](../tooling/tooling-protocols.md#verification-at-a-source-site),
compare the reported proof and compiler decision with independent observations.
Use `SlotIndex(64u32)` in the [copy service](../../examples/copy_service.hf).
With mask 63 the masked value is zero and the guard holds. With mask 127 the
value is 64 and the fallback returns zero. Both results meet the contract.
Check which branch is reachable in each version, then check the corresponding
lowered operation. Equal output bytes alone cannot distinguish the paths.

### Packed bitset qualification trial

A [bitset design comparison](https://willcrichton.net/notes/verus-lean-bitset/)
motivates a conditional held-out exercise of packed machine words, erased
dependent bounds and in-place iteration. Use this fixture when the represented
[scalar](../../PLAN.md#q25aw), [ownership](../../PLAN.md#q25ay) and
[lowering](../../PLAN.md#q25az) producers support a named consumer that needs
these operations. Freeze the contract, independent baseline, relevant evidence
endpoint, bounds, budget and stop criteria under the
[commissioning prerequisites](#comparison-prerequisites). This adds neither
a release gate nor a third adoption client to the packet and copy-service
trials. Missing support remains a named blocker for this trial, not a reason to
expand the release.

Freeze an independently reviewed extensional set model over the finite domain
`[0, domain)`, the admitted inputs, public operations and their observations
before adaptation. For the packed provider, prove that the represented word
count is the ceiling of the domain divided by the fixed word width, each
initialized word corresponds to membership of the indices it covers, and all
padding outside the domain is zero. Prove representability
of word counts, byte extents, indices, and allocation or storage requirements;
do not rely on a possibly overflowing addition before ceiling division.
Distinguish a maximum arithmetic input from a feasible storage witness.
Use reusable machine-word and quotient/remainder lemmas with checked
arithmetic and bit-operation semantics. In particular, do not shift by the
word width when treating a domain that ends at a word boundary. Keep runtime
lengths that drive computation and erase bounds evidence. The representation
remains private to the provider.

Require empty construction, membership, insertion and subset testing to agree
with the frozen set model. Prove equivalence of wordwise and extensional
subset tests using the padding law. Use a destination with exclusive access
and a disjoint shared source for union over equal domains. Equal word counts do
not imply equal domains (for example, domains 1 and 64). Prove domain
equality separately; self-aliasing is outside this contract. In a single
pass, union updates the destination in place to model the set union of the
two entry values, preserves both domains, the source and the unrelated frame,
restores every borrowed element loan, and reports a change if and only if the
abstract destination set differs from its entry value. Prove that bitwise OR preserves
zero padding and keep unaffected invariant conjuncts active under
[selective lifting](../language/reference.md#contracts). Establish the
initialized extent and padding invariant on every return. Compare the
idiomatic paired iteration (lending each mutable destination word alongside
its shared source word) with a matched indexed loop. Require checked
prefix/suffix, footprint and restoration laws, using the existing
[iteration contract](../language/first-release.md#sequence-models-and-iteration).
Record unsupported paired iteration rather than assuming every iterator
composes or replacing it silently with indexing.

Freeze legal witnesses including empty, duplicate insertion, equal, proper
subset, disjoint and partially overlapping sets. At 64-bit word width include
domains 0, 1, 63, 64 and 65, with members at the final legal index and
across word boundaries. Cover the largest arithmetic domain and
representability boundaries symbolically, without enormous concrete
allocations.
Exercise malformed padding, mismatched domains, out-of-range indices,
overflow, a shift by the word width, overlapping storage grants and
uninitialized words as negative neighbors at the intended invariant,
precondition or representation boundary.
For admitted calls, independently reject a wrong change flag, a missing word
update, a padding mutation, an unrelated write or a lost restoration. A false
precondition must not pass the proof by removing a legal witness. Follow the
existing [capacity-invariance gate](../language/first-release.md#qualification)
for represented storage and proof/certificate structure rather than unrolling
one proof per element.

Audit the cost of proof and abstraction using the
[proof review and replay rules](#proof-search-and-replay-under-change) and
[measurement protocol](#measurement-record-and-sampling). Freeze a private
representation change and replay the same opaque caller proof with renewed
provider conformance and artifact evidence under the
[retained caller protocol](#reusing-a-retained-caller-proof). Use the same
public membership and union laws; do not require callers to know the packing.
For an eliminated bounds check, trace its discharged proof to the actual
operation; record surviving redundant checks and retain checks still required
by representation or admission. Compare proof-only edits for equality of the
erased executable and inspect actual lowering, representation layout, storage
traffic, traversal count, allocation
and remaining checks against the matched single-pass baseline. Require the
packed union to introduce no auxiliary allocation, boxed elements, second
traversal or runtime proof witnesses; report any regression. A source proof or
host execution does not establish those costs at the
[exact-artifact endpoint](compiler-route-contract.md#equivalent-artifact-endpoint).
Report costs and benefits only at matched
[evidence endpoints](#review-and-evidence-endpoints); apply the
[cost-of-abstraction contract](#cost-of-the-verified-abstraction)
with frozen thresholds, not a claim that Lean or Verus has matching target
assurance.

### Representation-transfer comparison

Start with a pure representation that a client needs. Use standard Rocq
relations, explicit transport lemmas and generalized rewriting as the
baseline. Freeze the public laws, baseline and repeated steps before
comparing automation. Reprove the laws for the new representation and
replay the generic caller proofs unchanged. Measure handwritten transport,
generated terms, review and repair separately. The foundation still owns
CHERI memory, ownership and primitive laws.

Consider an external tool only for recurring work that the baseline shows
can be automated. First budget its dependencies, port, license review and
maintenance in a new checklist item. The tool must work with the locked
prover and its assumption policy. Generated proofs must establish the same
relations and client laws without strengthening preconditions or weakening
results. Set maintenance targets before the trial. Stop the trial and
keep the native transport and checked lemmas if the budget runs out,
compatibility or assumptions remain unresolved, or the tool misses those
targets.

#### Bounded FIFO ring trial and disposition

The [ring proof](../../tools/rocq/proof_transfer_trial.v) replaces a list
with a circular array, head and count. Both representations must preserve
FIFO order, the element count and refusal when full, under the same
preconditions. The [trial](../../tools/toolchain/proof_transfer_trial.py)
compares explicit Rocq proofs with HoldFast's
[QuotientTransfer](../extensions/quotients-relational-sessions.md#surface-quotients-adaptt-and-trocq-transfer).
The [results](completion-log.md#q25cg-trial-representation-proof-transfer-automation)
record proof sizes, assumptions and negative controls.

Keep the explicit proofs as the baseline and use `QuotientTransfer` for
parametric transfer. It needs no extra axioms or plugins. The external
CoqEAL and Trocq plugins require dependencies outside the
[locked environment](../../tools/opam/rocq.lock). The
[trial tests](../../tools/tests/test_holdfast_proof_transfer_trial.py)
check that both stay out of that environment.

## Clients and baseline evidence

**P (parser destination initialization)** fills a fixed destination and checks
a ring descriptor copied into it once. **S (private service staging)** is the
held-out client. It copies from a disjoint source into private storage.

The [FreeHold foundation map](https://github.com/symbiogenesis/FreeHold/blob/main/docs/hardware/cheri-foundation-map.md)
identifies producers, representations and gaps. [DescriptorCheck](https://github.com/symbiogenesis/FreeHold/blob/main/tools/bedrock2-lowering/DescriptorCheck.v)
models the read-only header check. [CopyRingService](https://github.com/symbiogenesis/FreeHold/blob/main/proofs/CopyRingService.v)
models the number and extent of reads abstractly.
Before starting, obtain runnable byte-copy baselines at the declared endpoint,
checked CHERI byte and resource laws and the actual ring and staging
declarations. Freeze revisions and digests. Mark missing inputs `unavailable`.

### Freeze and independence

Name the experiment author, baseline author and a reviewer independent
of the implementations and oracle checks. Follow the [licensing rules](../../COPYRIGHT.md#terms-this-tree-does-not-carry)
for incorporated tools.

- For P, freeze the operational definition, expected behavior, implementation,
  theorem statements and assumptions before adaptation. The baseline author
  works independently of generated output and logs effort as work proceeds.
- For S, freeze and hash the interface, generic theorems, concrete instance
  and qualified environment before adaptation. If S influenced the design,
  treat it as a development client. Choose a new held-out client, owner,
  baseline and budget and obtain independent review before measuring.

## Operational subset and observations

Use terminating, sequential byte operations with a fixed destination capacity,
runtime length, erased bounds proofs, explicit failures and a scoped callback
loan. Give each candidate one executable definition and review its behavior
independently. Track the inputs needed to regenerate code, representations
and proofs.

Keep runtime lengths and discriminants. Use the admitted CHERI semantics
to define byte order, word widths, overflow, capability provenance, bounds,
permissions, initialization, layout and how each owner's data maps to bytes.

Fix the capacity `C` and the stable extent of the readable source. Require
exclusive access to the destination and disjoint source and destination
ranges. Check capacity, indices, lengths, relative bounds and possible
overflow, including for symbolic inputs. Derive target inputs from the
frozen owner so that layout constants have a single definition.

### P: composed positive client

Give P one executable definition and one theorem covering all four steps.

1. Enter a scoped callback with the destination owner, stable permission
   to read the source and runtime length `n`. Check `n` against the source
   extent and `C` before reading the source, indexing the destination or
   computing a pointer.
2. Fill the destination with zeros, even if the length check failed.
   Invoke a total, reusable callback once per destination byte. It returns
   zero, captures only stable public values and has no competing destination
   loan, allocation or external effect. Prove capture and write permissions
   separately.
3. If the length is invalid, return the declared failure without reading the
   source. Otherwise copy the source prefix once and check the descriptor
   using only the private copy. The receiver checks the session table.
4. Return the initialized owner exactly once. Success also carries `n`
   and its bound witness. Failure carries evidence of the error. End the
   loan on both paths and preserve capacity, the source and unrelated memory.

An invalid length leaves the entire destination zeroed. An admitted length
leaves the copied prefix followed by zeros, even if
`Descriptor.descriptor_check` rejects the header. Resolve any differences
in failure-path writes before freezing the trial.

P covers destination initialization (R-05-124), receiver validation
(R-12-012a) and selected descriptor encodings. It excludes the full parser,
session validation, cross-compartment initialization, Byzantine peers and
atomic snapshots.

### S: held-out staging client

Apply the frozen disjoint-copy interface to private staging. For the
baseline, fix M7.1's lifetime, capacity, initial state, result and exact
failure status against `svc_op_record`. The statement artifact leaves
these open.

Freeze the payload extent `d` separately from storage capacity `C`. Prove
`d <= C` and test both limits. Spare storage never increases the permitted
payload. Start with an initialized destination and return its owner on
both paths.

- For an admitted length, copy `n` bytes. Preserve the destination suffix,
  the source and unrelated memory. To test `copy_once`, keep the first
  source prefix fixed and vary a later image. The result must match the
  first prefix.
- For an invalid length or extent, refuse without reading the source or
  writing the destination.

Adversarial atomic snapshots, concurrent single-producer/single-consumer
queues, publication, notification, cancellation, DMA and revocation each
need separate evidence.

Compare each client with its own baseline. P initializes its destination
and S receives an initialized one. The generic theorem must cover both
without relying on client-specific CHERI facts.

## Selected composition and rejection cases

Test every row together in P. If any mechanism is missing, mark the trial
unavailable until someone owns and estimates the missing work. Testing the
features separately cannot establish that they work together.

| Interaction in P | What must hold | What must fail |
| --- | --- | --- |
| Stable indices and erasure | Keep runtime `n`, fixed `C` and the result tag. Erase the `n <= C` witness. | The phase check rejects branching on erased `n`. Changing the bound invalidates the old witness. |
| Mutation and dependency | Fill and copy preserve shape and invalidate facts about the old contents. | The representation or postcondition check rejects a payload justified by a snapshot taken before the fill. |
| Scoped loans and results | Both branches end the loan and return the full owner. | The escape and restoration checks reject an error that returns the loan or omits the owner. |
| Callable reuse, effects and count | Invoke the zero callback at every index with permitted captures and no external effect. | Usage checks reject a second call to a consuming function. Effect checks reject a hidden destination write or allocation. Disjointness checks reject a capture that aliases the exclusive output. |
| Typestate and branch joins | Fill initializes every byte before either exit. Each result carries its own bound or status facts. | Initialization checks reject reads or claims of initialization for skipped bytes. The branch postcondition rejects a success claim on the error path. |
| Name and instance resolution | Local renames, qualified buffer operations and unrelated imports preserve the resolved constants. | A change of representation or effect instance must preserve meaning or report ambiguity. |
| Dependent computation and automation | Compute bounded cases, replay equation lemmas and audit the exact transitive assumptions. | The assumption audit rejects global uniqueness of identity proofs (UIP). Completeness checks reject open obligations. Evaluation must expose any concrete term that fails to compute. |

Use the locked prover's rules for definitions and conversion. Equality
proved for the selected decidable index is allowed. Global axioms are
forbidden. Saved proofs must replay without the search service.

The pilot excludes straight-line borrow inference, loans that outlive
a callback, inferred disjoint-field or nested reborrows, resizing,
suspension, cancellation, handlers, concurrency, general grades and a new
frontend. The [core design](../language/core-design.md) covers broader
mechanisms. The source proof makes no claim about general isolation,
observation policy or leakage across binaries. The sequential model says
nothing about SPSC, DMA or atomic snapshots.

### Expected behavior, witnesses and mutations

Before the proofs begin, an independent reviewer sets expected bytes and
status from the contract and format. Use legal entry states to exercise
the following cases.

- Try empty, one-byte, full and `C + 1` inputs. For S also try `d` and
  `d + 1` with spare staging space. For P cover every operation variant
  and truncate the input at each field position.
- Try the last valid and first invalid indices. Use malformed tag,
  direction, content and optional-deadline discriminants and an invalid flag.
  Give different byte positions distinct values to expose swapped accesses.
- Test relative offsets and lengths at the receiver's boundaries and check
  for word-size wraparound. If an input is too large to run, keep its
  proof case and report execution as unavailable. Do not shrink it.
- Give the destination an initial value distinct from the source. Include
  nonempty surrounding frames, adjacent disjoint ranges and rejected overlap.
  Check source and frame bytes on every exit.

Prepare valid mutations that store the wrong byte, shift a boundary by one,
omit a fill, return the wrong failure result or use a second image. Each
must reach the intended check. Distinguish malformed or unbuildable inputs,
intended rejections, unrelated failures, timeouts, unsupported cases and
survivors. Any survivor fails the trial.

Use the [oracle, seed and QuickChick procedures](https://github.com/symbiogenesis/FreeHold/blob/main/tools/README.md#the-three-generators-and-what-each-answers)
where supported. Review the specification independently. Keep test guards
out of theorem premises and name the theorem for each guarantee. Removing
a frame theorem while retaining operation laws must fail P. Profile flags
and source ownership alone cannot establish isolation.

### Change and weakening probes

1. **Tighten P's bound.** Start with `C > 0` and a legal `n = C`. Change the
   maximum to `C - 1`. Before repair, old claims and cached feedback must
   fail or be marked stale. Review the expected results again, regenerate
   them and renew source, representation and artifact evidence. Record all
   edits. Make the same change to the baseline before comparing repair costs.
2. **Weaken S's result.** Drop equality of the copied prefix. Keep bounds,
   initialization, frame and status. A wrong store now satisfies the contract
   but must fail the independent check on distinct bytes. If it passes,
   record a specification gap and reject the trial. A complete memory-safety
   proof on legal inputs would still permit the wrong data.
3. **Preserve behavior.** Rename a local, extract a helper, add an unrelated
   import and change an instance's private representation. Prove the changed
   instance laws and replay the generic theorems unchanged. Distinguish
   replay of a saved term from a new search. Record the seed, limit and
   reconstructed proof for new searches.

Changes to source maps, constants, representations, contracts or dependencies
invalidate the affected evidence even if the goal text stays the same.
New holes, admissions or undeclared assumptions fail R-05-018a and R-05-018b
under exact R-05-163.

## Measurement record and sampling

Generate a report from the machine logs and retain the raw logs, units,
predicates, instrument revisions, and uncertainty. Use `unknown` for missing
values and `n/a` for inapplicable fields. Record zero when the evidence
establishes zero.

| Record family | Required identity or observation |
| --- | --- |
| Trial | Contract/review revision, P/S identity and development/held-out status, named authors/reviewer, entry decision, case selection |
| Source | Baseline/candidate source closure + commit; operational def + independent behavior; representation/erasure; source maps, resolved names, elaboration/desugaring, imported contracts |
| Proof | Rocq/library/plugin versions + config; interface/instance digests; theorem constants + transitive assumptions; batch, assumption, `rocqchk` evidence; search seeds/limits |
| Target | Profile, pinned Sail term/config; compiler, optimizer, assembler, linker, composer versions/flags; ABI, link context, layout; memory classes/slots; final image + evidence digests |
| Effort | Event records (setup, learning, authoring, review, failure diagnosis, regeneration, proof repair, shared maintenance); diffs across source/contract/glue/proof; duplicate executable tracking |
| Host measurements | Diagnostic latency; cold and warm batch/kernel replay elapsed, CPU, max RSS; worker count, machine, cache state |
| Target measurements | Per-case code bytes, stack, peak storage, alloc/runtime support, memory accesses, target cycles with derivation/instrument |
| Decisions | All positive/negative outcomes, first failed obligation, mutation class, change invalidation, spec-gap status, endpoint cost comparison, decision |

Record events in UTC order with monotonic intervals. Include `actor`, `owner`,
`category`, start and end, and `id`. Pause authoring time during unattended
builds, count diagnosis separately and avoid double-counting overlaps.
Log every agent attempt and the integrator's review.

- Observe authoring and held-out adaptation once. Keep the original logs.
  Repetition would give the author advance knowledge.
- For batch timing, run once cold, warm up once without reporting that run,
  then run five times warm. For diagnostics, repeat the positive, edited and
  negative cases five times, alternating workflow order.
- Report raw durations, nearest-rank p95, median, maximum and environment
  IDs. Rerun only interrupted rounds and label both attempts.
- Time diagnostics from edit completion to feedback identifying the first
  unmet obligation in that source. A `stale` or `unfinished` result settles
  nothing. Keep `timed-out` even if an older success is cached.

For a performance comparison, publish the commands for both sides and
the inputs needed to rerun them. Run both on the same machine and check
their outputs and observable effects against the same independent
expectations. Keep failures and slower cases visible alongside raw samples,
memory use and code size. A wrong result invalidates that comparison.

Name the work inside the timer. Match API behavior, allocation policy,
enabled instructions, worker counts and cache state, or identify the
difference being measured. The [checksum trial](../language/first-release.md#checking-a-generated-schedule)
distinguishes single-threaded implementations from parallel runs.
The [tracing benchmark](../tooling/pure-prototype.md#bounded-compiler-traces)
times translation, which is only part of an edit and build cycle.
Attribute results to the measured implementations. A claim about a
language feature needs a control that isolates that feature.

Record acceptance and authoring effort separately from timings. Compare
C#/Dafny and Rust/Verus only for matching bounded algorithms and behavior.
Log unsupported features, manual restoration and the endpoint reached.
At a weaker endpoint, compare only navigation, source locations and latency.
These comparisons require no new installation, port or language server.

For the [lower-bound example](../language/first-release.md#public-standard-library),
measure `LowerBound` over sorted `Span<i64>` and `Span<usize>`. Include
overflow in `(lo + hi) / 2` and the off-by-one error `hi = mid - 1`.
Record the ratio of specification lines to proof lines, agent repair attempts
and the effort spent on borrowing, argument modes, missing bounded-range
lemmas and explicit proofs.

### Proof search and replay under change

Before editing, freeze the enabled checking tiers, solver settings and limits
on inference, search and kernel replay. Apply the same limits to candidate
e-graph tools, the in-tree SMT checker and the Rocq proof harness. Replay with
search disabled and audit the resulting assumptions. When a limit is exhausted,
report the open proposition, source site, local facts and limit. Record latency,
remaining goals, proof changes and fresh replay time. Hosted applications set
their own limits. The copying pilot has fixed thresholds.
[Checking tiers](verification-strategy.md#layered-proof-and-staging) ·
[Proof harness](completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness) ·
[Pilot thresholds](#accounting-and-decision-thresholds)

Review generated and handwritten proofs for maintainability as well as
discharge. Preserve the independently reviewed public contracts and intended
executable abstraction: avoid inlining, redundant copies of operational
definitions, flattened iteration, or additional runtime work solely to make
search succeed. Keep the independent behavior specification distinct from
duplicate operational code. Allow justified refactors preserving the frozen
behavior, evidence and resource bounds; record every such rewrite and its
justification, review effort, additional annotations, reused versus
repeated proof facts, and proof/implementation edits under the change probes.
Keep general lemmas at their semantic owner, with explicitly scoped automation
and controlled unfolding; local proof facts must retain their establishing
path and dependencies. Automatic context enrichment proves facts from
existing authority and valid snapshots, never creates a loan or permission.
Report goals with meaningful local hypotheses and source locations rather
than requiring the author to reconstruct the search context. Review AI-suggested contract edits independently, and charge all agent
attempts, discarded proofs and human review to discovery and repair. Passing
kernel replay is necessary but does not replace this review.

For the packet and independent package trial, track per-goal discharge methods, consumed defs/instances/assumptions, replayable certificates, and exact source/target/checker bindings, exercising:

1. Replay saved evidence cleanly with search off; log certificate replay separately from proof discovery.
2. Change a semantic dependency while preserving goal syntax: show staleness pre-replay; replaying an old certificate for a different proposition must fail at that obligation (cached success flags prove nothing).
3. Exhaust automatic search on a provable goal; insert the missing lemma at the reported site and replay within the same limit.
4. Reprove a private provider representation preserving public laws and recheck the unchanged caller; report rediscovered vs replayed proofs and per-side repair effort under [invalidation rules](../language/core-design.md#typed-holes-and-invalidation).

For [affected checks, proofs and tests](../tooling/tooling-protocols.md#selecting-affected-checks-proofs-and-tests),
freeze the expected dependencies before each edit. Compare the preview with
that inventory and compare the resulting diagnostics, proof goals and test
outcomes with a fresh run on the same inputs. Seed failures in the changed
dependencies, including a provider behind an unchanged signature. A missed
failure disqualifies the selection rule. Record extra work and edit latency
separately. Keep cold replay independent of the preview.

#### Locked lookup feedback rehearsal

Start each edit from a passing [lookup exercise](../../examples/lookup/README.md)
and freeze the expected [case selection](../tooling/tooling-protocols.md#selecting-affected-checks-proofs-and-tests).
Generate a fresh lock for each edit. Separately check that the original lock
rejects changed bytes. Use the [settings controls](../../tools/tests/test_holdfast_settings_lookup.py)
for both provider edits.

| Edit | Expected result under the new lock |
| --- | --- |
| Remove only the sortedness premise from `Locate`. | Identify the missing premise at the call to `Search.LowerBound`. |
| Switch to the other private comparison order in `Sequences.PairedSort.Sort`. | Recheck the provider and replay the unchanged caller without added assumptions. |
| Remove the strict prefix guarantee from `LowerBound`. | The caller can no longer [prove the first match](../tooling/elaboration-prototype.md#settings-table) even though the search body is unchanged. |

Deliver a [late success](../language/core-design.md#typed-holes-and-invalidation)
from the baseline after each edit and require it to stay stale. Explain each
rerun or skip. Compare selected results with an independent clean run on
the same inputs. Reject any missed failure or disagreement in source sites,
goals or outcomes. Restore the original bytes and lock and run both
[cases](../../examples/lookup/holdfast.tests.template.toml) offline. A skipped
case earns no verdict.

Follow the [sampling protocol](#measurement-record-and-sampling). For each
client and failing edit, include lock renewal in the time to the first useful
diagnostic. Compare that p95 with the [pilot's two-second target](#accounting-and-decision-thresholds)
for reference only. Time selection, checking, proof search and kernel replay
separately, retaining cold and warm results. Record human review and agent
attempts apart from machine time. This rehearsal supplies no verdict for the
[installed first hour](../../PLAN.md#q25hn), packet validator or independent
copy service.

Run `python tools/run.py holdfast-parser measure-lookup-feedback` from the
checkout to collect the [rehearsal report](../../tools/toolchain/lookup_feedback.py).
Both clients use the [standard test runner](../tooling/testing.md#select-tests-and-report-results).
The selected client saves a passing baseline and runs affected cases.
The fresh client runs the full suite in a new directory without that baseline. Both rerun
the native case because its harness has untracked preprocessor inputs.
The proof case depends on each changed module and the lock. A failed
declaration graph forces a component recheck. The stale control submits a
session result bound to the passing proof report and original inputs before
and after changing each source. It tests withdrawal independently of lock
renewal. Use `--smoke` for one pair per edit without timing estimates.

Keep the full JSON output. Each pair alternates which client runs first.
Elapsed time starts after writing the edit and includes relocking. The
single worker times nested calls exclusively. Selection excludes separately
timed profile checks, checking and proposition search. Replay includes live
Rocq compilation and kernel checking with both intervals also reported
individually. Cold means the first replay of the edited proof for that
client, followed by an unreported warmup and five measured repetitions.
Every replay bypasses verdict caches. OS caches are uncontrolled. CPU
includes child processes. Linux peak RSS values are cumulative high-water
marks for the process and its largest completed child. Human review and
agent activity require separate records.

#### SMT solver trial

Freeze the packet and copy-service obligations, premises, representations,
tool revisions, options, limits and decision thresholds. Record which goals
fall outside the supported quantifier-free fragment. For each eligible goal,
HoldFast generates a certificate for its in-tree Rocq checker. In a separate
comparison on the same formulas, cvc5 emits CPC proofs for Ethos and Alethe
proofs for Carcara. Z3 supplies a comparison verdict. Confirm counterexamples
against the original obligations. The WSL trial records each checker's results
and the exact tool and dependency versions.
[Supported fragment](verification-strategy.md#certificate-producing-smt) ·
[Trial results](completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) ·
[External tool inventory](../../THIRD-PARTY.md#q25fp-and-q25fe-local-wsl-development-tools)

Bind saved evidence to the exact source obligation, premises, semantic
dependencies, encoding, certificate and checker identities. Replay with search
disabled in the locked Rocq environment and audit the transitive assumptions.
Exercise a false neighboring goal, a certificate for an encoding with an altered
bound or word width, a changed dependency with identical goal text, an
unsupported rule or unresolved proof hole, and a timed-out search. Each control
must leave its obligation open at the expected site.

Report Rocq-accepted discharge counts, remaining goals by reason, proof search
and cold and warm replay times, certificate sizes, and manual proof effort.
Use the frozen thresholds and the cost of maintaining the exact solver and
checker closure to decide whether to offer an optional host tool. The
[first-release endpoint](../language/first-release.md#release-boundary) remains
independent of the trial and packaging decision.

## Accounting and decision thresholds

Freeze the thresholds before the run. A protocol change requires a new
trial identity and fresh runs.

| Measure | Acceptance threshold |
| --- | --- |
| Correctness and evidence | All positive cases reach the declared endpoint. Each negative case fails at the intended check. Reject any new assumption, acceptance of stale evidence or undetected weakening. |
| Interactive diagnostics | The 95th percentile of latency on the frozen edit sequence is at most 2 seconds. |
| Replay | Allow 10 minutes warm and 30 minutes cold. A timeout leaves the decision open. Repeated timeouts rule out adoption. |
| Recurring work on the held-out client | The candidate's upper bound is at most 90% of the matched baseline's lower bound, including learning, adaptation, review and probes. This margin accounts for recording uncertainty. |
| Full costs | Require conservative `NetSaved > 0` at the claimed endpoint. The two pilot clients must cover their share of setup and maintenance before expansion. |
| Native footprint and support | Keep stack and peak storage at or below baseline and all hard limits unchanged. Require no new allocation or runtime support. |
| Native code and cycles | Executable code size and cycles for each case must each stay within 105% of baseline. No hard bound may regress. |
| Selected optimization | Without separate review, neither cycles for any case nor total code bytes may exceed the unoptimized version. |

Account for all attributable work from initial qualification through P, S, and
the change probes at the claimed endpoint. Close the source ledger first, then
add measured artifact work. `NetSaved` is the total matched baseline effort
minus candidate effort, library establishment, shared maintenance, and concrete
instance work. Charge each cost once in the ledger below and credit only
measured consumers, targets, and edits. [Reuse criteria](verification-strategy.md#where-time-might-be-saved)

| Term or shared cost | Unique owner and treatment |
| --- | --- |
| Library/interface establishment `L` | Proof-tool qualification, interface design, initial learning counted once |
| Shared maintenance `M` | Common interface/tooling owner; client repair stays on client series |
| Concrete instance `P_j` | Concrete/foundation work counted once at consuming endpoint (investigation separate from implementation) |
| Baseline client effort `B_i` | Q2b (P) and M7.1 (S): matched source, proof, review, maintenance, baseline prerequisites |
| Candidate client effort `A_i` | Measured adaptation + maintenance incl. learning, integration, review (S shared adaptation counted once) |
| Representation, lowering and final evidence | Representation/lowering/optimization/artifact producers' evidence; artifact comparison pays own integration |

Report full setup, remaining work after the freeze and recurring maintenance
separately. Show how common costs are divided. Keep historical baseline
costs in the record and include outstanding work even when another team
owns it. Missing history makes the full setup comparison `unknown`.

Report attended human hours, summed agent hours, machine elapsed time, CPU
time, and calendar duration separately. Identify the trial series and evidence
endpoint for each claim. Compute conservative `NetSaved` from baseline lower
bounds and upper bounds on all costs deducted. If any bound is missing, report
`unknown`. Define how the trial counts duplicate executable source files and
changed operational lines. Accepted candidates have one executable implementation.

Reject integration if correctness or evidence checks fail. Missing an effort
or native target threshold rules out expansion at that endpoint. Retain
the component proofs. Missing logs, unsupported interactions or insufficient
timings leave the trial unopened or undecided. Never reduce estimates based
on projected future savings.

## Target and production artifact protocol

Choose a CHERI target and toolchain that can run both P and S under the
provisional profile and compiler requirements. Record revisions, options,
representation, ABI, code and data placement, memory classes, link environment
and schedule before comparing results. Every field is required.

Use identical targets, backends and environments for each manual and
generated pair, including rejected inputs. For optimization comparisons,
keep the unoptimized output and change only eligible optimization switches
on the same source. Use the [route comparison](compiler-route-contract.md)
when the backends differ.

Measure code bytes, stack, peak storage by memory class, runtime support,
allocation and memory and capability traffic alongside functional behavior.
Use a timing model for cycles. Instruction counts, host time and unqualified
counters cannot establish target cycles. Replay deterministic initial states
and check that results and cycles match. Worst-case execution time needs
exhaustive coverage or a checked bound. A sampled maximum or an overflow
proof alone is insufficient.

Require accepted workflow results, the applicable reviewed fault model and
[proofs for the exact artifact](compiler-route-contract.md#equivalent-artifact-endpoint).
Promote the exact optimized image that passed the tests, with current
source, validation, admission, resource and security evidence. Never
recompile, patch or rewrite the accepted bytes. Changes to bytes,
relocations, linkage or configuration block promotion until the affected
checks pass again. A digest establishes identity only.

Apply [Q1's limits](https://github.com/symbiogenesis/FreeHold/blob/main/docs/implementation/contracts/product-gate.md#2-the-limits).
Report `host_elapsed`, `target_model_cycles`, `fpga_observed` and
`silicon_measured` separately. Converting cycles to elapsed time requires
latency and operating-point evidence. Limit conclusions to the workloads tested.

## Review and evidence endpoints

Require legal entry witnesses, intended failures and frozen expectations that
reject wrong outcomes. **Source-verified** requires source proofs.
**Artifact-connected** adds checked lowering and linking to exact bytes.
**Production-qualified** adds admission, resources, security and target evidence.
Hardware refinement and silicon measurements have separate endpoints.

## Private linked queue trial

The [post-release trial](../../PLAN.md#q25ea) uses an independent FIFO client that enqueues owned values, borrows the front and dequeues. A full
enqueue returns the offered value and preserves the queue. Publish capacity, sequence and per-exit ownership. Use address-stable nodes with private
capability links. Prove the live chain models the sequence, the tail terminates it, live and free slots partition the pool, and front views borrow
live payloads. Head and tail may alias on a singleton.

Freeze empty, singleton, multi-node and full witnesses. Drain and reuse a singleton slot, then enqueue and drain multiple values. Check FIFO order,
returned ownership and the frame. Require a live front borrow to block removal and name both sites. End the borrow and repeat. A tail pointing to a
freed singleton must fail the invariant. Change slot order, reprove provider laws and replay the unchanged client.

Match capacity, guarantees, target and admission against an independent baseline. Under the [measurement protocol](#measurement-record-and-sampling),
freeze thresholds for loads, stores, branches, runtime calls, code bytes, peak storage, capacity checks, overhead and provider/caller effort.
Concurrent readers need a separate estimate and proof of delayed readers, ordering, linearization and quiescence. [Sharing and
reclamation](../extensions/interior-mutability.md#immutable-publication-and-reclamation)

<a id="two-phase-soundness-bug-containment"></a>

## Two-phase soundness bug containment and verifier hardening

When testing, differential checks, or red-teaming uncover a soundness defect in
elaboration, lowering, or proof auditing, HoldFast isolates emergency
containment from permanent fixes using a two-phase protocol (`holdfast-parser check-tripwires`):

1. **Phase 0 (fail-closed tripwire):** Register a canonical `Tripwire` entry in
   `tools/toolchain/tripwires.py` with a monotonically narrower refusal emitting
   `[PHASE0_TRIPWIRE:<bug_id>]` and a live negative regression test.
2. **Phase 1 (permanent fix and cleanup):** Land the root-cause fix and Rocq
   proof, add a single-guard mutation entry to
   `tools/toolchain/guard_mutation_catalog.toml` (`check-guard-mutation`),
   remove all `PHASE0_TRIPWIRE` stubs (`--mode phase1-cleanup`), and flip the
   regression test to positive verification.

Supporting release-hardening gates compose cleanly with existing locks:

- **Canonical golden spec closure (`spec-closure`):** Extracts and hashes public
  signatures, contracts, resolution declarations, and transitive private
  specification helpers while stripping implementation and proof bodies so
  pure code or proof edits yield zero diff and helper tampering fails `--check`.
- **Per-declaration obligations ratchet (`obligations`):** Tracks declarations
  across `uncontracted < deferred < assumed < runtime_checked < proven_conditional < proven`
  and fails `--ratchet` on tier drops, missing items, added conditions, or
  unproven growth.
- **Adversarial red-teaming and containment (`redteam`):** Evaluates untrusted
  submissions against pinned broken targets with private SHA-256 integrity
  snapshots and optional `bwrap` OS isolation (`tools/toolchain/sandbox.py`),
  scoring any bypass or defender mutation as `P0` and tainting unsandboxed runs.
- **Provenance-tagged verification statements (`statement`):** Labels every
  summary field as `receipt`, `sidecar-bound`, or `sidecar-unbound`, fails
  closed on bound-sidecar digest mismatches, flags tainted receipts unless
  `--passive` is passed, and rejects provenance or dual-kernel regressions under
  `--diff --no-regressions`.

### Dual-kernel replay

Pass the JSON output of [`check-minicic --dual`](../extensions/proof-automation-kernel-diversity.md#local-gallina-packages)
directly to `statement --dual-kernel`. The [replay contract](../../tools/toolchain/kernel_verdict.py)
records the root unit, SHA-256 of each supplied file and the independent
checker's source digest. For `checker_sha256.minicic` the producer hashes
the ordered filenames `minicic_checker.py` and `minicic_arithmetic.py`,
each followed by a zero byte and its 32-byte SHA-256, using the
[package digest](../../tools/toolchain/minicic_checker.py#package_digest).
When that checker accepts, the report also binds the
ordered dependency closure. Rocq then compiles those same bytes and
`rocqchk` audits the closure with an empty assumption allowance. A successful
replay records both executable digests.

The `holdfast-kernel-replay/1` report preserves both outcomes.

| Field | Possible outcomes |
| --- | --- |
| `minicic_status` | `accepted`, `rejected`, `unsupported` for features outside the profile, or `exhausted` for a resource limit |
| `rocq_status` | `not_run` when the independent checker did not accept, `accepted`, `exhausted` for a timeout, or `failed` for a compilation, tool or audit failure |

Only two acceptances yield `agreed=true` and an accepted dual report.
Unsupported inputs and exhausted budgets leave type correctness unresolved.
Rendering and comparison validate the [outcomes and closure](../../tools/toolchain/kernel_verdict.py#validate).
An embedded Boolean summary must give both checker results and agree with
any supplied replay. Bind a sidecar by recording the SHA-256 of its exact
file bytes in the receipt's `dual_kernel_sha256`. Unbound reports retain their
provenance label. Comparison checks each statement digest and flags a lost
closure identity even when a Boolean summary still claims agreement.
The [threat model](threat-model.md#trusted-computing-base-tcb) describes what
the checks assume about the host and proof tools.
