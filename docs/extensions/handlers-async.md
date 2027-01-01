<!-- seo-title: Effect handlers and structured async in HoldFast -->
<!-- description: Read HoldFast's design for effect handlers and structured async, including one-shot continuations, child ownership, cancellation, and bounded cleanup. -->

# Handlers and structured async lifecycle rules

> Design for effect handlers and structured async beyond the
> [first-release subset](../language/first-release.md#release-boundary).

## Boundary and shared resource interface

The first release is synchronous. Select structured async for a named service
after the synchronous component and independent client qualify. Start with
sequential helpers and one structured child. The initial handler design uses
deep one-shot continuations, with explicit disposal when a continuation is
never resumed. Multi-shot and shallow handlers require a separate client and
measured benefit over bounded control flow.

Async computations can own dormant state, run sequentially or spawn structured
children. On FreeHold, lower them to a finite reaction graph with explicit
cleanup and poll sites. The lowering proves the exit, cooperative execution
and scheduling requirements in R-05-100, R-07-037a and R-11-006. Each operation
uses its declared authority and graph transitions.

### Interpretation commitment

The [frontend](full-language-review.md#frontend-admission) must relate
each source expression `e` to its interpretation `Interpret(e)`. Prove
capture, substitution, return, erasure and progress laws over the chosen
ownership and frame predicates.

Use the [graded resource interface](graded-foundation.md#resource-and-computation-interface)
for the stable telescope `Gamma`, use vectors `u` and `v`, dependency rows
and resource context `Delta`. Each of `Capture`, `Dup`, `Dispose`,
`Suspend`, `Transfer` and `Share` needs a resource law. A grade alone
cannot establish a memory predicate or supply an ownership token.

```text
Gamma ; u ; v ; Delta_in |- e : Exit(A, Delta_out)
  [captures C, loans L, effects E, source trace bound B, representation rho]

Capture(e, Delta_k, C, L, rho_k)
  records every transitively retained resource and its exit duties
Dup(Delta_k, rho_k)
  permits a represented clone and a separating resource interpretation
Dispose(Delta_k, reason, Delta_disposed)
  accounts for cleanup, erasure, terminal protocols and examined verdicts
Suspend(Delta_k, frame, lifetime, Delta_resumed)
  preserves stable storage, closed invariants and restoration at activation
```

Prove the separating split `Delta_in = Delta_run * Delta_k * Delta_frame`,
including suspended parent permissions and restoration debts. Each named loan in
`Gamma` needs its permission in `Delta`. Check `Dup` through nested closures,
handlers and stored continuations. Repeated invocations need fresh separated
`Delta_i`. Operation contracts state source event counts independently of
graded demand and target worst-case execution time.

The call-by-value rule evaluates an effectful argument once and preserves its
trace and resource transition. Multi-shot resumption repeats the captured
continuation under its own contract. [Graded application rule](graded-foundation.md#functions-and-application)

The [synchronous core](../language/core-design.md#loans-and-control-flow) embeds without capture or suspended frames, retaining ordinary returns, resource-indexed errors, and loan restoration (fallible cleanup and suspended loans need extra laws):

| Source | Result and transfer limit |
| --- | --- |
| [Soundly Handling Linearity](https://arxiv.org/abs/2307.09383v2), POPL 2024 | Relates continuation use to linear resources and exposes the soundness bug; pen-and-paper proofs, GPL-3.0-or-later Links fork, unmechanized. |
| [Affect](https://iris-project.org/pdfs/2025-popl-affect.pdf), POPL 2025 | Iris/Rocq semantic soundness over Hazel separating one-shot/multi-shot continuations (including mutable-ref storage); no verified checker/inference. |

The [strategy](../assurance/verification-strategy.md#effect-handlers-sharing-and-protocol-logics) surveys relational, stack-switching, sharing, and disposal logics; none proves this graded dependent CHERI combination or models preassigned immovable frames.

## Handler lookup, capture and return

Each effect signature specifies argument and reply representations, effect
permission, input and output resources and a resumption allowance. A one-shot
handler supplies a finite table of deep operations, an environment layout,
operation, return and disposal clauses and a transformation of results and
resources. Specialization fixes the tables, layouts and bounds.

Binding a handler introduces an instance capability. Contracts list the
capabilities a computation can use. Effect polymorphism quantifies over them.
Each remaining operation needs a caller-supplied capability or an injected
primitive. At a composed entry, an unhandled operation leaves an unresolved
obligation. There is no default service or runtime fallback.

An operation names its capability or uses the nearest lexical binding,
including effect-contract parameters. The capability identifies a
[frame slot and incarnation](#frames-child-ownership-and-reaction-execution).
Capture includes the hole and all intervening frames and handlers in `E`.
It runs none of their clauses or cleanup. Resumption restores those frames.
The chosen clause runs outside `E` and its handler, in its lexical environment.

A handler capability is a shared, duplicable loan. It authorizes only
`perform`. The running context supplies capture authority.

- Check operation, return and disposal clauses outside the scope of the
  handler's own capability and those bound by the body.
- Check the dormant computation passed to `spawn` with no handler capability
  in scope. Children install their own handlers. A continuation segment
  cannot cross to an outer handler.
- Track capabilities transitively, including through closures read from
  cells. Every capture must be in scope at use. Operation arguments and
  replies cannot carry capabilities bound by the body.
- An operation argument can lend part of the body's frames to the clause.
  Resolve the loan at `k`'s invocation frame and end it before resuming,
  cloning, rehandling or disposing. No clone, rehandler or reply retains it.

Effect-polymorphic handlers cannot intercept operations performed through
capability parameters. This preserves parametricity, enforces
[R-04-003](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-04-003)
and allows constant-time lookup regardless of nesting depth. The lexical
rules draw on [Zhang and Myers](https://doi.org/10.1145/3290318),
[System C](https://doi.org/10.1145/3527320) and
[Effekt's capture discipline](https://effekt-lang.org/tour/captures).
Simulation against Affect and Hazel's first-matching-handler semantics
remains a separate obligation.

| Source | Checked result |
| --- | --- |
| Zhang and Myers | Coq parametricity and logical-relation soundness for contextual refinement (closed label types/effects). |
| [Biernacki, Piróg, Polesiuk and Sieczkowski](https://doi.org/10.1145/3371116), POPL 2020 | Coq lexically scoped instances, open/generative semantics, and logical relations. |
| System C | Coq progress and preservation for second-class capabilities and boxes. |
| [De Vilhena and Pottier](https://doi.org/10.1007/978-3-031-30044-8_9), ESOP 2023 | Coq type soundness encoded into Iris separation logic (supports lexical handlers without requiring them). |
| [Handling Higher-Order Effectful Operations](https://doi.org/10.1145/3776678), POPL 2026 | Judgmental monadic laws for scoped and higher-order effectful operations (Yang & Wu). |
| [HMCFA](https://doi.org/10.1145/3828703), ICFP 2026 | Big-step control-flow analysis for bounding handler dispatch and specialization tables (Whiting & Germane). |

For capability-directed lookup, prove Affect's separation of one-shot
and multi-shot resources under HoldFast's lexical rules and specialization.

```text
Interpret(handle_deep E[perform op(a)] with H)
  ~= Interpret(H.op(a, k)), with resume k(b) interpreted as handle_deep E[b] with H

Deferred shallow extension:
Interpret(handle_shallow E[perform op(a)] with H)
  ~= Interpret(H.op(a, k)), with rehandle k(b) with H' interpreted as E[b]
     handled by H' at k's invocation frame, for H' of H's effect signature
```

Here `~=` means the checked relation on behavior and resources in the
chosen semantics. Deep resumption reinstalls `H` and evaluates `H.return`
once per completed resumption.

In the proposed shallow extension, capture moves `H`'s environment into
the clause and leaves a hole at the delimiter. Only a `rehandle` with
the same signature at `k`'s invocation frame can resume it. Use a fresh
incarnation or clone frame. Specialization fixes the finite rehandler set
for constant-time dispatch. The rehandler's `return` receives the raw body
results and resources. Ordinary completion runs `H.return` once.
Effekt, [Lexa](https://doi.org/10.1145/3689770) and System C provide deep
handlers only.

| Rule | Required state and resulting obligation |
| --- | --- |
| Enter handler | Split exclusive env from body; bind declared frame + shared `perform` capability scoped to body; establish stable ref/lifetime laws (deferred clone/rehandle stores body-internal refs delimiter-relatively). Type clauses under lexical rules; check all exits against result transform. Sharing an immutable descriptor still needs permission. |
| Capture | Move `Delta_k`, transitive loan/authority graph, and exit duties (including intervening frames/capabilities) into `k` (clause loses them). Enforce represented extents/lifetimes with no dangling stack refs. One-shot keeps stable frames; deferred clone/rehandle preserves frame-relative refs and rejects absolute refs into the copied segment. `Suspend` preserves premises across gaps. |
| Perform past intervening handlers | Reach named outer frame directly; capture intervening `E` frames unexecuted and restore them on resume. |
| Explicit forward from a clause | Move `k` once into an adapter composing outer replies with `k` and performing via a supplied outer capability; retain no alias/reset allowance; compose both capture/disposal duties. |
| Resume once | Consume one-shot authority, transfer `Delta_k` + reply resources to resumed graph, return indexed result (errors still consume the descriptor). |
| Resume multiple times (deferred) | Require transitive `Dup` (including reinstated handler envs). Assign live clones distinct preassigned invocation frames + fresh incarnations; copy templates without rewriting relative refs; check fresh `Delta_i`, all exits, and finite resumption bound (sequential reuse waits for release; shared mutable handles need [interference laws](interior-mutability.md); descriptor copies grant no mutation). |
| Rehandle a shallow continuation (deferred) | Fill `k`'s hole at its invocation frame with a same-signature handler from its specialized finite rehandler set (fresh incarnation of vacated slot or clone frame) under one-shot/multi-shot premises; refuse shallow resume outside `rehandle`. |
| Dispose without resumption | Run declared bounded disposal graph: end descendant loans, erase must-erase contents, eliminate mandatory verdicts, request cancellation, join in-flight ops (may suspend under `Suspend`; waiting never frees the frame). |
| Leave handler | Consume, dispose, or transfer every continuation with its lifetime/exit contract while retaining needed env; no result outside a transferred segment retains the handler capability, and inside it reaches only the reinstated live handler. |

Branches with different result types or resources must establish a common
predicate or return a represented indexed sum. For example, disposing a
packet and resuming with a borrowed packet cannot both yield a writable
owner. Check disposal under the same judgment on a bounded graph.

Bound nesting, forwarding and resumption through specialization and loop
derivations. Recursive forwarding requires a decreasing bound. Capture
must reserve all required capacity or return all resources unchanged via
`CapacityExhausted(pool)`. Without that branch, prove sufficient capacity.

The [continuation replay](../../tools/rocq/handler_async_laws.v#replay_controls)
processes interleaved actions in order. A duplication check requires a live
capture and closed argument loans. The [lifetime law](../../tools/rocq/handler_async_laws.v#ha_consumption_persists)
keeps a consumed identity retired across all later accepted actions.
For each disposal the [generated proof](../../tools/toolchain/handler_laws.py)
shows that the continuation is consumed, no erasure, verdict or loan
obligation remains and every later resumption attempt fails for any reply.
The [trace controls](../../tools/tests/test_holdfast_handler_laws.py) include
duplication before capture, during a loan and after resumption or disposal.

## Frames, child ownership and reaction execution

Live frames occupy preassigned immovable slots holding finite PC state, incarnation, represented environment, handler links, child membership, cancellation latch, bounded mask state, and indexed result slot. Validity restricts reads to initialized variant fields; erasure removes proof obligations while preserving executable bases, extents, tags, and identities. Checked incarnation exhaustion detects stale handles without kernel epochs.

A slot assigns incarnation 0 on its first activation and advances the
incarnation on each later activation. Release retains the last identity and
retires a slot that has used its maximum incarnation. When storage is free but
incarnations are exhausted, allocation returns `IncarnationExhausted(pool)`
and the unchanged dormant computation and input owners. Restarting the
namespace requires a new pool identity or proof that all previous capabilities
and completions have retired.

A scope or continuation owns each frame. Dropping a handle leaves scope
membership intact. External references name a slot and live incarnation
under `Suspend`. They expire when storage moves or retires. A handler link
authorizes `perform`. Returning a frame view transfers a pin or loan until
the view ends. An API may return an owner or copy instead. Inter-core
transfer requires `Transfer` or `Share` as applicable, composition grants
and a publication theorem.

One-shot capture transfers existing frame ownership once under `Suspend`.
The cloning and rehandling proposal adds the following rules.

- Frames from the delimiter to the running frame form a capture segment.
  From entry, all internal references, including nested handler capabilities
  and deep delimiters, are relative to the delimiter.
- `Dup` copies the template into a fresh clone frame without rewriting
  references. Resolve the slot and incarnation through the new frame's
  capability. Shallow delimiters use the rehandler hole. Specialization
  fixes nesting bounds and base capabilities.
- An absolute reference may point only to external storage with the
  required permission. An absolute reference into the segment fails
  `Capture`, `Suspend` or `Dup`.

See [stack-address alternatives](../assurance/verification-strategy.md#general-handlers-with-resource-safe-resumptions)
and [Virtualizing Continuations](https://cs.uwaterloo.ca/~yizhou/papers/multilexa-pldi2026.pdf).
Task program counters refine the R-08-046 frame lifecycle. The
[IDL profile](https://github.com/symbiogenesis/FreeHold/blob/main/docs/languages/idl-profile.md#43-the-ring-schema-and-its-lifecycle)
and [ring contract](https://github.com/symbiogenesis/FreeHold/blob/main/proofs/RingContract.v)
define request states and terminal statuses. Task completion, ring
reclamation and reader release are distinct events.

| Source event | Frame and scope transition |
| --- | --- |
| Construct async computation | Move captures into a dormant owned value in declared storage with no body effects (disposing unspawned requires `Dispose`; storage must fit plan). |
| Directly await a dormant computation | Consume once into a bounded sequential subgraph ([sequential rules](#sequential-async-composition)) using declared nested storage; no child registration or completion record created. |
| Scoped spawn | Transactionally bind frame + completion slot and transfer dormant value to child slot, reading scope's latched cancel bit (if set, register already marked); execution starts only at admitted activation. Failure returns unchanged dormant value + capacity verdict with no registration. Only the scope owner's graph has a registration edge (scope handles do not pass to children; cleanup registers none). |
| Run activation | Execute declared finite CFG branch for frame state within compartment reaction (proved bounded control flow; no ready queue). |
| Await checkpoint | Require closed invariants + released default dynamic guards, check suspension/restoration premises, observe sticky cancel bit and deadline (elaboration inserts only separately proved close/release ops before this edge). Runs even when ready (semantic checkpoint, not mandatory OS dispatch). |
| Await ready | Match result at checkpoint and take declared successor (same bounded reaction if admitted). Enclosing cancellation routes through cleanup while still accounting for any produced result. |
| Await pending | Save continuation PC + retained resources and return at syntactic poll site; later activations recheck authoritative state in declared order (coalesced notifications are hints; ring index/recheck still required). |
| Child reaches terminal | Store result/resources in reserved completion record; keep scope membership until collection (local result never hides unexamined service completion; R-12-093 / R-12-100 govern service publication). |
| Join child | Consume mandatory result by named outcome and transfer/restore resources; reclaim child frame only after loans, readers, erasure, and pool release gate permit. |
| Finish scope | Normal exit joins every child; early return, explicit scope-crossing error propagation, declared failure, or scoped timeout marks descendants (including post-latch registrations; cleanup adds none) and joins all of them before releasing captured parent storage. Completed error values alone do not trigger early exit; detached children are excluded. |

Composition fixes activation order without unplanned wakeups, poll-spins, or work donation (R-07-037b rotation has no task scheduler); collect completed/cancelled/failed children by declared index ([completion policy](#task-completion-and-scope-failure)) and eliminate every outcome (including post-cancel failures). Every variable occupancy (dormant envs, frames, scope membership, completions) needs R-08-046 classification/manifest contracts, transactional slot binding, and pre-reserved cleanup capacity (R-08-045 charges metadata/unused reserves; R-08-047 forbids borrowing other pools).

### Sequential async composition

`await dormant` runs a helper sequentially within the current task. `await child`
observes or joins a child that has already registered. Both use the current
lifetime and cancellation budget. A directly awaited helper may use the caller's
handler capabilities while their lexical scope and frame are live. Close open
invariants and release default dynamic guards before awaiting either kind, even
when the result is immediately ready.

```hf
async Result<Data, Error> Load()
{
    return await ReadAndValidate();
}
```

`ReadAndValidate()` moves captures into a dormant value. At the caller's
checkpoint, accepted cancellation disposes of the unstarted captures. Otherwise
the helper runs. If pending, it saves its program counter and resources at a
poll site and resumes before the caller. On return it transfers its result and
resources. Its contract declares any exit that leaves the enclosing scope.

Even a ready async helper adds a checkpoint when extracted from synchronous
code. Test an extraction by latching cancellation before that checkpoint and
checking whether the next body write still occurs. Preserve checkpoint placement
or extract a synchronous helper when the behavior must stay the same.

Both inline and out-of-line lowering follow the same contract. Specialization
accounts for call depth, program counters, storage, captures, loans and cleanup.
Removing unused capability parameters requires lowering and frame evidence.
Recursive helpers need a static depth bound and storage and cost proofs. Returned
views require caller backing or pinned storage that outlives them, and resource
requests expose their failure outcomes.

The caller and helper share a cancellation latch and commit phase. To commit an
enclosing operation, the helper must consume its unique commit permission and
return the receipt. Both then follow the bounded postcommit path. Independent
requests keep their own commit and quiescence contracts.

Accepted cancellation closes active helper loans and runs helper cleanup before
caller cleanup. It accounts for each dormant value and result once. Cleanup can
await an admitted helper with reserved effects, storage and work. Checkpoints
retain the latch and continue that cleanup. The cleanup graph permits only its
declared operations and excludes spawning, recursion and new commits. Failures
follow bounded recovery or fail-stop, and masks count against the same task bound.

### Task completion and scope failure

Source APIs index resources by task outcome (examined by name or explicitly propagated; stricter payload duties still apply):

| Outcome | Meaning and scope effect |
| --- | --- |
| `Completed(value)` | Returned declared `T` and resources (`Completed(Err(e))` on `Result<A,E>` is ordinary completion and does not cancel siblings). |
| `Cancelled(resources)` | Accepted cancellation and finished cleanup; stays in scope until collected and released (collection does not turn it into failure). |
| `Failed(reason, resources)` | Selected an interface-declared failure exit after establishing its predicate (empty failure set if none); initial scope policy latches sibling cancellation on observation at an admitted site. |

Checked failure returns never hide panics, illegal accesses, or missed quiescence (environmental fail-stop keeps platform recovery semantics); postcommit contracts constrain postcommit failure outcomes without undoing committed effects, and service mappings preserve terminal statuses/ownership. The fixed first policy cancels/joins remaining children on `Failed`; handling `Completed(Err(e))` normally leaves siblings alive, while explicit scope-crossing error/cancellation propagation cancels/joins without rewriting recorded outcomes (no name-based implicit promotion). Simultaneous terminal records are observed in composition-declared child order, preserving every outcome and latching early exit once (later failures never erase results or restart cleanup; postcommit siblings join normally; collect-all/supervisor policies need separate contracts/bounds; stopping waits or failing never makes storage reusable).

## Cancellation, commit and all exits

Cancellable children declare frame-incarnation identity, checkpoints, commit, bounded masks, cleanup/join graph, quiescence, and terminal bound (service cancellation also uses R-12-097 generation/request IDs and control plane without new wire fields or rings; local `Task` does not restore deleted IDL `future`).

Check the target identity and liveness before delivering a cancellation
request. A `not_live` reply leaves the target and scope unchanged. In
particular it preserves any earlier cancellation and cannot cancel a
later registration in an otherwise active scope. Delivery to a live
cancellable target latches a persistent bit even when the target has
committed and replies `too_late`. The [scope replay](../../tools/rocq/handler_async_laws.v#replay_cancellations)
checks the ordered replies and unstarted cancellations from registration,
commit, completion and request events in each accepted trace.

Delivery marks descendants in bounded graph order. Children registered
after the latch take the unstarted path. Only owner graphs register into
scopes. Cleanup can run synchronous steps, [sequential helpers](#sequential-async-composition),
child joins and declared service or control operations. It registers no
children. Grandchildren stay in their live parent's scope and count toward
its `B_terminal`.

Control-plane delivery may wait for a scheduled visit under bounded transfer
refusal and reoffer. Receipt alone establishes neither release nor quiescence.
`cancel_cancelled` enters cancelled completion and keeps storage owned until release.

| Target state at cancellation decision | Required continuation |
| --- | --- |
| Dormant, not registered | Owner disposes locally under `Dispose`; no nonexistent service request cancelled. |
| Registered, unstarted (incl. marked registration / `Submitted` request) | Cancel pre-effects; run unstarted cleanup to restore/consume inputs and record one `cancelled` terminal result. |
| Live before commit | Accept cancellation at next checkpoint and enter cleanup (sticky bit persists across bounded inter-checkpoint segments; contract defines precommit semantics). |
| Commit already linearized | Answer `too_late` and finish committed protocol normally (scope stays cancelled without rolling back commit or token). |
| Stale generation, not live, or non-cancellable | Answer `not_live` (R-12-097) where applicable and inspect owned terminal/generation state (never invent cancellation or free frame); non-cancellable children require bounded normal join. |
| Accepted cancellation during cleanup | Keep bit latched and continue same cleanup idempotently (no restart, duplicate terminal record, or ordinary reentry). |

The final checkpoint arbitrates cancellation before a bounded no-capture/no-suspend commit segment: requests seen there skip commit; later arrivals answer `too_late` (committed state represented before next checkpoint); already-terminal targets answer `not_live` keeping original results (service lowering refines R-12-097 serialization points). At `await`, validate generation, check cancellation/deadlines (interfaces choose whether precommit expiry returns `deadline_expired` directly or cancels to `cancelled`), then collect ready child results in order before cleanup/continuation without discarding ready results or reclassifying commits.

| Runtime | Cancelled-scope behavior |
| --- | --- |
| [Kotlin default start](https://kotlinlang.org/api/kotlinx.coroutines/kotlinx-coroutines-core/kotlinx.coroutines/-coroutine-start/-d-e-f-a-u-l-t/) | Skips execution and marks cancelled if cancelled before start. |
| [Java JDK 27 `fork`](https://docs.oracle.com/en/java/javase/27/docs/api/java.base/java/util/concurrent/StructuredTaskScope.html) | Returns `UNAVAILABLE` without thread on cancelled scope; throws `IllegalStateException` post-join/closure. |
| [Python `TaskGroup.create_task`](https://docs.python.org/3/library/asyncio-task.html) | Closes coroutine and raises `RuntimeError` during shutdown. |
| [Trio](https://trio.readthedocs.io/en/stable/reference-core.html) | Child inherits nursery cancellation and raises `Cancelled` at first checkpoint. |
| [Swift SE-0504](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0504-task-cancellation-shields.md) | Outside shields, `addTask` creates an immediately cancelled child (`addTaskUnlessCancelled` starts none); shields start uncancelled. |

Unlike Kotlin's [`NonCancellable`](https://kotlinlang.org/api/kotlinx.coroutines/kotlinx-coroutines-core/kotlinx.coroutines/-non-cancellable/), HoldFast gives marked registrations `cancelled` without body effects and runs cleanup sequentially ([R-05-065](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-065) favors sequential cleanup whose `B_cleanup` fits the terminal bound; declared service requests may still overlap waits before await).

| Exit | Resource and control duty |
| --- | --- |
| Fallthrough, return, `break`, `continue`, propagated `Result` | Close local loans, establish return/loop invariant; scope-crossing exits join/cancel; local `Err` handling keeps siblings alive. Retain reason and resource predicate. |
| Handler abort by zero resumption | Run `Dispose` graph (joins + mandatory verdicts) returning disposed resources; explicit typed branch, no unwinding. |
| Precommit cancellation / scoped timeout | Stop ordinary work, cancel/join registered children (register none), quiesce device refs, run cleanup, publish terminal result, follow pool release gate. |
| Client wait timeout | Stop wait only; scope retains task, authority, and join/cancel obligation (never returns loans early). |
| Declared child `Failed` | Preserve outcome, latch scope once, cancel/join siblings (`too_late` siblings finish normally and join); `Completed(Err(e))` remains ordinary. |
| Postcommit normal completion | Keep committed effect, finish bounded remaining work, quiesce, return outcome (cancel ack never frees storage early). |
| Fallible cleanup | Bounded recovery cleanup with retained resources or fail-stop; never returns writable owner, retries unboundedly, recurses, or allocates unreserved resources. |
| Compartment fault, teardown, restart | Source cleanup not assumed; containment/revocation/generation change govern recovery (`peer_restarted` R-12-093); storage stays held until device authority + reuse gate clear. |

R-12-100 completion retains no DMA capability; reclamation also requires all R-12-094 readers consumed, pool release-to-Reusable gate, and R-08-007a barrier/sweep (deleted handles, errors, or absent completions prove no quiescence; missed DMA bounds trigger R-12-099 fail-stop).

## Compositional handler summaries

Retained for the deferred multi-shot search extension (not needed by first async service or one-shot handlers, which still need work/frame/disposal bounds via the common derivation). Public higher-order handler contracts state `Work` and `Frames` bounds via ghost params and `requires`/`ensures` (e.g., `SearchBudget` in [`BestScore`](../assurance/verification-strategy.md#handlers-with-accountable-continuations)), binding callback model, captures, clauses, and resumption across all reply histories/nested choices/exits (invalidated by callback/handler edits). `Search.ExpansionFits(body.Model, budget)` denotes checked compositional evidence, not an assumed Boolean or renamed postcondition; failed inference leaves an open goal.

`Work` counts callback/handler steps, resumptions, cloning, and disposal (adding sequentially, taking worst case across alternatives; `d` binary choices can reach `2^d` leaves despite local `resumes(0..2)`). `PeakFrames` counts max simultaneous live source frames/continuations/envs (not total resumptions). Source summaries confer no pool capacity: lowering connects to layouts/slots/metadata ([R-08-045](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-08-045), [R-08-047](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-08-047), [R-05-102](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-102), [R-08-017](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-08-017); source step ≠ target cycle). `HA-resume-dispose`, `HA-suspend-scope`, and `HA-lowering-erasure` test nested choice, sequential frame reuse, and simultaneous clones, rejecting single-branch-max summaries, omitted callback/disposal work, stale summaries, and live-frame counts used as byte/time evidence.

### Lowered snapshot choices

The [choice replay](graded-foundation.md#snapshot-choice-replay) also emits
a linear instruction stream. Each node uses three instructions. The first
enters the root, false arm or true arm. The second begins a branch, calls
the callback or disposes of the invocation. The final instruction releases
its slot after both arms have returned. Registers hold the next identity
and the stack of live handles and replies.

The [simulation](../../tools/rocq/handler_machine.v#simulate) proves that
the compiled subtree restores the enclosing slots and emits exactly its
source events before continuing with any remaining code. At
[every instruction boundary](../../tools/rocq/handler_machine.v#every_cut)
the prefix reaches a state from which the suffix produces precisely the
remaining observations. Changing the false reply to true fails the
[instruction comparison](../../tools/tests/test_holdfast_handler_choice.py)
even though the two answers are equal. These boundaries describe the
interpreter's state. They do not grant permission to suspend, cancel or
expose the frames at those sites.

For [closed source clients](graded-foundation.md#snapshot-choice-replay)
the [freestanding interpreter](../../tools/toolchain/handler_machine.c)
uses the checked instruction bytes. At each possible stop, the
[driver](../../tools/toolchain/handler_native.py) copies the registers
and live frame array, runs the remaining instructions and compares each
operation, slot, identity, reply path, call count and running sum against
an independent preorder traversal. It runs at `-O0` and `-O2` and reports
CompCert assembly when the compiler is installed. Five controls change one
reply, omit a release, change an owner, lose the call count or exhaust
the incarnation range. These are C execution tests. The simulation theorem
ends at the instruction model.

## Bounds and progress premises

Specialization bounds nesting, children, resumptions, checkpoint distance, masks, cleanup, control delivery, quiescence, and publication via acyclic measures (requests may repeat indefinitely; each request/cancel cleanup has a finite terminal bound; no cyclic join-release waits). For finite path `p`, `L(p) = sum(C(v)) + sum(G(e)) + sum(D(e))` sums work, activation gaps, and uncharged waits (coefficients come from artifacts, not grades; R-05-102/R-08-017/R-11-006 charge polls, checks, failed visits):

```text
B_decide(t) = B_deliver(t) + B_checkpoint(t)
B_tail(t) = sum(B_terminal(child)) + B_collect(t) + B_cleanup(t)
            + B_quiesce(t) + B_publish(t)
B_cancel_suffix(t) = B_tail(t)
B_commit_suffix(t) = B_normal_remaining(t) + B_tail(t)
B_cancel_request(t) = B_decide(t)
                     + max(B_cancel_suffix(t), B_commit_suffix(t),
                           B_unstarted_suffix(t))
B_terminal(t) >= max(B_normal_from_start(t), B_cancel_request(t))
```

Use the same elapsed-time unit for every term. `B_decide` runs from the request
or expiry to the decision, including delivery, reoffers, propagation and masks.
Then add the selected suffix. For example, a decision delay of 5, committed work
of 10 and tail of 1 give a bound of 16.

Sum child bounds over the children registered at cleanup entry, including those
registered after the latch. Each child bound covers its descendants and
unstarted, cancelled and normal paths. `B_collect` covers parent handling, and
`B_normal_from_start` includes the registration-to-activation delay. Storage
release also needs completion, reader release, erasure and any revocation and
sweep. Charge a directly awaited helper once, either as expanded steps or as a
subgraph summary, under the enclosing task's mask budget.

Progress requires admitted worst-case execution time, activation cadence, live
generations, bounded quiescence and bounded delivery. An unbounded or unavailable
peer needs a bounded failure or teardown path for a hard progress claim. Bind
witness units to the actual service timing contract. [Ring timing model](https://github.com/symbiogenesis/FreeHold/blob/main/proofs/RingContract.v) ·
[Copy service model](https://github.com/symbiogenesis/FreeHold/blob/main/proofs/CopyRingService.v)

### Checkpoint progress

Derive the predecision checkpoint bound on the checked control-flow graph,
including calls, cleanup paths and the immediately ready path of `await`.
For each reachable cycle that can delay a cancellation decision, establish
a bounded amount of work before a checkpoint or an exit from the cycle on
every feasible back edge. A masked checkpoint contributes only once
cancellation can be decided. A decreasing
measure needs a uniform bound on segment work to prove a hard elapsed-time
limit. Charge transitive helpers and foreign waits using their declared
progress premises. Show the blocked cycle, missing premise or exhausted
budget when proof of the bound is unavailable.

Qualify a bounded checkpoint-free loop, a cancel-aware loop, and a neighbor
where one feasible back edge can bypass every checkpoint indefinitely. Include
an opaque blocking helper with no admitted bound. The proof still carries the
scheduler, quiescence and terminal requirements of the enclosing scope.

Run this [reaction graph](../../tools/tests/fixtures/handler-progress.json)
with the local checker.

```console
python tools/run.py holdfast-parser check-handlers --progress tools/tests/fixtures/handler-progress.json
```

Start at PC 0. Expand bounded loops and inline calls into the graph, preserving
every feasible successor. Each site supplies its operation, worst elapsed
`cost` including waits and activation gaps, and `next` PCs. A request may arrive
at any PC. `Work`, `Wait` and `Masked` continue the segment. `Checkpoint`,
`AwaitReady`, `AwaitPending` and `Exit` end it, including the site's own cost.
Only `Exit` has no successor. The [checker](../../tools/toolchain/handler_progress.py)
accepts up to 64 reachable sites with individual costs up to 1,024 and
distances and terminal bounds up to 4,096. Use `null` for an unknown helper
cost to obtain a refusal at its PC.

[Rocq](../../tools/rocq/handler_progress.v) checks a decreasing rank even on
zero-cost edges between decisions. It bounds every segment and proves that
one path attains the maximum under the declared charges. In this graph the
wait and checkpoint cost seven units. Delivery adds three. The committed
suffix adds ten plus a twelve-unit tail, so 32 covers all three cancellation
paths. The [controls](../../tools/tests/test_holdfast_handler_progress.py)
exercise a bypass on just one edge and a masked cycle. The result assumes
the supplied graph, site costs and suffix limits. A target timing claim also
needs correspondence with the executable, scheduling and quiescence evidence.

### Bounded request replay

Run the [request example](../../tools/tests/fixtures/handler-request.hf)
with the checked reaction table.

```console
python tools/run.py holdfast-parser check-handlers --request-source tools/tests/fixtures/handler-request.hf
```

`Submit` first awaits `Read(17)` in its own frame. It spawns one
`Check(25)`, collects the result and commits the sum, 42. The two
declared operations return their byte-sized arguments on success.
This is a supplied contract. Each pending visit has one bounded wait.
The [projector](../../tools/toolchain/handler_request.py#project)
checks the entire development parser tree for this shape, allows both
literals to vary from 0 through 255 and reports the authored byte ranges.

The [request](../../tools/rocq/handler_request.v#request) samples twelve
decisions. A set bit has the following meaning when the path reaches it.

| Bit | Observation |
| --- | --- |
| 0 | Cancellation at helper entry, before any body work |
| 1, 2 | A pending helper, then cancellation on its return |
| 3 | No child slot available |
| 4 | A pending child |
| 5, 6 | Cancellation at collection and a child failure, respectively |
| 7 | Another delivery during cleanup |
| 8, 9 | Cancellation before the commit or a late request after it |
| 10, 11 | Cleanup failure or missing permission to reuse storage |

A ready result or child failure stays visible during cancellation.
The [protocol proof](../../tools/rocq/handler_request.v#protocol) checks
every branch against the resource transitions. A held exit preserves
any commit and withholds reuse. In the separate
[scope model](../../tools/rocq/handler_scope.v#at_index), a failure marks
later siblings and an ordinary error value leaves them alone.
[Reclamation](../../tools/rocq/handler_rounds.v#protected_exit) requires
distinct live slots, disjoint exclusive resources, the complete ordered
receipts and release gates. After reuse, an old incarnation can neither
collect nor cancel the new occupant. These checks assume protected scope
records and truthful reader, quiescence and sweep observations.

Rocq checks the [387 encoded rows](../../tools/rocq/handler_reactions.v#lower),
the [frame fields at every event](../../tools/rocq/handler_storage.v#every_prefix)
and [delivery during execution](../../tools/rocq/handler_delivery.v#all_prefixes).
Each path tests a site at most once. A single assignment therefore describes
every prefix even when a decision depends on earlier work. With independent
slots and local decisions, [22 visits](../../tools/rocq/handler_rotation.v#rotation)
per request suffice. One path needs all 22. The maximum charge is 34 units.
Helper and child waits cost five and seven, cleanup costs three and commit
costs two. All other visits cost one. Actual waiting and scheduling bounds
require a target timing contract.

The [numerical visitor](../../tools/rocq/handler_visitor.v#simulation)
fetches triples at a row index, checks the displacement and performs the
partial field updates used in C. Rocq proves that no prefix faults, the
program counter stays within the 387-row image or at its end and the
sum never exceeds 510. After 22 visits one source assignment explains the transcript,
status, charge and returned fields even if the mask changes between
visits. These statements apply to the image reconstructed by the checker.

The [serial schedule](../../tools/rocq/handler_cadence.v#accounting)
sums every slot's charge and every declared gap. Gaps include dispatch
and inspection of finished slots. They exclude waits already charged in
a row. For a rotation of distinct slots with gap at most `g`, 22 rounds
cost at most `34 + 22*g` units per slot. One slot attains 100 units for
a gap of three. The [slot lifecycle](../../tools/rocq/handler_lease.v#receipt)
rejects collection between the release event and the final return.
Collection copies the receipt once and permanently quarantines a held
slot. It rejects the old ticket across all later operations. The ready
path uses all 256 incarnations before the next binding refuses.

For [successive calls](../../tools/rocq/handler_budget.v#campaign), the
collected incarnations form a consecutive sequence. Each receipt obeys
the row and charge limits below. One assignment per exit attains both
limits. The [row count](../../tools/rocq/handler_budget.v#conservation)
includes the current uncollected request and counts a quarantined receipt
once, even if more calls follow. Refused polls and visits to a finished
slot still incur dispatch costs.

| Exit | Maximum executed rows | Maximum row charges |
| --- | ---: | ---: |
| Success | 20 | 31 |
| Cancelled | 22 | 34 |
| Failure | 20 | 32 |
| No space | 11 | 15 |
| Held | 21 | 33 |

The [independent oracle](../../tools/toolchain/handler_request_native.py)
checks the [C11 interpreter](../../tools/toolchain/handler_request.c)
at two optimization levels. It covers 4,096 assignments, 128 distinct
paths, 47,560 saved states including both endpoints and 4,096 paired
rotations with changing masks. The two longest requests together attain
200 units. Separate ready calls drive a slot to exhaustion. A mixed
sequence on one slot reaches all five limits in order, executing 94 rows
for 145 units before dispatch costs. The
[controls](../../tools/tests/test_holdfast_handler_scope.py)
include a changed pending jump, a mismatched slot, premature collection,
a reused ticket, a lost receipt, a missing gap and a reopened quarantine.
CompCert assembly emission is reported separately. The local replay
assumes the parser projection, supplied operations, serialized access,
protected tickets and truthful gates. The numerical visitor models the
successful C steps on a checked image. Linking it to compiled instructions
and admitting the [storage manifest](full-language-review.md#runtime-storage),
actual delays and restart policy remain separate requirements.

### Dispatch and cooperative restart

The same command runs a [two-slot service](../../tools/toolchain/handler_dispatch.c#hf_rotation)
for the development request. Each rotation visits slot 0 then slot 1.
The owner supplies one offer per slot. It contains the operation answers and
an optional cancellation key. An activation stops on return or just before
the next control decision. The six decisions occur at helper entry, helper
resumption, child collection, the final checkpoint, cleanup and after commit.
A caller cannot interrupt the final checkpoint between its decision and
the commit. A pending cancellation waits until the next decision.

The [dispatcher proof](../../tools/rocq/handler_dispatch.v#service) checks
both directions of every test in the numerical table. Each activation runs
at most nine rows and costs at most 14 units. Only a key with the current
namespace, slot and generation can supply the cancellation bits. The
[control proof](../../tools/rocq/handler_service.v#cancellation) establishes
that accepted cancellation occurs once and ends in cancellation or a held
exit. Repeated requests during cleanup do not restart it. A request at
the postcommit checkpoint receives a late reply and leaves the sum
published. A request after return receives a stale reply.

For two newly bound requests, [five rotations](../../tools/rocq/handler_service.v#rotation)
suffice for both returns. Each offer can change the operation answers.
Each slot incurs its own work and five dispatch gaps, including visits
after an early return. If each gap costs at most `g`, the pair costs at
most `68 + 10*g`. The [longest pair](../../tools/rocq/handler_service.v#tight)
attains 98 units with a gap of three. Collection is separate. These bounds
assume serialized access, a visit in each rotation, and the declared wait
charges. They exclude time waiting for the first offer and for collection.

The local storage manifest reports the C11 object sizes checked by the
[driver](../../tools/toolchain/handler_dispatch_oracle.c#hf_dispatch_trial).
The service owns two fixed 56-byte slots and one four-byte namespace
counter, 116 bytes in all. The read-only table takes 2,322 bytes. The
owner supplies two 20-byte offers and two 48-byte activity records per
rotation. Each key and each receipt takes 12 bytes. The owner keeps
occupancy and activity records private. Its 16-byte occupancy report
counts free, busy, quarantined and exhausted slots separately. A slot
reserves space for its helper, child, cleanup and completion at binding.
Cleanup needs no additional allocation.

An [idle restart](../../tools/rocq/handler_restart.v#exact_gate) advances
the namespace and restores both generation counters. Each counter permits
256 identities, including zero. An occupied slot, an unread result or a
[quarantined record](../../tools/rocq/handler_restart.v#held) prevents
restart. The [lifetime bound](../../tools/rocq/handler_restart.v#lifetime)
limits each slot to 65,536 successful bindings across arbitrary actions.
The [C11 driver](../../tools/toolchain/handler_dispatch_oracle.c#hf_lifetime)
reaches 131,072 ready calls across both slots, offering the previous keys
during each later request. An old key stays invalid through later [collections](../../tools/rocq/handler_restart.v#across_collection)
and [restarts](../../tools/rocq/handler_restart.v#across_restart).
The checker assumes protected owner storage, intact counters and truthful
release gates. This covers a cooperative restart. Crash recovery, device
quiescence, stack and target layout, key authentication and platform
admission still require the [runtime storage evidence](full-language-review.md#runtime-storage).

### Paired admission and collection

The serialized owner can [request both slots](../../tools/toolchain/handler_dispatch.c#hf_start_pair)
at once. A busy or quarantined slot returns `HF_CAPACITY` even if the other
slot has exhausted its generations. Two idle slots with either generation
spent return `HF_EXHAUSTED`. On either refusal the owner keeps both inputs.
The service consumes no generation and writes no output.

[Paired collection](../../tools/toolchain/handler_dispatch.c#hf_collect_pair)
checks both keys in slot order before reporting readiness. A stale key
returns `HF_STALE`. With two valid keys, one unfinished request returns
`HF_PENDING` and leaves both receipts unread. Success copies both receipts
in order and releases each slot independently. A held result keeps its
frame, including any commit. Either [retired key](../../tools/rocq/handler_batch.v#stale_pair)
prevents later collection even alongside a valid replacement key.
These calls require exclusive owner access and distinct service, key and
receipt buffers. They provide no crash atomicity.

Rocq relates the [generation counter and flags](../../tools/rocq/handler_batch.v#encoded_collection)
to the slot states at admission, collection and restart. The
[batch proof](../../tools/rocq/handler_batch.v#batch) follows both requests
from admission through five rotations, ordered collection and a restart
attempt. The [campaign proof](../../tools/rocq/handler_campaign.v#campaign)
covers a finite input sequence starting with equal idle generation counters.
It attempts restart after each generation 255. It serves an input prefix
with consecutive identities, at most 65,536 pairs from an empty service.
Any unserved suffix starts at a state where both paired admission and
restart refuse. Quarantine can stop the sequence before exhaustion.

Each pair costs at most the sum of its two [exit bounds](#bounded-request-replay),
ten gaps, two issue charges and two collection charges, plus the restart
charge when attempted. The [C11 campaign](../../tools/toolchain/handler_dispatch_oracle.c#hf_campaign)
uses three units per gap, two per issue, three per collection and five per
restart attempt. It exercises all 65,536 pairs with mixed exits. Separate
runs withhold reuse just before, at and after the first namespace change.
The [path replay](../../tools/toolchain/handler_dispatch_oracle.c#hf_dispatch_trial)
also checks all 16,384 ordered combinations of the 128 distinct request
paths, including all 25 exit pairs. These are supplied work charges.
The proofs cover a field model of the serialized service. Native replay
checks the compiled C11 behavior on the selected cases. Target instruction
correspondence and timing still require platform evidence.

### Cancelling and collecting a pair

At any rotation boundary after admission and before collection, the
[owner](../../tools/toolchain/handler_dispatch.c#hf_drain_pair) may cancel both
requests and collect their receipts. It checks both keys before changing
either slot or any output. A stale peer refuses the whole call.
The owner supplies four operation answers and receives four activity
records in rotation order, including visits to already finished slots.
The answers occupy 16 bytes and the records occupy 192 bytes in the
[local layout](#dispatch-and-cooperative-restart).

The [drain proof](../../tools/rocq/handler_drain.v#pair) considers arbitrary
earlier offers. A new cancellation costs at most seven units and reaches
the cleanup checkpoint. The repeated offer completes cleanup in at most six
more. A slot already cleaning up or past commit needs at most one activation.
A completed slot keeps its result. The published flag and sum stay unchanged
in every case, even if cleanup or the reuse gate fails. Collection leaves
a held slot in quarantine.

Two rotations and paired collection cost at most `26 + 4*g + 2*readout`,
where each dispatch gap costs at most `g`. At three units per gap and
readout the [pending child case](../../tools/rocq/handler_drain.v#tight)
attains 44 units. The [C11 replay](../../tools/toolchain/handler_dispatch_oracle.c#hf_drain_cut)
checks all six boundaries of all 16,384 ordered path pairs. These bounds
begin when the serialized owner starts the drain. They assume the declared
operation costs and exclude the delivery delay to that boundary.

If the owner latches cancellation during a rotation and delivers it at
the next boundary, the [elapsed bound](../../tools/rocq/handler_turnover.v#latched)
includes that entire rotation. Both seats together add up to 28 units of
work and two gaps. With both prices at three, the bound is 78 units from
the start of the interrupted rotation through collection. Two pending
children [attain it](../../tools/rocq/handler_turnover.v#peak). A commit
in that rotation remains effective.

The [campaign](../../tools/rocq/handler_turnover.v#campaign) allows a different
number of ordinary rotations for each pair before cancellation. For
`r` ordinary rotations, charge the two exit costs, `2*r + 4` gaps, two
issues, two readouts and any attempted restart. The exit costs already
include the drain. Successful pairs have consecutive identities. If a
suffix remains unserved, both restart and admission refuse at its start.
The [C11 campaign](../../tools/toolchain/handler_dispatch_oracle.c#hf_cancel_campaign)
cycles through zero to five ordinary rotations over 65,536 pairs.
Additional runs force cleanup failure at pair 254 or 255 and a withheld
release after commit at pair 256, counting from zero and exercising
each slot. Separate stale-key probes check that neither seat changes
before a valid drain. Their cost lies outside the campaign bounds.

<a id="qualification"></a>

## First async service qualification

After [synchronous qualification](../language/first-release.md#qualification) and [delivery plan](../../PLAN.md#holdfast-first-release-delivery) deliverables, freeze a real bounded request service's format, capacities, cleanup reserve, independent valid/invalid fixtures, result/resource contracts, generation/commit interface, and target endpoint (no shared counter or general handlers needed unless used). Exercise one reusable sequential async helper and one structured child (adding a second child only for pre-fixed scope-failure ordering) with inhabited entry states and checked elaboration resources:

| Case | Required behavior and evidence |
| --- | --- |
| Sequential helper, ready and pending | Matches synchronous value/resource contract where applicable; one task, bounded nested storage, checkpoint even on ready, no child registration; factored/inline equivalent without requiring inlining. |
| Error value vs task failure | Local `Completed(Err(e))` keeps siblings alive; scope-crossing propagation cancels/joins; `Failed` triggers scope policy without implicit promotion. |
| Capacity exhaustion and pre-start cancel | `spawn` returns unchanged dormant value on exhaustion; marked child / cancelled direct helper runs zero body effects and disposes/returns captures once. |
| Commit race and cleanup helper | Precommit cancel runs helper then caller cleanup once; postcommit preserves effect and bounded suffix; repeated cancel during cleanup helper neither restarts nor spawns. |
| Ready result beside cancel or failure | Preserve/eliminate every result/resource by outcome, including simultaneous records in order and `too_late` committed siblings. |
| Cleanup failure, late completion, stale handle | Bounded recovery/fail-stop, retain unavailable backing, reject stale generation/incarnation, enforce quiescence and release-to-Reusable gate. |
| Cost, storage, source maintenance | Charge nested frames, masks, results, children, cleanup once; edits invalidate stale evidence; helper factoring/contract edits trigger diagnosed rechecks. |

Negative neighbors must fail their semantic premise (never unsupported syntax): skipping ready checkpoint, omitting helper state, double-consuming resources, promoting `Err`, resetting commit phase, spawning in cleanup, or reclaiming on cancel ack.

## Positive derivations and invalid neighbors

Symbolic paper derivations (not executable checker outputs; multi-shot and shallow stay deferred and do not replace [first async service](#first-async-service-qualification)); fix positive capacities, initialized representations, authority, live generation (`emp` = empty), and expected branches before implementation:

| Case | Trace and resource derivation |
| --- | --- |
| Zero resumption with disposal | `Own(packet) * EraseRequired(packet)` moves into `k`; rejection runs `dispose(k)` finite erasure graph, clears obligation, returns cleared owner (no resumed body events). |
| One resumption with a loan | Pinned outer packet lends shared prefix into `k` (parent suspended); `resume k(reply)` uses view, ends loan, restores parent once. Deep `return` runs once; shallow `rehandle` uses identity return and clause transforms raw result. |
| Multiple resumptions | Handler over `let b = perform choose(); callback(snapshot,b)` captures only immutable snapshot + repeatable effect-free callback (packet/frame outside delimiter). `Dup` clones template, resumes `false`/`true`, collects scalars, disposes template; callback runs twice with independent clone locals/handlers and shared immutable snapshot. |
| Nested lookup and forwarding | Outer `c` (`choose`) + inner `t` (`trace`): performing via `c` captures inner frame unexecuted (deep resume restores both); intervening unhandled `choose` joins `k` unexecuted; explicit forwarding moves `k` into outer-`choose` adapter retaining disposal of `k` and both trace envs. |
| Shallow rehandle | Shallow `S(0)` binds `s` (`tick`) with `emp` resources; first `tick` captures `k1` (`s` is delimiter hole), clause rehandles `k1` with `S(1)` at `k1`'s invocation frame (fresh incarnation of vacated slot), second `tick` reaches `S(1)` capturing `k2` rehandled by `S(2)` whose `return` pairs scalar with `2` (finite specialized set `{S}`). |
| Incarnation exhaustion | 2-bit slot issues/releases 0–3 while holding stale handle 0; 5th allocation returns `IncarnationExhausted(pool)` unchanged without transferring inputs, and stale handle observes/cancels nothing. |
| Ready await | Child finishes `Completed(value)`; parent checkpoints with clear cancel bit and takes ready edge (if cancel latched, still collects ready result then runs parent cleanup without ordinary continuation). |
| Pending await | Spawn, parent checkpoint, store PC, poll-site return; child finishes later; parent revisits, rechecks authoritative completion, checkpoints, matches result (loans stay pinned/closed across gap). |
| Cancellation race | Precommit checkpoint -> cancelled cleanup (token unspent); post-commit segment -> `too_late` then normal completion; post-terminal -> `not_live` and normal collection. |
| Child failure and cleanup | Lower-index child fails precommit -> scope latches, marks sibling -> sibling answers `too_late`, completes normally, joins -> returns indexed pair after cleanup; cleanup failure keeps ownership held under recovery/fail-stop. |
| Spawn after the latch | Within one cooperative segment (R-07-037a), parent reads child 1's `Failed`, latches bit, then `spawn`s child 2 already marked; child 2 runs unstarted path (`Cancelled`, zero body events), and parent's next checkpoint joins both. |
| Capacity and timeout | Full pool -> `CapacityExhausted(pool)` + unchanged dormant value; client wait timeout leaves task in scope; scoped timeout cancels/joins under `B_terminal` (including `too_late` committed child). |

The [combined client](full-language-review.md#composed-client-and-inhabited-entry) adds a repeatable choice callback and atomic counter commit (`N=4`, `n=2`, source `[1,2]`, dst `[1,2,0,0]`; packet owner, frame, and `AddOnce` outside delimiter; final checkpoint + single aligned `AMOADD` form bounded commit segment emitting `Added(c,g,k,n,old)` before next checkpoint; second child tests simultaneous failure/join; service mapping requires explicit cancellation/commit declaration and generation).

| Well-formed change to a positive case | First refusing premise |
| --- | --- |
| Clone one-shot `k` or store in shared cell and invoke aliases | `Dup` for transitive owner/loan or one-shot consumption (cell descriptor copies ≠ contents). |
| Keep `AddOnce` inside multi-shot delimiter | `Dup` for unique commit token (callback repeatability insufficient). |
| Dispose `k` without erasing packet or inspecting child failure | `Dispose` erasure or mandatory-verdict elimination obligation. |
| Resume after parent expires, move self-ref frame, or store absolute ref into captured segment | `Suspend` live incarnation/stable address/parent lifetime; `Capture`/`Suspend`/`Dup` frame-relative premise. |
| Perform via captured handler capability outside handler scope | Lexical-scope premise (every capture must be in scope at use). |
| Pass closure retaining `c` into `c`'s own handler clause (arg or cell) | Lexical-scope premise (arg types bar body-bound capabilities; clauses exclude own `c`). |
| Spawn child whose dormant value captures handler capability | Lexical-scope premise (spawned values type with no handler capability in scope). |
| Resume/clone/rehandle/dispose `k` while clause holds arg loan into `k`'s frames | Argument-loan premise (loan must end before acting on `k`). |
| Resume shallow `k` retaining its handler capability outside `rehandle` | Shallow rehandle premise (delimiter hole filled only by `rehandle` frame). |
| Rehandle shallow `k` with handler outside specialized set | Finite rehandler set (slot sizing and $O(1)$ dispatch fixed at specialization). |
| Perform via handler capability absent from enclosing effect contract | Effect-contract membership. |
| Return parent writable owner while pending child or returned view holds loan | Indexed exit restoration and structured-scope extent. |
| Skip ready-await checkpoint when cancel bit is set | Checkpoint trace and cancellation-priority simulation. |
| Clear cancel bit in mask or resume ordinary work after accepted cancel | Sticky cancellation invariant and cleanup-only transition graph. |
| Spawn child from cleanup graph | Cleanup-only graph (no registration edge). |
| Register into scope from child holding scope handle | Owner-only registration (scope handles do not transfer to children). |
| Spawn after latch and claim child body events or `ok` | Registration-time marking (unstarted `cancelled` path only). |
| Reuse terminal slot under live reader, DMA holder, or pending sweep | Request reclamation and release-to-Reusable gate. |
| Ignore sibling failure or overwrite full completion record | Mandatory outcome elimination / pre-reserved completion capacity. |
| Free task on `too_late`, `not_live`, or wait timeout | Missing terminal ownership transfer and quiescence/reclamation evidence. |
| Add unbounded cleanup retry, forwarding cycle, or ready-task queue | Finite path/ranking proof or R-07-037a lowering obligation. |
| Mutate packet after counter-only AMO as if published | Distinct publication/ownership theorem (counter gives no payload access). |

Negatives must preserve valid parsing/resolution, unrelated entry resources, and op identities, failing at the named premise (not syntax errors or timeouts); deferred cases are not first-release duties.

<a id="open-laws-and-amendment-duties-for-q25d"></a>

## Proof and admission obligations

Each row is a theorem obligation over `Interpret` and the selected anchor (including exact source correspondence), scoped to the commissioned subset (one-shot/sequential async omit cloning, shallow rehandling, and general grade domains until commissioned):

| Open obligation | Required statement and evidence |
| --- | --- |
| `HA-capture-substitution` | Context moves preserve usage dependencies, separation, capabilities, and loans; reply substitution preserves deep/forwarded contracts. Selection reaches named frame and captures intervening frames unexecuted; effect-polymorphic handlers never intercept param capabilities. Lexical scoping holds across args, replies, cells, and spawns; arg loans resolve to `k`'s invocation frame and end before resume/dispose. Include nested envs and forwarding adapters. (Deferred clone/shallow: close arg loans before clone/rehandle; shallow hole resolves only to same-signature rehandler.) |
| `HA-resume-dispose` | One-shot transfers once; zero-shot disposal closes erasure, restoration, verdicts, and protocols on every exit. Duplicated capabilities authorize `perform` only. (Deferred multi-shot: transitive `Dup` for separated invocations, fresh `Delta_i`, compositional traces, clone-local internal refs/handlers; mutable-cell continuations keep disposal duties.) |
| `HA-suspend-scope` | Every activation preserves frame typed representation, stable concrete addresses, and loan tree; parents/frames release only after all child indexed outcomes and returned views discharge. Direct await composes nested state without child registration, keeps lexical capabilities, and restores helper resources. |
| `HA-cancel-progress` | Relate sticky-bit/commit machine to R-12-097 replies with unique terminal result, finite masks, and delivery/child/quiescence bounds; direct helpers inherit cancel/commit without fresh mask budgets or duplicate cleanup. Distinguish `Completed(Err(e))` from `Failed` (fixed-order policy / explicit scope exit). Cover owner-only registration, marked post-latch registrations, cleanup adding none (`B_tail` over fixed cleanup-entry child set; `B_terminal` bounding grandchildren), paths with both decision delay and committed suffix, and crash/cleanup-failure safety without assuming cleanup. |
| `HA-lowering-erasure` | PC-graph simulation of checkpoints, slot lookup, return transforms, and indexed exits; erasure keeps executable tags/effects; one-shot preserves stable frames. (Deferred clone/rehandle: delimiter-relative refs from entry so capture/Dup copy without rewriting, resolving via invocation frames/incarnations including shallow holes and finite rehandler dispatch.) Prove legal effect motion/cloning across checkpoints/commits/handlers; link graph cost/storage to TAL and pinned Sail. |
| `HA-combined-embedding` | Instantiate interface with real bounded async service (helper, child, outcome/cleanup negatives); prove no-suspension restriction matches synchronous core semantics/exits. Later cell/multi-shot extensions instantiate their protocol and combined counter/search fixture. |

The [extension plan](../../PLAN.md#language-extensions) assigns implementation.

### Local qualification evidence (`Q25bg`)

For `HA-combined-embedding`, the [Rocq proofs](../../tools/rocq/extension_clients.v)
check equivalence with the synchronous core when suspension is excluded.
One-shot resumption and disposal without resumption preserve the resources
of the modeled carrier. The [implementation](../../tools/toolchain/extension_clients.py)
and [tests](../../tools/tests/test_holdfast_extension_clients.py) reject
adapter-only capture checks and unsupported substitutes such as
`multi_shot_clone`, `shallow_rehandle` and `unbounded_loop`. Rocq and
`rocqchk` check these results without axioms or an import of
`graded_cbv_span_carrier`. The [machine laws](../../PLAN.md#q25bt),
[target correspondence](../../PLAN.md#q25bu) and
[admission criteria](../../PLAN.md#q25bv) require separate evidence.

The local checker requires a service trace. It matches the captured resources,
continuation identity and reply resources to the embedding account. Declared
helper and child features require corresponding trace events. The synchronous
restriction admits a ready helper and refuses a pending await.
The trace replay audits that resumption returns the captured resources and
reply, and that disposal discharges its obligations. The negative neighbors
include a discarded mandatory verdict and a cancelled outcome after a commit.

| Platform requirement | Acceptance evidence |
| --- | --- |
| R-08-045 through R-08-047 | Declare and account for all frames, scopes, continuations, and completions under [runtime storage](full-language-review.md#runtime-storage). |
| R-05-009 and R-05-020a | Check interpreted computation, exact source correspondence, and concrete laws. [Frontend admission](full-language-review.md#frontend-admission) |
| R-05-100 and R-07-037a | Prove typed absence and cooperative reactions over PC graph with bounded nonblocking joins and explicit exits. |
| R-12-093 through R-12-095, R-12-097, R-12-100 | Use declared control replies, terminal ownership, completion capacity, and device quiescence. |
| R-05-132 through R-05-134 and R-11-006 | Project source evidence into admitted TAL attributes and separate kernel-checked obligations with schedule evidence. |
