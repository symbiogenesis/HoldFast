# Finite-state model checking

The development checker explores authored finite machines with exact state
identity. It checks invariants and transition reachability, and it replays a
shortest invariant counterexample from the initial state.
[Machine semantics](../language/reference.md#finite-state-model-checking) ·
[Command and verdicts](../../tools/README.md#finite-state-model-checking)

## Checking every event

The [copy history example](../../examples/copy_history.hf) tracks two requests.
Each action records one event. Counters summarize earlier events so a finite
state can express properties of the whole prefix. Publication requires initialized
data, delivery follows request order, each request has at most one terminal
outcome, and reclamation waits for the reader. Check the last condition with
`always ReclaimAfterReaders: reclaimed == old(reclaimed) || old(readers) == 0u8`.
The checker tests this predicate before deduplicating the destination state.
The [mutation tests](../../tools/tests/test_holdfast_model_check.py) break
each guarantee independently and replay the failing trace.

The same file contains `CopyCalls`, a separate machine for observations at the
serialized [copy service](../../examples/copy_service.hf) call boundary.
The [C11 observer](../../tools/tests/fixtures/copy_history.c) submits two
one-byte requests, tries to submit a duplicate, takes with too little space
and then takes both requests. At each return it samples the ring counters,
two staging bytes, output values and success flag. The
[replay test](../../tools/tests/test_holdfast_model_check_copy.py) checks the
generated adapter at `-O0` and `-O2`. Changing staging on a duplicate,
clobbering the length on refusal or corrupting the first delivery fails at
the corresponding call. These observations cover call boundaries only.
They cannot establish the order of stores inside a call.

To replay a recording, pass `--trace FILE` to `model-check SOURCE MACHINE`.
Supply one UTF-8 JSON object of at most 4 MiB, with exactly three fields.

| Field | Value |
| --- | --- |
| `machine` | Selected declaration name |
| `source_sha256` | Lowercase SHA-256 of the exact source bytes |
| `trace` | Nonempty array of objects with `action` and `state` |

Start with a null action and the complete initial state. Each later entry names
one enabled transition and records every field after simultaneous updates.
Encode a Boolean as a JSON Boolean and a byte as an integer. To replay a search
failure, take `machine` and `source_sha256` from the report and `trace` from
`counterexample.trace`. Replay checks each guard, snapshot and property and
identifies the first failure by zero-based index. The result binds the trace
digest. Success covers just the supplied prefix. Establishing that an observer
reported every event of an implementation requires separate evidence.

## Extension contract

Use the same checked pure, total transition bodies for exhaustive exploration,
implementation replay, and seeded simulation. Bind the model to the locked
declarations and their finite input domains. Each parameterized transition
must enumerate every value in its domain. Report whether an action, or an
explicitly required action instance, has a reachable enabling state. Trace
replay must check each recorded input, guard, and next state. Shrinking must
replay the shortened trace and confirm the same failure. Qualifying target
behavior requires evidence linking the executed transition to those bodies.
[Arena replay](../language/systems-profile.md#fixed-capacity-arena-trial) ·
[Deployed claims](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)

A leads-to clause requires its consequent at or after each reachable occurrence
of its antecedent on a fair maximal execution. Accept fairness only as an
explicit assumption on a named transition or action family. Weak fairness
requires an action enabled continuously from some point to recur. Strong
fairness requires an action enabled infinitely often to recur. Terminal states
remain valid finite executions and need their own check for a pending
consequent. Detect both a never-triggered antecedent and a trigger from which
the fairness assumptions permit no execution. Replay a violating finite trace
or a prefix and cycle with the triggering state, absent consequent, and
fairness evidence. A progress verdict requires complete search within its
declared bounds.
[Distributed progress trial](../../PLAN.md#q25ib)

For refinement, type-check the state projection and action mapping against
the selected abstract model. Check that the concrete initial state maps to an
abstract initial state and each reachable concrete step projects to a permitted
abstract step or an explicitly allowed stutter. Transport liveness only with a
separate argument about infinite stuttering and preservation of fairness.
Bind both models, the projection, and the action mapping in the verdict.
[Protocol and trace trial](../../PLAN.md#q25ib)

Symmetry reduction may permute identities only in an explicitly finite nominal
domain. The checker must establish that allowed permutations preserve the
initial set and properties, and that guards, updates, and action labels commute
with renaming. Ordering, numeric encodings, fixed identities, and calls with
unchecked behavior can violate those conditions. If reduction also covers
progress, it must preserve the declared fairness and triggering predicates.
Reconstruct and replay a concrete witness from the original initial state.
[Resource model trial](../../PLAN.md#q25bs) ·
[Assurance claim status](../extensions/assurance-profiles.md#claim-status-and-what-each-status-licenses)
