# Finite-state model checking

The development checker explores authored finite machines with exact state
identity. It checks invariants and transition reachability, and it replays a
shortest invariant counterexample from the initial state.
[Machine semantics](../language/reference.md#finite-state-model-checking) ·
[Command and verdicts](../../tools/README.md#finite-state-model-checking)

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
