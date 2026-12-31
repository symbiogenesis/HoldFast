<!-- description: Reproduce the source typing, command, contract and finite analysis proofs and identify the exact fragment checked by each result. -->

# Checking the source theory

Run `python tools/run.py holdfast-parser check-source-theory` on Windows or
`python3 tools/run.py holdfast-parser check-source-theory` in WSL or Linux.
Use `--section` for one row below. For a full replay the
[producer](../../tools/toolchain/source_theory.py#qualify) builds shared
units once in a fresh directory. It checks the independent statement types,
requires an empty assumption ledger, audits the named declarations with
`Print Assumptions` and runs `rocqchk` over the complete local unit list.
It uses no cached proof verdict or external solver. The
[review digests](../../tools/toolchain/source_theory.py#_review) bind
the module order, exported names and independent statement files. Compare
changes against the rules before updating a digest.

The JSON report identifies the ordered modules and statements, hashes the
source of each unit and records the producer, compiler and checker digests.
`--check REPORT` requires the same inputs and statement inventory before
repeating the proof checks. An earlier verdict alone cannot pass replay.

| Section | Rule or decision | Scope |
| --- | --- | --- |
| `typing` | [Explicit checking and conversion](../../tools/rocq/source_typing_review.v#exact_checking) | Natural binders, natural indices, indexed vectors, explicit transport, bounded levels and contextual word literals |
| `safety` | [Typed prefixes](../../tools/rocq/source_safety_review.v#every_prefix) and [erasure](../../tools/rocq/source_contracts_safety.v#all_exits) | The synchronous [command grammar](../../tools/rocq/sync_core.v#Cmd), with closing substitutions, backed locations, compatible loans, exact duties and signature calls |
| `loans` | [Exact flow](../../tools/rocq/loan_saturation_audit.v#validates_iff), [least effects](../../tools/rocq/helper_saturation.v#least) and [demand](../../tools/rocq/graded_reconstruction.v#reconstruction) | A supplied finite graph, resolved callback and place substitutions, explicit allowances and a checked telescope |
| `contracts` | [Generated conditions](../../tools/rocq/source_contracts_review.v#vc), [relative completeness](../../tools/rocq/source_contracts_review.v#exact) and [command equivalence](../../tools/rocq/source_contracts_core.v#exact) | Finite public outcomes, partial guards, bounded loops and representable exit predicates |
| `arithmetic` | [Checked translation](../../tools/rocq/source_width.v#preserves_reflects) and [decision](../../tools/rocq/source_width_decide.v#exact_decision) | Finite variable ranges, explicit widths, casts, affine comparisons, static congruences and guarded partial operations |
| `machines` | [Exact graph](../../tools/rocq/source_machine.v#exact_edges), [witness replay](../../tools/rocq/source_machine_progress.v#counterexample) and [progress certificates](../../tools/rocq/source_machine_progress.v#progress) | Resolved simultaneous updates on a finite domain, named actions and declared fairness |

The [source proof boundary](../../PLAN.md#type-system-and-verifier-metatheory)
separates the semantic rules from the shipping parser, elaborator, obligation
producer and executable. Replaying this inventory proves the listed results.
It does not identify any particular package with their inputs.

## Explicit terms and commands

[Conversion](../../tools/rocq/source_typing_review.v#exact_indices) compares
normal forms, including indices blocked on a local variable or opaque head.
[Substitution](../../tools/rocq/source_typing_review.v#substitution_typing)
respects binder depth. [Closed evaluation](../../tools/rocq/source_typing_review.v#closed_evaluation)
requires transparent natural globals and computes the proofs used by
transports. The checker distinguishes an ambiguous literal, an open proof,
an unsupported term and exhaustion from a negative decision. Its fuel
measures traversal and conversion depth. It gives no target timing bound.

A command can be well typed with no backing for a read. The
[entry relation](../../tools/rocq/source_safety_review.v#entry) rules this
out. Every prefix has a typed residual command and a bounded footprint.
[Completion](../../tools/rocq/source_safety_review.v#completion) uses
structural descent. A signature call reports effects and returns unit.
The [reborrow example](../../tools/rocq/source_safety_review.v#reborrow)
keeps the owner suspended until both shared readers close. This model
does not execute a separately compiled callee.

## Contract rules

[Execution](../../tools/rocq/source_contracts.v#run) enumerates all outcomes
of a public summary. An empty summary, undefined guard or continuing loop
at zero remaining iterations faults. Only ordinary fallthrough executes
the next command. Break exits a loop, continue consumes an iteration and
return and error propagate. [Ordered clauses](../../tools/rocq/source_contracts.v#source_contract)
take the original entry as the snapshot. A false guard can protect a
partial operation in a later clause.

The [generator](../../tools/rocq/source_contracts.v#generate) computes an entry
condition and obligations for each branch and loop body. Each continuing
edge spends one unit of the declared loop bound. The
[construction](../../tools/rocq/source_contracts.v#synthesized) uses the
weakest precondition for each remaining allowance as its invariant. The
inner annotation can refer to the enclosing allowances. Erasure recovers
the original program. Implications are Rocq proof obligations. Completeness
requires an executable predicate equivalent to the exit assertion and a
faithful representation of the generated tests.

For any [fixed bit width](../../tools/rocq/source_contracts.v#fixed_width),
a finite disjunction of cases represents every Boolean test. Enumerating
all entry states decides the triple. A [negative answer](../../tools/rocq/source_contracts.v#counterexample)
has a permitted entry and an offending outcome. The budget counts possible
entries. This construction can be exponential in the width.

For [synchronous commands](../../tools/rocq/source_contracts_core.v#lower),
sequence and branch generate structural goals. Atomic summaries use
the command evaluator. The result preserves the returned value, exit,
store, resource state and ordered footprint. Here the postcondition can be
any Rocq predicate. The [guarded update](../../tools/rocq/source_contracts.v#guarded)
also exercises a separate, nondeterministic public summary. Its error
outcome must clear the loan before propagation.

## Finite analyses

[Loan validation](../../tools/rocq/loan_saturation_audit.v#all_paths)
checks the least relation and uses node consistency to cover executed
paths. A closed table with unsupported cyclic facts fails. The
[split graph](../../tools/rocq/loan_saturation_exit.v#correspondence)
distinguishes predecessor exit kills from successor entry. Infeasible
paths can contribute facts. The
[region replay](../../tools/toolchain/loan_saturation.py#verify_region_loans)
is opt-in. [Helper effects](../../tools/rocq/helper_saturation.v#controls)
follow callback forwarding, substitutions and recursive edges. Restoring a
written value still counts as a write. [Pure demand reconstruction](../../tools/rocq/graded_reconstruction.v#bounded)
distinguishes computational uses from later type dependencies for exact
and upper-bound allowances. The
[modal proof](../../tools/rocq/graded_modal_reconstruction.v#principal)
allows slack in computational uses and requires exact type uses.

The [arithmetic reference procedure](../../tools/rocq/source_width_decide.v#replay_sound)
checks a complete cover or a countervaluation against the original
formula. Integer variables need explicit finite bounds. A failed
condition need not be reachable in a program. An incomplete search can
still report a checked counterexample.

For [machines](../../tools/rocq/source_machine.v#simultaneous), each field
reads the same pre-state. Exploration has a sufficient budget given a
finite closed domain. The [walk checker](../../tools/rocq/source_machine_progress.v#fairness)
tests both weak and strong fairness, including enabled actions that would
leave the walk. Each accepted nonempty walk supplies an
[infinite fair continuation](../../tools/rocq/source_machine_progress.v#periodic).
The positive progress certificate uses ranks and weak
fairness. This sufficient criterion does not decide general fair progress.
[Model checking](../tooling/model-checking.md#checking-progress)
