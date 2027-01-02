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
| `typing` | [Explicit checking and conversion](../../tools/rocq/source_typing_review.v#exact_checking) and [mixed binders](../../tools/rocq/source_typing_review.v#mixed_checking) | Value and natural binders, natural indices, dependent pairs, indexed unit vectors, explicit transport, structural recursion, bounded levels and contextual word literals |
| `safety` | [Typed prefixes](../../tools/rocq/source_safety_review.v#every_prefix), [provider calls](../../tools/rocq/source_safety_calls_review.v#termination) and [client obligations](../../tools/rocq/source_safety_vc_review.v#independent) | The synchronous [command grammar](../../tools/rocq/sync_core.v#Cmd) and ranked calls with closing substitutions, backed locations, compatible loans, exact duties and weighted traces |
| `loans` | [Exact flow](../../tools/rocq/loan_saturation_audit.v#validates_iff), [least effects](../../tools/rocq/helper_saturation.v#least) and [demand](../../tools/rocq/graded_reconstruction.v#reconstruction) | A supplied finite graph, resolved callback and place substitutions, explicit allowances and a checked telescope |
| `contracts` | [Generated conditions](../../tools/rocq/source_contracts_review.v#vc), [finite replay](../../tools/rocq/source_contracts_finite_review.v#supplied) and [relative completeness](../../tools/rocq/source_contracts_finite_review.v#completeness) | Finite public outcomes, partial guards, bounded loops, finite local layouts and representable exit predicates |
| `arithmetic` | [Checked translation](../../tools/rocq/source_width.v#preserves_reflects) and [decision](../../tools/rocq/source_width_decide.v#exact_decision) | Finite variable ranges, explicit widths, casts, affine comparisons, static congruences and guarded partial operations |
| `machines` | [Exact graph](../../tools/rocq/source_machine.v#exact_edges), [witness replay](../../tools/rocq/source_machine_progress.v#counterexample) and [progress decision](../../tools/rocq/source_machine_review.v#arbitrary) | Resolved simultaneous updates on a finite domain, named actions, weak and strong fairness |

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

The [mixed rules](../../tools/rocq/source_typing_review.v#mixed_substitution)
track value and natural binders separately. An indexed recursive step can
use its predecessor's result. [Closure evaluation](../../tools/rocq/source_typing_review.v#closing_evaluation)
interprets opaque natural heads using a valuation. Conversion still treats
those heads as opaque. The [omission relation](../../tools/rocq/source_typing_review.v#omission_exact)
specifies which nested annotations an expected type recovers. It does
not infer arbitrary implicit arguments or assign meanings to open proofs.
For [indexed matches](../tooling/elaboration-prototype.md#checking-indexed-branches),
use `holdfast-parser check-transports tools/tests/fixtures/indexed-union.hf`
to replay the elaborated branch evidence.

A command can be well typed with no backing for a read. The
[entry relation](../../tools/rocq/source_safety_review.v#entry) rules this
out. Every prefix has a typed residual command and a bounded footprint.
[Completion](../../tools/rocq/source_safety_review.v#completion) uses
structural descent. A primitive signature action reports effects and returns
unit. A [provider dispatch](../../tools/rocq/source_safety_execution.v#runs)
also executes the private body. Each nested dispatch must decrease the
declared rank. The [prefix bound](../../tools/rocq/source_safety_calls_review.v#every_prefix)
charges weighted invocations and checks a separate minimum for each final
exit. Discarding an unused return retains writes, errors and cleanup.
For [shared reborrows](../../tools/rocq/source_safety_calls_review.v#last_reader)
of one location, closing a child restores the previous loan stack.
Writes remain blocked until the last reader closes.

The [client generator](../../tools/rocq/source_safety_vc.v#generate)
checks the public precondition and requires the continuation for every
allowed response. A [link proof](../../tools/rocq/source_safety_vc_review.v#independent)
gives an execution, establishes its postcondition for every run and
validates the generated command obligations for every sufficiently deep
expansion before and after erasure. A compatible provider must establish
its own body typing and decrease. The theorem concerns core programs and
does not establish separate compilation.

### Mixed ranges across opaque calls

The [batch rule](../../tools/rocq/source_safety_ranges_review.v#decision)
uses the entry owners, live loans and each pair of requests. Each cell
has a distinct loan identifier and restoration duty. For two
[half-open ranges](../../tools/rocq/source_safety_ranges_review.v#separation)
with consecutive identifiers and duties, each request must be eligible
at entry. The ranges may overlap only if both are shared. Touching and
empty ranges do not overlap. The core accepts exactly these batches.
[Closing in reverse order](../../tools/rocq/source_safety_ranges_review.v#restoration)
restores the entry state, including any previous loans.

A provider could close an exclusive loan, write twice and borrow again,
leaving the original value, identifier and duty in place. The
[token check](../../tools/rocq/source_safety_protected.v#check_frame)
rejects [that provider](../../tools/rocq/source_safety_ranges_review.v#temporary).
It checks both branches for explicit closes or transfers of protected
tokens and checks each declared primitive footprint. The separate typing
proof covers call resolution and access permissions. On
[every prefix](../../tools/rocq/source_safety_ranges_review.v#every_prefix),
the original and erased executions keep each protected loan live, avoid
writes to its cell and avoid reads of exclusively lent cells. Abrupt exits
consume protected local duties and preserve nonlocal loans.

The [recursive example](../../tools/rocq/source_safety_ranges_review.v#checked_invocation)
reads a shared cell and writes a disjoint scratch cell at each descent.
The invocation count, including the outer call, is one plus the argument.
The caller releases its batch after normal return. Error, break and
continue close the batch during propagation. The fifth exit transfers a
fresh shared child. The caller can [read through the child](../../tools/rocq/source_safety_ranges_review.v#reuse)
and must close it before writing. The [five traces](../../tools/rocq/source_safety_ranges_review.v#exits)
include overlapping readers, an exclusive tail and an unrelated returned
loan. Cleanup requires distinct owner keys.

The [exclusive access rule](../../tools/rocq/source_safety_exclusive_review.v#decision)
accepts exactly an initialized cell and its live local exclusive loan
in a valid resource state. The handle names the location, loan and duty.
[Writing through the child](../../tools/rocq/source_safety_exclusive_review.v#writeback)
preserves every other location and leaves the loan table unchanged.
The parent can neither read nor write that cell. The
[mixed batch](../../tools/rocq/source_safety_exclusive_review.v#controls)
checks both exclusive cells, a neighbouring handle, swapped duties,
shared readers, absent initialization and use after restoration.

These operations extend the store model for a
[carried field](../../tools/rocq/lending_loop_cursor.v#carried). They use
natural location numbers and assume the caller supplies the right handle.
General command typing, source place resolution, handle freshness across
reuse of an identifier and duty, and target memory laws remain separate.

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

[Local layouts](../../tools/rocq/source_contracts_finite_review.v#encoding)
concatenate fields of different fixed widths. Width one represents a
Boolean. Disjunctions of field tests represent all Boolean predicates on
that layout. [Loop tables](../../tools/rocq/source_contracts_finite_review.v#lookup)
use the enclosing allowances as part of the key. In the
[nested example](../../tools/rocq/source_contracts_finite_review.v#histories)
the same inner state needs different answers depending on the outer budget.
Loading the tables recovers sufficient annotations and preserves erasure.

The [resolved assertion language](../../tools/rocq/source_contracts_language.v#expressions)
uses Boolean constants, individual field comparisons with word literals,
conjunction and disjunction to express every such case. At a loop head, the
[measure](../../tools/rocq/source_contracts_rank.v#least) is the least
remaining allowance with a true case for the current state and the saved
outer measures. The invariant says that a case exists. Rank zero requires
a defined false guard. At rank `j + 1`, fallthrough and `continue` must
restore the invariant at rank at most `j`. The body can use `j` in a
nested loop even if it has changed the outer counter.

The [relative completeness theorem](../../tools/rocq/source_contracts_rank_review.v#completeness)
applies to bounded programs over any such finite layout. It assumes an
executable test representing the exit predicate and valid implications
between assertions. Every valid triple has a derivation and an annotation
with valid entry, preservation and decrease conditions. Erasing the
annotation recovers the same command. A [public call](../../tools/rocq/source_contracts_rank_review.v#summary)
requires a nonempty reply set and checks every permitted exit and state.
The [examples](../../tools/rocq/source_contracts_rank_review.v#saved) distinguish
two outer ranks, a missing key, an inadequate invariant and a stationary
back edge. This construction can enumerate exponentially many cases.
It supplies no general invariant search for the elaborator.

[Manifest replay](../../tools/rocq/source_contracts_manifest.v#exact)
regenerates the ordered outcomes for every entry, including faults and
the snapshot used by exit clauses. Removing an
[error outcome](../../tools/rocq/source_contracts_finite_review.v#missing_error)
fails even when every supplied row passes. This checks a finite contract
and its evidence. A separate correspondence is needed to identify them
with a particular package's emitted obligations.

For [synchronous commands](../../tools/rocq/source_contracts_core.v#lower),
sequence and branch generate structural goals. Atomic summaries use
the command evaluator. The result preserves the returned value, exit,
store, resource state and ordered footprint. Here the postcondition can be
any Rocq predicate. The [guarded update](../../tools/rocq/source_contracts.v#guarded)
also exercises a separate, nondeterministic public summary. Its error
outcome must clear the loan before propagation.

### Replay a finite contract

Run the [two-function example](../../examples/contracts/LoopContracts.hf) on Windows
with the command below. Use `python3` on Linux or in WSL.

```text
python tools/run.py holdfast-parser check-finite-contract examples/contracts/LoopContracts.hf
```

`Sweep` calls `Relay` inside two countdown loops. Its caller must supply
equal inputs. The [reader](../../tools/toolchain/source_contracts.py#replay)
compares resolved call sites and the ordered function and proof exports
against the elaborator. The generated Rocq unit checks each proof against
the expected type and compares a separate inventory of both branch arms,
back edges, writes, calls and exits with the projected program.
It checks each function on all allowed inputs. At a call it uses only
the [provider's public equalities](../../tools/rocq/source_contracts_language.v#application).
Every permitted execution must return the emitted function's result and
satisfy every authored postcondition. The [erasure proof](../../tools/rocq/source_contracts_language.v#erasure)
preserves the full ordered outcomes after removing authored loop checks.
Pass `--check REPORT` to compare an earlier JSON report before fresh replay.

This command accepts up to 16 public Boolean functions in one file.
Use parameter equalities in `requires`, and `result == parameter` in
`ensures`. Declare helpers before callers. Use positional Boolean
arguments, initial `var` declarations, Boolean tests, assignments,
`if`, `break` and returns. A loop tests `counter > 0usize`, uses Boolean
invariants, declares `decreases counter` and ends with `counter -= 1usize;`.
Counters take literals through 15 and cannot otherwise change while
active. The reader limits each function to ten state bits and a conservative
100,000 statement visits across the state space. A limit or unsupported
construct stops replay. Parsing, resolution and projection to the reviewed
syntax remain trusted. This check covers the emitted mathematical functions
and their source results. General package and resource correspondence
remain with [contract soundness](../../PLAN.md#q25td).

## Finite analyses

[Loan validation](../../tools/rocq/loan_saturation_audit.v#all_paths)
checks the least relation and uses node consistency to cover executed
paths. A closed table with unsupported cyclic facts fails. The
[split graph](../../tools/rocq/loan_saturation_exit.v#correspondence)
distinguishes predecessor exit kills from successor entry. Infeasible
paths can contribute facts.

The [region replay](../../tools/toolchain/loan_saturation.py#verify_region_loans)
checks the solver's answers against the original uses, declarations, scope
boundaries, subset constraints, issues, kills and invalidations. The
[backward pass](../../tools/rocq/loan_region_review.v#live_iff) keeps demand
within a local definition and blocks propagation to its predecessors unless
that definition also uses the origin. The
[forward subset pass](../../tools/rocq/loan_region_review.v#subset_iff)
composes constraints at each point and transfers a pair only if both ends
are live at the successor. An explicit self edge survives. Transitivity
alone cannot add a self edge.

[Replay](../../tools/rocq/loan_region_review.v#check) starts with no derived
rows. Each step adds a new fact. The bound counts reported rows and the
possible local demands hidden at definition points. Rocq proves that this
bound suffices for every correct table. A shorter claim cannot justify
itself by omitting a row or supplying an unsupported cycle. The
[combined check](../../tools/rocq/loan_region_review.v#validation) compares
those answers, the forward loan table, live loans and invalidation conflicts
in both directions. For [higher-ranked escapes](../../tools/rocq/loan_region_review.v#escape_iff)
and [undeclared outlives requirements](../../tools/rocq/loan_region_review.v#outlives_iff),
the checker propagates universal origins over the checked graph and compares
parameter reachability with the declarations alone. Replay checks the
diagnostic point and endpoints. The [outlives query](../../tools/rocq/loan_region_review.v#queries)
then checks `can_outlive` on every ordered pair of declared origins at
each graph point, including refusals. It leaves the intermediate explanation,
source locations and [graph construction](../language/loan-analysis.md#input-and-composition)
outside these proofs.

[Helper effects](../../tools/rocq/helper_saturation.v#controls)
follow callback forwarding, substitutions and recursive edges. Restoring a
written value still counts as a write. [Pure demand reconstruction](../../tools/rocq/graded_reconstruction.v#bounded)
distinguishes computational uses from later type dependencies for exact
and upper-bound allowances. The
[modal proof](../../tools/rocq/graded_modal_reconstruction.v#principal)
allows slack in computational uses and requires exact type uses.

For the separate [graded core](../../tools/rocq/graded_core_review.v#exact),
the computed rows characterize derivations with exact type comparison
or [subtyping](../../tools/rocq/graded_core_review.v#subgraded).
[Open binder replay](../../tools/rocq/graded_core_review.v#open_binders)
checks the computation row and adds uses in later annotations to the
type row for each binder. [An example](../../tools/rocq/graded_core_review.v#later_type_only)
requires four type uses and zero computation uses. The proof begins
with the resolved telescope and terms.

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
The [decision theorem](../../tools/rocq/source_machine_review.v#arbitrary)
also converts an arbitrary fair violation to a finite witness. The search
requires a reachable trigger and accounts for terminal continuations.
[Replay a progress verdict](../tooling/model-checking.md#replay-a-progress-verdict-in-rocq)
to check the supplied graph and answer against a resolved machine.
Field resolution and implementation scheduling remain separate obligations.

For [two machines](../tooling/model-checking.md#comparing-two-machines),
the [trace theorem](../../tools/rocq/source_machine_refinement_review.v#preservation)
projects each finite path from reset. The [progress theorem](../../tools/rocq/source_machine_refinement_review.v#progress)
projects violations using the finite witness characterization. A terminal
violation stays terminal. A repeating walk retains a visible action because
every hidden step lowers a natural number. For weak fairness, the hidden
steps leading to the next visible action have the same projected source,
including across the end of the walk. For strong fairness one enabling
source on the projected walk suffices.

## Replay arithmetic obligations

Run the following on Windows. Use `python3` in WSL or Linux.

```text
python tools/run.py holdfast-parser check-refinement examples/contracts/IntegerRefinement.hf
```

[Replay](../../tools/toolchain/source_refinement.py#replay) selects the
binary word equations from successful elaboration or the first supported
residual scalar obligation that stopped it. The example checks a guarded
byte increment and signed remainder at the minimum value. A successful
word replay audits both the emitted proof names and the independent
formulas. A proof of one residual obligation does not admit the file.

Only an initial sequence of variable comparisons with constants may
narrow the enumeration. [Coverage](../../tools/rocq/source_width_scope.v#coverage)
requires a proof that the cuts account for all typed inputs, including
unbounded naturals. A [countervaluation](../../tools/rocq/source_width_scope.v#refutation)
requires true premises and a defined false conclusion. An undefined
premise cannot serve as a refutation.

`--max-models` sets the per-obligation budget from 0 to 4096, default 256.
An incomplete search can refute a residual goal. Unsupported or exhausted
obligations cannot pass. Save the JSON output and use `--check REPORT`
to compare the inputs and replay the proofs. Parsing, elaboration and the
Python projection from source terms to formulas remain trusted.
