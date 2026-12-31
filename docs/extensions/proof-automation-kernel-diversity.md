<!-- seo-title: Slotted e-graphs and independent proof checking | HoldFast -->
<!-- description: Learn how HoldFast uses slotted e-graphs to prove equalities under binders and independently rechecks a subset of Gallina alongside Rocq. -->

# Slotted e-graphs and independent minimal-CIC kernel diversity

> Design for binder-aware equality saturation and an independent checker for
> the [minimal CIC fragment](../assurance/verification-strategy.md#research-and-semantic-boundaries).

## Scope and boundary

Slotted e-graphs extend the existing congruence-closure prover with bounded
reasoning under binders. The mathematical elaborator uses a guarded fallback
for lambda and beta equalities. [Existing certificates](../../tools/toolchain/proof_certificates.py) · [Qualification record](../assurance/completion-log.md#q25ev-qualify-binder-aware-slotted-e-graph-equality-saturation)

The independent minimal-CIC checker addresses bugs that `rocq c` and `rocqchk`
could share because both use Rocq's OCaml implementation. The Python checker
can recheck selected Gallina units alongside Rocq through `check-minicic --dual`.
Local package replay uses the [declared Gallina subset](#local-gallina-packages).

<a id="slotted-e-graphs-for-binders"></a>

## Slotted e-graphs for binder-aware equality saturation

HoldFast's slotted e-graph represents bound variables by de Bruijn indices
in `slot` nodes. Index zero names the nearest binder. Alpha-equivalent terms
share an e-class, while free variables retain their spelling.

- `fun x => f x` and `fun y => f y` have the same canonical form, so inserting
  either reuses the same e-class without an alpha-rewrite rule.
- `push_version` and `pop_version` isolate branch-local equations. Separate
  caps bound nodes, merges and saturation iterations.
- `saturate_and_explain(lhs, rhs)` finds a shortest path through recorded
  equality edges between the original terms and emits a Gallina certificate
  for Rocq replay. Congruence steps include proofs for the children.
  Only matching instances of rules supplied to this query enter
  `emitted_rules`. The theorem is relative to those equations. The
  [elaborator](../../tools/toolchain/elaborate_proofs.py) checks conversion
  or reconstructs a proof from the facts in scope before accepting a goal.
  `slotted_cert_sound` relates the checked certificate to the modeled equality.
  A negative control checks that `fun x => x` differs from `fun x => y`
  where `y` is free.

### Opt-in rewrite lemmas

The proposed rewrite registry names a checked equality theorem, an oriented
pattern and its admitted scope. The pattern has a defined head and binds every
variable used by its replacement or guard. Packages opt into exported rules by
qualified identity. A rule may use erased premises, including facts established
by a local branch. Each applied use carries a checked instantiation of the
theorem and a proof of every premise in scope at that use. Branch-local facts
expire on leaving the branch or when an operation invalidates their snapshot.
Bound matching and saturation and report budget exhaustion. Definitional
equality keeps the language's conversion rules.

For executable simplification the optimization pass also establishes its
[preservation obligations](unified-source-contract.md#optimization-stages-and-evidence)
on the transformed IR. In particular, proof erasure provides no justification
for dropping operand evaluation, observable effects, resource uses or failure
exits. Report the theorem identity, matching source and IR sites, and applied
proof or missed premise through [verification at a source site](../tooling/tooling-protocols.md#verification-at-a-source-site).
Check the same rewrite under a valid guard and on a reachable unguarded path.
Replay the certificates for the applied case and refuse a changed theorem or
stale guard certificate. [Cinch laws and rewrites](https://cinch.systems/learn/19-rewrites-and-performance/)

The [Stage 0 inspection](../../tools/toolchain/native_stage0_rewrite.py)
supports one rule, [`StageSpecialize.mask_lt`](../../tools/rocq/native_stage0_specialize.v#mask_lt).
It replaces a register comparison `r < k` by true when the current register
holds an integer bounded by `b` and `b < k`. The [local proof](../../tools/rocq/native_stage0_specialize.v#apply_mask_lt)
derives that bound from a successful execution of the preceding assignment.
For every choice of argument and result registers, the
[inlined assignment](../../tools/rocq/native_stage0_pipeline.v#slot_copy)
and the [retained call](../../tools/rocq/native_stage0_pipeline.v#slot_call)
implement the corresponding masked result and fallback. Both preserve the
caller's memory, frame slots and loans. Passing a capability traps without
writing a result. The pass
[invalidates the bound](../../tools/rocq/native_stage0_specialize.v#post)
if a load overwrites the register. The inspection matches one guard in
`SlotIndex` and checks the complete [service projection](unified-source-contract.md#stage-0-specialization-and-inlining)
at depth 4,256. This opt-in replay uses the existing specialization pass.
It does not register new rules for packages or alter definitional equality.

<a id="independent-minimal-cic-second-checker"></a>

## Independent minimal-CIC second proof checker

The standalone Python checker implements a subset of Gallina without sharing
Rocq code. Match arms use a single constructor with variable or wildcard
arguments. The [parser](../../tools/toolchain/minicic_checker.py) rejects
nested constructor patterns and checks each `return` annotation as a type
in the scrutinee's context.

Before parsing, the checker rejects `SProp`, universe or sort polymorphism
(`Polymorphic`, `Cumulative`, `NonCumulative`), `CoInductive`,
`CoFixpoint`, `Module Type`, `Register`, `Primitive`, `vm_cast_no_check`,
`native_cast_no_check`, `native_compute`, `Admitted`, `admit`,
`Type in Type`, `Unset Guard`, `Unset Positivity`, `Axiom`, `Parameter`
and `Conjecture`.

The checker then enforces four rules.

1. **Predicative universes.** Use `Prop : Type(0)`,
   `Type(i) : Type(i+1)`, `Prod(_, Prop) : Prop` and
   `Prod(Type(i), Type(j)) : Type(max(i, j))`. Reject `Type(i) : Type(i)`
   cycles and oversized constructor arguments (`no_type_in_type`,
   `ctor_arg_fits`, `large_inductive_rejected`).
2. **Strict positivity and elimination.** Check constructor domains
   after weak-head reduction (`whnf`). `strictly_positive_arg` rejects
   negative occurrences even behind transparent definitions.
   `prop_elim_allowed` permits large elimination from `Prop` only for
   empty inductives or those with one constructor taking only proofs.
3. **Structural recursion.** A recursive `Fix` call must pass a strict
   subterm of the decreasing parameter in position `rec_arg`.
   `fix_call_guarded` and `fix_wrong_arg_rejected` rule out unchanged
   arguments such as `Fix f (n : nat) := f n` and misplaced decreases.
4. **Bounded conversion.** `whnf` and `convertible` check alpha, beta,
   delta, iota, zeta and eta conversion, including constructor-indexed
   `Match` branches and dependent motives. Fuel exhaustion leaves the
   check unresolved.

Dual-kernel acceptance requires both the independent checker and Rocq
(`rocq c` and `rocqchk`) to accept the same inputs with empty assumption sets.

### Local Gallina packages

Supply a root `.v` unit and its reachable local units with repeated
`--dependency` arguments. Each filename stem names a unique unit. Leading
`Require` declarations resolve qualified references, and `Require Import`
also exposes the unit's top-level declarations unqualified. The checker
resolves the dependency graph before checking declarations in each unit.
Missing units, cycles, unreachable inputs and assumption declarations fail.

```console
python tools/run.py holdfast-parser check-minicic Consumer.v --dependency Support.v --dual
```

The package check accepts up to 64 units of 65,536 bytes each and reports the
SHA-256 of each exact input and a digest of the ordered closure. With `--dual`,
Rocq compiles the same bytes in a fresh directory with scrubbed search paths,
and `rocqchk` checks the closure with an empty assumption allowance. The
package input uses the minimal-CIC Gallina subset. The ordinary mathematical
package emitter's library imports, Gallina prelude and tactics require a
wider checker or a compatible proof-term producer.
The [finite map replay](../tooling/map-replay.md) supplies such a producer
for the locked map library and its roster client.
[Locked mathematical packages](../tooling/elaboration-prototype.md#locked-mathematical-packages)

### Conversion and parallel checking

The default checker runs serially. Use `--reference` to disable the shortcuts
below. Either mode accepts `--jobs N` for one to eight workers and `--dual`
for independent Rocq replay. The [map trial](../tooling/map-replay.md#checker-comparison)
compares the same inputs, including a false claim.

- When a function starts with consecutive lambdas, the [reducer](../../tools/toolchain/minicic_checker.py#_fused_beta)
  substitutes several supplied arguments in one traversal. It charges one
  unit of fuel per lambda. Under a binder it keeps local indices intact,
  shifts the selected argument by the remaining depth and lowers more distant
  indices by the number of removed binders. It retains at most the latest
  shift of each argument within this application and checks its depth on use.
- The [arithmetic reducer](../../tools/toolchain/minicic_arithmetic.py)
  recognizes closed calls to `madd`, `mleb`, `mltb` and `meqb`. It checks the
  transparent definition, constructor layout and required helpers against
  the [map definitions](../../tools/toolchain/MapKernel.v). It follows
  transparent numeral aliases and nested additions. Each operand may visit
  at most 256 nodes. Operands and numeric results may have up to 128
  successors. An unmatched definition, open operand, opaque alias, larger
  input or insufficient fuel for the shortcut resumes ordinary reduction.
- The [checker](../../tools/toolchain/minicic_checker.py) keeps at most
  4,096 reductions and 4,096 conversion answers during one definition check.
  It retains the exact input nodes and keys each computation by node identity
  and fuel. Open indices stay neutral. Both equality and inequality can be
  reused. The first completed miss beyond capacity clears that table and
  inserts the new result. Once it fills again, hits still work and further
  misses skip insertion. Each table may reset once per definition. At zero
  capacity all insertions are skipped. Exhaustion produces no answer.
  Success and failure both discard the tables before the environment changes.

Use `check-minicic SOURCE --shadow` during development to compare each
memo hit with uncached ordinary reduction or conversion at the same fuel.
For each fused application, shadow checking substitutes the same arguments
one at a time, compares the entire resulting term and continues with the
ordinary result. [Capture and fuel tests](../../tools/tests/test_holdfast_minicic_checker.py#_beta_fusion)
Each arithmetic attempt receives a private copy of the checked prefix
and cache. Even a declined attempt must leave both unchanged. For a fold,
ordinary reduction must produce the same Boolean or every constructor of
the same bounded sum. Checking continues with the ordinary weak head.
The first disagreement stops checking and identifies the operation,
enclosing definition and fuel. A checker disagreement supplies no verdict
about the source. The command prints counts to standard error on success
and preserves the receipt format. Use either `--shadow` or `--reference`.
Both support parallel checks and independent `--dual` replay.
[Injected failures](../../tools/tests/test_holdfast_minicic_arithmetic.py#_shadow)

With multiple workers, the parser collects up to eight independent definitions
or proofs. A reference to a pending name, an inductive declaration or the end
of a unit closes the group. A single body stays in the parent. For a larger
group, the parent splits the declarations into consecutive ranges of nearly
equal length, with at most as many ranges as workers. It sends one copy
of the already checked declarations per range. Within a range the
[worker](../../tools/toolchain/minicic_checker.py#_check_bundle) shares
immutable terms. Each body gets private tables, work counters and memo
state. No sibling can use a pending declaration.

Each worker stops at its first failure. The parent checks the group number,
range boundaries and complete declarations in source order. It counts work
through the first refusal. A later parser error cannot hide an earlier
failed proof. Only a complete successful group extends the environment.
A stale, missing, cancelled, substituted or timed-out result leaves the
check unresolved. Each group has 180 seconds.
[Isolation and accounting](../../tools/tests/test_holdfast_minicic_checker.py#_bundled_workers) ·
[Failure controls](../../tools/tests/test_holdfast_minicic_checker.py#_pending_failure)

## What the verified checker proves

[MiniCore](../../tools/rocq/minicic_core.v) has independent inductive rules for
conversion and typing. Its formulas have implication, falsehood, atomic
propositions and equality of natural number expressions. Proofs use bound
variables, functions, application, local bindings, equality rules and
elimination of falsehood. Conversion folds sums of literals. It leaves sums
involving free indices symbolic.

| Question | Result for this fragment |
| --- | --- |
| Which proof terms does the checker accept? | `checker_exact` proves both directions between acceptance and `HasType` for every context, proof term and expected formula. `conversion_exact` connects comparison to the conversion rules. |
| Can an optimization change a verdict? | `optimization_exact` proves that checking for syntactic equality before normalization preserves every answer. |
| What if a table fills? | `bounded_memo_exact` preserves the answer, entry bound and validity, prevents a second reset and leaves the table unchanged on exhaustion. `bounded_trace_exact` covers arbitrary request lists. `bounded_checker_exact` covers conversion during checking and `Dependent.bounded_whnf_exact` covers weak-head requests indexed by revision, position and fuel. |
| Can consecutive applications be combined? | [`Fusion.Resident.blocks_exact`](../../tools/rocq/minicic_core.v#blocks_exact) proves the same substituted term, remaining arguments and contraction budget as serial application, including exhaustion. The [executable comparison](#cached-substitution) checks all twelve term constructors. |
| When can a result be reused? | `reduction_reuse` and `conversion_reuse` preserve the invariant that every entry agrees with the reference function. `cached_checker_exact` preserves every typing answer with valid tables. |
| Which jobs can publish together? | `pending_sound` reduces the remaining proof obligation after each checked completion. `batch_exact` requires a permutation of the requested jobs and a valid proof for each. [Ordered worker results](#ordered-worker-results) also preserve the first refusal and charged work. |
| What do accepted proofs mean? | `model_sound` interprets free indices as naturals and atoms as arbitrary propositions. `consistency` rules out closed proofs of falsehood. |
| What does a byte stream certify? | `replay_bytes_exact` accepts exactly canonical encodings of the expected formula paired with a derivable closed proof. `replay_bytes_valid` gives the semantic result. The claimed formula must match even when another formula converts to it. |

The [replay producer](../../tools/toolchain/minicic_core.py) supplies certificate
bytes independently. [MapCore](../../tools/toolchain/MapCore.v) interprets the
proof of equality composition at the two range updates and checks six reads
at the specified hours. It relates the compact equality, data types,
conditionals, arithmetic and comparisons to Rocq primitives. For arbitrary
inputs, `read_roster` gives the value after both updates and `native_frame`
proves that every in-range read outside both half-open intervals stays
unchanged, using Rocq's own inequalities and equality. Rocq checks the
expected theorem types and assumptions and `rocqchk` rechecks the compiled
units. The [map replay](../tooling/map-replay.md) runs this check for both
representations.

For arbitrary expressions built from zero, successors, resolved aliases,
addition and the three comparisons, `closed_arithmetic_exact` proves that
converting the native result back into constructors gives the original
map operation's value. `roster_batch` checks all seven positive certificate
jobs in reverse completion order.

The dependent fragment in [MiniCore](../../tools/rocq/minicic_core.v)
binds a natural index and evidence of its domain predicate. It proves
product inversion and disjointness from sorts directly from conversion.
Convertible products have pointwise convertible domain predicates and
result types. This justifies passing a proof to a function after a change
of domain by conversion. Weak-head reduction preserves typing.
`whnf_exact` relates evaluation with fuel to reduction to an irreducible
head. `whnf_total` supplies a sufficient budget for every expression in
this fragment and `whnf_more_fuel` preserves the answer at larger budgets.
`cached_whnf_exact` covers both completion and exhaustion for an
expression slot, environment version and budget. These rules are separate
from the byte decoder.

The results apply to the Rocq functions on these terms and lists of bytes.
The [arithmetic replay](#arithmetic-shortcuts) checks recorded folds. The Python exporter,
cache keys, process transport, Gallina parser, general dependent conversion,
positivity, recursive guards, compiled executables and the translation from
HoldFast need their own correspondence proofs. The
[resident checker contract](unified-source-contract.md#bootstrap-and-qualification)
governs promotion.

### Cached substitution

[MiniCore](../../tools/rocq/minicic_core.v#quote_injective) encodes the
[checker's terms](../../tools/toolchain/minicic_checker.py#_instantiate)
as binding trees. A shared symbol table assigns distinct numbers to distinct
names. The encoding retains universe levels, constructor and recursion
indices, binder names, match return flags and every branch arity. Two
terms with identical encodings are equal.

Rocq checks that shifting and one-at-a-time substitution agree with the
tree operations. [Simultaneous substitution](../../tools/rocq/minicic_core.v#instantiate_exact)
threads a table of shifted arguments through every child. Each entry
matches the original argument at the recorded depth. Only slots in the
argument list can have an entry, and a use at depth zero leaves the table
unchanged. In a match, the traversal of each branch adds its own arity to
the surrounding depth. Moving from one branch to another can therefore
require a fresh shift of the same argument.

The [selector](../../tools/rocq/minicic_core.v#select_exact) stops when
the function runs out of lambdas, arguments or fuel. The optimized block
and ordinary substitution agree on every selected prefix. If the result
exposes another lambda, both paths consume any remaining arguments with
the same remaining fuel. This budget counts beta contractions alone.
Resolving the head, other reductions and the final check for an
irreducible term have separate costs in the Python checker.

The [map replay](../tooling/map-replay.md#what-the-kernels-check) also
checks seven calls of the executable reducer. They cover nested scopes,
an extra argument and partial and complete applications of functions from
the map support unit. The [controls](../../tools/tests/test_holdfast_minicic_checker.py#_rocq_minicic_spec_proofs)
change only one result field at a time. Rocq refuses a changed branch
arity, remaining budget or recorded lift depth.

### Arithmetic shortcuts

The [recognizer](../../tools/rocq/minicic_arithmetic.v#reduce_exact) checks
the four map operations against independent trees on the resident syntax.
The prefix contains the natural and Boolean declarations, constructor
indices, operation types and bodies, and candidate numeral aliases. A
less-than call needs the less-or-equal definition too. A nested sum needs
the checked addition body even when the outer call is a comparison.

The [scan theorem](../../tools/rocq/minicic_arithmetic.v#scan_exact) proves
both directions between scanning pending operands and a finite derivation.
Every alias use costs a visit, including repeated uses of the same name.
Each operand has at most 256 visits and 128 successors. The reducer sets
aside 784 units per operation, including nested additions, and splits the
remaining outer budget equally between operands. An odd spare unit stays
unused. A successful result survives an increase in fuel or an extension
that preserves the layouts and all existing definitions.

The [conversion proof](../../tools/rocq/minicic_arithmetic.v#shortcut)
constructs a reduction of the original application to the reported
constructor tree. It unfolds transparent definitions, substitutes actual
arguments into the two lambda bodies and selects the matching branches.
A recursive call unfolds only on a numeral. The recorded budget bounds
the number of these contractions. The proof permits reduction under an
application, so the bound describes one conversion derivation. The
Python checker's weak-head strategy, cache work and elapsed time have
separate measurements.

The [map interpretation](../../tools/toolchain/MapCore.v#correct)
also relates the same result to the operations in
[MapKernel](../../tools/toolchain/MapKernel.v). The
[locked replay](../tooling/map-replay.md#what-the-kernels-check) applies
both theorems to each captured shortcut. The producer still supplies
the correspondence between the Python environment and the exported trees.

### Ordered worker results

[MiniCore's ordered model](../../tools/rocq/minicic_core.v#completion_order)
fixes one checking function for a group of independent jobs. A job's
answer includes its work counters and any diagnostic. Each worker checks
a contiguous range, stopping at its first failure. When ranges finish
out of order, the pool supplies their replies by the original ticket.
For every permutation of completions, joining those replies gives exactly
the serial history. This includes the diagnostic and all counters through
the first failure in source order. Later speculative work contributes
nothing to that history.

The [publication rule](../../tools/rocq/minicic_core.v#publication_exact)
requires the current group number, the exact jobs in each range, no
missing or extra rows and no failure. A stale or substituted result
cannot complete a group. This rule checks the structure of replies.
The [certificate instance](../../tools/rocq/minicic_core.v#certificate_publication)
also checks the canonical proof bytes for each expected statement and
proves that publication succeeds exactly when every job is valid.

For the [executable comparison](../../tools/toolchain/minicic_core.py#_ordered_runs),
the producer assigns each distinct declaration an index. It checks each
one in isolation against the same prefix, then runs the
[bundle worker](../../tools/toolchain/minicic_checker.py#_check_bundle).
Rocq compares complete replies, diagnostics and work vectors in three
cases. One group succeeds, one fails in both ranges and one fails only
at its last job. Changing a returned job, work count or group number
breaks agreement. This comparison uses the host checker for the individual
judgments. The general proof requires that the workers use the same
judgment and immutable prefix.

## Rocq4All trial

The [Galilei article](https://galilei.com/research/who-specs-the-provers/)
separates the typing specification, correctness of the algorithm and
consistency of the rules. HoldFast also separates those results from the
behavior of a particular executable. The published Rocq4All WebAssembly
build accepts an unchanged recursive call that both reference checks
refuse. Its results are diagnostic only. The trial leaves Rocq, `rocqchk`
and the independent checker in place.

The reported upstream revision defines both a
[structural guard](https://github.com/MetaRocq/Rocq4All/blob/6cf8df87f9ed492f864550796a539d05c5d10616/safechecker/theories/template-typechecker/GuardChecker/PCUICStructuralGuard.v)
and an [opt-in unchecked guard](https://github.com/MetaRocq/Rocq4All/blob/6cf8df87f9ed492f864550796a539d05c5d10616/safechecker/theories/template-typechecker/GuardChecker/PCUICUncheckedGuard.v).
The observed verdict alone cannot identify which code the demo uses.
The [native build](https://github.com/MetaRocq/Rocq4All/blob/6cf8df87f9ed492f864550796a539d05c5d10616/README.md)
requires a development Rocq 9.4 and OCaml 4.14. Evaluating it requires
a separate toolchain and an explicit guard selection.

Supply the two [pinned external files](../../THIRD-PARTY.md#rocq4all)
in one directory. Run with Node.js 22.22.1 in Linux or the WSL guest.
The comparison works offline. Omit `--output` for a disposable run.

```console
python3 tools/run.py holdfast-parser check-rocq4all --runtime out/rocq4all --output out/comparison
```

1. Regenerate the [locked map packages](../tooling/map-replay.md) and require
   successful dual replay. Check the exact unit digests and empty assumption
   lists before exporting anything.
2. The [exporter](../../tools/toolchain/rocq4all.py) uses the independent
   Python parser to translate the closed, monomorphic fragment to the
   [Rocq4All version 2 dialect](https://github.com/MetaRocq/Rocq4All/blob/6cf8df87f9ed492f864550796a539d05c5d10616/export/FORMAT.md).
   It represents `Type` at level zero, uses nameless binders, passes explicit
   match parameters and shares repeated subterms. It supplies a body for
   every constant. This route shares parsing with the Python checker and
   does not use Rocq4All's Rocq plugin.
3. Check one dependency closure per claim with additional roots for any
   uncovered declarations. A single environment can exhaust this build's
   WebAssembly memory. The union must cover all five units. Each fresh
   [worker](../../tools/toolchain/rocq4all.mjs) receives one export and
   returns a standalone type. Require byte equality with the expected
   type printed without subterm sharing.
4. Require type errors for the false gap and for a dependency whose body
   changes from a Boolean function to zero while its declared type and
   final reference stay fixed. Require a parse error for truncated input.
   Compare the structural guard on a nondecreasing call separately.
   A timeout, worker failure, or missing result stops the comparison.
   Only an explicit checker answer counts as a verdict.

The optional output retains the original map evidence, exported environments,
expected types and `comparison.json`. It records the runtime file hashes,
each package digest and `dual-kernel.json` hash, declaration coverage,
returned type digests, per-run heap use and elapsed time. Each version's
sidecar is the [dual-kernel report](../assurance/workflow-contract.md#dual-kernel-replay)
that `statement --dual-kernel` reads. A completed comparison always
reports `qualified_for_acceptance=false`. No external verdict supplies
[dual-kernel evidence](../assurance/workflow-contract.md#dual-kernel-replay).
[Local findings](../assurance/completion-log.md#q25ew-qualify-independent-minimal-cic-second-proof-checker)

## Proof obligations

| Obligation | Required artifact and refusal predicate |
| --- | --- |
| `SE-alpha` | Give alpha-equivalent terms one canonical form. Keep bound `slot` nodes distinct from free variables, including `"$slot_0"`. |
| `SE-cert-sound` | Prove `check_cert_sound` and `slotted_cert_sound` over explicit de Bruijn terms (`SEquiv`) and replay reconstructed `SlottedCert` Gallina proofs in Rocq; refuse unproved rewrites and budget overruns. |
| `SE-capture-avoid` | Prove `eval_subst_sound` and `beta_eval_sound` and reject variable-capture rewrites such as `lam x. x = lam x. y`. |
| `MC-universes` | Prove `no_type_in_type`, `prod_sort_predicative`, and `large_inductive_rejected`; reject `Type : Type`, impredicative large inductives, `SProp`, and `Polymorphic`. |
| `MC-positivity` | Prove strict-positivity refusal of negative recursive inductives (`strict_positivity_rejects_negative_rec`, `strict_positivity_rejects_nested_negative`) even behind delta definitions, plus `prop_or_elim_to_type_rejected`. |
| `MC-guard` | Enforce `fix_call_guarded` (`fix_wrong_arg_rejected`) rejecting unguarded or wrong-argument recursive `Fix` definitions while accepting structurally decreasing functions (`myadd`). |
| `MC-dual-check` | Cross-verify identical minimal-CIC Gallina modules in both Rocq (`rocqchk`) and `minicic_checker` with empty assumption sets. |

## Qualification and implementation artifacts

| Component | Artifact | Role |
| --- | --- | --- |
| Rocq slotted soundness proof | [slotted_egraph_soundness.v](../../tools/rocq/slotted_egraph_soundness.v) | Zero-axiom `SlottedEGraphSoundness` β/λ-congruence and certificate checker soundness (`rocqchk`) |
| Slotted e-graph prototype | [slotted_egraph.py](../../tools/toolchain/slotted_egraph.py) | Canonical-slot α-hash-consing, versioned saturation, shortest-path explanations and Gallina emission |
| Rocq minimal-CIC spec | [minicic_spec.v](../../tools/rocq/minicic_spec.v) | Zero-axiom `MiniCicSpec` universe non-circularity and negative-inductive refusal specification (`rocqchk`) |
| Independent second kernel | [minicic_checker.py](../../tools/toolchain/minicic_checker.py) | Standalone minimal-CIC typechecker, Gallina parser, positivity/guard checker, and SHA-256 verdicts |
| Qualification records | [Q25ev](../assurance/completion-log.md#q25ev-qualify-binder-aware-slotted-e-graph-equality-saturation) · [Q25ew](../assurance/completion-log.md#q25ew-qualify-independent-minimal-cic-second-proof-checker) | Slotted e-graph and independent kernel diversity tracks |
