<!-- seo-title: HoldFast mathematical elaboration and Rocq proof replay -->
<!-- description: Use the HoldFast mathematical elaborator to check dependent and graded definitions, inspect compiler obligations, and replay emitted Gallina in Rocq. -->

# HoldFast mathematical elaboration prototype

## Elaboration boundary

Run `python tools/run.py holdfast-parser elaborate SOURCE` to translate
one module from [Menhir surface syntax](parser.md#acceptance-and-commands)
to Gallina. The translation includes a digest of the exact source bytes.
Use [`holdfast audit`](authoring-tools.md#compiler-commands-and-publication)
for a separate kernel check of a standalone module, or
[build a locked package](#locked-mathematical-packages) for imports.
The [correspondence contract](../extensions/unified-source-contract.md)
defines what links the source to the executable.

The prototype supports type-valued parameters, definitional reduction and
compositional constants. The metaprogramming design covers general descriptor
reflection and generated declarations. [Metaprogramming](../extensions/metaprogramming.md)

## Native checker organization

The [mathematical elaborator](../../tools/toolchain/elaborate.py#_Elaborator)
owns the checking context for one module, including binder identities, source
locations and the remaining proof budget. Its components operate on that same
context. For example, a write in an argument must reach both the next operand
and the statement that contains the call.

| Question | Owning components |
| --- | --- |
| What does a declaration introduce? | [Declarations and imports](../../tools/toolchain/elaborate_declarations.py), [records and unions](../../tools/toolchain/elaborate_data.py), [interfaces and witnesses](../../tools/toolchain/elaborate_interfaces.py), [effects](../../tools/toolchain/elaborate_effects.py) |
| Which operation does an expression denote? | [Expressions](../../tools/toolchain/elaborate_expressions.py), [members and receivers](../../tools/toolchain/elaborate_members.py), [operators](../../tools/toolchain/elaborate_operators.py), [intrinsics](../../tools/toolchain/elaborate_intrinsics.py) |
| Which paths reach the next statement? | [Blocks](../../tools/toolchain/elaborate_statements.py), [branches](../../tools/toolchain/elaborate_branches.py), [loops](../../tools/toolchain/elaborate_loops.py), [error propagation](../../tools/toolchain/elaborate_propagation.py) |
| Which state can the next operand observe? | [Indexed reads and loans](../../tools/toolchain/elaborate_indexing.py), [writes](../../tools/toolchain/elaborate_writes.py), [scopes and cleanup](../../tools/toolchain/elaborate_scopes.py) |
| What must the kernel check? | [Word proofs](../../tools/toolchain/elaborate_word_proofs.py), [Gallina terms and obligations](../../tools/toolchain/elaborate_emission.py) |

Each checking method belongs to one component. Specializations inherit the
operation they extend, as [graded patterns](../../tools/toolchain/elaborate_graded.py)
extend [ordinary pattern checking](../../tools/toolchain/elaborate_patterns.py).
The [composition tests](../../tools/tests/test_holdfast_elaboration_boundaries.py)
reject accidental shadowing and check that every component contributes to the
[compiler fingerprint](../../tools/toolchain/elaborate.py#FRONTEND_SOURCES).
They compare a fixed loop with its unrolled form, including emitted Gallina,
runtime signatures and the location of a failing division in each source.

## Default grade checking

Ordinary `holdfast-parser elaborate` and locked builds replay explicit
`NatExact` or `NatBound` annotations across a pure definition's graded
dependencies before emission. The fragment covers dependent functions,
type-valued polymorphism over predicative `Type` / `Type<n>`, calls to earlier
definitions, natural indices, `let` and indexed records. A typed `let`
supplies its declared callable type to an initializer lambda, including
dependent parameter and result types. Tuples supply component types to
lambdas. Indexed record matches specialize those types by branch motive.
Tuple `let` bindings infer field computation demand using the enclosing
callable interfaces, including repeated uses advertised by callbacks.
The locked frame client checks exact and bounded callables and replays the
emitted callback behavior in Rocq.
[Locked frame controls](../../tools/tests/test_holdfast_graded_client.py#_locked_indexed_record_callbacks)

Locked modules can export a record with a natural index and a vector indexed
by it. The vector element is `Nat` or the record's single type parameter.
Clients construct it by qualified name, supply the element type for a generic
constructor, pass and return it through imported callables, and specialize
match motives from its fields. Construction and constructor patterns accept
a positional prefix followed by field labels in provider declaration order.
An irrefutable `let` in an expression or a pure function body uses the same
checked field demands as `match`. A `let` or a match with an omitted motive
can specialize the expected result type for a record variable using the bound
index. Without an expected type, either form can infer a result type independent
of its pattern bindings.
Replay binds declaration identity and exact provider source, checks labels,
element type and extent, and refuses identical shapes from other declarations.
[Exported record replay](../../tools/tests/test_holdfast_graded_client.py#_locked_exported_indexed_record) ·
[Type-parametric replay](../../tools/tests/test_holdfast_graded_client.py#_locked_polymorphic_indexed_record) ·
[Call labels](../language/surface-grammar.md#concise-authoring-syntax) ·
[Pattern labels](../language/surface-grammar.md#ergonomic-authoring-and-bounded-collection-iteration)

A client can project the declared natural index of an indexed record from a
variable, constructor, imported function or callback. A computed receiver is
evaluated once and contributes its full computation demand, including when
the projection appears in natural addition. Its dependent callable interface
tracks type use in separate rows.
[Locked index projection replay](../../tools/tests/test_holdfast_graded_client.py#_locked_indexed_record_projection)

Projecting a field of an ordinary graded record checks the same demands as
matching the whole record. The receiver contributes its full demand, the
selected field is used once and every discarded field must admit zero uses.
Local and imported graded records require a grade-checked caller. Dependent
records use one shared computation grade and reject individual field grades.
[Record projection controls](../../tools/tests/test_holdfast_graded_projection.py)

A canonical `Box` keeps grade and payload distinct. Clients can construct,
open, pass and return it across graded callables and public locked-module
interfaces. A `.Value` projection on a box returned by a function or callback
checks the call and consumes one use of its payload under the box's grade.
For a natural payload, `match` and irrefutable `let` can specialize the expected
result type of a box variable at its bound payload, including in the branches
of a sum index case. Without an expected type, either form can infer a result
independent of the payload binder.
Calling a graded `Box` or callback interface requires a grade-checked caller.
Unsupported grades yield located refusals before publication.
[Locked box projection and elimination replay](../../tools/tests/test_holdfast_graded_client.py#_locked_box_result_projection)

A two-constructor sum match supplies each branch with its specialization of
the motive, including nested index cases over the same sum. For a stable sum
variable, the expected result type can supply that motive. With neither an
explicit motive nor an expected type, the match can infer a shared result type
independent of the branch binders. Locked clients use these rules to construct
callbacks with indexed vector parameters and results. Computation and type-use
allowances are checked separately.
[Locked sum callback replay](../../tools/tests/test_holdfast_graded_client.py#_locked_sum_callback_elimination)

The [graded lowerer](../../tools/toolchain/graded_lowerer.py) accepts at most
one payload per sum constructor. Match arms must cover each constructor
once and bind or discard its payload. A declaration with no parameters
can be called with `()`. First-class nullary function types and nullary
lambdas are outside this graded fragment.

For Booleans and local two-constructor enums without payloads, graded replay
checks `is` and `is not`. Unguarded alternatives also work for two-constructor
sums with one matching payload binder, as in `{Wait, Delay}(n)`.
A shared computation grade can be written on both payloads or once inside
the group. The graded checker applies that allowance to both branches and
charges the subject once at the selected demand. Each distinct alternative
checks the shared arm under the domain's ordinary branch rule. Bounded replay
of the concise and explicit forms produces identical graded terms and demand rows.
[Pattern contract](../language/surface-grammar.md#concise-syntax-refinements) ·
[Graded pattern replay](../../tools/tests/test_holdfast_graded_patterns.py)

Grade receipts bind source, certificate and Rocq support. Locked build identity
also binds support sources. `check-grades` reports separate demand rows and the
certificate. Pure graded callers can use public first-order, type-polymorphic,
box and higher-order definitions by name, module alias or selected alias, and
pass imported definitions as callbacks. Replay uses the provider's grade
domain for arguments. Nested calls retain labels through partial application
and dependent specialization. An imported canonical `Box` and its qualified
constructor projections use the resolved domain in computation and natural type
indices. The grade receipt binds the declaration's locked identity and source
digest. Caller receipts bind every reached provider's locked identity and grade
receipt, including through private helpers in other modules. General grade
domains need further qualification.
[First-release contract](../language/first-release.md#default-graded-checking)

## Pure graded source replay

Run `python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-dependent.hf Specialize`
to check a definition and its same-module dependencies in the
[pure graded calculus](../../tools/rocq/graded_pure.v). This investigation accepts
lambdas with typed parameters and pure `Fn` telescopes over `Type`, `Type<n>`,
type variables, `Nat` and `Vec<Nat, n>` with explicit
`@ NatExact(n)` computation allowances. Dependent application indices use
variables, decimal literals and addition. Type arguments use `type ...` or a
bound type variable and enforce predicative universe levels. Application checks
the argument's type, including its grades, up to renaming of binders. A label
must match the next named callable parameter. This value
rule requires a codomain well formed without the applied binder. The checker
computes type use separately from the computation demand and checks the
specialized codomain.
[Application fixture](../../tools/tests/fixtures/graded-application.hf) ·
[Type-identity fixture](../../tools/tests/fixtures/graded-type-identity.hf)

A natural `let` accepts a stable initializer of names, natural literals and
addition. Count the initializer once, check the allowance against body demand,
and substitute into the result type and type-use row. A local with zero
computation use can still determine a vector extent.
[Natural let fixture](../../tools/tests/fixtures/graded-let.hf)

Symbolic natural grade reconstruction checks each `let` and lambda binder
under its own allowance, including binders inside conditional and match arms.
Product and record elimination checks each pattern field's computation demand
against its reconstructed allowance. An insufficient allowance reports the
local binder's span.
[Nested binder replay](../../tools/tests/test_holdfast_graded.py#_nested_symbolic_binders) · [Product and record replay](../../tools/tests/test_holdfast_graded.py#_symbolic_pair_and_record_payloads)

Reports bind source digest and declaration span to Rocq replay and support
digests. Replay proves the reported exact computation and type rows, including
binder annotation and final result dependencies. In `Specialize`, `n + n`
contributes zero computation uses of `n` and two type uses each in the returned
parameter and result types.
[Source fixture](../../tools/tests/fixtures/graded-dependent.hf) ·
[Core source replay predicate](../../tools/rocq/graded_core_source.v)

For a concrete `NatExact` or `NatBound` definition whose body begins with
local lambda bindings, `check-grades` includes `capture_demand`. The report
lists parameters and local closures in declaration order with their source
spans, allowances, computation demand and direct captures. Each capture
names its binding by zero-based position. The `result` row records direct
uses in the rest of the body. In `NatBound`, a closure initializer's
captures are scaled by the declared allowance, including when later code
does not use the closure. Rocq checks the initializer and result rows from
the emitted term. The report checks propagated parameter demand against
Rocq's computation row. Locked package admission uses the existing grade
certificates.
[Capture graph replay](../../tools/tests/test_holdfast_graded_demand_graph.py)

### Bounded natural grades

Run `python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-bounded.hf Specialize --domain NatBound`
to replay explicit `@ NatBound(n)` allowances on all binders in the definition
and its dependencies. Rocq checks reconstructed computation demand against the
allowance. Each binder reports its `allowance` and the source of its
`computation` entry. When `computation_source` is `body`, the entry gives the
static demand checked for the body. When it is `signature`, the entry gives
the allowance from a returned function type. Calls scale demand by that
advertised bound. For symbolic definitions, `sample_grades` identifies the
valuation used for these rows. Symbolic obligations are checked separately.
Type-use and telescope rows remain exact in both natural domains.
[`NatBound` admission order](../extensions/graded-foundation.md#dimensions-and-lawful-domains)

In `Specialize`, `n` has computation bound zero and four type uses. Its
returned signature allows two uses of `values`. Run the same command with
`PreserveLength` to see that its body uses `values` once. Replay rejects
a third use and catches changed type rows by equality.
[Bounded source fixture](../../tools/tests/fixtures/graded-bounded.hf) ·
[Core source replay predicate](../../tools/rocq/graded_core_source.v)

### Graded box source replay

Run `python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-modal.hf PromoteAndOpen`
to replay promotion and an explicitly motivated match over a natural-valued
box. The input declares the ordinary `Box<T, grade q : NatExact>` record with
one `T Value @ q` field. The replay checks that declaration shape. Construction
uses `Box<Nat, q>(value)` with a literal grade and a pure natural index.
Elimination uses `match (box) as whole : TYPE { Box(value) => BODY, }`.
Type indices can observe `whole.Value` or the value of a promoted index.
Pair results let an example expose both a computation and a dependent type.
[Dependent elimination](../extensions/graded-foundation.md#dependent-data-and-elimination)

The checker specializes the motive for both the branch and the actual
scrutinee. It checks the grade of the branch binder and both resulting type
demand rows. The report records the exact source bytes by digest, the box record
dependency, the declaration and binder spans, and the telescope demand rows.
`PromoteAndOpen` uses its input `n` four times in computation and eight times in
the result type. `KeepShape` uses its box only in the next parameter's type and
the result type, with one use in each row.
[Modal source fixture](../../tools/tests/fixtures/graded-modal.hf) ·
[Core source replay predicate](../../tools/rocq/graded_core_source.v)

#### Bounded graded box replay

Run `python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-modal-bounded.hf OpenBounded --domain NatBound`
to check the same modal fragment with `record Box<T, grade q : NatBound>` and
explicit `@ NatBound(n)` computation allowances. Rocq checks bounds at the
definition parameters, lambda binders and the match payload. The
`computation` field gives the declared allowance. Motive specialization and
telescope and result type demand retain their exact natural counts.

`OpenBounded` uses its box once with allowance two, reads the payload twice
with allowance three and returns a function that uses its argument once with
allowance two. The result type uses the box twice. `PromoteBounded` scales the
computation demand of `n + n` by the box grade to six and records twelve uses
of `n` in the result type. An over-budget branch, an inconsistent motive or
an altered type-demand row fails replay.
[Bounded modal fixture](../../tools/tests/fixtures/graded-modal-bounded.hf)

When the box grade `q` is symbolic, Rocq replays the payload computation
allowance `q` and type-use allowance `q * kappa` for the motive allowance
`kappa`. Both checks cover every natural grade assignment. A refusal points to
the payload binder.
[Symbolic payload replay](../../tools/tests/test_holdfast_graded.py#_symbolic_box_payload)

### Graded dependent pair replay

Run `python tools/run.py holdfast-parser check-grades tools/tests/fixtures/graded-dependent-pair.hf OpenIndexed`
to check a match on `record Indexed(Nat Length, Vec<Nat, (Length)> Payload)`.
The replay accepts named records with a `Nat` field followed by a natural
vector. The vector extent can use the first field, natural literals and
addition. Construction checks the vector against the extent instantiated at the
first argument. Matching checks the record identity and binds the vector at the
extent instantiated at the first pattern binder. An explicit motive can
project the record's first field. The checker specializes the motive at both
the pattern and the scrutinee and checks the two type-use rows.

One computation grade governs both fields. Under `NatExact` the field counts
must agree. Under `NatBound` the checker uses the least common upper bound
of the two natural counts. This grade scales the scrutinee's computation
row. The motive scales its type-use row independently. `OpenIndexed` checks
two computation uses and two type uses of `packed`. `BuildAndOpen` keeps
the length and payload in the result type with zero computation demand.
Use `OpenBounded --domain NatBound` with the same fixture to replay
an asymmetric body under a shared bound. `OpenStereo` constructs and opens a
record whose vector has extent `Ticks + Ticks + 1`. The extent contributes
two type uses in the vector parameter's annotation, and the specialized motive
contributes two more uses of the index without any computation demand.
[Dependent pair fixture](../../tools/tests/fixtures/graded-dependent-pair.hf) ·
[Elimination rules](../../tools/rocq/graded_modal.v)

Flat product patterns with three or more binding names use nested eliminations
of the right-associated product. Each pair applies the same computation rule,
and Rocq checks the dependent result type. The locked exact and bounded replay
checks both a computed `let` scrutinee and a parameter matched in place.
[Locked triplet replay](../../tools/tests/test_holdfast_graded_client.py#_locked_wide_tuple)

### General modal domains, sums and type-grade replay

`holdfast-parser check-grades` replays projected source in the Rocq
`GradedCore` calculus. It checks separate type-use and computation rows for
functions, lambdas, let bindings and dependent eliminators. Its source
fragment includes `Box`, `Sigma`, `Sum`, records, indexed
`inductive` families, dependent motives and predicative universes.
Built-in domains support `JoinDomain` ordered semirings, symbolic grade
polynomials and `<grade q : D>` polymorphism. Failures identify the
relevant source spans.
[Unified graded replay](../../tools/tests/test_holdfast_graded.py#_domains_and_grade_polymorphism) · [General modal replay](../../tools/tests/test_holdfast_graded_modal.py#_general_modal_source_replay) · [Sums and presence replay](../../tools/tests/test_holdfast_graded_modal.py#_sums_and_presence_modal_replay)

For concrete grades a source `domain` can name either of two built-in
structures. The checker matches the constants and typed operations against
`NatBound` (`0`, `1`, `+`, `*`, `<=`) or `Presence` (`false`, `true`, `||`,
`&&`, `!used || allowed`). An optional interpretation maps a natural to
itself or tests it against zero, respectively. The optional `laws true`
entry supplies no evidence for other operations. Other definitions and
symbolic grades over a custom domain are refused.
[Domain declaration controls](../../tools/tests/test_holdfast_graded_domains.py)

Symbolic `NatBound` demand takes the maximum of branch demands. Rocq checks
the bound under every grade assignment, including when a callable consumes
`q` uses in one branch and `r` in the other. An allowance of `q + r` admits
that demand. An allowance of `q` requires evidence that it also bounds `r`.
Failed symbolic checks report the binder's source span and the required
relation, such as `max(q, r) <= q`. The display omits a relation that exceeds
its rendering budget. Branch diagnostics distinguish computation, type-use
and natural-index demands. For example, using a size parameter on just one
side of a `match` in a vector length can fail exact natural-index demand.
[Index branch controls](../../tools/tests/test_holdfast_graded.py#_index_branch_demand) ·
[Branch replay](../../tools/tests/test_holdfast_graded.py#_symbolic_bound_branches) · [Bound checker soundness](../../tools/rocq/graded_domain_exprs.v#bound_expr_allows_sound)

The frontend checks up to 256 pairs of demand and allowance polynomial
alternatives per symbolic `NatBound` obligation. Each demand alternative
needs an allowance alternative whose polynomial coefficients bound its own.
Above the limit, the frontend reports an unresolved obligation at the
affected binder before expanding the joins. Expressions without joins use
the direct polynomial check.
[Expansion budget controls](../../tools/tests/test_holdfast_graded.py#_symbolic_bound_comparison_budget)

Symbolic `NatExact` checks agreement of the two branch demands before using
their common demand. Rocq accepts equal polynomials such as `q + r` and
`r + q` and reports an obligation such as `q + r = q + q` at the affected
binder when equality fails.
[Exact branch controls](../../tools/tests/test_holdfast_graded.py#_symbolic_exact_branches)

For natural grades, Rocq checks that a symbolic sum match has positive demand
under every assignment. Addition, multiplication and bounded branch maxima
are monotone, so a positive demand at the all-zero assignment establishes the
premise. A demand such as `q + 1` passes, and `q` leaves a located obligation
at the match. For the finite-carrier modal domains (`Presence`, `Linear`,
`Affine`, `SecurityLoHi`), Rocq checks symbolic sum-match demands with the
decidable all-zero monotonicity checkers (`gexpr_nonzero_presenceb`,
`gexpr_nonzero_linearb`, `gexpr_nonzero_affineb`, `gexpr_nonzero_securityb`)
and their zero-axiom soundness theorems (`gexpr_nonzero_*_sound`): expressions
that vanish at zero (such as bare `q`) fail with a located `grade` error,
while provably nonzero expressions (such as `q + 1`, `LOne + q`, or `true`)
pass. Custom `domain` declarations without built-in nonzero theorems still
receive an `unsupported` refusal.
[Sum demand replay](../../tools/tests/test_holdfast_graded_modal.py#_symbolic_sum_demand) · [Finite-domain nonzero checkers](../../tools/rocq/graded_domain_exprs.v#gexpr_nonzero_presence_sound)

When `<grade q : D>` grade variables are in scope, `check-grades` structurally
compares inferred and expected types across `Box`, `Fn` arrow domains and
codomains, dependent pairs, `Vec` indices, records, and sums
(`_collect_symbolic_type_obligations`) and replays the resulting symbolic
equality (`@gexpr_eqb`) and subgrading (`@gexpr_allowsb`, `bound_expr_allowsb`)
obligations in Rocq (`source_symbolic`). Returning `Box<Nat, q>` where
`Box<Nat, r>` is declared is refused, while valid subgraded weakening and
dependent substitution replay cleanly in Rocq. Generic records parameterized by
`<grade q : D>` substitute concrete and symbolic grade arguments into their
field allowances during both construction and `let`/`match` pattern-demand
checking.
[Symbolic type correspondence](../../tools/tests/test_holdfast_graded_modal.py#_symbolic_type_correspondence) · [Generic record grade substitution](../../tools/tests/test_holdfast_graded.py#_generic_record_grade_substitution) · [Graded frontend record](../assurance/completion-log.md#q25bj-reconstruct-checked-graded-domain-evidence)

Use `--infer-grades` to infer omitted local grades and `@ _`
placeholders, including parameter allowances, before replay.
`check-grades` lists source edits in `inferred_grades.replacements`. Each
entry links a binder name and solution key (`hole`) to the UTF-8 byte
`span` of its underscore and a `replacement` such as `NatBound(3)`.
Use only the source identified by `source_sha256`. Apply the entries
together, from the last span to the first. The command leaves the file
untouched. It offers edits only when whole placeholders cover the solution
and the explicit source replays with inference off, preserving the core
terms, types, demand rows and support digests.

The `derive-combinator` and
`synthesize-graded` commands exercise bounded derivation and search.
[Grade inference replay](../../tools/tests/test_holdfast_graded_inference.py) · [Derived combinators](../../tools/tests/test_holdfast_graded_combinators.py) · [Grade-directed synthesis](../../tools/tests/test_holdfast_graded_synthesis.py)

Bounded natural inference propagates lower bounds through inequalities between
metavariables, including constant offsets on either side. For `3 <= a` and
`a + 2 <= b`, the least assignment is `a = 3`, `b = 5`. A positive offset cycle
has no finite assignment. Conflicts retain the source constraints that
contributed to the bound, and propagation counts against the solver budget.
Ambiguous arithmetic remains an explicit obligation. Replay checks that the
Rocq certificate binds the original constraints, domain, assignments and
theorem inventory before checking the proofs.
[Bound propagation and replay](../../tools/tests/test_holdfast_graded_inference.py)

Separate Rocq trials cover metatheory, call-by-value erasure and substitution
skipping. A zero in the type-use row can arise from a promotion such as
`Box<Nat, 0>(n).Value` even when `n` is free in a vector length. Before
skipping substitution or dropping a binder, the frontend checks for free
occurrences in later parameter types and the result.
[Zero-grade promotion controls](../../tools/tests/test_holdfast_graded_dependencies.py)

The locked client replay checks the projected callable and record interfaces
against an importing client. The extension qualification governs the remaining
correspondence duties.
[Metatheory](../../tools/tests/test_holdfast_graded_metatheory.py) · [Erasure replay](../../tools/tests/test_holdfast_graded_cbv.py) · [Zero-type-use agreement](../../tools/tests/test_holdfast_graded.py#_zero_type_use_skip_agreement) · [Client replay](../../tools/tests/test_holdfast_graded_client.py) · [Extension qualification](../extensions/graded-foundation.md#extension-selection-and-qualification)

In the mathematical `Span<byte>` model, an argument that writes through nested
loans supplies a record extent with zero computation demand. A later argument
reborrows the same byte in the owner after both loans restore and reads the
first write.
The checked exact and bounded consumers erase the extent while retaining its
type dependencies. Rocq checks the result, ordered restoration, frame and
writeback, including failure during either argument. A first-argument
failure skips the reborrow.
[Reborrow replay](../../tools/tests/test_holdfast_graded_metatheory.py#_source_scoped_record_reborrow_replay)

An exact and bounded sum consumer keeps the selected alternative when it
erases a box payload that indexes the parameter and result types of a vector
callback. The other alternative uses its payload twice. Rocq checks both
results against the checked source and preserves scoped writeback, owner
restoration and the untouched frame, including an argument failure before
the sum is opened.
[Sum replay](../../tools/tests/test_holdfast_graded_metatheory.py#_source_scoped_sum_replay)

## Client upgrade replay

`python tools/run.py holdfast-parser check-upgrade old.hf new.hf --client client.hf`
compares revisions of one named module. Repeat `--client` and `--dependency` as
needed. Each client must transitively import the module. Success records SHA-256
for both revisions and all fixed sources. Failure names the revision, module
and position. Clients can rely on exported proofs, public `definition` equations
and `const` static computations. Imported ordinary function bodies and
post-state computations are opaque.

The exported theorem names each updated parameter separately, even when two
updates compute the same value. For example,
[`Append`](../../stdlib/collections/bounded-collections/Bytes.hf) promises
the state of a single write at the old count when space remains. A full
buffer keeps its contents and count. The importing
[`Record`](../../examples/library-clients/containers/Client.hf) proves
both outcomes from the public guarantees alone.

The check validates [recorded import reads](tooling-protocols.md#rechecking-after-an-edit)
before reusing local elaboration of an unchanged final client. Both provider
revisions and their import resolutions run fresh. Use
`holdfast-parser --no-cache check-upgrade` to check every client from scratch.

Nested imported calls match instantiated premises against local proof context
and call guarantees in the goal, within the elaboration budget. A provider
promising positivity can feed a function requiring and preserving it. The
proof uses both public theorems with both bodies opaque. A function that
returns a callable contracts the original call. Applying its result still
requires a witness for each premise.

The result covers the supplied clients in this mathematical fragment. The
[release contract](../language/first-release.md#public-api-evolution) also
accounts for separately compiled consumers, ABI, and replayed kernel evidence.

## Supported mathematical increment

Elaboration checks exact syntax bytes under work and reduction budgets and emits
hygienic Gallina names. A limit diagnostic identifies which budget ran out,
including when the same step exhausts both. Unresolved types, obligations
and unsupported constructs yield located refusals.
[Surface grammar](../language/surface-grammar.md) · [Elaborator](../../tools/toolchain/elaborate.py)

### Types, calls and proofs

- Generic telescopes can bind types and ghost values. The elaborator keeps
  parameters rigid inside the declaration and instantiates them explicitly or
  through bounded unification at calls. Mathematical `definition` bodies
  can compute with ghost indices. Executable bodies cannot use erased values or
  specification-only operations.
- Predicative `Type` and `Type<n>` levels 0 through 8, dependent
  `Fn` signatures, type-valued parameters and computed types use
  capture-avoiding substitution. Universes must match exactly. Proof
  polymorphism uses an explicit `<P : Prop>` binder.
- Expected types guide lambdas, immutable locals, tuples and omitted generic
  arguments. `_` requests inference. Unresolved or escaping metavariables
  fail the check. Calls keep their declared arity, so `Fn() -> Unit`
  and `Fn(Unit) -> Unit` are distinct.
- Callbacks preserve the call mode (`Fn`, `FnMut` or `FnOnce`) and each
  parameter's loan or ownership mode. Untyped lambda parameters inherit
  their modes from the expected signature. The prototype refuses `out`
  and `owned` lambda parameters. Higher-ranked signatures can rename bound
  regions while preserving which inputs and result share each region.
  For a borrowed result, the lambda check conservatively rejects references
  to inputs from other bound regions anywhere in the body.
  [Mode checks](../../tools/tests/test_holdfast_elaborate.py#_callback_modes) ·
  [Region checks](../../tools/tests/test_holdfast_loan_returns.py#_higher_ranked_view_callback)
- A `shared ref` value can change through an alias and cannot serve as a
  [stable type index](../language/core-design.md#dependency-and-joins).
  The check also applies to generic aliases and indices of types such as
  `usize` and `bool`.
  [Index checks](../../tools/tests/test_holdfast_elaborate.py#_stable_dependent_arguments)
- A call can use a positional prefix followed by labels in declaration order.
  The checker instantiates types and preconditions left to right. Named
  `Fn` parameters can accept labels. A function passed to a plain
  callable type must accept any argument allowed by that type.
- The prototype checks unary effect-free contracted callbacks supplied as
  named functions or contracted parameters. Their requirements and guarantees
  must satisfy the receiving contract. Aliases, captures and nonempty callback
  effects need the broader callable checker.
- `requires` and multiple `ensures` clauses express assumptions
  and guarantees. Proofs can use immutable locals, existential witnesses,
  inductive matches, [calculational proofs](#calculational-proofs) and
  `assert ... by` with a term, tuple of facts or block. Equality in
  expression position returns `bool`. Equality in proposition position
  denotes an equality proposition.
- Natural recursion on a smaller `Succ` binder lowers to Gallina
  `fix`. Definitions and functions can name the decreasing parameter.
  Mathematical definitions and proofs also support [structural
  induction](#structural-induction) on unindexed `inductive` declarations.
  Recursive calls must retain the generic arguments and fully apply the
  recursive definition. Represented packet calls must form an acyclic graph.
  [Proof replay](#commands-and-acceptance) · [Packet qualification](../language/first-release.md#first-slice-qualification)

### Values and control flow

- The mathematical carriers include `Nat`, `bool`, Unicode scalar
  `char`, `Unit`, fixed-width words, products, `Vec<T, n>`
  and `Seq<T>`. Structural equality also covers non-dependent nominal
  records and unions. Word operations use the declared width in literal and
  conversion checks. Partial operations need bounds such as masks, widenings,
  branch guards or explicit requirements. Wrapping, saturating and checked
  variants are available where defined by the primitive. [Primitive semantics](../language/first-release.md#primitive-semantics)
- Regular and raw UTF-8 literals lower to byte vectors of at most 256 bytes.
  The C11 representation supports `TextBuilder` capacities from zero through
  256 bytes. Lowering uses the capacity resolved by the checker, including
  when the surrounding type supplies it, and refuses construction with a
  larger or unresolved capacity.
  `TextBuilder<capacity>` supports the format specifiers `:x2`,
  `:x4`, `:x8`, `:d` and `:b`. A symbolic `byte` or `u8` with the
  default or `:d` format contributes one to three decimal digits. The `:b`
  format emits one to eight binary digits. Both formats spell zero as `0`.
  For a symbolic byte, `:x` or `:X` emits one or two hexadecimal digits.
  The `2`, `4` and `8` suffixes set the minimum width and pad with leading
  zeroes. The letter in the specifier selects the case. The
  [lowering tests](../../tools/tests/test_holdfast_sync_lowering.py) check
  all byte values, exact fits and preservation of prior bytes on exhaustion.
  Symbolic `i8`, `i16`, `i32` and `i64` also support the default and `:d`
  formats. Negative values emit a minus sign followed by their decimal
  magnitude, including each type's minimum value.
  Symbolic `u16`, `u32`, `u64`, and `usize` also support the default and `:d`
  decimal formats, `:b` binary formatting (without leading zeroes, spelling
  zero as `0`), and `:x`/`:X` hexadecimal formatting (including minimum-width
  zero-padded suffixes `2`, `4`, and `8`), including `0`, digit-count
  transitions, and each width's maximum value. Non-decimal symbolic formats
  (`:b`, `:x`, `:X`) are refused for signed integer types.
  When used with a byte vector, the caller proves `ValidUtf8(bytes.Model)`.
  Interpolation holes evaluate once from left to right under the builder loan
  before the capacity check. Exhaustion sets `Fits` false and preserves prior bytes.
  In C11, a chain such as `TextBuilder<6>.Empty().Write($"é").Write($"={n}")`
  uses one private builder. A value expression starting with a named receiver
  copies it before evaluating the holes. A `ref` write uses the destination
  directly. Each chunk checks its size and UTF-8 before copying. For multiple
  chunks, the compiler can also [bound the total](../../tools/rocq/runtime_primitives.v#tb_write_bounded_equivalent)
  for UTF-8 literals, decimal bytes and Booleans. If the bound fits, it writes
  in one pass. Otherwise the same built-in encoders run first with a byte
  budget and no destination, then write the saved values only if every chunk
  fits. With two bytes free, `=7` succeeds even though `=255` needs four.
  This removes the 256-byte scratch buffer. A failed call leaves even
  the unused backing bytes intact.
  Rocq checks [equivalence to a staged append](../../tools/rocq/runtime_primitives.v#tb_write_preflight_equivalent)
  for a fixed sequence of chunks. The
  [C11 checks](../../tools/tests/test_holdfast_sync_lowering.py#_text_builder_preflight)
  exercise the generated code and its handling of failed writes.
  [Bytes and text](../language/first-release.md#bytes-and-text)
- Typed required-static constants use earlier constants and pure calls on
  static arguments or parameters. Their dependencies must qualify before
  reduction, including those in dead branches. Runtime calls to `const`
  functions are permitted. Their `const` parameters must receive static
  arguments, including through callable values.
  [Required-static rules](../language/surface-grammar.md#required-static-constants) · [Frozen tables](#frozen-static-tables)
- Exhaustive matches cover the supported scalars, natural vectors, products,
  and nominal records and unions. Patterns can use literals, tuple and
  constructor patterns, declaration-order labels and bounded `Nat`
  patterns. A match can state a dependent motive with `as name : Type`.
  Irrefutable product and record patterns also work in `let` bindings.
  When the first split finds a whole case missing, the diagnostic names
  the Boolean, natural pattern or visible constructor, including its import
  alias. For example, a [client upgrade](#client-upgrade-replay) can report
  a newly added `S.Pending`. A gap inside a payload or after a
  [guard](../language/surface-grammar.md#bindings-match-arms-and-generic-calls)
  keeps the general coverage diagnostic.
  The mathematical checker also accepts nonrecursive unions with uniform type
  parameters, one trailing `ghost Nat` index, and an explicit constructor
  result for every constructor. Indexed matches use a direct scrutinee and an
  expected type in `Type<0>` or `Prop` independent of the scrutinee. The
  expected type can mention its surrounding index. The case tree rejects a
  missing possible constructor and emits a contradiction proof for each
  impossible branch. A named or computed value can be transported in either
  direction across a checked branch index equality, including one obtained by
  projecting equal successors. For example, a callback can take an enclosing
  vector at the constructor's index and return a vector at the enclosing index.
  Contextual checks of tuple components, conditional results,
  callback bodies and nested matches retain that equality. Nested matches can
  compose constructor equalities when a computed result depends on more than
  one refined index, such as the sum of two vector lengths. Each equality is
  scoped to its branch. The composed search bounds the number of intermediate
  types and reports exhaustion at the branch expression.
  [Indexed match fixture](../../tools/tests/fixtures/indexed-union.hf) · [Rocq replay](../../tools/tests/test_holdfast_indexed_union.py)
- Conditional expressions, pattern tests and `let ... else` carry
  facts and bindings into the appropriate branch. Postfix `?` propagates
  through the checked two-variant `Option<T>` and `Result<T, E>`
  shapes, including in a short-circuited operand. Extract earlier sibling
  calls, moves and blocks to locals before propagation. Compound pattern tests
  in Boolean expressions require read-only calls. Executable bodies must
  handle or explicitly transfer `Result<T, E>` values on each
  reachable path. Proof assertions supply no runtime handling credit.
  [Pattern scope](../language/surface-grammar.md#pattern-test-scope) · [Failure semantics](../language/reference.md#errors-and-failure)
- Mutable locals, fields and indexed targets support assignment and compound
  assignment. Non-terminal branches carry the new state into subsequent
  statements. Bounded `foreach` and `while` loops support checked
  invariants, decreasing measures and exits in the supported fragment.
  Symbolic ranges use folds, counters and contiguous fill rules. Symbolic
  `while` uses a decreasing bound as fuel. Some early exits and
  writebacks require explicit control flow.
- The `|>` pipeline binds its left operand once as the value of `$`.
  The placeholder works in calls, labeled arguments and expressions, including
  `move $` and `in $`. A `using let` or `using var`
  declaration schedules disposal in reverse declaration order on fallthrough,
  early return and propagation after initialization. The checker refuses
  escaping borrows, moves or returns of managed resources and loop exits that
  cross a `using` boundary. [Scoped cleanup](../language/first-release.md#scoped-cleanup-and-receiver-calls)

### Nominal types, resources and modules

- Nominal records use ordinary products or dependent pairs in Gallina.
  Properties are read-only, and record methods can use an implicit receiver.
  When changing a field with `with`, include fields whose dependent
  types change. A `distinct Name = T` wrapper has a transparent Gallina
  carrier and its own constructor, `Value` projection and optional
  invariant and members. Synchronous C11 lowering passes a plain wrapper
  around a fixed-width integer or `usize` as that scalar. The frontend
  still distinguishes wrappers of the same width. The constructor and
  projection leave the payload unchanged. Generic wrappers, invariants,
  members and composite carriers are outside this ABI.
  [Scalar ABI checks](../../tools/tests/test_holdfast_distinct_abi.py)
- Record construction and updates establish invariants. An `open` block
  can lift selected invariant clauses for an update. The block must restore
  them before completion and refuses an early exit. Proofs over a record receive
  its invariant as a premise, and
  successful initialization establishes it for an `out` parameter.
- The `Span<byte>`, `Slots<T, capacity>` and pure sequence carriers
  expose abstract models, checked indexing, slicing and updates in their
  supported fragment. Vector reads use a proof-backed `Fin` index.
  [Gather](#gathering-vector-elements) uses a vector of these indices to
  reorder or repeat elements.
  `old(...)` selects entry-state facts, and a `ref` span or slot
  parameter automatically preserves its descriptor. General deferred
  `restores` predicates are unsupported.
  [Resource and loan semantics](../language/reference.md#loans-and-parameter-modes)
- For `Span<i64>` and `Span<usize>`, the read-only model pairs the descriptor
  with an index-to-element function. Length counts elements. Indexing checks
  `CanRead` and a strict upper bound. An index below `k + 1usize` is at most
  `k`. The guard `k < a.Length` supplies both the read bound and the premise
  of the checked increment. This model supplies no byte layout or update rule.
  [Ordered contract checks](../../tools/tests/test_holdfast_sequential_contracts.py)
- Slot relocation splits the checked operation into
  `CopyRepresentation` and `TransferType<T>`. The checker uses
  region-wide bounds and vacancy facts independent of capacity. Moving an
  initialized region requires source write permission, and publishing the
  initialized destination prefix requires read permission.
  [Relocation contract](../language/first-release.md#relocation-and-storage-reuse)
- Path-sensitive initialization tracks `out` parameters through
  branches, loops and exits. Reads and partial mutations need a prior
  initialization. `ensures` observes the final value. A standalone
  `Unit` call can introduce a fresh `out var` through a concrete
  update.
- Ownership transfers require `move`. Shared and exclusive loans
  restrict conflicting access until their last use and permit access to
  disjoint sibling fields. Mutations invalidate overlapping mutable facts and
  preserve checked snapshots and disjoint facts. Receiver reservations for
  implicit `ref` interface calls and `slots.Write(...)` can permit
  temporary reads while evaluating arguments and check remaining overlaps at
  activation. [Borrow analysis](../language/core-design.md#borrow-analysis-promotion) · [Two-phase receiver borrows](../language/core-design.md#two-phase-receiver-borrows)
- Closed effects track reads, writes and calls. Named effect sets can combine
  entries, prohibit effects and bound a local block. Private functions and
  methods and package-internal functions infer from checked calls, receiver
  access, invoked callback parameters and callable fields. Structural
  self-calls can reuse the body's footprint when effect-bearing arguments
  keep their identity. Inference tracks transient writes and resolved call
  identities across imports. A concrete interface call, including implicit
  `IDispose.Dispose` on scope exit, uses the selected implementation's checked
  footprint within the locked package. Dispatch through a generic witness or
  an external instance without a published footprint cannot establish a
  closed bound. Release exports publish authored bounds.
  [Package effect contracts](../language/first-release.md#package-effect-contracts)
- Explicit nonoverlapping interface implementations check requirements,
  guarantees and abstract proof laws. `where T : ISized` supplies a
  checked dictionary for static or receiver dispatch. Blanket and computed
  implementation heads are unsupported.
  [Interface resolution](../language/first-release.md#interface-constraints-and-dispatch)
- Plain, aliased and selective imports resolve across an acyclic module graph
  with checked visibility. Emission distinguishes lookalike module spellings,
  including `A.B` and `A_B`. Locked source provenance follows the
  defining module, including through private helpers.
  [Locked packages](#locked-mathematical-packages)

## Calculational proofs

In the [triangular sum proof](../../stdlib/math/arithmetic/TriangularNumbers.hf), the successor
case of `SumToClosedForm` doubles the sum, distributes the factor of two and
uses the induction hypothesis on the smaller sum.

```hf
calc
{
    2 * SumTo(Succ(k));
    == 2 * (SumTo(k) + Succ(k));
    == 2 * SumTo(k) + 2 * Succ(k);
    == k * (k + 1) + 2 * Succ(k) by SumToClosedForm(k);
    == Succ(k) * (Succ(k) + 1);
}
```

The elaborator checks each adjacent pair as an assertion. On the third
step, `SumToClosedForm(k)` proves `2 * SumTo(k) == k * (k + 1)`. Congruence
justifies adding `2 * Succ(k)` to both sides. The recursive call still
owes the [decrease check](#induction).

Each checked step supplies a local fact to later steps. A missing proof
points to the step's operator, even if the checker could establish the
endpoints directly. The elaborator composes the steps in order with
checked transitivity proofs. Only the [resulting relation](../language/reference.md#calculational-proofs)
leaves the block. Use separate assertions when later statements need
the intermediate facts.

## Induction

Use `decreases` on a lemma or theorem to prove a statement by induction
on a natural number. Recursive references require a direct call, even in a
`by` expression. Writing `by SumToClosedForm` would let inference choose the
recursive argument without checking descent. Write `by SumToClosedForm(k)` so the
elaborator can check that the measure strictly decreases.
Other arguments can change. In the [triangular sum proof](../../stdlib/math/arithmetic/TriangularNumbers.hf),
`SumToAddition(left, right)` uses `decreases left + right`. When
`left` is `Succ(k)`, the call `SumToAddition(right, k)` decreases the
sum by one, even if `right` is larger than `left`. Using just
`decreases left` would fail in that case.

When a step can reset another counter, use a tuple of two to four natural
measures. The [row walk](../../examples/proofs/RowWalk.hf) proves that a partial
row followed by `rows` full rows has `rows * width + cells` cells left.
With `decreases (rows, cells)`, a step can consume one cell while keeping
`rows` fixed. At zero cells it can open a full row and reset `cells` to
`width`, because `rows` drops by one. The sum of the counters can increase.
Reversing the tuple fails at the reset.

The [elaborator](../../tools/toolchain/elaborate_declarations.py#_NatInduction)
emits one nested structural induction per natural upper bound. Each call
supplies evidence for a strictly smaller bound at one position and weak
bounds for every earlier position. No constraint remains on later positions.
The bounds are local to the proof. The exported theorem has its authored
parameters and premises. This rule applies to proof blocks with immutable
parameters. Definitions and functions retain their structural recursion check.

The [grid traversal library](../../stdlib/math/grid-traversal/GridTraversal.hf) derives
the count for any function satisfying the empty, reset and single-cell
equations. The [raster client](../../examples/library-clients/raster/Scan.hf)
uses that theorem to bound a clipped scan. Run the [package checks](#locked-mathematical-packages)
with `raster v1` or run `python3 tools/run.py test --only holdfast_induction --require-toolchain`
in Linux or WSL to replay both packages and the
[invalid variants](../../tools/tests/test_holdfast_induction.py).

### Structural induction

Use `decreases left` when every recursive call consumes a child of `left`.
For example, [Append](../../stdlib/math/chains/Chains.hf)
walks a chain of events. Matching `Link(x, xs)` makes `xs` a valid smaller
argument. Passing `left`, reconstructing `Link(x, xs)` or passing a tail
from another chain fails the decrease check. A theorem can change other
arguments. The proof of `FoldAppend` changes the accumulator to `step(state, x)`
before it applies the induction hypothesis to `xs`.

The [pattern checker](../../tools/toolchain/elaborate_patterns.py#match)
keeps the motive and branch binders in the typed term. Each proof arm
receives the premises specialized to its constructor. This lets the
[edit client](#finite-maps) recover the remaining range exclusions for a
recursive call. Recursive fields must be direct occurrences of the family
with unchanged parameters. Nested patterns can expose deeper children.
The declaration can omit `decreases` if all calls descend on one common
parameter. Indexed families retain their [separate rules](#general-modal-domains-sums-and-type-grade-replay).

These [library packages](../../stdlib/README.md#mathematical-models-and-proofs)
and their importing examples replay existing Rocq statements.

- [Math.Chains](../../stdlib/math/chains/Chains.hf) proves
  that a left fold can resume after any prefix. A second induction removes
  chunk boundaries, including empty chunks. [Stream.Digest](../../examples/library-clients/digest/Digest.hf)
  uses both results to continue the rolling checksum from a saved history.
  The [comparison](../../tools/tests/fixtures/chunk_history.v) relates chains of natural
  numbers to lists of binary naturals and checks the [four streaming laws](../../tools/rocq/streaming_checksum.v).
- [Tensor.Indices](../../stdlib/tensor/indices/Indices.hf) recurses
  on both children of a sum or product. It proves that simplification
  preserves evaluation and a successful structural comparison proves
  equality. [Tensor.Conversion](../../stdlib/tensor/conversion/Conversion.hf)
  uses those laws to compare dimension expressions. The [comparison](../../tools/tests/fixtures/index_conversion.v)
  checks evaluation, normalization and the Boolean test against the
  [graded core](../../tools/rocq/graded_core_closure.v#idx_norm_sound).
- [Tensor.Equivalence](../../stdlib/tensor/shape-equivalence/Equivalence.hf)
  compares graded types. Boxes and arrows must agree on the grade. Vector
  lengths must have matching normal forms. A successful comparison makes
  both types equal after evaluating every length in any common environment.
  The [comparison](../../tools/tests/fixtures/index_conversion.v#reflect_shapes)
  checks both directions between this pointwise equality and the graded
  core's [conversion relation](../../tools/rocq/graded_core_closure.v#ty_conv).
  It recovers soundness of the Boolean test and all three equivalence
  laws. [Tensor.Rows](../../examples/library-clients/shape-conversion/Rows.hf)
  applies the test to convert a vector of length `1 + 1` to length `2`.
- [Graded.Demands](../../stdlib/graded/demands/Demands.hf)
  builds vectors on imported chains. Addition truncates at the shorter
  vector, so its coordinate and width laws require equal widths.
  [Tensor.IndexUsage](../../stdlib/tensor/index-usage/IndexUsage.hf) proves
  that counting references in any index expression produces one entry per
  tracked slot. The [comparison](../../tools/tests/fixtures/demand_vectors.v) checks
  twelve [vector laws](../../tools/rocq/graded_core_closure.v#zero_vec_length)
  and the [index demand length](../../tools/rocq/graded_core_closure.v#idx_demand_length).
- [Tensor.Types](../../stdlib/tensor/type-usage/Types.hf)
  counts references in vector lengths, boxes and both sides of a function
  type. If slot `k` is tracked and has zero demand, substituting any index
  tree for `k` preserves the entire type. A missing coordinate also reads
  as zero, so the proof needs `k < n`. A zero computation grade still
  allows a type dependency. The [comparison](../../tools/tests/fixtures/demand_vectors.v#from_zero_type_use_irrelevance)
  checks both substitution functions, both omission laws and type demand
  width against the [graded core](../../tools/rocq/graded_core_closure.v#zero_type_use_irrelevance).
- [Graded.Contexts](../../stdlib/graded/contexts/Contexts.hf)
  inserts an unused slot and shifts existing uses. Removing a binder
  adds the replacement's demand to the older slots, multiplied by the
  number of uses. For example, removing the second slot from `[1, 3, 4]`
  with replacement demand `[2]` gives `[1, 10]`. The first entry stays
  fixed and the last becomes `4 + 3 * 2`. The [comparison](../../tools/tests/fixtures/demand_vectors.v#splice)
  recovers all four [insertion laws](../../tools/rocq/graded_core_closure.v#insert_at_unit)
  and six [substitution laws](../../tools/rocq/graded_core_closure.v#subst_demand_zero).
  [Tensor.Bindings](../../examples/library-clients/bindings/Bindings.hf)
  uses the laws to introduce a length binder, then eliminate it. The
  resulting demand agrees with the original vector type for any length
  expression and any number of repetitions. A separate induction proves
  that every type has [empty demand](../../tools/rocq/graded_core_closure.v#ty_demand_0)
  when there are no index slots.
- [Tensor.Typing](../../stdlib/tensor/typing/Typing.hf)
  reconstructs the computation demand of a typing derivation from reads,
  sums, grade multiplication and binder removal. The [projection](../../tools/tests/fixtures/demand_vectors.v#projection)
  supplies such a tree for every typing rule, including the two nested
  binders of a recursive function. Its width always equals the number of
  term variables. Adding one to a vector length preserves type demand.
  A [conversion check](../../tools/tests/fixtures/demand_vectors.v#check_rows)
  compares every entry and both row lengths. A shape match still requires
  unchanged term and type demand and agreement with the target type.
  The [importer](../../examples/library-clients/bindings/Bindings.hf)
  exercises a recursive closure and two successive vector constructors.
- [Graded.Renaming](../../stdlib/graded/renaming/Renaming.hf)
  handles all fourteen term constructors with a parameter for annotations.
  Lifting a renaming under a binder keeps slot zero fixed. It maps every
  outer slot `Succ(i)` to `Succ(r(i))`. A recursive function binds two
  slots, so its body requires two lifts. The [comparison](../../tools/tests/fixtures/term_renaming.v)
  instantiates annotations with the inventory's own types, checks renaming
  under every constructor and recovers [pointwise equality, identity, composition and lifted insertion](../../tools/rocq/graded_core_closure.v#ren_term_ext).
  [Graded.Weakening](../../examples/library-clients/weakening/Weakening.hf)
  uses composition to combine two weakenings into one traversal. Its
  recursive function example shifts a captured variable from slot two
  to four and leaves both local variables unchanged.
- [Graded.Substitution](../../stdlib/graded/substitution/Substitution.hf)
  removes a slot, lifting the replacement past each local binder to avoid
  capture. Substituting for a fresh slot after weakening recovers the
  original term for every replacement. The [comparison](../../tools/tests/fixtures/term_renaming.v#cancel)
  checks this law with the graded core's [substitution](../../tools/rocq/graded_core_closure.v#subst_term)
  and renaming functions. The client eliminates two fresh slots and
  exercises capture avoidance under a recursive function.
- [Graded.Erasure](../../stdlib/graded/erasure/Erasure.hf)
  erases annotations and boxes. A zero-grade binding with a pure value
  and an unused slot keeps its evaluation step and substitutes a unit
  placeholder for the value. The [client](../../examples/library-clients/weakening/Weakening.hf)
  checks both outcomes when a recursive closure introduces two local slots.
  The [comparison](../../tools/tests/fixtures/term_renaming.v#erasure)
  checks purity, slot use and [erasure](../../tools/rocq/graded_core_closure.v#erase)
  over every term constructor. It transports the empty and extended mask
  laws and uses the authored erasure equation in the original zero-demand
  [simulation](../../tools/rocq/graded_core_closure.v#zero_demand_pure_binder_erased)
  and [accounting](../../tools/rocq/graded_core_closure.v#zero_demand_pure_binder_accounting)
  statements. The adapter still uses the Rocq proof of general typed
  simulation.
- [Graded.Evaluation](../../stdlib/graded/graded-evaluation/Evaluation.hf)
  traverses a term at one fuel level. Entering a function, a recursive
  call, a local binding or an unboxed body consumes a step. The
  [comparison](../../tools/tests/fixtures/term_renaming.v#evaluation)
  relates the full result to [graded evaluation](../../tools/rocq/graded_core_closure.v#eval)
  for any environment and fuel, including closures saved in vectors.
  Purity excludes a timeout with positive fuel. A malformed vector tail
  can still cause a fault. Typing ensures that every pure tail is a
  vector, so [pure value progress](../../tools/tests/fixtures/term_renaming.v#pure_progress)
  supplies the result of the discarded argument in the accounting proof.
  The [importer](../../examples/library-clients/evaluation/Observations.hf)
  checks a captured variable, two vector faults, successful projection and
  a recursive call that exhausts every finite fuel bound. The adapter
  supplies the typing derivations for the projection and recursion examples.

The [index proof](../../stdlib/tensor/index-usage/IndexUsage.hf)
uses the fact that a reference to `i` contributes one use at `i`. In
the equality branch `i == k`, the same coordinate would have to be
both zero and one. For such branches the [prover](../../tools/toolchain/proof_certificates.py#PropositionalPrechecker)
reconstructs an equality between distinct natural literals by congruence.
Rocq checks that equality and eliminates the contradiction. The
[branch tests](../../tools/tests/test_holdfast_proof_certificates.py#_egraph_congruence_and_branch_isolation)
keep the other branch reachable and reject identical observations.

Run `python3 tools/run.py test --only holdfast_structural_induction --require-toolchain`
in Linux or WSL. The [tests](../../tools/tests/test_holdfast_structural_induction.py)
lock the packages, replay the generated units and comparisons in Rocq and
audit their assumptions. Changing 31 to 30 and updating the checksum example
still gives a valid history proof. It fails the comparison at the byte step.
Skipping every substitution in the return type of an arrow also preserves
the omission law but fails the comparison of substitution functions.
Omitting the lift under single binders preserves the cancellation law
because a weakened term never uses the new slot. The comparison with
the original substitution catches that error. The controls also drop
the saved environment when opening a box and ignore the shape decision
when comparing two demand rows. Both changes pass the local examples
but fail correspondence.

The [combined replay](../../tools/tests/graded_replay.py) builds the
three graded package closures from scratch in dependency order and
shares identical units. Of the [graded core's](../../tools/rocq/graded_core_closure.v)
78 lemmas and theorems, 54 use HoldFast results through handwritten
Rocq adapters. The other 24 reuse their original Rocq declarations and
proof scripts, including those for weakening, substitution, evaluation
safety and typed erasure. Each result must inhabit the original statement.
Rocq reports the transitive dependencies of the combined proof. A control
includes the original proof of [iterated weakening](../../tools/rocq/graded_core_closure.v#weakening_n)
with the same statement and assumptions. The dependency check must reject
that fallback.

## Using universal premises

In the [price list example](../index.html?example=quantifiers#playground),
run `PairCost(3, 3)` and `PairCost(3, 4)`. The first pair costs 10.
The second costs 11 because item 4 falls outside the guarantee.

In [PairBudget](../../examples/proofs/Quantifiers.hf), a price table satisfies
`forall (Nat i) when i < size => price(i) <= limit`. To check
`price(first) + price(second) <= 2 * limit`, the elaborator finds the two
calls to `price`, proves both indices are in range and instantiates the
premise twice. Arithmetic combines the resulting inequalities. Replacing
`second < size` with `second <= size` leaves the price at `size` unconstrained.

The [search](../../tools/toolchain/elaborate_quantifiers.py#universal_instances)
tries single applications first. Several applications can also determine
the arguments together. For example, in [Dispatch](../../stdlib/math/dispatch/Dispatch.hf),
`work(round, job)` and `limit(round, worker)` supply three arguments.
Both calls must give the same round. A reservation implies eligibility,
which supplies the guard of the work bound. The [schedule client](../../examples/library-clients/schedule/Pair.hf)
applies the resulting theorem to two jobs sharing one setup charge.

Each instance checks argument types in order, including indices that depend
on earlier arguments. Search considers up to 16 rules with up to four named
value binders and one optional guard, 32 applications per goal or rule
and 16 candidate instances. Each rule can retain 32 partial matches and
try 128 combinations. If ordinary facts fall short, guard proofs can use
one round of instances from the other rules. Those instances must establish
their own guards from ordinary facts alone. An unresolved guard supplies
no evidence. [Scope and search controls](../../tools/tests/test_holdfast_quantifiers.py)

An explicit `by` can prove a universal claim using a lemma with its own
premises. The elaborator first checks whether the lemma already has the
required type. Otherwise it tries to prove each leading premise from the
local facts, preserving the quantified value binders for the conclusion.
A wrong conclusion or an unproved premise rejects the justification.

## Finite-domain case splitting

`FiniteDomainCaseProver` tries every combination of values for up to four
variables. Each must be a Boolean or a union with no type parameters,
no payloads and at most 16 constructors. The combined search may cover
at most 64 combinations. Each branch uses the equality between a variable
and its chosen constructor to specialize the goal. Propositional and
arithmetic search handle the remaining symbolic goals. The prover emits
Gallina terms for [Rocq replay](#commands-and-acceptance).

## Natural arithmetic

In the [Playground](../index.html?example=grid#playground), run
`Offset(2, 3, 4, 8)` to get `19`. The next two suggestions divide by
the width and take the remainder to recover row 2 and column 3.

The [grid arithmetic module](../../stdlib/math/arithmetic/Arithmetic.hf) uses a row number and
column number starting at zero. A row holds `width` cells. Run
`python tools/run.py holdfast audit stdlib/math/arithmetic/Arithmetic.hf` to check the
definitions and proofs with Rocq and inspect the assumptions.

```hf
module Grid;

public definition Nat Offset(Nat row, Nat column, Nat rows, Nat width)
    requires row < rows
    requires column < width
    ensures result < rows * width
=> row * width + column;
```

From `row < rows` we get `row + 1 <= rows`. Multiplying both sides by
`width` gives `row * width + width <= rows * width`. The column bound
then puts the offset strictly below the size of the grid. If the column
could equal the width, the last row could reach the first position past
the grid. The checker rejects that change.

The same arithmetic search works in lemma assertions, guarded universal
claims, explicit witness checks and postconditions. It can use an equality
in either direction. To prove equality by order, it proves both bounds
separately. To prove `a != b`, it can establish either strict order.
Deriving `a * k < b * k` from `a < b` also needs evidence that `k` is
positive, since at zero the products are equal.
An explicit `by` can supply a needed bound. Local definitions can expose
the expression for `result` while sealed imports retain their contracts.

`Nat` subtraction, division and remainder need checked premises. For
`total - used`, `requires used <= total`, closed operands or branch facts
can prove the bound. Missing premises point to the operation.
`Nat.SaturatingSub(a, b)` is total. Unconstrained function values still
check partial operations in their bodies.
[Natural operation rules](../language/reference.md#expressions-and-operators)

With evidence that `d != 0`, the checker can use
`n == d * (n / d) + n % d`, `n % d < d` and `n / d <= n`. With
`used <= total` it can recover `total` by adding `used` back to the
difference. The opposite bound lets it prove that saturating subtraction
returns zero. The [law collector](../../tools/toolchain/nat_laws.py#natural_laws)
checks up to 128 arithmetic nodes and 128 scoped facts for the guards of
up to four operations. A quotient and remainder with the same operands
share one set of laws.

### Modular arithmetic

Try [moving around a circular buffer](../index.html?example=modular#playground).
Both `Slot(6, 5, 8)` and `Slot(6, 13, 8)` return `3`. The second move
includes one extra turn.

For a nonzero `size`, adding any number of complete turns to a circular
buffer index leaves the slot unchanged. The [number theory module](../../stdlib/math/arithmetic/NumberTheory.hf)
proves this property without repeating the formula in the proof.

```hf
module CircularBuffer;

public theorem FullTurns(Nat start, Nat turns, Nat size)
    requires size != 0
    ensures (start + size * turns) % size == start % size
proof {}
```

The [empty proof block](../language/reference.md#proof-mode) asks the
checker to prove the sole postcondition just as it would an `assert`.
Adding one more step to `start + size * turns` makes the claim false.
The checker reports the failure at `ensures`. The example also shows
how to reduce an intermediate product in a checksum and preserve the
column when wrapping at a whole number of rows.

The [modular prover](../../tools/toolchain/proof_certificates.py#NatModularProver)
uses equal remainders in scope under addition, multiplication and
successor. It can remove an inner remainder when its divisor is a
multiple of the outer one. For two residues modulo `d`, it looks for
natural expressions `k` and `l` such that `a + k * d == b + l * d`.
Rocq checks this polynomial identity. If the goal gives a plain value
instead of a second remainder, that value must also be less than `d`.

The search bounds traversal and scoped facts at 128 each. It uses at
most 32 symbolic variables, degree eight, 64 monomials and 64 division
steps. Witness coefficients are at most 256.
[Refusals and corrupted proof](../../tools/tests/test_holdfast_proof_certificates.py#_modular_congruence)

## Frozen static tables

A mathematical `const` stores static scalar or nested vectors or UTF-8 byte
strings. Its initializer requires empty transitive effects across helpers,
receivers, both branches and callbacks. The 64-slot budget counts every level,
so two 31-element rows use 64 slots. Symbolic initializers evaluate at closed
specialization.

Emission includes a `_freeze` equality checked by Rocq conversion and
a `holdfast_freeze_observe` transport term. Locked builds bind the
frontend, parser, target and transitive sources.
[Locked builds](#locked-mathematical-packages)

## Commands and acceptance

Add `--output FILE` to [`elaborate`](#elaboration-boundary) to publish
Gallina atomically after validation. The destination cannot alias the
source. An elaboration error leaves existing output intact.

Run `holdfast-parser elaborate-qualify` to build the pinned parser and
replay the examples and independent controls in the locked Rocq environment.
The replay checks Gallina against the minimal CIC profile, compares canonical
statements, audits assumptions and runs `rocqchk -silent -o` in a scrubbed
environment. Refusal controls must reach their intended semantic failures.
The report binds the source, parser, elaborator, proof tools and OCaml, Zarith
and GMP runtime. A late input change withdraws the receipt.
[Kernel qualification](../assurance/verification-strategy.md)

The first [span fixture](../../tools/toolchain/elaboration_check.py#fixtures)
keeps a read-only slice live across a disjoint
owner write. It passes the observed bytes through a graded function whose
length indexes its input and output vectors with zero computation demand,
then selects an element with a bounded index. Rocq checks both selections
and the caller's post-state. Three source edits exercise an insufficient
grade, a mismatched index and a write overlapping the live slice.

The indexed variant selects a different read-only slice on each branch and
updates a disjoint owner byte before reading the slice. Each indexed-union
arm transports the sampled vector to its constructor's extent before calling
the exact-grade function. Rocq checks the selected byte and all three owner
bytes for both branches. The nearby refusals change the computation allowance,
the constructor-specific extent or the write's byte offset.

Each `assert`, including its `by` steps, emits a span-indexed
Gallina definition for the assumption audit. The natural-bound checker
combines comparisons in scope, including negated guards, through Rocq
monotonicity and transitivity lemmas. Inside the true branch of
`if (n < 5)`, it can derive `n <= 4`. In the other branch, it
can derive `5 <= n`. An arithmetic assertion can also use a bound
obtained by adding or canceling a common addend. The checker tries up to
256 candidate joins per assertion. Exhaustion leaves an outstanding
proposition at the assertion, where an explicit `by` proof can supply
it.

Natural comparisons that need several bounds can use an affine
fallback. It searches for nonnegative integer weights that combine scoped
inequalities and the negated assertion into a contradiction. The generated
Gallina term applies the weighted inequalities and checks cancellation of
the symbolic coefficients in Rocq. It uses the evidence for the actual
guard arm, including strict and false comparisons.

The [affine search](../../tools/toolchain/proof_certificates.py#NatAffineProver)
shares a limit of 256 pair combinations per arithmetic goal across passes
and directions.
It first tries elimination without rounding. If that fails and a row permits
rounding, the second pass can use up to eight Chvátal–Gomory cuts. For example,
the two bounds `2 * i <= 2 * n + 1` and `2 * k <= 2 * i + 1` give
`i <= n` and `k <= i` by integer division, hence `k <= n`. Rocq checks
the divisor and the rounded inequality via `holdfast_affine_div_cut`.
[Cut replay and corruption test](../../tools/tests/test_holdfast_proof_certificates.py#_nat_affine_div_cut_certificates)

Each weighted sum of $n$ premises uses $n-1$ additions in a tree of depth
$\lceil\log_2 n\rceil$ for $n \ge 1$. The search bounds input size and
certificate weights. It reduces addition, successors and multiplication by
small constants. Literals above 256 stay opaque. The affine passes treat a
symbolic product as a single term.

If those passes fail and a product occurs, the checker expands polynomials
of degree at most eight. It can multiply a bound by factors drawn from
the monomials in the problem. For example, `a <= b` and `c <= d` give
`a * c <= b * c` and `b * c <= b * d`. The search uses at most 16
symbolic terms and 32 inequalities per pass. It uses the remaining pair
budget and makes no rounding cuts on polynomial rows. Rocq checks each
multiplication and verifies that the resulting inequality contradicts a
polynomial equality with a positive gap. This bounded search can leave
true claims open. Split a large calculation into [steps](#calculational-proofs)
or supply an explicit lemma.
[Round trips and a corrupted certificate](../../tools/tests/test_holdfast_proof_certificates.py#_natural_arithmetic) ·
[Proof search and replay under change](../assurance/workflow-contract.md#proof-search-and-replay-under-change)

Equality and propositional checks also use bounded e-graph saturation,
reflective natural semiring normalization and propositional search. A
`by (h1, h2, ...)` proof can supply several facts. The generated term
is the subject of replay.

A guard on a stable immutable local can contribute a scoped Boolean equality
when its initializer is an unreduced conditional or match. An explicit `by`
proof can use literal `Nat` and `bool` equalities to specialize fixed-result
matches in its obligation. It composes the resulting equality proofs with
the existing bound reconstruction. Mutation, joins, missing premises and
exhausted search cannot supply an equality witness.
[Refinement and normalization controls](../../tools/tests/test_holdfast_refinement_normalization.py)

Run `holdfast-parser check-arithmetic SOURCE` to replay the supported
word-operation equations. Each emitted theorem equates a checked operation to
`Ok` of the ordinary operation, including shift-count checking for
`WrappingShiftLeft`. The replay covers closed operands at all widths,
exhaustive one-byte symbolic cases and supported wider symbolic operations
under checked guards. Wider cases include signed and unsigned addition,
subtraction, quotient and remainder, signed negation, and supported shifts.
Named scalar constants can supply word operands and comparison bounds.
For an unsigned `ShiftLeft` of a widened byte by a literal count, the replay
checks the count and result bounds and proves checked and ordinary execution
agree for every byte, including bytes read from a span.
The replay also proves unsigned multiplication of a losslessly widened word
by a constant in either operand order. If the full source range would
overflow, it can retain a sufficient upper bound on that word as a premise.
Unsupported operands receive no equation verdict.
[Replay fixtures](../../tools/toolchain/elaboration_check.py)

### Checking arithmetic at two word widths

Use `holdfast-parser check-arithmetic SOURCE --portable` to require both
32-bit and 64-bit `usize`. The checker parses one source snapshot, then
elaborates and audits the equations separately with each width in the
integer model and Gallina prelude. A passing report binds the two generated
files and statement inventories to the same source digest. The ordinary
command still uses 64 bits. Both commands check source arithmetic only.
The [target ABI](../language/first-release.md#primitive-semantics) and native
lowering keep their own qualification requirements.

For a `u32` slot, `usize.From(slot) * 16usize` fits at both widths under
`requires slot <= 268435455u32`. Allowing the next slot requires 33 bits.
The [regression](../../tools/tests/test_holdfast_copy_word_replay.py#_portable_offsets)
also checks a shift, the reversed product and the default width after refusal.

### Checking indexed branches

Run the [indexed match fixture](../../tools/tests/fixtures/indexed-union.hf)
through the elaborator and the [source typing rules](../assurance/source-theory.md#explicit-terms-and-commands).

```text
python tools/run.py holdfast-parser check-transports tools/tests/fixtures/indexed-union.hf
```

In `ReadFromSibling`, each constructor supplies an equality between
successors. To pass the right vector to the callback at the left length,
the elaborator takes predecessors, follows one equality to the enclosing
length and reverses the other. The [report](../../tools/toolchain/source_typing_replay.py#replay)
identifies the source value, enclosing natural binders, equality witnesses,
ordered casts and emitted declaration. Save the JSON and pass `--check REPORT`
to require the same inputs and evidence on fresh replay.

The [path checker](../../tools/rocq/source_typing_transport.v#exact) validates
each supplied proof and motive. The [call checker](../../tools/rocq/source_typing_calls.v#checking)
reconstructs applications including casts on their arguments. A vector
parameter indexed directly by a generic natural determines that argument
from the vector's principal type. For the same transport path, a
[written index](../../tools/rocq/source_typing_instantiation.v#agreement)
checks exactly when it converts to the recovered index. Both calls give
the same evaluation answer at every budget. The
[provider theorem](../../tools/rocq/source_typing_instantiation.v#evaluation)
allows simultaneous substitution of indices and compatible values. Erasing
the casts preserves the modeled result under the branch equalities.
The [impossible arm rule](../../tools/rocq/source_typing_transport.v#impossible)
excludes a branch only with evidence of disjoint constructors or distinct
literals. A [negative case](../../tools/rocq/source_typing_review.v#branch_unreachable)
shows why execution needs the equalities even when the branch typechecks.

Replay covers standalone definitions with homogeneous vectors, empty
vectors, natural literals, variables, successors, addition and dependent
vector calls. An operation can take one uniform element parameter at
`Type<0>`. The Python projection checks that every vector in its signature
uses that parameter. Rocq checks the emitted definitions and replays the
projected indices with an empty assumption ledger. The mixed evaluator
models vector lengths. The [payload law](../../tools/rocq/source_typing_transport.v#contents)
separately preserves every observation of a vector across an index
transport. Replay refuses ambiguous source spans for identical emitted
terms. Parsing, resolution and projection remain trusted. A refused
path does not rule out another proof. The checker makes no completeness
claim for the elaborator's transport search.

### Tracing elaboration

Run `holdfast-parser trace-elaboration SOURCE --measure-terms` for an input-bound
report of definition unfoldings by source declaration. The optional term
measurements distinguish expanded tree size, existing object sharing and
structurally distinct terms. The report records truncated data and located
refusals.
[Trace and term-sharing checks](../../tools/tests/test_holdfast_elaboration_trace.py)

Add `--shadow` to `trace-elaboration` for a development check. The
[recorder](../../tools/toolchain/elaboration_trace.py) runs speculative
unification on a private copy and repeats it with cold normalization tables
and a full inference snapshot. It compares diagnostics, solutions, scopes,
pending capacities, rollback state, bindings, proof obligations and output.
The reference result determines the next inference state. The checker also
recomputes weak-head cache hits outside these attempts with an empty table.
It stops on the first disagreement and compares the complete checked module
or refusal with a separate ordinary elaboration.

The report counts memo hits, speculative attempts and rollbacks. A paid
lookup can fit a budget too small to repeat the original computation.
Each such recomputation has a fresh bounded allowance. `budget_saves`
counts hits whose replay cost exceeded the caller's remaining allowance.
`extra_work` and `extra_reductions` report the additional charges separately.
This check supplies no kernel acceptance.

### Measuring bounded updates

Run `python tools/run.py holdfast-parser benchmark-word-count --replay-rocq`
for the [word counter](bounded-collections.md#counting-words-in-borrowed-storage).
The [driver](../../tools/toolchain/word_benchmark.c) prepares 1,024
independent tables before starting the clock. It rotates among insertion,
a hit in a full table and a refused insertion. Each case has one warmup
and seven measured batches. The clock covers the call loop and result
stores. Every timed batch must have a positive duration. After each batch
the driver checks every outcome, table and buffer. It also checks that
the shared key and input spans retain their bounds, cursors, tags and
permissions.

The [report](../../tools/toolchain/word_benchmark.py) counts key bytes
copied in a separate instrumented run. It records capacities, table and
descriptor sizes, compiler flags, the entry wrapper's static stack frame
and code size, and the size of the whole test executable. The optional
uncached replay reports source compilation and assumption audit time
separately from `rocqchk`. Without replay that field is null. Local
timings and per-function frames provide no deployed time or stack bound.

## Named goals

The native checker reports `?name` sites with an expected type and the
local context, including branch facts, loans and the enclosing return type.
For example, `assert n == 4 by ?bound;` expects `Eq(Nat, n, 4)`.
Other sites can constrain the inferred type. Earlier errors can leave an
incomplete report. Inspection is limited to 128 sites and 65,536 UTF-8 bytes.

Outstanding goals block compilation, evaluation and package builds. The
playground ties reports to the active buffer. Goal inspection retains the
obligations imposed by copying, cleanup and returned views.
[Playground reports](playground.md#browser-behavior) · [Diagnostic contract](../language/core-design.md#typed-holes-and-invalidation)

Run `holdfast-parser motive-preview SOURCE --line N --column N` at the start
of a failing Boolean expression match with two unguarded arms of distinct
literal types (`Nat` and `bool`). The preview constructs a type-valued match
using the existing motive syntax, checks the entire edited source and replays
the generated Gallina in Rocq. It returns one byte-range insertion bound to the
source, candidate and compiler identities. Consumers revalidate a retained
preview against the current source before applying it.
[Motive preview controls](../../tools/tests/test_holdfast_motive_preview.py)

## Locked mathematical packages

The batch builder composes `math-2` packages for the
`rocq-gallina` target. Put `holdfast-package.toml` in the package directory
`<name>/`. It declares the revision, modules, dependencies and inputs.
Paths are relative to the manifest. To keep an additional revision beside
the first, give it its own manifest under `<name>/<revision>/`, as in
[settings](../../examples/library-clients/settings/holdfast-package.toml)
and [settings v2](../../examples/library-clients/settings/v2/holdfast-package.toml).
Each requested revision must match exactly one manifest for that name.
A lock binds the selected directories and manifests,
the exact files and revisions, the parser and elaborator, and the
target configuration.
[Example manifest](../../examples/packages/scale/holdfast-package.toml) · [Package contract](../language/first-release.md#modules-and-packages)

```console
python tools/run.py holdfast-parser lock-package examples/packages scale v1 --output scale.lock
python tools/run.py holdfast-parser build-package examples/packages scale.lock --output scale.json
```

A workspace normally contains its package directories directly. To keep
libraries separate from clients, place a `holdfast-workspace.toml` file at
the workspace root. The [checkout manifest](../../holdfast-workspace.toml)
selects the [standard library](../../stdlib/README.md) and its examples.
Use `.` as the workspace from the repository root for a client that
imports a library module.

```toml
roots = [
    "stdlib/core", "stdlib/collections", "stdlib/sequences",
    "stdlib/math", "stdlib/tensor", "stdlib/graded", "examples/library-clients",
]
```

The file declares one to 64 distinct existing subdirectories relative to
the workspace. The resolver searches only those directories. It rejects
filesystem aliases, paths outside the workspace and package names present
in more than one root, even at different revisions. The lock binds the
manifest bytes and the relative root of each selected package. Moving the
whole workspace preserves the lock. Moving a package between roots requires
a new lock.

Dependencies must resolve to one revision per package. A module can import
from its own package or a direct dependency. Instance digests distinguish
nominal declarations across package closures. The builder checks missing
inputs, undeclared imports, ownership collisions, cycles and stale locks,
then rereads inputs before publication. It also checks canonical layout for
the root package. [Locked package authoring](authoring-tools.md#locked-package-authoring)

The optional bundle maps full module names to generated Gallina and binds the
ordered module, lock, source, instance and output digests. Limits are 64
packages, 256 files, 16 MiB of input and 32 MiB of Gallina.

Use `build-package --linked-proofs --output FILE` to export a linked bundle.
Its `files` entries give the Gallina source bytes as UTF-8 text. Write them to
the named files and compile them in `file_order`. Each module has one file and
imports its dependencies and the versioned shared prelude. The bundle binds
the prelude digest and the source, instance and output digests per module.
The default export keeps each module independently replayable.

Package assurance compiles the linked graph and audits every emitted export
against the same closure. The provider's body is available to its own proofs.
Importers use its published contracts at the same opacity boundary as the
standalone export. The kernel checker separately checks the compiled graph.
[Package assurance](../extensions/assurance-profiles.md#composition-across-mixed-assurance)

`holdfast-parser compare-package-evidence` accepts `--match-theorems` to find
possible matches among changed, added and removed public theorem statements in
the same module. The supported fragment covers closed equality statements with
up to five independent scalar binders. The matcher canonicalizes binder
order, equality symmetry and left-neutral natural addition. Rocq replay checks
both implications between the exact emitted propositions. With `--no-rocq`,
the report identifies candidates. Package compatibility and assumption review
still use the original locks, declarations and client evidence.
[Package review contract](../assurance/workflow-contract.md#reviewing-a-public-contract-change)

### Proving two representations agree

The [simulation library](../../stdlib/math/simulation/Simulation.hf)
defines `Run<T>` by iteration. Its `RunPreservesRelation<A, B>` theorem takes two
transitions and a relation between states of different types. If the
initial states are related and each pair of steps preserves that relation,
the states are related after any equal number of steps.

The [cursor client](../../examples/library-clients/cursor/Offset.hf) calls
`Simulation.RunPreservesRelation<Nat, Cursor>` to compare an absolute address with a
base and offset. Advancing the absolute address and increasing only the
offset give the same address after every finite scan. These are natural
numbers. Machine pointer bounds and write authority require separate proofs.

Qualified calls accept explicit type arguments on exported generic
declarations. The imported theorem's quantified premises use the caller's
chosen types. Type checking restores each formal parameter after leaving
its binder, including on a failed specialization.
The [replay](../../tools/tests/test_holdfast_simulation.py) checks the locked
client and provider, swapped types, a wrong initial cursor and a double step.

### Mapped package inputs

A package can give a declared JSON file a module name. For example, add
`"limits.json"` to the top-level `inputs` list and add this table to
`holdfast-package.toml`.

```toml
[mappings]
"Data.Limits" = { input = "limits.json", decoder = "scalar-json-v1" }
```

With `{"Capacity":64,"Enabled":true}`, the module exports `Capacity()`
of type `Nat` and `Enabled()` of type `bool`. Import `Data.Limits` and
call `Limits.Capacity()` in a definition or proof. The builder passes the
generated module through the ordinary parser and elaborator. A data-only
package declares `modules = {}`. The same direct dependency and unique
module ownership rules apply.

Each mapping selects a distinct declared `.json` input. The
[reader](../../tools/toolchain/content_mapping.py) accepts UTF-8 JSON with
unique object keys, Unicode scalar strings and integer numbers. Each file
has at most 65,536 bytes, 24 nested containers and 8,192 values including
the root. Each module has 1 to 128 definitions. A closure allows 32 mappings.
`scalar-json-v1` requires an object with ASCII keys beginning with a capital
letter followed by up to 63 letters or digits. Each value is a Boolean or
a natural below 2³². The other [fixed decoders](../../tools/toolchain/freehold_inputs.py)
read selected FreeHold declarations.

The manifest and producer identities bind the input selection and decoder.
Under each package's `mappings`, the lock records the input path, decoder,
generated module digest and half-open UTF-8 byte range per definition in
the original input. The builder checks the input digest before decoding on
replay and reconstructs these records. Re-lock explicitly after a change,
including whitespace. Keep the original files with the lock for offline use.
[Replay rules](../extensions/metaprogramming.md#locked-external-inputs-and-replay) ·
[Definition and hover](lsp-prototype.md#locked-mathematical-package-navigation)

#### Checking a FreeHold export

Run the [FreeHold export and comparison](https://github.com/symbiogenesis/FreeHold/blob/main/tools/README.md#offline-holdfast-interface-export)
in FreeHold. Copy the exported `freehold/` directory into a fresh workspace
such as `out/interfaces/` in HoldFast. No command below needs the upstream
checkout. Keep locks outside the export.

```console
python tools/run.py holdfast-parser lock-package out/interfaces freehold v1 --output out/interfaces.lock
python tools/run.py holdfast-parser check-freehold-interfaces out/interfaces out/interfaces.lock > out/interfaces-report.json
```

The [comparison](../../tools/toolchain/interface_review.py) replays four
claims in Rocq and checks the resulting units with `rocqchk`.

| Claim | Checked relation |
| --- | --- |
| `copy_bounds` | The IDL's ring bounds, operation indices and payload limits agree with the [copy laws](../../tools/rocq/copy_service_laws.v) and the corresponding [source constants](../../examples/copy_service.hf). |
| `slot_modulo` | For every natural index, the checked source projection of the mask and guard returns the remainder modulo the mapped capacity. |
| `block_direction` | The block status register is read-only and the command register is write-only. |
| `packet_extent` | The packet descriptor is read-only and 40 bytes wide. A 32-byte extent omits the write-permission word. |

The report links the copy constants and mask to the original ring input
in `utf8_byte_links`. For example, changing the capacity to 128 and locking
again leaves the old mask in range. The comparison refuses the mismatch
and shows that the old implementation returns zero at index 64.

The [review client](../../examples/interfaces/review/Interfaces.hf)
proves a slot decomposition and checks register directions and a short
descriptor. Choose one [package layout](#locked-mathematical-packages)
before locking the client.

- For ordinary use, copy [review/](../../examples/interfaces/review/)
  beside `freehold/` in the same workspace.
- For FreeHold's [linked comparison](https://github.com/symbiogenesis/FreeHold/blob/4714dcaa137787d5a457d05fac6c497ea07da776/tools/vos/holdfast_interface_review.py#L581),
  copy the two files from that directory into `out/interfaces/review/v1/`.
  The reader reconstructs the versioned lock. A manifest directly under
  `review/` adds `direct: true` and changes the package instance.

```console
python tools/run.py holdfast-parser lock-package out/interfaces review v1 --output out/review.lock
python tools/run.py holdfast-parser check-assurance out/interfaces out/review.lock --preset safe --replay-rocq > out/review-assurance.json
python tools/run.py holdfast-parser build-package out/interfaces out/review.lock --linked-proofs --output out/review-bundle.json > out/review-build.json
```

For the linked comparison, copy both locks, the three JSON reports,
`review-bundle.json` and the exact [copy source](../../examples/copy_service.hf)
to FreeHold's `out/`. Run [`holdfast-interfaces compare`](https://github.com/symbiogenesis/FreeHold/blob/4714dcaa137787d5a457d05fac6c497ea07da776/tools/README.md#offline-holdfast-interface-export)
against the original export with all seven files.

FreeHold checks its declarations against their owners at export. HoldFast
checks the selected projections against the retained bytes. The proof
boundary includes the generated Gallina definitions and the copy reader's
translation. Review of those translations and the original intent remains
necessary. No definition authorizes a device access or proves the behavior
of a device or installed binary. The [independent trial](../../PLAN.md#independent-copy-service-trial)
retains its separate pin, inputs and acceptance conditions.

### Divisibility and packing

[Math.Divisibility](../../stdlib/math/divisibility/Divisibility.hf)
expresses divisibility by `d` as `exists (Nat k) => n == d * k`.
The addition and transitivity proofs open two such facts and combine
their witnesses. Neither proof needs to divide by a possibly zero factor.

For a positive divisor, `EuclideanDivision` supplies both a quotient and a
remainder with `proof by witness((dividend / divisor, dividend % divisor));`. The
[packing client](../../examples/library-clients/packing/Batches.hf)
uses `let (q, r, _) = Divisibility.EuclideanDivision(items, size);`. This gives
the client `r < size` and `items == size * q + r`. With `extra` more
full boxes the new witnesses are `q + extra` and `r`. For 17 items in
boxes of five, adding two full boxes gives five full boxes and two loose items.

```console
python tools/run.py holdfast-parser lock-package . packing v1 --output packing.lock
python tools/run.py holdfast-parser check-assurance . packing.lock --preset safe --replay-rocq
```

The [proof checker](../../tools/toolchain/elaborate_existentials.py)
introduces the witnesses in order and closes their scope using Rocq's
existential elimination rule. The [tests](../../tools/tests/test_holdfast_divisibility.py)
check dependent witness types, guard evidence and proof-local scope.

### Finite maps

[Math.Maps](../../stdlib/math/finite-maps/Maps.hf) represents
a map by its size and a lookup function. `Read` and `Set` require
`key < data.Size`. `Fill(data, start, limit, value)` updates the keys
from `start` up to but excluding `limit` within the existing domain. An
empty or reversed range changes no entries.

[Roster.Shifts](../../examples/library-clients/roster/Shifts.hf) imports the
library and assigns two four-hour shifts with a one-hour break. At a start
time of 8, the assignments cover hours 8 through 11 and 13 through 16.
`OtherShiftsUnchanged` proves the general claim for every valid hour outside
both shifts. Its [calculation](#calculational-proofs) applies `ReadOutside`
first to the afternoon fill and then to the morning fill.

```console
python tools/run.py holdfast-parser lock-package . roster v1 --output roster.lock
python tools/run.py holdfast-parser check-assurance . roster.lock --preset safe --replay-rocq
```

The [package tests](../../tools/tests/test_holdfast_finite_maps.py) replay
the linked proof units and reject a stale lock, a changed endpoint and a
missing guard. The library models mathematical values. Its claims cover
lookup results and domain size.
The [two-kernel replay](map-replay.md) also checks the unchanged client
against a provider with a shifted lookup and compares it with a handwritten
Rocq client.

[Roster.Edits](../../examples/library-clients/edits/Edits.hf) applies
any finite chain of half-open range updates in order. `KeepSize` preserves
the domain. For any hour in the original domain, `Frame` uses
`Maps.ReadOutside` at each step to show that `ReadAfter` returns the prior
assignment if every range excludes that hour. An overlap example checks
that the last assignment wins. The [structural induction replay](#structural-induction)
checks the same source against both layouts in Rocq.

### Gathering vector elements

For positions supplied as natural numbers, start with
[`Core.Bounds`](../../stdlib/core/bounds/Bounds.hf).
`TryIndex(n, i)` returns `Option<Fin<n>>`. The empty vector has no valid
positions. For a nonempty vector, zero selects its head. For a successor
position, the function checks the preceding position in the shorter vector
and applies `FSucc` on success. `ReadPair` reuses the resulting index to
read two equal-length vectors whose element types may differ.

The [Rocq tests](../../tools/tests/test_holdfast_bounds.py) prove for all
`n` and `i` that `TryIndex` returns `None` exactly when `n <= i`. A
successful result denotes position `i`. For every valid position, the
pair agrees with independent reads at that position. Giving the second
vector a different bound fails type checking.

The same module checks divisors. `TryNonZero(5)` returns
`Some(NonZero(4))` because the record stores the predecessor.
`TryNonZero(0)` returns `None`. `Divide` takes the record and divides by
the successor of its field, so even `NonZero(0)` represents a positive
divisor. The tests check agreement with natural division by the original
input on every successful conversion.

Use `DivRem` when you also need the leftover. For example,
`let (boxes, loose) = DivRem(17, NonZero(4));` gives three full boxes of
five and two loose items. For every checked divisor representing `d`,
`DivRemBounds` proves that the first component agrees with `Divide`,
`value == boxes * d + loose` and `loose < d`. The Rocq tests also check
both components against natural division and remainder by the original
input to `TryNonZero`.

`DivCeil` takes the same checked divisor. An empty input needs zero groups.
For a positive input, divide its last index by the group size and add one.
With groups of five, 15 entries need three groups and 17 need four.
`DivCeilBounds` proves that the groups cover the input and that dropping the
last group for a positive input leaves an entry uncovered. The Rocq tests
check every successful divisor conversion and every candidate group count.

Run the proofs and refusal test in Linux or WSL.

```console
python3 tools/run.py test --only holdfast_bounds --require-toolchain
```

[`Sequences.Selection`](../../stdlib/sequences/selection/Selection.hf)
provides `Gather(values, indices)`. Given `Vec<T, n>` and `Vec<Fin<n>, m>`,
it returns `Vec<T, m>`. Each selector carries the input bound. The number
of selectors determines the output length, which can exceed the input
length when a position occurs more than once.

For a two-byte vector, `FZero<1>()` selects the first byte and
`FSucc(FZero<0>())` selects the second. `ReversePair` puts the second
selector first. `ReverseTwice` proves that one application swaps the bytes
and two restore the original pair. `GatherEmpty` covers an empty selection
and `RepeatValue` selects a singleton's only element twice.

```console
python tools/run.py holdfast audit stdlib/sequences/selection/Selection.hf --show ReverseTwice
```

The [Rocq tests](../../tools/tests/test_holdfast_gather.py) prove that for
any `i` of type `Fin<m>`, reading the result at `i` yields
`At(values, At(indices, i))`. A locked client uses `GatherPair` to prove
that selecting the same index twice returns two copies of that value.
These are mathematical values. The proofs grant no permission to duplicate
an owned resource or write through a loan. For byte order in caller-owned
storage, see [`Transcode16Into`](../../stdlib/core/uint16-codec/UInt16Codec.hf)
and the [encoding client](#encoding-a-field).

### Encoding a field

Start with the [frame size example](../index.html?example=frames#playground)
to compare the two errors using natural numbers. The native client below
checks conversions and additions on fixed-width integers.

Lock the [encoding client](../../examples/library-clients/encoding/Encoding.hf)
to select its [core dependencies](../../examples/library-clients/encoding/holdfast-package.toml),
then replay its proofs.

```console
python tools/run.py holdfast-parser lock-package . encoding v1 --output encoding.lock
python tools/run.py holdfast-parser check-assurance . encoding.lock --preset safe --replay-rocq
```

| Task | Operation and outcome |
| --- | --- |
| Look up a byte | [`Core.Values`](../../stdlib/core/values/Values.hf) supplies `LookupU16` and `NarrowToByte`. The client returns `None` for a missing entry, `Some(Err(OutOfRange))` for 256 and `Some(Ok(255))` for 255. |
| Propagate a lookup error | `TryLookupByte` applies `Transpose` to `LookupByte`. A missing entry returns `Ok(None)`, 256 returns `Err(OutOfRange)` and 255 returns `Ok(Some(255))`. |
| Combine failures | `FrameSize(254u16, 1u8)` returns `Ok(255)`. A payload of 255 plus one header byte gives `FrameTooLarge(Overflow)`. A payload of 256 fails earlier with `InvalidLength(OutOfRange)`. |
| Change byte order | [`Core.UInt16Codec`](../../stdlib/core/uint16-codec/UInt16Codec.hf) reads and writes unsigned 16-bit words. `Transcode(2usize, 2usize)` reads `34 12` in little-endian order and writes `12 34` in big-endian order. Reducing either length to one leaves all three destination bytes unchanged. |
| Slice UTF-8 | [`Core.Text`](../../stdlib/core/text/Text.hf) checks the encoding and then the byte range. In `"aé!"`, two bytes starting at offset one encode `é`. Even an empty slice at offset two splits that scalar. |
| Append a number | `AppendDecimalField` takes a builder by value. Appending `=255` to `é` needs six bytes in total. With five, the returned builder keeps the prefix and reports `Fits == false`. |

`Transpose` converts `Option<Result<T, E>>` to `Result<Option<T>, E>`.
Its three laws preserve absence, the success payload and the error payload
for any `T` and `E`.

Use `BindOption` when the next operation also returns an option.
`FieldOr` skips lookup for a missing index and uses `OptionOr` to supply a
default for either kind of absence. For two operations with the same error
type, `BindResult` preserves the first failure. `PacketLength` checks the
header plus the payload before adding the trailer. `ResultOr` discards
the error when the caller wants a fallback value. These four operations
are mathematical definitions.

In a mathematical definition, use `MapResult` to change the success type
or `MapError` to change the error type. In `FrameSize`, the expression
`MapError(u8.TryFrom(raw), reason => InvalidLength(reason))?` converts
the failure before propagation. `MapErrorOk` proves the success
payload passes through unchanged. `MapErrorErr` proves the failure
contains the result of applying the conversion to the original error.
The [executable client](../../examples/library-clients/encoding/Frames.hf)
uses the same calls and proves `CheckFrameSize` agrees with `FrameSize`
for every input. The [verdict checker](../language/reference.md#errors-and-failure)
recognizes the two branches of the elaborated polymorphic definition.
Renaming the definition or swapping arm order preserves the check.
The success arm must return the original payload and the error arm must
apply the supplied function exactly once to the original error.

For C11, the argument `reason => InvalidLength(reason)` identifies a
local, non-generic union case with one field. The compiler evaluates the
incoming verdict once, copies the success payload on success and builds
the tagged error only on failure. The conversion cannot substitute a
constant, capture a value or call an arbitrary function. The native test
checks all 16,777,216 pairs of payload and header lengths, including the
original error inside each failure.

`Core.UInt16Codec.Transcode16Into(in src, ref dst)` takes disjoint spans in
caller storage. A short source or destination returns `false` before
the first byte access. Success reverses the first two source bytes
into the destination and preserves its suffix. The client uses two
disjoint slices of one five-byte buffer.

For a single writable span, `Core.UInt16Codec.SwapEndian16(ref buffer)` exchanges
the first two bytes in place and leaves the suffix unchanged. It returns
`false` without accessing any byte if fewer than two are available.

Lookup and slicing use immutable mathematical sequences. The
[encoding tests](../../tools/tests/test_holdfast_encoding.py) also replay
the client's observed bytes in Rocq and check the lowered C implementations
of narrowing, checked byte addition, both byte orders, transcoding and formatted append
against [independent expected results](../../tools/tests/fixtures/encoding.c).
[Primitive semantics](../language/first-release.md#primitive-semantics) ·
[Bytes and text](../language/first-release.md#bytes-and-text)

### Settings table

Run the [settings caller](../../examples/library-clients/settings/Lookup.hf)
against the locked [sequence library](../../stdlib/sequences/byte-sequences/holdfast-package.toml).

```console
python tools/run.py holdfast-parser lock-package . settings v1 --output settings.lock
python tools/run.py holdfast-parser check-assurance . settings.lock --preset safe --replay-rocq
```

The [range library](../../stdlib/core/ranges/Ranges.hf) supplies
half-open lengths and offset bounds for [generic slices](../../stdlib/sequences/byte-sequences/Order.hf).
For byte spans, the binary search proof uses the descriptor and its byte
reader in the same partition theorem as the [word searches](../../stdlib/sequences/word-search/WordSearch.hf).
A forwarding function can use a provider's quantified postconditions and
the restoration laws for both writable spans while the provider stays opaque.
Removing the strict prefix leaves the caller unable to prove the first hit.

Both settings revisions import [`Sequences.PairedSort.Sort`](../../stdlib/sequences/byte-sequences/PairedSort.hf).
It preserves both spans on refusal. On success the keys are sorted and
equal keys keep their original payload order. The [version 1 wrapper](../../examples/library-clients/settings/Lookup.hf)
exports only the length test through `Prepare`, so a caller of `Locate`
must supply the order proof separately. Version 2 exposes the
[success guarantees](../language/first-release.md#composing-sort-and-lookup)
through `Prepare`. The [native checks](../language/first-release.md#settings-lookup)
exercise both comparison orders.

Run the [independent caller](../../examples/library-clients/settings-caller/Resolve.hf)
against [version 2](../../examples/library-clients/settings/v2/Lookup.hf) with
both private comparison networks.

```console
python tools/run.py holdfast-parser qualify-stable-lookup
```

The [elaborator](../../tools/toolchain/elaborate_pairs.py) recognizes the
two bounded networks by their typed conditions, reads, writes and results.
The [kernel proof](../../tools/toolchain/paired_network.v) connects the
generated result and both post-states to the stable row model. The
[public laws](../language/first-release.md#composing-sort-and-lookup) apply
to the exact post-states in the success branch. Writing a key loses the
order evidence. Writing just a payload preserves the order evidence and
loses the link to the original payloads.

The [replay](../../tools/toolchain/stable_lookup.py) builds the
[caller proof](../../tools/tests/fixtures/settings_caller_v2.v) once over
an [abstract interface](../../tools/tests/fixtures/settings_api_v2.v).
Each lock supplies its own functions, generated proofs and a checked
equation for the caller's control flow and post-states. The JSON report
identifies the common source, proof and contract, each provider's lock and
proofs, elapsed times and kernel assumptions. This checks the
[source endpoint](../assurance/workflow-contract.md#reusing-a-retained-caller-proof).

The [backing proof](../../tools/tests/fixtures/settings_backing.v) uses the
same public interface and the generated restoration laws. Suppose both
input spans describe bytes in one bank at their logical bases. The caller
recovers two disjoint, writable spans with the original descriptors. On
success the bank contains the prepared rows and every byte outside the
two ranges is unchanged. Reading the key and payload at the cut suffices
to identify the first original payload on a hit. A miss proves absence in
the original rows. On refusal the entire bank is unchanged.

The same command also [lowers the four modules](../../tools/toolchain/stable_lookup_native.py)
using the elaborator's resolved declaration sites for the four imported
calls. Each provider's `runtime` block records those sites, C and receipt
digests and host C11 executions at both optimization levels. The
[driver](../../tools/tests/fixtures/settings_backing.c) ranks rows by key
and original index. It first checks the prepared rows, cut and first
payload against the 17 [frozen queries](../../examples/library-clients/settings/lookup.toml).
The report includes the digest of these cases. It then checks all byte
queries over tables of up to three rows drawn from keys 0, 3, 8 and 255.
It also checks every refused length pair from zero through five. Both
address orders use touching and separated ranges. After each call the
driver compares the entire bank, checks all descriptor fields and writes
through each nonempty span.

The [observed execution](../../tools/tests/fixtures/settings_observe.c)
counts comparisons and checks backing accesses. Preparation makes zero,
zero, one or three comparisons at lengths zero through three. Lookup
uses at most zero, one, two or two key comparisons respectively. Refusal
performs no lookup or backing access. On LP64 the emitted functions
declare at most 149 bytes of simultaneous named locals during sorting,
37 during lookup and 64 on refusal. These bounds exclude parameters,
probes and compiler stack layout. Where available, CompCert also compiles
the uninstrumented caller through a public entry. The
[release proof](../../PLAN.md#q25ay) still requires the machine's memory
laws and correspondence to the deployed code.

For the [compiled caller trial](../assurance/workflow-contract.md#reusing-a-compiled-caller),
run the command on LP64 Linux or in WSL with a C11 compiler and GNU
`objdump`. The [host linker trial](../../tools/toolchain/stable_lookup_link.py)
checks the [public ABI](../../tools/tests/fixtures/settings_abi.h) in each
translation unit. It compiles the caller, lookup wrapper and binary search
once with link-time optimization disabled. It links and executes those same
objects with each private sort implementation. Each provider's `link`
block records the objects, ABI and resulting image. For each imported call,
`call_sites` identifies the authored span, the statement in the emitted C
module, the line in the compiled translation unit and the linked destination.
Byte ranges are half-open and lines start at one.

The [direct call check](../../tools/toolchain/host_link.py) compares the
function-relative instruction offset and callee symbol with the object
relocation and checks the destination address in the image. It recognizes
AArch64 and x86-64 direct calls. A control replaces the call to `Locate`
with a direct call to `LowerBound`. Every result still matches the oracle,
but the destination check rejects that link. The other controls change the
query width and present the other image's digest. The host results supply
no purecap ABI or installed-image verdict.

### Retained caller proof trial

```console
python tools/run.py holdfast-parser qualify-retained-caller
```

The trial elaborates a generic caller against a locked contract and saves its
exact Gallina proof unit. Two separately locked providers implement the same
claim with different data representations. Each replay binds the original
caller unit and selected provider unit to the same contract, keeps the provider
implementation opaque, and applies the caller theorem to the provider's
conformance proof. Rocq and `rocqchk` run with proof caches disabled. The report
records the caller, contract and provider digests, kernel assumptions and
refusals for changed caller sources or proof bytes, a changed contract, an
incorrect provider pin and a provider that supplies the wrong claim.
[Package evidence contract](../assurance/workflow-contract.md#reusing-a-retained-caller-proof)

## Try the mathematical fragment

Run these commands from the repository root. On Linux use `python3`.

```console
python tools/run.py holdfast-parser elaborate examples/proofs/DependentTypes.hf
python tools/run.py holdfast-parser elaborate-qualify
```

The dependent example infers vector lengths and type arguments, passes and
returns higher-order functions, and uses `Fin` to check vector lookup.
Its proof blocks use `assert`, `calc` and `by`. It also shows how to pass
an equality proposition with `type[Eq<T>(left, right)]`.
The first command prints Gallina. The second runs the kernel replay suite.
[Dependent example](../../examples/proofs/DependentTypes.hf)

The bounded word counter borrows a validated UTF-8 input for each lookup.
With three bytes of key storage, `red`, `red`, `blue`
records two occurrences of `red` and returns `KeyBytesFull`
for `blue`, leaving existing keys and counts intact. Other replay
cases cover input reuse, two-slot exhaustion and a two-byte UTF-8 key.
[Word counter](../../examples/systems/WordCount.hf) · [Represented storage](../language/first-release.md)
