<!-- description: Review the HoldFast compiler and editor protocols for diagnostics, proof inspection, source maps, and debugging, including which features need further checks. -->

# HoldFast compiler, editor and debugger interoperability

Diagnostics, navigation, edits and proof inspection share compiler facts
and identify the exact source they describe. This document sets the
requirements for qualifying tools. See the [language server guide](lsp-prototype.md#connect-an-editor)
for the features available in each editor mode.
[Release boundary](../language/first-release.md#release-boundary) · [Delivery plan](../../PLAN.md#holdfast-whole-system-authoring-proposal)

## Standards and shared boundaries

Exchange immutable source snapshots and convert coordinates at protocol
boundaries. Apply formatting through an explicit edit. Check, emission and
build follow the [source-preserving command policy](authoring-tools.md#compiler-commands-and-publication).

Qualify each adapter against its named consumer and identified producer.
Native DWARF needs an executable producer and ABI. Native DAP additionally
needs a qualified execution backend and matching debug information.

LSP uses JSON-RPC 2.0. Qualify the advertised features against the
[LSP 3.17 specification](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/).
DAP defines its own requests, responses and events. Both use length-framed UTF-8
JSON. Pin exact specifications, schemas and client/server revisions. Capability
exchange advertises implemented optional services and grants no target authority.
[DAP specification](https://microsoft.github.io/debug-adapter-protocol/specification) ·
[DAP schema](https://github.com/microsoft/debug-adapter-protocol/blob/main/debugAdapterProtocol.json)

Qualify readers separately for native DWARF 5 and the packet adapter's verified
DWARF v4 sidecar. [DWARF 5 and its errata](https://dwarfstd.org/dwarf5std.html) ·
[Upstream incorporation rules](../../THIRD-PARTY.md)

The compiler is the server's sole source of syntax, resolution, types, elaboration
and source maps. Reuse `core-diagnostics` judgments. HoldFast-server qualification is
separate from the Rocq editor and R-05-018a workflow.
[Contextual diagnostics](../language/core-design.md#typed-holes-and-invalidation) ·
[R-05-018a](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-018a)

Versioned semantic snapshots serve analysis, refactoring and generation. Link
generated definitions to the request, generator, instantiation and source inputs.
Debug mappings add final-image sites. Editor recovery can diagnose incomplete
source and suggest repairs. Splicing, theorem reuse and production emission
require checked inputs.
[Compiler services](../extensions/metaprogramming.md#compiler-services-and-runtime-information)

Exports bind the file digest, input closure, compiler, configuration, target,
supported scope and completion in standard metadata or a hash-bound manifest.
The HoldFast wrapper checks freshness and completion against the requested
inputs before handing the export to an independent consumer for format interpretation.

Host development uses stdio with separate logs. Resident FreeHold services
use delegated compartment transport and supervision. Scope document and debug
access to delegated workspaces and targets. URIs, settings and protocol
capabilities confer no file, process, network or hardware authority. Fix protocol
and features at composition, advertise that profile and refuse incompatible offers.
[FreeHold transport](https://github.com/symbiogenesis/FreeHold/blob/main/docs/implementation/userspace-porting.md#zed-the-reference-editor) ·
[R-12-043a](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-12-043a)

Host development tools provide untrusted diagnostics. Before admitting a resident
attacker-facing endpoint or interchange reader, inventory exact framing, encoding,
schema profile and descriptor identities. Admission requires verified copy-once
Narcissus parsing, its lowering and independent descriptor review. Bounded JSON
libraries and successful transcripts supply no such evidence.
[Wire-format inventory](https://github.com/symbiogenesis/FreeHold/blob/main/docs/assurance/wire-format-inventory.md) ·
[R-05-042](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-042) ·
[R-05-043](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-043) ·
[R-05-046](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-046)

The [host tooling estimates](../../PLAN.md#tooling-and-metaprogramming)
leave the resident profiles and their parsers undecided.
[Planning scope](../../PLAN.md#planning-basis-and-scope)

Before qualification, bound header/body bytes, JSON nesting, document/workspace
size, outstanding requests, result size and worker time. For malformed, truncated
or over-budget input, return bounded errors or close the session as permitted.
Handle request correlation, cancellation, shutdown and disconnect independently of
worker completion. Discard abandoned and late results.

## Compiler service architecture

The pure compiler accepts exact source bytes. A caller that checks successive
edits can own a [PureSession](../../tools/toolchain/pure_session.py). The
[isolated worker](../../tools/toolchain/compiler_worker.py) owns one session
for its sequential request stream. Batch and editor clients use the same
[compiler operations](../../tools/toolchain/compiler_services.py) for
diagnostics, formatting and inspection. Even a diagnostic reply with no
finding must match the requested source digest.

| Boundary | Data and responsibility |
| --- | --- |
| [Checked parser](parser.md#checked-parser-boundary) | Parse each complete input and validate its located syntax against the exact bytes. |
| [Pure checker](pure-prototype.md#source-fragment) | Resolve names in declaration order, check types, evaluate constants and specialize calls. Only a successful check supplies definitions. |
| [Resolution facts](../../tools/toolchain/inspection_facts.py) | Check symbol identities, occurrences, types, documentation and completion choices against a snapshot. Retain half-open UTF-8 byte spans. |
| [Publication](#compiler-inspection-api) | Bind exports to the producer and current inputs. The language server owns document versions and UTF-16 edits. The [SARIF exporter](#qualified-pure-batch-sarif) owns batch outcomes and byte regions. |
| [Lowering](#retained-lowering-snapshots) | Relate authored spans to emitted operations. Runtime locations additionally require [image and ABI evidence](#dwarf-native-debug-information). |

### Portable scalar rules

The [scalar rules](../../tools/toolchain/scalar.py) own the common
`Nat` and `bool` decisions. Native Python calls them directly. The Playground
imports [generated JavaScript](../compiler/scalar.mjs) from the same functions.
These rules decide operator arity and types, argument labels, arithmetic results,
comparison facts, lower bounds, guard sufficiency and pure Gallina terms.
The two-operand subtraction rule cannot type a unary minus. Negation of
a signed integer requires the native checker.
A host supplies the resolved operands and attaches failures to source sites.
A rule can ask for a closed operand only when the available facts do not
suffice. That request spends the caller's evaluation budget.

Keep source checking distinct from reduction of existing proof terms.
For example, the source needs evidence of a nonzero divisor before emitting
`a % b`. In the [mathematical reducer](../../tools/toolchain/elaborate_whnf.py)
Gallina still defines `a % 0` as `a`. The
[arithmetic controls](../../tools/tests/test_holdfast_scalar.py) exercise
both interpretations. Only [kernel replay](elaboration-prototype.md#elaboration-boundary)
can establish proof acceptance.

The [emitter](../../tools/toolchain/scalar_codegen.py) translates a small
set of Python expressions and conditional returns at development time.
Use exact naturals, Boolean values, ASCII terms and explicit unknowns.
JavaScript uses `BigInt` for naturals. Division and remainder assume
nonnegative inputs. Keep host objects, proof terms, source locations
and effects outside this interface. Run `python tools/run.py prepare scalar`
after editing a rule. The [portable gate](../../tools/README.md#validation-profiles)
requires an exact match. The browser executes the shipped ES module without
a Python runtime or an external service.

The [browser adapter](playground.md#dependent-mathematics-increment)
selects a checking path for a complete buffer. Pure evaluation uses the
signatures and constants from that successful check. A change of source
invalidates that snapshot. The mathematical preview has a separate syntax
tree and limited type information. Native elaboration owns dependent
unification, loans and proof evidence.

The design follows [Gleam's compiler and browser adapter](https://github.com/gleam-lang/gleam/blob/main/compiler-wasm/src/lib.rs),
[TypeScript's control-flow analysis](https://www.typescriptlang.org/docs/handbook/2/narrowing.html#control-flow-analysis)
and [Rust's diagnostic tests](https://rustc-dev-guide.rust-lang.org/tests/ui.html).
HoldFast keeps the checked native parser boundary and the offline Playground.
The [conformance suite](../../tools/tests/test_holdfast_browser_conformance.py)
compares source hashes, values, complete pure translations and located
refusals through the public interfaces. It also checks shared scalar values
in wider preview syntax. The browser and the native mathematical elaborator
run the same controls for binding scope, vector indices, UTF-8 literals,
negation and incomplete source. Independent
[expected terms and values](../../tools/tests/test_holdfast_expressions.py)
protect against a common error in both hosts.

### Rechecking after an edit

A [pure declaration](../../tools/toolchain/__init__.py) can use only earlier
declarations. The session walks the new module in source order. For each name,
it compares the [decoded syntax](../../tools/toolchain/ast.py) with the last
successful revision. The [formatter](authoring-tools.md#qualification) shares
this comparison. Moving a declaration or changing whitespace can preserve its
meaning. The resolver maps the old sites to the new ones before publishing
symbols, uses and completion choices. It reads documentation from the new bytes.

The checker records which earlier bindings and function bodies it reads.
An ordinary call reads a signature, including parameter names, types and
static requirements. Static evaluation and specialization also read the
bodies they enter and the bindings used inside those bodies. This includes
evaluation to establish an [arithmetic premise](pure-prototype.md#extended-pure-expressions).

For example, suppose `Call` calls `Add`, a constant `Result` evaluates
`Call(1)`, and `Divide` uses `Result` as its divisor. Editing only the body of
`Add` rechecks `Add` and `Result`. The signature still satisfies `Call`.
If the checked value and facts of `Result` are unchanged, the session can
reuse `Divide`. If the divisor becomes zero, the checker reports the error at
the current site. Deleting a dependency or moving it below a use forces the
resolver to check the use again.

The session keeps one revision for translation and evaluation and one for
resolver inspection. It retains the emitted definition, binding, reads and
resource use of each declaration. Reuse charges static work and output bytes.
If a budget could change a guard decision, a generated binder would have
a different name, or a resolver limit could be exceeded, the checker runs
again. Resolver reuse also requires matching symbol IDs. Completion considers
all visible constants, including those the expression never names. Changing
the module name, relevant limits or completion profile starts a fresh check.
Full syntax and scope exports, compiler traces and decision remarks run fresh.

Every emission hashes the current source. Failed checks leave the last
successful revision intact. Worker exit releases both revisions. The
[edit tests](../../tools/tests/test_holdfast_incremental.py) compare results
and refusals with fresh checks. The
[worker tests](../../tools/tests/test_holdfast_compiler_worker.py) count
the declarations checked through the framed interface.

For mathematical modules, the [diagnostic session](../../tools/toolchain/diagnostic_session.py)
and [client upgrade check](elaboration-prototype.md#client-upgrade-replay)
reparse or validate the supplied syntax and recheck every provider and import.
The last client in dependency order can reuse its local declarations if its
source, syntax, checking profile and [import reads](../../tools/toolchain/import_reads.py)
still match. No other module consumes that client's elaborator state.

The recorder distinguishes a missing name, a presence test, a binding and a
body read. For example, `P.Value` may select a field of a local parameter
named `P`. A newly private `P.Value` in an imported namespace can change the
diagnostic even when the old check resolved no imported declaration there.
A proof that unfolds an imported definition also depends on any transitive
bodies it reads. The checker compares the rest of the import environment
as a whole, including declaration kinds, binders, contracts, effects,
instances, term sharing, remaining work and generated name counters.

Enumeration of a watched table, unsupported state, more than 8,192 reads or
more than 65,536 snapshot nodes disables reuse. Imports must precede local
declarations. Graded replay receipts, search preludes and package-wide output
limits require a fresh check. The compiler combines current provider output
with the client's local Gallina and reapplies the per-module output limit.
Only successful current generations publish a revision. An edit still
withdraws old verdicts and any requested kernel audit runs on the current
unit. The
[edit controls](../../tools/tests/test_holdfast_import_reads.py) compare
warm and cold results, refusals and certificates.

[Locked package navigation](lsp-prototype.md#locked-mathematical-package-navigation)
shares a separate immutable snapshot across editor queries. Its reuse requires
revalidating the [complete dependency closure](elaboration-prototype.md#locked-mathematical-packages)
and overlays. Proof sessions enforce their own
[invalidation rules](../language/core-design.md#typed-holes-and-invalidation).
The [package preview](#selecting-affected-checks-proofs-and-tests) reports
which proofs and tests an edit selects. The [locked lookup rehearsal](../assurance/workflow-contract.md#locked-lookup-feedback-rehearsal)
measures how long the author waits for a useful answer, including lock renewal.

These boundaries draw on [Roslyn's immutable compilations](https://learn.microsoft.com/en-us/dotnet/csharp/roslyn-sdk/compiler-api-model),
[rustc's comparison of query results](https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation-in-detail.html)
and [Zig's distinction between types and compile-time values](https://mlugg.co.uk/posts/incremental-compilation-internals/).
Source order lets HoldFast validate the pure dependencies in a single forward pass.

### Locked edit alternatives

One [argument or proof completion](lsp-prototype.md#navigating-the-locked-sources)
can check several edits to one module. The worker uses the same locked
inputs for every alternative and revalidates the closure before returning
the ordered edits. A single candidate takes the ordinary package path.

For multiple alternatives the [elaborator](../../tools/toolchain/elaborate.py#ProviderReplay)
can save the checked modules that precede the edited one in dependency order.
Each candidate validates its syntax and import graph. Reuse requires the
same ordered prefix, exact source and syntax, package scopes and output
limit. A prefix with graded replay receipts, over 65,536 source bytes
or over 4 MiB of generated Gallina runs fresh. If the checker cannot
copy the state it falls back to fresh checking.

Each branch owns its mutable checker state and navigation tables. It
inherits the prefix's output charge and instance checks, elaborates the
edited module and all later modules and checks package policies again.
The [argument](../../tools/tests/test_holdfast_lsp_workspace.py#_argument_replay)
and [proof](../../tools/tests/test_holdfast_lsp_package_proof.py#_proof_replay)
controls compare the ordered edits against fresh builds. Provider state
expires with the request. Only an independent replay can establish a
[proof verdict](lsp-prototype.md#completing-a-proof-name).

### Coordinates and identity

The [source index](../../tools/toolchain/source.py) maps exact UTF-8 byte
boundaries to one-based Unicode code-point sites and zero-based UTF-16
positions. It rejects split characters and split CRLF pairs. The
[LSP adapter](lsp-prototype.md#interface-and-bounds) opts into clamping
past line ends. The [synchronous lowering](../../tools/toolchain/sync_lowering.py)
and [DWARF sidecar](../../tools/toolchain/sync_dwarf.py) producers share one
index for the same bytes. The offline reader checks spans independently.

A byte range identifies text within a source. The editor binds it to a URI,
version and generation. A [debug adapter](#adapter-lifecycle) also needs a
matching executable, a live stop and the client's declared coordinate bases.
The packet simulator uses its verified assembly map. A source edit does not
move a breakpoint to a new executable or extend a stopped frame's lifetime.

## Language Server Protocol

| Surface | Required behavior for the declared supported language subset |
| --- | --- |
| Lifecycle and documents | Initialize/capabilities, initialized, shutdown/exit, open/change/save/close, workspace changes and dependency-file invalidation |
| Diagnostics | Located lexical, syntax, name, type, resource and proof-obligation failures with clause-role attribution (`precondition`, `postcondition`, `loop-invariant-entry`, `loop-invariant-maintenance`, `decreases-termination`, `representability`); separate `Refuted` outcomes (with optional untrusted counterexample witness) from `Unproved` outcomes (with normalized residual goal state and active hypotheses), unsupported features, unfinished work, timeout and stale results ([Diagnostic channels](../language/core-design.md#refinement-effects-and-staging)) |
| Navigation and discovery | Hover, completion, signature help, definition/type-definition, references, document/workspace symbols and semantic tokens, using compiler-resolved identities |
| Refactoring | Prepare/perform rename and code actions as source edits tied to the current document versions; reject ambiguous, capturing or stale edits |
| Proof interaction | Inspect typed holes, local hypotheses, loans/captures, expected exits, theorem subjects and assumptions; show erased/proof information separately from runtime values |

Advertise each provider after its success and refusal cases pass. Pure
navigation requires a checked buffer. At a single unfinished expression, the
server can check temporary replacements and suggest visible values of the
required type. The original buffer keeps its diagnostic.
[Pure navigation](lsp-prototype.md#pure-navigation-increment) ·
[Recovery completion](lsp-prototype.md#single-expression-recovery-completion)

When a direct `by` proof fails to establish the goal, the checker shows the
expected proposition and the proposition supplied after argument substitution.
If implicit proof search stopped at a premise, the diagnostic shows that premise
in place of the supplied proposition. Search limits retain their own diagnostic.
The comparison is omitted if rendering both terms exceeds the diagnostic budget.
See [proof probes](agent-proof-playbook.md#trying-a-proof-expression).

Show resolved receiver modes/views, explicit argument modes and inferred types on
request. Resource conflicts show both accesses and the exit obligation. Snapshot
suggestions are version-bound edits that preserve order, effects and lifetimes,
with argument movement explicit. Exhaustive `Option`/`Result` templates use
resolved constructors and resource-bearing outcomes. Propagation preserves cleanup
and restoration. Preserve proof status and authority. Advertise semantic features
only with a supporting producer.
[Authoring surface](../language/surface-grammar.md#ergonomic-authoring-and-bounded-collection-iteration) ·
[Lint and assist scope](authoring-tools.md#lint-policy)

Semantic tokens use compiler-resolved facts and a declared legend. Test legend
interpretation, Unicode and edit invalidation. Advertise each full, range or
delta provider after qualification. Qualified producers can add standard folding,
selection ranges, inlay hints and call/type hierarchies.

Versioned overlays take precedence over disk. Bind results to the document
version and source/dependency/tool/configuration generation. Invalidate the
affected closure conservatively until precise dependency analysis qualifies.
Clear or mark diagnostics on close or dependency removal. Discard superseded replies.

Convert [parser spans and diagnostic locations](parser.md#bounded-increment)
to zero-based LSP positions in the advertised encoding. The
[current server](lsp-prototype.md#interface-and-bounds) selects UTF-16
even when a client lists UTF-8. Test non-ASCII comments and strings,
supplementary characters, LF, CRLF, bare CR, edits before diagnostics
and invalid ranges inside encoded characters.

Keep diagnostics and hover available to standard clients. A richer proof view
can use a versioned, capability-advertised extension with a schema, source and
dependency identities, statuses and cancellation. Recovery, holes and cached
goals are presentation only. Report a completed batch verdict with its exact
artifact and environment evidence. [Batch acceptance](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-05-018a)

## Compiler inspection API

HoldFast has no language-independent typed-AST interchange contract. ESTree
describes JavaScript syntax and Clang exposes compiler-specific views with
different stability boundaries. HoldFast compiler services own versioned schemas
for their stable public views.
[ESTree](https://github.com/estree/estree) · [Clang tooling](https://clang.llvm.org/docs/Tooling.html) ·
[Metaprogramming contract](../extensions/metaprogramming.md#compiler-services-and-runtime-information)

| View | Information to expose for the declared supported subset |
| --- | --- |
| Concrete syntax | Tokens, comments/trivia, half-open source spans, syntax structure and explicit missing/error nodes; enough information for source-preserving tools |
| Resolved and typed syntax | Declaration and reference identities, binding/scope links, inferred types, implicit arguments and selected instances |
| Elaboration | Desugared and generated definitions, concrete specializations and origin links to source requests, generators and instantiations |
| Analysis and proof state | Effects, ownership/loan facts, resource grades, obligations, assumptions, erasure decisions and [verification at a source site](#verification-at-a-source-site) |
| Lowering | The compiler's own intermediate representations, control/data-flow edges, concrete layouts and source-to-final-instruction mappings when the corresponding backend exists |

Use the same producers for bounded type-at-location, explain-obligation and
inspect-expansion queries and bulk exports. Before advertising a view, publish
its machine-checkable schema, version policy and independent client fixtures.
A JSON CLI or local API can transport these views. Expose LLVM/MLIR
representations only from producers that use them. Compatibility exports can
use the native pipeline.

Bind responses and exports to schema/compiler versions, immutable sources and
dependencies, configuration, target/ABI and producer stage. Declare node and
symbol ID lifetimes, scope, coordinate units, cross-file references, unavailable
fields and partial, refused, timed-out and checked statuses. Keep verdicts scoped
to the checked stage. Claims about executable sites also bind image and layout.

Independently check source reconstruction, nested scopes and shadowing, inferred
and explicit arguments, generated origins and erasure. Change a dependency,
compiler option and target to test stale queries, edits and cross-snapshot handles.
Test malformed versions, unsupported views, incomplete input and truncation
status. Inspection is read-only. Checked generation retains its own obligations.

### Independent proof suggestions

The [standalone example](../../examples/proof-suggestions/README.md) uses
the public inspection schema and a [locked proof probe](agent-proof-playbook.md#trying-a-proof-expression).
To repeat the [trial](../../tools/tests/test_holdfast_proof_suggestions.py)
in WSL, run `python3 tools/run.py test --only holdfast_proof_suggestions --require-toolchain`.
The host replaces the first justification in [`SliceIndex`](../../examples/library-clients/slices/Slices.hf)
with a named hole in memory. It projects the public theorem and lemma
headers of direct module imports from the checked parse. The tool receives
the goal, context and these laws. It proposes `Ranges.OffsetBound` without
seeing the previous application or any provider body.

Bind the request and reply to the schema, producer, [base lock](elaboration-prototype.md#locked-mathematical-packages),
module, exact edit, hole occurrence, goal, local context and candidate.
Check the base closure before applying the edit in memory. Keep this
provisional state separate from [locked navigation](lsp-prototype.md#locked-mathematical-package-navigation).
The editor and agent must agree on the goal, whether the candidate fits
and the reason a wrong argument fails. Neither may update files or the lock
during a probe.

Repeat with the same tool across a compatible producer update using fresh
snapshots. Refuse an unsupported schema, a changed import under the old lock
and a reply to an earlier edit. A fabricated success, timeout or missing
tool must leave the obligation open. To accept a suggestion, apply the
edit explicitly, refresh the lock and [replay the proof](../assurance/workflow-contract.md#proof-search-and-replay-under-change)
with the tool absent. Require the original statement and assumption policy.

### Derived compiler facts

Use a complete, immutable compiler snapshot for declarative package analyses.
Keep each relation at the visibility of the source facts it reads. Imports
contribute their published facts. Use derived facts for read-only reports and
keep proof premises under the existing compiler and kernel checks.

Recursive rules must be monotone over a finite-height lattice with an explicit
bottom and deterministic join. Each rule binds values from finite input tables
or declared finite domains. Set union, Boolean disjunction and maximum over a
bounded domain qualify. A constant-valued cell has an explicit conflict value
or refuses incompatible contributions. Rules that test for absence need a
sealed input relation or a completed earlier stratum. Excess work, conflicting
facts and incomplete producers have distinct refusal or partial outcomes.

Explain derived rows with the originating rule, checked source facts and
premise rows. Share repeated derivations and give recursive premises their
finite supporting derivation. A revision comparison requires each side's
complete result and the same rule, schema and projection identities. Match rows
by declared semantic keys across revisions. Snapshot handles and source spans
remain local to each input. Ignore source movement when the derived values
agree. Report additions, removals and changed values with their respective
derivations.

#### Reachable imports from a locked definition

`holdfast-parser analyze-package-facts WORKSPACE LOCK MODULE ENTRY` derives
which public imported mathematical definitions a public entry definition
reaches through definitions in its own module, including private helpers.
The rule reads resolved references from a complete locked inspection. The
selected module must have complete reference coverage for scalar expression
definitions with qualified imports. The rule stops at the imported
declaration boundary and reports the imported definition's published identity.
Run the command with `--against WORKSPACE LOCK` to compare two locked revisions
of the same entry.

Add `--human` to see how each import is reached. For example, lock the
[booking client](../../examples/library-clients/bookings/Slots.hf)
and inspect its `Fits` definition.

```console
python tools/run.py holdfast-parser lock-package . bookings v1 --output bookings.lock
python tools/run.py holdfast-parser analyze-package-facts . bookings.lock Booking.Slots Fits --human
```

`Fits` calls [`Core.Ranges.Length`](../../stdlib/core/ranges/Ranges.hf)
directly and reaches `Core.Ranges.Contains` through the private helper
`OpenAt`. Each arrow shows the half-open UTF-8 byte span of the reference
in the selected module. The tree shares common prefixes and gives one
shortest path to each import. It omits branches that support no import.
With `--against`, each revision has its own lock digest and tree, followed
by the added and removed imports. These paths describe scalar references
only. For evidence about proofs and assumptions, use
[package assurance](elaboration-prototype.md#locked-mathematical-packages).

The `reachable-import` rule starts with the entry and grows a finite set by
union. Each scanned edge spends one unit of work, including edges that lead
back to an already reached definition. `--max-work` sets the limit per
revision, from 1 to 100,000. Only this positive recursive rule is registered.
An unsupported rule, exhausted budget, incomplete snapshot or stale locked
input makes the command exit with a diagnostic.

The default schema-1 JSON report binds each revision to its inspected source and lock.
Each derivation names a definition, its already reached premise and the
half-open UTF-8 reference span that connects them. The entry roots these
derivations and shared premises appear once. Revision comparison keys facts
by imported module and definition name. Changed spans and alternate paths to
the same import leave the compared set unchanged. The command rechecks both
locks and their inputs before publication.

### Pure development snapshot increment

`python tools/run.py holdfast inspect SOURCE` gives the pure worker five seconds
to export snapshot schema 7. The snapshot binds exact UTF-8 source, URI,
`pure-default-v1` configuration, `gallina-pure-v1` target and producer
identity, including Python, compiler, parser and locked inputs.
[Schema](../../tools/toolchain/inspection.schema.json) · [Exporter](../../tools/toolchain/inspection.py) · [Resolution worker](lsp-prototype.md#pure-navigation-increment)

A complete snapshot publishes these views. Spans use half-open UTF-8 byte
offsets. Handles identify nodes, symbols and scopes within one snapshot.

| View | Contents |
| --- | --- |
| `concrete` | Ordered tokens, whitespace and comments whose exact spellings concatenate to the source, including all original line endings |
| `syntax` | The bounded checked AST in preorder, with node roles, list indices, parent and child links, and scalar values where applicable. `Nat.SaturatingSub` has distinct qualifier and builtin leaves. |
| `symbols` and `occurrences` | Declaration kinds, spans, documentation, structured scalar or callable types, authored origins and resolved uses. Equal spellings can identify different bindings. |
| `expressions` | Each literal, name, call, operation and group in syntax order, paired with its scalar type. A call has the result type, and its callee has the callable type. |
| `scopes` | Lexical module, function and block scopes, including expression bodies, with parent, child and declaration links. A named argument has the caller's use scope and links to the callee's parameter. |

`available_from` gives visibility by byte offset. Parameters enter at the body
start, locals after initializers and callables after their declarations. The
producer checks source coverage, span order, spelling, type and identity shape,
and view completeness.

Use `holdfast inspect SOURCE --query REQUEST.json` to query a snapshot. Each
request includes `schema` 7, the `snapshot` digest and the `operation`. The
optional `limit` ranges from 1 to 256.

| Operations | Selector and result |
| --- | --- |
| `symbols`, `tokens`, `syntax`, `expressions`, `scopes` | List the chosen view in source order. |
| `symbol-at`, `type-at` | Use `offset` to select the resolved identifier under the cursor. Positions outside occurrences return an empty result. |
| `token-at` | Use `offset` to select the containing concrete piece, including trivia. |
| `syntax-at`, `expression-at`, `scope-at` | Use `offset` to select the innermost containing node, typed expression or scope. |
| `references` | Use a `symbol` handle to list occurrences, including the declaration. |
| `syntax-children`, `expression-type` | Use a `node` handle to list its children or retrieve its expression type. |
| `scope-symbols` | Use a `scope` handle to list its direct declarations. |

Queries reject offsets inside UTF-8 characters or CRLF, cross-snapshot handles
and stale bindings. EOF selects nothing. Capped results give `partial`,
`complete: false` and `result-limit`. Only `checked` exits zero.

Bulk caps are 65,536 source bytes, 1,024 declarations, 4,096 occurrences,
16,384 concrete pieces, 8,192 each for syntax nodes and expressions, 2,048
scopes and 1,048,576 output bytes. Unavailable, timed-out, unsupported and
refused snapshots give status and reason without complete facts.

`holdfast inspect SOURCE --snapshot EXPORT.json [--query REQUEST.json]` serves
queries offline after rechecking bindings, exact source reconstruction, spans,
handles, tree links and each view's structural inventory.
[Offline reader](../../tools/toolchain/inspection_reader.py) · [Reader controls](../../tools/tests/test_holdfast_inspection_reader.py)

### Mathematical generated origins

Export with `python tools/run.py holdfast-parser inspect-math SOURCE --output EXPORT.json`.
Use `--workspace` and `--lock` for a locked package and `--module` to select
by name. Query with the selected module's authored file as `SOURCE`.

For a generated location, run
`python tools/run.py holdfast-parser inspect-math SOURCE --snapshot EXPORT.json --gallina MODULE.v --query REQUEST.json`.
The request uses `schema` 1, the `snapshot_sha256` as `snapshot`,
`operation` equal to `generated-origin` and the zero-based UTF-8 byte position
as `generated_offset`. Use `module.v` from [source-map export](#generated-source-maps)
for standalone source or extract the selected module text from the
[locked build bundle](elaboration-prototype.md#locked-mathematical-packages).

The offline reader checks the exact Gallina digest and each origin's snippet,
ordered lines and source spans. A checked response returns the digest and one
origin or empty `items`. Arithmetic proofs map to operation and enclosing
declaration spans. Preludes, unmapped helpers, line ends and EOF return empty.
Changed Gallina, incomplete elaboration and invalid coordinates refuse. Lookup
uses published origins without a parser, compiler or kernel.
[Schema](../../tools/toolchain/math_inspection.schema.json) ·
[Controls](../../tools/tests/test_holdfast_math_inspection.py)

The offline reader checks that concrete pieces reconstruct the exact source
bytes and that each piece's kind agrees with its spelling. It checks module
membership for declarations, references and specializations. It requires
exactly one reference at each declaration's published name span and rejects
duplicate references. It checks the selected module's ranges against the
supplied UTF-8 bytes. When a locked workspace is available, it also checks the
ranges in each dependency against that module's locked bytes, including UTF-8
character and CRLF boundaries.

Use `inspect-expansion` to look up generated chunks by authored declaration
handle, source byte offset or both. Each snapshot publishes expansions for its
selected module. A handle from an imported module has an empty expansion in
that snapshot, even if its byte spans overlap the selected module's spans.
With both selectors, each result must match the handle and the position.
The reader checks that every origin's source span falls inside its declaration
span and that the recorded handle agrees with the enclosing declaration in
the selected module. These checks also apply when verifying a bulk export.

Use `specialization-at` with an authored UTF-8 byte `offset` to inspect the
innermost recorded generic call in the selected module. The result contains
the half-open call span, resolved declaration handle and concrete type
arguments. The mathematical producer records calls whose type arguments
resolve to `Nat` or `bool`, including inferred arguments, explicit arguments
and inferred calls to qualified imports. Positions outside recorded calls
return empty. The offline reader uses the same records as the bulk export.

For a locked snapshot, add `--workspace WORKSPACE --lock LOCK` to the offline
command to recheck package inputs and compare the resulting dependency digests
with the publication. The workspace must contain `SOURCE` at its declared
module path, and that module must be the snapshot's selected module. A changed
dependency refuses under the old lock. A revised lock requires a fresh snapshot
and fresh query handles. With just `--snapshot`, the reader checks the retained
publication against the supplied source and optional Gallina bytes. Refused
offline queries exit nonzero.

### Mathematical solver assumptions

Query `assumptions` to list the solver axioms in the selected module. With
`--gallina`, the reader reconstructs the ordered [solver ledger](../../tools/toolchain/solver_ledger.py)
from the supplied output. It checks the published entries, generated
declarations, source coordinates and obligation verdicts even when reading
the bulk export. A grouped theorem is solver-trusted if any of its clauses
uses a solver axiom. Changed, missing or duplicated entries refuse.

To restrict the list, supply the exact [Gallina output](#mathematical-generated-origins)
and add a `declaration` handle from `symbols`, an `obligation` handle from
`explain-obligation`, or both. Each returned axiom's authored site must fall
in every selected half-open byte span. Foreign snapshot handles and imported
declarations refuse. The response includes `gallina_sha256` when the reader
has checked the ledger. An unfiltered query without Gallina returns only the
snapshot's published list.

This lookup associates assumptions with their authored sites. An empty list
leaves transitive dependencies and kernel validation to the proof audit.
[Offline controls](../../tools/tests/test_holdfast_math_inspection.py)

### Retained lowering snapshots

Run `python tools/run.py holdfast-parser lower-sync SOURCE --output MODULE.c`
to retain the C and `python tools/run.py holdfast-parser inspect-lowering SOURCE --output EXPORT.json`
to retain its inspection snapshot. To verify a snapshot or query it without
invoking the HoldFast parser, elaborator or lowerer, use
`python tools/run.py holdfast-parser inspect-lowering SOURCE --snapshot EXPORT.json --c-source MODULE.c`.
Add `--query-json REQUEST.json` to query a view. A request accepts `schema` 1 or 2
and can include `binding.snapshot_sha256` as `snapshot` to require that exact
publication. Re-export schema-1 snapshots to bind the complete projection and
receipt payload in schema 2.

To [compare two retained lowerings](semantic-inspection.md#compare-retained-lowerings),
run `holdfast-parser diff-lowering --base OLD.hf OLD.json OLD.c --head NEW.hf NEW.json NEW.c`.
Each side must pass the same offline checks below. The comparison uses the
verified C syntax trees and full receipts, including erased sites and pending
external producers. Query result limits do not truncate the inputs.

| Operation | Selector and result |
| --- | --- |
| `c-line-origin` | Select a one-based `c_line` and return the authored span, generated line and associated operation receipts. |
| `source-to-c` | Filter by one-based `line`, `declaration`, zero-based UTF-8 `source_offset`, or their intersection to find C ranges and erased source sites. |
| `erased-proofs` | List erased sites, optionally filtering by `declaration` and `kind`. |
| `operation-receipts` | List operation receipts, optionally filtering by `declaration`, `c_symbol` or `rocq_theorem`. |
| `resolved-calls` | List resolved statement calls to functions in the module, optionally filtering by `caller` and `callee`. |
| `two-phase-calls` | List recorded receiver calls, optionally filtering by `caller` and `callee`. |
| `c-signatures` | List authored runtime function signatures with the emitted C declaration and definition header, optionally filtering by `declaration`. |
| `c-function-at` | Select a one-based `c_line` to find the authored runtime declaration whose prototype or definition contains that line. |
| `lowering-receipt` | Summarize the lowering stage, input digests, view counts and pending external producers. |

Authored spans use half-open UTF-8 byte offsets. Authored positions use
one-based lines and Unicode code-point columns. C ranges use inclusive one-based
lines, with zero marking erased sites. The default query cap is 256 results.
Use `limit` from 1 to 256 to reduce it. Truncation reports `partial` and
`complete: false`. The reader checks the schema, snapshot digest, exact source
and C bytes, source-map digest and receipt projections. It checks that authored
positions agree with span starts and that coordinates stay within the inputs.
Each operation receipt's authored span must lie inside a mapped statement
with the same declaration and emitted C line range. Each mapped runtime
statement must lie within its owning emitted C function body. These checks
apply to snapshot verification and every query, including maps for emitted
implementation and disposal methods. Function prototypes, definition headers
and closing braces must occur in C code outside comments and literals. The
reader accounts for backslash-newline splices when locating them. It parses
the emitted bytes before export and on replay with
[Tree-sitter C](https://github.com/tree-sitter/tree-sitter-c)
and rejects syntax errors. Recorded calls require separate direct call
expressions in their mapped ranges. A prototype or a field with the same
name cannot supply a call. The [reader](../../tools/toolchain/lowering_inspection.py)
checks the function boundaries against the syntax tree before returning a view.
Snapshot and C inputs each have a 4 MiB cap. A refusal with `--snapshot`
or `--output` exits nonzero and leaves any existing snapshot intact. A live
query without either option reports a refusal in the JSON `status` field.
The exported facts describe the C11/Clight lowering stage and carry the pending
external producer identities for deployed evidence.
[Schema](../../tools/toolchain/lowering_inspection.schema.json) ·
[Controls](../../tools/tests/test_holdfast_sync_dwarf_inspect.py)

With `source_offset`, `source-to-c` returns the sites whose authored spans
contain that byte position. This distinguishes statements and proofs on the
same line. The end of each span is excluded. Unmapped positions and end of
file give an empty result. Offsets inside a UTF-8 character or CRLF pair,
and offsets outside the source, refuse.

The reader checks that each inline `assert` or `proof` receipt has exactly one
erased source-map site with the same declaration and authored span, and that the
span starts at the recorded keyword. Missing and duplicate sites refuse.
Standalone `theorem`, `lemma` and `definition` receipt entries have no C map
sites. The reader checks that each entry has a non-empty unique authored span
starting with optional visibility (`public`, `internal` or `private`), trivia
and the matching keyword, with the recorded declaration name matching the
`theorem` or `lemma` name or appearing as a whole identifier before the
`definition` body delimiter (`=>`, `{` or `;`). It refuses erased declarations
that also appear in `executable_signatures`, in non-erased source-map entries
or in emitted C function headers outside comments and literals.

Call queries include the authored expression and the generated C line range.
Resolved statement calls include the callee's authored declaration span.
Two-phase calls include the receiver expression, mode and receiver field path.
Use the exact caller and callee symbols from the lowering receipt as filters.
The reader checks statement origins and callee declarations, matches receiver
calls to their source-map sites and requires a distinct emitted callee token
within the C range of each recorded call. Duplicate authored call sites or
resolved statement entries refuse. A name inside a comment, string literal or
character literal cannot support a call site.
The query inventory covers the call sites recorded by the synchronous lowerer.

The `c-signatures` query lists the receipt's authored runtime functions in
source order. Each item includes `source_span`, `source_signature`, the exact
`c_signature` shared by the prototype and definition, and the one-based
`c_prototype_line` and `c_definition_line`. The C signature shows hidden
backing and composite-result parameters when the lowerer emits them. The
reader requires a unique matching pair in the bound C and checks that the
declaration span encloses its authored runtime map sites. Generated helpers
and proof-only declarations are outside this view.

`c-function-at` returns the same declaration and signature fields plus
`c_definition_end_line`, the selected `c_line`, its exact `c_text` and `c_site`
(`prototype` or `definition`). The definition range includes the header and
closing brace and covers lines without a statement map, such as local storage
declarations. Lines outside the authored definitions and prototypes give an
empty result. The reader checks the lowerer's unindented closing brace and
requires each mapped runtime site for that declaration to lie inside its C body.

## Syntax grammars and highlighting

Distribute [Tree-sitter grammars and queries](https://tree-sitter.github.io/tree-sitter/3-syntax-highlighting.html)
for syntax-aware consumers and a
[TextMate grammar](https://code.visualstudio.com/api/language-extensions/syntax-highlight-guide)
for lexical highlighting clients. Generate these assets from the
[Menhir grammar](parser.md) where possible. Check others against the same
versioned corpus. LSP uses the compiler frontend for semantic tokens and
typed trees. [Editor recovery](highlighting.md#recovery-and-acceptance-boundaries)
cannot establish semantic acceptance.

Pin grammar/query and editor revisions. Test comments, strings, nested syntax,
generic/dependent constructs, malformed/incomplete edits and embedded-language
boundaries where supported. Exercise each distributed grammar in its intended
consumer and test [incremental Tree-sitter results](highlighting.md#executable-qualification)
against a fresh parse after the same edit. Record known recovery
differences without presenting recovered
syntax as accepted HoldFast. Source-preserving tools use the compiler's qualified
concrete-syntax view when exact language correspondence is required.

## Diagnostic and semantic-index exports

Export batch diagnostics and static-analysis findings as
[SARIF 2.1.0](https://docs.oasis-open.org/sarif/sarif/v2.1.0/os/sarif-v2.1.0-os.html),
with stable rule identifiers, severities, source regions, related locations,
applicable fixes and code flows where the producer supplies them. Preserve
unsupported, unfinished, timeout and refusal outcomes; an empty findings list
does not imply that analysis completed. Retain the input closure and producer
identity in the report or an explicitly bound companion manifest. Diagnostic
export consumes the same judgments as LSP rather than reimplementing analysis.
Validate the pinned schema and import into an independent consumer; independently
expect Unicode locations, cross-file findings and fix edits, and corrupt locations,
rule references and completion status to require visible rejection or degradation.

### Standalone clause diagnostics

Use `holdfast-parser diagnose-clauses SOURCE` for one mathematical file.
The JSON report binds the source digest, producer and search options. A
failed obligation carries the [clause role](#language-server-protocol),
half-open byte span, normalized goal and hypotheses. For a failed call,
the primary location is the callee requirement and the related location
is the call. The ordinary elaborator supplies the first failure. The
[lower bound controls](../../tools/toolchain/lower_bound.py) can supply
one checked counterexample per declaration for an overflowing addition,
a lost partition or a stalled loop.

The [model search](../../tools/toolchain/clause_models.py) tries up to
128 assignments to at most eight scalar variables by default. Set
`--max-models` from 0 to 1,024 to adjust that search. Use `--smt` to ask
the pinned Z3 for a candidate on supported linear scalar comparisons.
The checker substitutes the candidate into the typed terms and requires
every active premise and the negation of the goal before reporting
`Refuted`. A missing witness, an exhausted budget or a solver timeout
leaves the obligation `Unproved`. Check the reason and the residual goal.
Neither status nor an empty report establishes a proof.

For a replayed scalar comparison, `witness.observed` includes the expression,
operator and values of the left and right operands. For example, when
`requires x <= 4` permits `x = 4` and the function returns `x + 1`, the
diagnostic for `ensures result < 5` shows both `5 < 5 is false` and
`x <= 4 gives 4 <= 4 (true)`. The `hypotheses` array in this observation
shows distinct comparisons from the first eight premises. Every premise
must pass replay, including those omitted from the display. Displaying
operands uses the remaining checker budget and up to 16 KiB for term
rendering. If that runs out, the assignment still stands.

For fixed-width operations the witness includes the operand values and
representable range. Overflow reports the exact mathematical result.
Division or remainder by zero reports the divisor without computing a
quotient or remainder. The [local Playground](playground.md#browser-behavior)
uses the same replay on compile errors with no SMT query.

For a [fact invalidated by a write](../language/loan-analysis.md#when-a-write-invalidates-a-fact),
the optional `fact_loss` object gives half-open byte ranges in the checked
source. `established` locates the earlier fact, `invalidated` the operation
that changed its subject and `use` the rejected expression or statement.
`fact` and `change` describe the first two locations. Those locations
appear in order in SARIF and editor related locations. Missing or ambiguous
evidence leaves the original diagnostic without this object. The explanation
does not affect the verdict or supply a counterexample.
[Diagnostic controls](../../tools/tests/test_holdfast_fact_loss.py#_surfaces)

Use `--format sarif` for SARIF 2.1.0. Supply `--schema FILE --reader DIRECTORY`
to check the [pinned schema and independent reader](#qualified-pure-batch-sarif)
before publication. The result's `properties.holdfast` contains the same
diagnostic as JSON. Unproved or incomplete analysis sets
`executionSuccessful` to false. SARIF uses one-based UTF-16 coordinates.

Run `holdfast-lsp --clause-diagnostics` to receive these findings on the
current unsaved buffer. The optional `--smt` switch has the same meaning.
The server publishes zero-based UTF-16 ranges, related locations and the
snapshot-bound diagnostic in `data`. Repairing the failing clause or
closing the buffer clears obsolete findings.
[Publication controls](../../tools/tests/test_holdfast_clause_diagnostics.py)

### Qualified pure batch SARIF

`python tools/run.py holdfast sarif <source> ... --schema <schema.json> --output <report.sarif>`
exports the current pure `Nat`/`bool` diagnostic producer used by LSP. Its actual
consumer is the pinned offline `sarif-tools` importer, providing portable batch
review of multiple development files without a running language server. The
qualified scope is 1–16 independent UTF-8 source files, each at most 65,536 bytes;
the report is bounded to 1 MiB, 4,096 findings and 64 JSON nesting levels. Each
pure diagnostic worker has the existing five-second budget. Sources remain
unchanged, and output is atomically published after source, producer and schema
freshness checks. The report cannot alias a source or the external schema.

Stable rules are `HOLDFAST-SYNTAX`, `HOLDFAST-NAME`, `HOLDFAST-TYPE`, `HOLDFAST-ENCODING`,
`HOLDFAST-UNSUPPORTED`, `HOLDFAST-LIMIT`, `HOLDFAST-TIMEOUT` and `HOLDFAST-INTERNAL`.
An ordinary source rejection is a completed check with error findings; unsupported,
limited, timed-out and failed checks set standard `executionSuccessful: false`
and visible error notifications. Empty findings alone never supply completion.
`properties.holdfast` binds the exact source URI/byte hashes, configuration, target,
current compiler/runtime identity, supported scope, per-file outcomes and report
bytes. These are development analysis judgments, with `unqualified: true`;
neither a clean report nor its integrity binding supplies a source theorem.

`--format-fixes` additionally requests the existing canonical formatter in its
bounded worker. A `HOLDFAST-FORMAT` warning carries an explicit whole-file replacement
using SARIF byte regions; this is a preview, and the command applies no edit.
An unavailable requested formatter emits `HOLDFAST-FORMAT-UNAVAILABLE` and incomplete
status. The current producers supply no related locations, code flows or semantic
fixes, so those fields are absent. Findings in different batch files preserve
their own source associations; imports and wider semantic producers retain their
existing owners and unsupported verdicts.

Reports use the exact external OASIS SARIF 2.1.0 schema recorded with the
[reader pins and licence review](../../THIRD-PARTY.md#independent-sarif-importer).
Supply that file explicitly; these commands download nothing.
`holdfast sarif-validate <report.sarif> --sources <source> ... --schema <schema.json>`
rechecks the schema, report binding, current producer and exact ordered inputs,
including source bounds, rule references, UTF-16 source regions, fix ranges and
consistent completion status. Both commands exit nonzero for rejected or
incomplete analysis, preserving the report for inspection. A changed report,
source, producer, scope or schema is refused before handoff.

`holdfast sarif-qualify-reader --reader-directory <wheels> --schema <schema.json> --output <report.json>`
runs the exact-pinned importer from verified external wheels in an isolated
Python process, with a 15-second process budget and 64 KiB output bounds. Its
independently expected real fixtures cover Unicode/space file URIs, CRLF sources,
cross-file finding associations, source locations, canonical-format fix bytes and
unsupported analysis. The stock importer independently interprets rule/severity,
path and line records; the harness additionally checks the imported UTF-16 regions
and applies the standard byte replacement independently of the exporter.
Malformed and stale handoffs refuse through the HoldFast wrapper before import;
stock `sarif-tools` alone grants no freshness or completion guarantee. The
[behavioral controls](../../tools/tests/test_holdfast_sarif.py) additionally exercise
supplementary-character coordinates, every unavailable worker outcome, missing
findings, corrupt messages/rules/status/fixes, malformed JSON and publication
aliases. The pure lexer permits Unicode in line comments only; its adapter's
same-line supplementary-character control claims coordinate conversion alone.

Export offline definitions, references, implementations and symbol relationships
through [SCIP](https://github.com/scip-code/scip). Pin its Protobuf schema and
consumer. Bind the index bytes and source/configuration/dependency identities
through the companion manifest; document symbol-identity rules, index scope and
omissions. Import and query it
without a running language server; test shadowing, imports, generated definitions,
specializations and deleted/renamed dependencies against independently expected
navigation. The HoldFast wrapper refuses a stale index as current source evidence
and distinguishes an incomplete index from a verified absence of references
within the qualified scope; the stock reader supplies no such verdict. SCIP is a navigation
projection, not the typed AST or the complete analysis/proof-state interface.

### Locked mathematical package index

Run `python tools/run.py holdfast-parser scip WORKSPACE LOCK --output DIRECTORY`
with a fresh destination directory after
[locking a mathematical package](elaboration-prototype.md#locked-mathematical-packages).
The bundle contains `index.scip`, `manifest.json`, the exact authored module
files at their package paths, and one generated Gallina file per module under
`__generated__/`. For [mapped inputs](elaboration-prototype.md#mapped-package-inputs)
the same directory contains the generated HoldFast definitions. The package
lock relates their names to JSON byte ranges. A SCIP v0.10.0 reader can open the index offline. Positions
are half-open UTF-8 byte columns. Its project root identifies the bundle's
absolute location. Rebuild at the new location after moving a bundle.

The [elaborator recorder](../../tools/toolchain/package_navigation.py) retains
value-parameter bindings, callable definitions, looked-up value names and
interface methods at their resolved sites. A concrete method has an
implementation relationship to its checked interface method. A call
instantiated at concrete `Nat` or `bool` type arguments links to the generic
definition. The instantiated call has its own generated occurrence at the
authored call range. The [exporter](../../tools/toolchain/scip.py) locates
each compiler-named Gallina definition in the exact emitted module and links
its generated symbol to the authored declaration. Source globals carry the
package name and content-bound instance, module path, spelling and declaration
offset. A parameter's local symbol uses its declaration offset within its
document. Identical spellings can resolve to different declarations.

Before handing an index to an offline consumer, run
`python tools/run.py holdfast-parser scip-check WORKSPACE LOCK DIRECTORY`.
This rebuilds against the current compiler and locked closure and compares all
published bytes, including the schema-bound manifest and generated documents.
A changed dependency or lock needs a fresh export. Use `--require-complete`
before interpreting an empty authored-reference result. This mode qualifies
the same scalar expression-bodied definitions over `Nat` and `bool` as
[language server references](lsp-prototype.md#navigating-the-locked-sources),
including positional calls and members of explicitly aliased imports.
After `import Provider as P;`, the member `Echo` in `P.Echo(x)` links to
the definition in `Provider` even if the caller also defines `Echo`. The
alias `P` is outside the value-reference scope. Every value use must
resolve to a single declaration in the locked package closure.
Selective imports and wider syntax can still supply locations and relationships.
The manifest lists these modules as incomplete. Record fields, general type
references and generated helper internals are outside this coverage.
Qualification budgets allow 100,000 occurrences and 32 MiB of serialized
index in addition to the locked build's own limits.
Run `python tools/run.py holdfast-parser qualify-scip-reader READER` with the pinned
Linux ARM64 SCIP v0.10.0 executable to replay both package revisions in the
independent reader. [Behavioral controls](../../tools/tests/test_holdfast_scip.py)

## Build integration

Expose selected build targets, source roots, dependencies, options and build
operations through the [Build Server Protocol](https://build-server-protocol.github.io/docs/specification).
Consume the actual package/build graph and exact tool configuration; the language
server must not guess a second graph. Pin BSP and a consuming IDE/build client,
with declared capabilities, operation bounds, cancellation and completion states.
Qualify multiple targets/configurations, generated sources, failed/cancelled builds
and dependency changes; a stale or partial graph cannot publish a successful
current build. A build request invokes the existing batch producer and reports
its exact verdict and artifact identities, never interactive proof acceptance.

For actual C/C++ bridge invocations, export
[`compile_commands.json`](https://clang.llvm.org/docs/JSONCompilationDatabase.html)
with exact argument arrays, working directories and source/output associations.
An independent tooling consumer must recover the same includes, defines and target
flags, including paths with spaces. This export describes bridge compilations;
it neither replaces HoldFast's module graph nor assumes every build has a C stage.

### Locked mathematical package builds

`holdfast-parser bsp WORKSPACE LOCK [LOCK ...]` serves BSP 2.1.1 over length-framed
stdio on the native parser lane. Pass one to eight locks created by
[`lock-package`](elaboration-prototype.md#locked-mathematical-packages). Supply the
workspace's file URI in `build/initialize`, then send `build/initialized`.
`workspace/buildTargets` exposes every package in each checked configuration.
The target URI binds the exact lock bytes and package name. Dependencies point to
targets in that configuration. The `holdfast-locked-package` data includes the
edition, target, package instance, declared input hashes and locked producer.
Each lock's root exposes the batch compile operation. Supply a separate root
lock to compile a dependency by itself.

`buildTarget/compile` runs the existing `build-package` command for one root at a
time, with its locked options and a 180-second process budget. Success carries
the batch verdict, module digests and exact generated bundle URI and SHA-256 in
`holdfast-batch-build` data. `buildTarget/sources` reports the declared HoldFast files,
[mapped JSON inputs](elaboration-prototype.md#mapped-package-inputs)
and, following success, the corresponding generated Gallina files. Outputs live
in a private directory for the session. A changed dependency or lock requires
a new checked graph. A failed build returns its exit status and bounded diagnostic.
`$/cancelRequest` interrupts the active process group and suppresses publication.
The package build's verdict is mathematical elaboration. Kernel replay and the
packet compiler are separate operations.

Run `python tools/run.py holdfast-parser qualify-bsp-client` for the
[pinned bsp.nvim client](../../tools/toolchain/bsp_client.py). Its Neovim
project loader reads five targets from three configurations in a workspace
whose path contains a space. The qualifier compares the two generated modules
and their bundle against the direct batch build. The client cancels an active
build, receives the compiler's unknown-name diagnostic for a broken root,
and observes the stale graph after the imported provider changes. It checks
the server's clean shutdown after these requests. [BSP 2.1.1 specification release](https://github.com/build-server-protocol/build-server-protocol/releases/tag/v2.1.1)

For the [packet walkthrough](packet-walkthrough.md), pass
`--compile-commands NEW_DIRECTORY` to `holdfast-parser packet-example`. The new
directory retains the generated C, compiled executable and compilation database.
The database records the same working directory and argument vector passed to
the successful C compiler process, including the translation unit and output.
`holdfast-parser qualify-compile-commands /usr/lib/llvm-21/bin/clang-scan-deps`
checks this build and a cross-compiled RISC-V object with an explicit target,
include path and definition. The [Clang reader](../../THIRD-PARTY.md#independent-compilation-database-reader)
recovers the expected translation units, included files, options, working
directories and outputs with spaces in their paths.

## Compiler decisions and performance traces

Expose optimization decisions using an
[LLVM remarks](https://llvm.org/docs/Remarks.html) compatibility exporter for the
declared supported subset, initially YAML where a selected reader supports it.
Report pass/site identities, performed or missed transformations, analysis reasons
and source/IR origins. Keep HoldFast-specific legality, proof, resource and cost causes
in a documented extension or bound compiler-service record rather than inventing
standard fields. This serialization adds no LLVM dependency to the native path.
Qualify an independent reader and independently chosen applied/missed/refused
cases, including generated and optimized-away sites. A remark reports a decision;
it supplies no transformation-preservation proof or target speedup measurement.

The pure compiler exports the decisions of its required-static specialization
pass with `python tools/run.py holdfast remarks SOURCE --output REMARKS.yaml`.
The LLVM YAML pass name is `holdfast-static-specialization`. Each record names the
containing generated Gallina function or constant and points to the authored
call in one-based lines and Unicode code-point columns. `File` is the
UTF-8 percent-encoded source basename. The `Callee` argument
locates the original declaration. Each `GeneratedFrom` argument identifies an
enclosing call whose specialization produced this site, outermost first.

| LLVM tag and decision | Meaning |
| --- | --- |
| `!Passed Specialized` | All required-static arguments were closed. The compiler substituted them and replaced the call with its specialized body. |
| `!Missed SymbolicStaticArgument` | The generic definition retains the call. The `String` argument identifies the static inputs that a later instantiation may supply. |
| `!Failure SpecializationRefused` | Static checking or specialization failed at this call. The `String` argument carries the compiler diagnostic and its location. |

An explicit UTF-8 percent-encoding prefix protects diagnostic strings that
LLVM's YAML reader cannot represent verbatim.

The leading YAML comment binds the source basename and exact bytes, compiler
and runtime identity, target, decision count, and either the emitted Gallina
digest or the compiler refusal. The command returns failure for refused
source and publishes the decisions reached before it stopped. A syntax error
can therefore yield an empty stream with a refusal in its header. Recording
allows 256 decisions and one MiB per file. Exhaustion preserves the previous
file. Run `python tools/run.py holdfast remarks-validate SOURCE REMARKS.yaml` to
recompile and compare every byte, including the decision order and bindings.

Run `python tools/run.py holdfast-parser qualify-remarks /usr/lib/llvm-21/bin/llvm-remarkutil`
with the [pinned Ubuntu ARM64 reader](../../THIRD-PARTY.md#llvm-optimization-remark-reader).
LLVM converts the exported YAML to its native bitstream, decodes it, and counts
the decisions per function. The [qualification](../../tools/toolchain/remarks_reader.py)
compares every decoded field, including callee and instantiation origins, with
independently selected records and checks the calls present in the generated
Gallina. A runtime value supplied to a static parameter produces a located
failure with the original argument diagnostic. Controls cover malformed YAML,
changed source and a valid LLVM record naming the wrong generating call.

Export compiler phase and nested-work timings as Chrome Trace Event JSON or a
native Perfetto trace, according to the selected consumer's
[supported formats](https://perfetto.dev/docs/getting-started/other-formats).
Identify parsing, resolution, elaboration, generation, proof work and lowering,
with explicit clock/time units, worker identities, counters and input/tool
identities. Bound recording overhead and size; mark dropped events, incomplete
spans and cancellation. An independent viewer must recover expected ordering,
nesting and durations from a deterministic fixture. The recorder and HoldFast
validation wrapper bind those events and completeness metadata in the export
manifest; malformed timestamps and overflow/truncation cannot produce a complete
measurement claim. Compiler traces
measure the compiler run, separately from emitted-program WCET and constant-time
evidence. Runtime profiling or coverage formats need their own named consumers
and commissioning; these compiler exports do not implement them.

### Verification at a source site

The [verification view](../../tools/toolchain/verification_site.py) answers two
questions about [`SlotIndex`](../../examples/copy_service.hf). Can the fallback
run? Does the emitted code still check the index? Run
`python tools/run.py holdfast-parser inspect-verification examples/copy_service.hf`
for the JSON record. In an editor, start `holdfast-lsp --verification-hover`
and hover over `index & 63u32` or `raw < CAPACITY`. The editor displays the
same summary and evidence digest for the current buffer. This read-only mode
suppresses pure-subset diagnostics. The separate `holdfast remarks` command
reports static specialization.

The [inspection record](#compiler-inspection-api) binds the source snapshot,
declaration, UTF-8 byte spans, resolved types, producer and checker. Each
endpoint has its own verdict.

| Evidence | What the author sees |
| --- | --- |
| Source | The obligation, path facts and assumptions, [claim status](../extensions/assurance-profiles.md#evidence-beside-the-declaration) and whether redundancy is proved, refuted or unresolved. |
| Replay | The discharge method and a link to the exact proof or certificate, checker, input closure and [replay result](../assurance/workflow-contract.md#proof-search-and-replay-under-change). Distinguish skipped replay, timeout and checked refutation. |
| Compiler | For each mapped operation, the pass, stage, decision and reason. A redundant check can survive lowering. Link the [remark](#compiler-decisions-and-performance-traces) and [operation receipt](#retained-lowering-snapshots) when available. |
| Target | Report retention or elimination only with [checked correspondence](../extensions/unified-source-contract.md#optimization-stages-and-evidence) through the [exact image](../assurance/compiler-route-contract.md#equivalent-artifact-endpoint), including every specialized copy. Otherwise show the missing evidence. |

The reader checks the function signature, contract, immutable binding,
word operations and both returns. It resolves the earlier `CAPACITY` constant
to `64u32` and builds the [SMT trial's](../assurance/workflow-contract.md#smt-solver-trial)
[`copy_service.slot_index_mask_bound`](../../tools/toolchain/smt_trial.py)
from the two literals. Rocq and `rocqchk` replay the bit-vector certificate
without search. The JSON includes the certificate and checker identities.
With `--no-rocq` or a timeout the bound stays unresolved.

| Mask | Raw value at index 64 | Guard at index 64 | Return | Fallback over all inputs |
| --- | ---: | --- | ---: | --- |
| `63u32` | 0 | True | 0 | Unreachable |
| `127u32` | 64 | False | 0 | Reachable |

Both versions meet the postcondition at index 64. The [native controls](../../tools/tests/test_holdfast_verification_site.py)
observe the raw value and branch in instrumented C11 at `-O0` and `-O2`.
The reader reports the guard in emitted C only when the mask receipt,
statement mappings and emitted body agree. Missing mappings leave the C
decision unknown. Exact-image retention and elimination remain unknown.

To inspect the [Stage 0 rewrite](../extensions/proof-automation-kernel-diversity.md#opt-in-rewrite-lemmas),
save the JSON output and replay the certificate against the same source.

```console
python tools/run.py holdfast-parser inspect-verification examples/copy_service.hf --stage0-rule StageSpecialize.mask_lt > slot.json
python tools/run.py holdfast-parser inspect-verification examples/copy_service.hf --stage0-rule StageSpecialize.mask_lt --check-stage0 slot.json
```

With mask 63, Stage 0 removes the guard and inlines all five calls.
Change the mask to 127 and repeat the first command with a new output
file. Stage 0 keeps the guard and all five calls. Removing the guard
would return 64 at index 64. In both cases `stage0.certificate` gives
the local premise, decision, source spans, argument and result registers,
and the digest of each proof input. The [replay](../../tools/toolchain/native_stage0_rewrite.py#replay)
rebuilds the certificate from the current elaboration, compares it with
the saved certificate and checks the regenerated proofs with Rocq and
`rocqchk`. A different theorem, bound, source or caller list fails the
comparison. This option requires proof replay and is separate from the
default hover.

Run `python tools/run.py holdfast-lsp --qualify-verification-hover` to
repeat the unsaved mask edit in [Neovim and Emacs Eglot](../../tools/toolchain/lsp_verification_clients.py).
The new hover replaces the proof with the counterexample. The server discards
a late reply after a source or producer change.

### Runtime costs at a source site

Run the [packet cost inspector](../../tools/toolchain/packet_costs.py) to
compare a source operation with the generated C and local observations.
Omit both selectors for all 21 operations and four inputs.

```console
python tools/run.py holdfast-parser packet-costs --path success --operation payload-copy
```

Use `--path short-header --operation disjoint` to see a retained overlap
check skipped by short circuiting. Use `--path bad-checksum --operation clear`
to see the eight zero writes. Other operation names appear under
`paths.<path>.operations`. Each entry gives a declaration, half-open UTF-8
byte span, source text, generated C expression and one-based line number.
The [packet projection](../../tools/toolchain/packet_source_core.py) checks
the validator and helper bodies, guards and ordered copies. `--source PATH`
accepts another source file within this same projection and reviewed C closure.
[Runtime cost record](../language/systems-profile.md#runtime-costs-and-reproducibility)

The source model evaluates the guards and predicts the ordered backing
accesses for the [four walkthrough inputs](packet-walkthrough.md).
Independent probes in the generated C record short-circuit decisions and
span operations. The [walkthrough driver](../../tools/toolchain/packet_example.c)
runs each case at `-O0` and `-O2`. The inspector compares the entire event
sequence and driver output, including the untouched ninth destination byte.

| Path | Bounds checks | Overlap checks | Bytes cleared | Header bytes written | Payload bytes copied | Backing bytes read / written | Peak named C objects (bytes) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `short-header` | 2 | 0 | 0 | 0 | 0 | 0 / 0 | 241 |
| `bad-checksum` | 9 | 1 | 8 | 0 | 0 | 6 / 8 | 251 |
| `success` | 9 | 1 | 8 | 4 | 2 | 8 / 14 | 329 |
| `successive` | 9 | 1 | 8 | 4 | 0 | 4 / 12 | 329 |

On `successive`, the first payload is empty. Only its header is read.
The copy helper still creates the two slice descriptors and loop index.

Bounds counts include the four `i < payloadLen` evaluations in the checksum
helper. The report counts magic, flags and checksum comparisons separately.
Each copied payload byte contributes one read and one write. The four header
writes reuse values read earlier. For a `copy` event the two numbers are the
source and destination backing offsets. Other memory events give the offset
and byte value. Counts exclude metadata, loop machinery and driver setup.

The LP64 driver reserves two spans of nine and eight bytes in one 32-byte
backing array before the call. The validator and its helpers request no new
backing or heap allocation in this C closure. The measured object sizes
include the array once, two descriptors (80 bytes), the result (56 bytes)
and validator locals (73 bytes). Add the largest simultaneous helper
footprint. For success the two slice descriptors and copy loop index use
88 bytes together, after the checksum helper has returned. These scope
totals exclude parameters, probes and compiler stack overhead.

The report distinguishes source predictions, retained C expressions and
observed events in instrumented builds. It gives no proved cost bound.
The [controls](../../tools/tests/test_holdfast_packet_costs.py) remove a
mapping, withdraw dependent totals, omit a run, swap builds and change
individual events. Unknown costs have no count. Affected totals are `null`.
Each run identifies its input, compiler, options, instrumented sources and
executable. Machine stack, instruction counts and deployed costs remain
unknown pending [image correspondence](#verification-at-a-source-site).

#### Catching packet cost regressions

Keep a full report from a trusted checkout. Run the second command on the
candidate with the same C compiler and target. Supply the saved file from
the first run in a directory visible to both checkouts.

```console
python tools/run.py holdfast-parser packet-costs --save-baseline out/packet.json
python tools/run.py holdfast-parser packet-costs --ratchet out/packet.json
```

The saved file contains the ordinary JSON report. Both options require
all four inputs and all operations, so omit `--path` and `--operation`.
For each input and optimization, the earlier count sets a ceiling for
each operation, each traffic and check total, the measured storage sizes
and the validator's allocation counts. Two fewer reads on one path cannot
cover an extra read elsewhere. The command reports every change with its
path, optimization, metric, old and new counts and signed difference.
It returns the fresh evidence under `current` and exits 1 on any increase.

The comparison pairs builds by optimization and operations by name,
declaration, metric and unit. Source positions and build identities can
change. The validator and helper signatures and contract text, driver,
inputs, expected outputs and compiler environment must agree. Older
reports without the interface digest require identical contract blocks
and spans. A changed workload, missing observation, unknown count or
damaged report stops comparison with exit 1. Baselines accept up to
1 MiB of UTF-8 JSON and 32 nesting levels. An oversized report leaves
the previous file intact. Digests detect stale records.
The comparison assumes the earlier producer and the saved file are trusted.
These ceilings apply only to the four instrumented walkthroughs.

## Debug Adapter Protocol

### Packet assembly simulator

The simulator backend runs the four packet assembly controls on the single-hart
Sail development model. Its source view is the exact assembly passed to the
assembler, including the call and trap harness. The assembler supplies a line
for each expanded instruction. Each retirement must match the encoding at its
mapped address. The session records SHA-256 identities for that source, the
resulting ELF, the simulator executable and its configuration.
[Backend](../../tools/toolchain/simulator_debug.py)

Run the passing control at its packet-view length query with
`python tools/run.py holdfast-parser debug-simulator --command "until 102" --command stack --command step --command "eval c13.length"`.
At line 102, PC `0x80000164`, the stack shows `main` called from `_start` at
line 20. One machine step retires `cgetlen`, making `c13.length` available as
4. Use `--command source` to see the numbered assembly and `--control tag-trap`
to inspect the cleared tag before its fault. Commands accept register names and
observed fields. The register bits and tag come from Sail's merged-register
writes. Length and permissions come from executed queries on that register and
expire on its next write. On success, `cgetperm` reports 2 for the payload view,
granting data loads alone. Unobserved fields such as base, sealing and provenance
report `unavailable`. Evaluation grants no memory access.

Each control first runs to HTIF completion within 256 instructions. For a
requested stop, the backend reruns the exact image with Sail's native PC stop
and an instruction limit one beyond the expected stop. The complete prefix
of instruction and effect records must agree. The selected controls have unique
PCs along their execution paths. Calls, returns and trap entries determine
the available stack frames. Disconnect expires the stop handle. Reconnect
repeats the stop and issues a fresh handle. Each run has a ten-second deadline.
After execution, the backend rejects traces larger than 128 KiB before reading
them. Sessions inspect development assembly. Source-level
HoldFast debugging additionally requires [exact-image debug information](#dwarf-native-debug-information).

Run `python tools/run.py holdfast-parser debug-simulator --qualify` in a lane with
a configured simulator and profile. To select the installation used for the
four controls explicitly, append
`--simulator /path/to/sail_riscv_sim --profile /path/to/scalar-profile.json`
to either command. Use `python3` inside Linux. Qualification checks independently
expected PCs, stacks, register values, capability observations, disconnect and
reconnect, exhausted inspection budgets and refused commands. The passing
control retires 95 instructions and exits with HTIF 0. The tag, bounds and
permission controls each reach the trap handler with cause 28 and HTIF 284.
[Qualification](../../tools/toolchain/simulator_debug_check.py) ·
[Malformed and stale controls](../../tools/tests/test_simulator_debug.py)

### Adapter lifecycle

Provide a DAP adapter over an explicitly identified execution backend. Qualify
simulator debugging first; physical-target support requires the actual target
adapter and authenticated lifecycle authorization. A Gallina translation or
syntax tree alone supplies no runtime to debug.

The baseline session supports initialize, launch or attach for its declared
backend, configurationDone, source breakpoints, threads, stackTrace, scopes,
variables, continue, pause, next, stepIn, stepOut and disconnect, together with
the corresponding stopped, output and termination events. Honor the DAP startup
ordering and client path/line/column conventions. DAP coordinates have their own
declared conversion; do not reuse LSP coordinates implicitly. Each stopped state
has a generation; frame and variable handles expire on resume, restart, target
replacement or disconnect. Distinguish adapter termination from debuggee exit.

Resolve breakpoints against the exact image and its matching source/debug
sidecar. Report relocated positions and unverified breakpoints explicitly when
a line has no executable site. Source stepping accounts for inlining,
specialization and optimized control flow. Display optimized-away, erased,
uninitialized and unavailable values honestly. A suspended async frame is a
logical task frame only when the compiler/runtime supplies its mapping; it is
not an invented operating-system thread or physical stack frame.

Evaluation is bounded, read-only inspection of the stopped program's available
values. Refuse calls, writes, capability fabrication and access beyond delegated
authority. Pretty printers and DWARF expression evaluation obey the same limits.
Memory/register inspection requires explicit backend support and authority;
missing CHERI tag, bounds, permissions, sealing or provenance information is
reported unavailable, never reconstructed as live authority from an integer.
Mutation, arbitrary command execution, reverse execution, data breakpoints and
hot reload remain unadvertised unless separately contracted and qualified.

FreeHold's [debug lifecycle](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-15-078) excludes production Debug
Module access. Development/RMA entry retains
[authenticated authorization and crypto-erase](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-15-079).
The [trigger-module exclusion](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-15-079a) applies in every lifecycle
state: no hardware breakpoints or watchpoints may be assumed. Use simulator
breakpoints or bounded external single-step/PC comparison on an authorized target,
reporting the latter's cost and limits. Never patch executable memory or add a
trigger comparator to make a DAP request work. A debug session's perturbed timing
is not WCET, constant-time or production-admission evidence.

### Packet debugger editor qualification

The [packet adapter](../../tools/toolchain/dap_server.py) serves framed DAP
stdio over the Sail simulator and a verified assembly DWARF sidecar. It reports
breakpoint readiness after validating and launching the target. Configuration
completion reports a stop at the entry instruction. The selected source
coordinates are native paths, with the client's declared line and column bases.

On Ubuntu 26.04 ARM64, run the [two-client qualifier](../../tools/toolchain/dap_clients.py)
with the installed Sail executable and its matching JSON profile.

```text
python3 tools/run.py holdfast-parser qualify-dap-clients --simulator SIMULATOR --profile PROFILE
```

Neovim nvim-dap and Emacs Dape place an executable and a comment-line
breakpoint in the generated packet assembly. Each client observes the stop
and caller stack, reads a capability and an erased proof, and steps the length
query before observing length 4. Each session exercises step-over, step-out
into the caller, expired frame and variable references, a refused write
expression, and exit and termination.
The report binds the client, protocol reference, harness, simulator, profile,
source, image and sidecar identities. The [native DAP controls](../../tools/tests/test_holdfast_dwarf_dap.py)
also exercise trap, disconnect, invalid launch and transport cases.
[Upstream pins and terms](../../THIRD-PARTY.md#independent-editor-clients)

## Debugger backend protocols

When a selected simulator or authorized development target needs integration with
an existing debugger engine, qualify the
[GDB Remote Serial Protocol](https://sourceware.org/gdb/current/onlinedocs/gdb.html/Remote-Protocol.html)
for that connection. DAP remains the editor-facing adapter; DWARF remains the
native information format. If an integration drives GDB itself, separately
qualify [GDB/MI](https://sourceware.org/gdb/current/onlinedocs/gdb.html/GDB_002fMI.html)
instead of scraping its human-readable CLI. Neither protocol is required by a
backend that already provides its contracted DAP execution services directly.

Freeze the permitted packet/command subset, transport, target/register description
and CHERI tag/bounds/permission encoding. Exercise an independent engine against
known stops, stepping, registers, capability metadata and reconnect/target changes;
test stale stop state, truncated packets, unsupported commands and unauthorized
reads or mutation. Standard debugger support must not imply unavailable hardware
triggers, executable patching or production debug access. Preserve all DAP
inspection and lifecycle restrictions at this backend boundary.

## DWARF native debug information

Emit source-level debug information from the compiler's own representations,
carrying it through optimization, allocation, ABI lowering, linking and final
image composition. Describe compilation units, source files/lines/columns,
subprograms, lexical scopes, parameters/locals, concrete types/layouts, inlined
calls, address ranges and changing variable locations. Supply external stack
unwind descriptions sufficient for the qualified call/return and trap-frame
inspection; this introduces no runtime exception unwinder.

Map generics to their concrete specializations while retaining source identity.
Describe union discriminants, fields, arrays and concrete dependent indices where
represented. Ghost terms, proofs, resource grades and erased indices have no
fabricated runtime storage. Mark absent locations and optimization effects;
do not point an unavailable local at a recycled register. Identify generated
helpers and prologues so stepping can distinguish authored operations from
compiler work.

The target profile must specify register numbering, capability-sized locations,
pointer/address distinctions and unwind rules for its exact purecap ABI. Use
standard DWARF encodings where adequate and document every required CHERI/HoldFast
extension with independent reader controls. A generic RV64 debugger is not
presumed capability-aware. Consult the
[assigned language codes](https://dwarfstd.org/languages.html): obtain an assignment
or document a temporary code in DWARF's user range; never claim another language's
code as HoldFast's or invent a registered `DW_LANG_HoldFast` value.

Bind the debug sidecar to the final stripped/composed executable bytes, layout,
source closure, compiler/options and target/ABI identities. DWARF file checksums
and build identifiers aid matching; the package's exact-image binding remains
required. Any executable/layout change invalidates the match. Reproducible path
mapping must not leak host directories or silently substitute changed source.
Validate addresses against the final image, including dead elimination and
instruction encoding, rather than an intermediate object alone.

Keep ELF/DWARF readers in producer/debug compartments under
[R-13-010](https://github.com/symbiogenesis/FreeHold/blob/main/docs/spec.md#r-13-010). Symbols, debug and unwind metadata stay outside
execution SRAM under R-13-010c. The package contract governs whether they live
in host sidecars or the authenticated store.
[FreeHold requirements register](https://github.com/symbiogenesis/FreeHold/blob/main/docs/requirements-register.md#131-the-admitted-artifact) No loader,
install-path parser, admission certificate or capability authority is introduced
by a debug sidecar.

For both packet and synchronous sidecars, the [verifier](../../tools/toolchain/dwarf_debug.py)
checks size limits and the supported ELF and DWARF formats before opening the
same bytes with [pyelftools](https://github.com/eliben/pyelftools). Both
readers must agree on the build ID, ordered debug entries and their nesting,
attributes, source positions and frame ranges. The report records
`pyelftools_verified` independently of the optional GNU `readelf` check.
The reader neither follows links to external files nor applies relocations.

### Synchronous mapping control

Use these commands to exercise the [synchronous lowerer](../../tools/toolchain/sync_lowering.py)
and recheck the retained bundle with the current compiler.

```text
python tools/run.py holdfast-parser emit-sync-dwarf examples/first_slice.hf --output out/sync-debug
python tools/run.py holdfast-parser verify-sync-dwarf examples/first_slice.hf out/sync-debug
```

The control ELF contains a no-op instruction for each mapped statement.
Its function ranges, frame instructions and source positions exercise the
DWARF producer and readers. The verdict covers this control image only.
The optional CompCert assembly summary is informational. The verifier never
runs a compiler named in the manifest. Relating locations to instructions in
a deployed build requires the final linked image and its compiler maps.

Emission uses one checked lowering. Verification independently lowers the
specified source again, compares it with the bundled copy and checks the
exact C, control ELF and sidecar bytes. It checks the ordered statement
mappings, source coordinates, C line ranges, function extents, and erased
proof entries against the regenerated data. An inline assertion belongs to
its function. A top-level theorem belongs to the compilation unit. Both
have a zero-byte proof type and no storage location.

When available, GNU `readelf` checks the build ID, decoded lines and frame
ranges. The [verifier](../../tools/toolchain/sync_dwarf.py) also compares each
reader entry's offset, depth, name, ranges, declaration coordinates and type
reference where applicable. The report records whether this reader ran.
[Replay and mutation controls](../../tools/tests/test_holdfast_sync_dwarf_inspect.py)

## Generated-source maps

To find the HoldFast source of a generated Gallina proof, run
`python tools/run.py holdfast-parser source-map SOURCE --output NEW_DIRECTORY`.
The mathematical compiler elaborates a standalone module with word equations
enabled. The directory contains its exact `module.v`, a version 3
`module.v.map` and a companion `manifest.json`. The text map follows the
[first edition of ECMA-426](https://ecma-international.org/publications-and-standards/standards/ecma-426/).

Run `python tools/run.py holdfast-parser source-map-query SOURCE DIRECTORY --node /usr/local/bin/node --line LINE --column COLUMN`
at a position in that Gallina file. The command accepts and returns one-based
UTF-16 coordinates. A declaration maps to its authored start. A generated
arithmetic statement and its proof map to the operation that required the
equation. Each map embeds the original text under a `holdfast-source:` URI
containing its SHA-256 and escaped filename. Offline readers can open the
embedded source after the bundle moves. The lookup command also returns the
verified local file URI. The manifest preserves both the operation and its enclosing
declaration as half-open UTF-8 byte ranges, together with the generation stage.
The source map gives the same location throughout each nonempty emitted line.
Compiler preludes, hoisted shared literals, separators, line ends and module
wrappers report `unmapped`. Native instruction locations and unwinding belong
to the [DWARF producer](#dwarf-native-debug-information).

The [lookup wrapper](../../tools/toolchain/gallina_source_map.py) regenerates
the three files from the current source, mathematical compiler and
[native parser and its runtime](parser.md#ordinary-build-cache).
It verifies their exact bytes before passing the map to the stock
Node.js reader. Use `python tools/run.py holdfast-parser qualify-source-maps --node /usr/local/bin/node`
on the qualified Linux ARM64 setup to exercise Unicode, proof origins after
literal sharing, unmapped locations and stale inputs.
[Reader pin](../../THIRD-PARTY.md#independent-gallina-source-map-reader)
· [Qualification controls](../../tools/toolchain/source_map_check.py)

## Generated development tests

`python tools/run.py holdfast generated-tests` exercises source coordinates,
synchronous LSP overlays and pure formatting. It installs the pinned generator
and its dependency in a disposable environment using the manifest's Python
minor version and the locked tool runtime. The command runs with Python's
`-I` isolation, exact generator pins and an explicit dependency cooldown.
[Campaign implementation](../../tools/toolchain/generated_tests.py) · [Dependency terms](../../THIRD-PARTY.md#generated-development-tests)

Check UTF-8 and UTF-16 coordinates, atomic edits and invalidation, current
snapshots, and token and comment preservation across repeated formatting.
Independent source and overlay models avoid production coordinate and edit
helpers. An isolated diagnostic stub bounds transitions. Real producer and
protocol controls run separately.

Defaults cap properties at 64 examples, traces at 32 actions, documents at
4,096 UTF-8 bytes and processes at 60 seconds. Reports bind seeds, settings,
inputs and tools. Timeouts and replay failures leave the campaign incomplete.
Minimized data replays without the generator. Each reduction must reproduce
the original observation's `failure_identity`, such as `position.to-byte`
or `overlay.snapshot`. Coordinates and diagnostic wording can change during
reduction. The final replay checks both the identity and the minimized
observation. Seeded faults check code-point
to UTF-16 conversion, sequential edit coordinates and rollback after a later
invalid edit. [Replay fixtures](../../tools/tests/test_holdfast_generated_tests.py)

The [native syntax campaigns](parser.md#generated-syntax-campaigns) use Menhir's
generation and interpreter facilities. Both campaigns exercise development
tools. Source correspondence, kernel replay and client qualification require
their own evidence.

## Package-owned acceptance cases

The [test and verification commands](testing.md) read schema 1 and
schema 2. Schema 2 adds [unit and property cases](property-testing.md)
and [mutation campaigns](mutation-testing.md). Both versions support
[linked providers, ordered observations, required statements and diagnostic anchors](integration-testing.md).

Place a schema-1 TOML case manifest beside its inputs. Run a complete manifest
or select named cases with repeatable `--case NAME`. Add `--list` to preview
the selected cases. Cases run in manifest order.

```console
python tools/run.py holdfast-parser test-package examples/copy_service.cases.toml
```

Each `[[case]]` has a unique `name` and a `kind`. Paths resolve inside the
manifest directory. `native` elaborates and lowers `source`, compiles its C11
`harness` with the lowered output, and checks execution at `-O0` and `-O2`.
`replay` checks `source` or `workspace` and `lock` with cold Rocq and
`rocqchk`, reporting the emitted Gallina or locked source endpoint. `reject` checks
`source` or `workspace` and `lock` and requires the diagnostic `kind` and
location. Supply `line` and `column` or a unique source fragment in `at`.
Add `rule` to match a stable checker rule at that
site without depending on diagnostic wording. Add `clause = "Space"` for a
[named contract](../../examples/contracts/NamedContracts.hf) to distinguish two
failed requirements at the same call. The runner takes the label from the
clause that raised the reported error. For an imported requirement it uses
the resolved provider's declaration. An unnamed or ambiguous origin cannot
satisfy a named expectation. Use `message_contains` when the
diagnostic text is part of the expectation. A locked case can also require a
`module` to identify which module in the closure raises the diagnostic. Setup
errors and unexpected diagnostics fail the case. Each result records its own
evidence endpoint and the requested rule, clause and module when matched.
[Copy-service manifest](../../examples/copy_service.cases.toml) ·
[Independent package trial](../../PLAN.md#q25bb)

### Required native observations

Add a `required_observations` array to a `native` case to require specific
checks on every run. For example, the [copy harness](../../examples/testing/copy-service/observations.c)
checks a refusal before retrying with a larger buffer. Deleting the refusal
call would still let the retry succeed. Its missing label fails the case.
The harness also checks that a busy ring refuses a nonzero generation
change without modifying its header. After delivery of the original bytes,
the same request to change generation must succeed with both counters intact.

```c
holdfast_expect("short-buffer-refused",
    !Take(backing, &ring, &meta, &staging, &output, 2ul, &length, &request));
```

Declare 1 to 64 distinct, case-sensitive names of 1 to 64 ASCII letters,
digits, hyphens or underscores. `--list` checks and displays the declarations.
An `expected_trace` array can supply the labels and require their exact
order and repetition. Either array makes `holdfast_expect(label, condition)`
available to the harness. Use it with the check itself. A false condition
fails immediately. The harness reserves lines beginning `holdfast-observed:`
on standard error for successful checks. Standard output remains available
for the ordinary output comparison.

Each optimization must hit every declared name at least once. The
[runner](../../tools/toolchain/sync_lowering.py#verify_lowered_c) rejects
missing or undeclared names even on exit zero, compares hit counts between
builds and reports `observation_counts` under each entry of
`observations.optimizations`. Only cases that declare `expected_trace`
also report [`observation_trace_sha256`](integration-testing.md).
The [copy-service cases](../../examples/copy_service.cases.toml) require
counts and leave event order unspecified. These counts describe the trusted harness
execution. They cannot establish that the harness chose the right conditions
or that untested inputs meet the contract.

### Locked client isolation

For a locked `replay` case, add `production_lock = "sequences.lock"` to
check test isolation. Use a second lock for the production package alone
in the same workspace. The ordinary `lock` selects an importing client
with at least one additional module. A chain of resolved references from
the client must reach the production package. Listing a dependency alone
does not exercise it.

The [runner](../../tools/toolchain/package_cases.py#_check_production)
compares the complete production closure in both builds, including sources,
name resolution, instance choices, runtime types and linked Gallina.
Modules with executable functions must also lower to identical C, source
maps and receipts. Unsupported lowering fails the case. The report records
both lock digests and the C digests by module. The cold kernel replay
checks the combined closure, including client helpers. This comparison
ends at emitted C. For an intentional code change, use the
[lowering comparison](semantic-inspection.md#compare-retained-lowerings).
[Settings client controls](../../tools/tests/test_holdfast_package_cases.py#_client_isolation)

### Diagnostic rules for rejection cases

| Rule ID | Checker condition |
| --- | --- |
| `contract.boolean-precondition` | Active facts do not establish an invoked callable's Boolean `requires` clause. |
| `loan.receiver-reservation` | Evaluating an argument conflicts with a reserved receiver. |
| `loan.span-argument-disjointness` | Arguments from a common byte-span owner cannot be proved disjoint at a call that includes an exclusive loan. |
| `proof.justification` | A direct `by` proof leaves a premise missing or supplies a proposition that does not establish the goal. |
| `refinement.nat-subtraction-bound` | The checker cannot establish the operand bound for `Nat` subtraction. |
| `refinement.nonzero-divisor` | The checker cannot establish a nonzero divisor for `Nat` or fixed-width integer division or remainder. |
| `resource.fnonce-reuse` | A call invokes an already consumed `FnOnce` callback. |

For a conflicting byte-span call, the diagnostic identifies both argument
sites, modes and names. The [overlapping slices](../../examples/testing/copy-service/Overlapping.hf)
use `arena[0..2)` and `arena[1..3)`, so they share byte 1. Offsets include
enclosing slices. A symbolic extent is marked unknown and does not establish
an actual overlap.

Unknown rule names fail manifest validation, including `--list`. A rule-qualified
case fails if checking succeeds or if the error has a different or absent rule,
even when its kind and location match. The [checker rule inventory](../../tools/toolchain/ast.py)
defines these stable identifiers.

### Proof-aware mutation checks

Use [package mutation cases](mutation-testing.md) to apply this policy to
a standalone source. The [dispatch trial](#replaying-the-dispatch-trial)
also exercises a locked importing client.

Start from a checked baseline and change one well-typed operation at a time
while freezing the original specification, assumptions and proof policy.
Bind each mutant to its baseline declaration and source site, checked
representation and operator or operand substitution. Replay the original
proofs, refinements or model properties against the mutant at their original
evidence endpoints. Report the first decisive changed obligation with its
stable rule or independently replayed counterexample.

Record mutants that fail before the intended check as invalid. A timeout or
tool failure is inconclusive. A mutant that passes all
selected checks survives unless a replayed equivalence witness establishes
the relevant equality. Use an appropriate kernel-checked algebraic law or a
complete finite case proof. Equivalence includes the properties observed by
the original endpoint, such as effects and integer overflow conditions when
applicable. Reserve sampling for finding differences and require checked proofs
to certify equivalence.
[Artifact mutation requirements](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)

#### Replaying the dispatch trial

The [trial](../../tools/toolchain/package_mutation.py) checks one
[dispatch policy](../../examples/testing/mutation/dispatch/Policy.hf) against
[an importing client](../../examples/testing/mutation/dispatch/Checks.hf).
Run it from the repository root with the [native tools](../../tools/README.md#native-tooling).
The second command rechecks a retained equivalence claim.

```console
python tools/run.py holdfast-parser check-package-mutation > dispatch.json
python tools/run.py holdfast-parser check-package-mutation --replay-equivalence dispatch.json
```

The trial freezes the manifest and both modules by digest. It locks and
replays the original package first. Each edit selects a single operand
or operator in the checked body, records the original half-open UTF-8 byte
range, declaration and representation, then locks a separate copy. The
client, contracts, compiler inputs and prohibition on solver assumptions
stay fixed. Each successful proof replay uses the emitted linked Gallina,
an assumptions audit and `rocqchk` with the proof cache disabled.

| Edit | Decisive check |
| --- | --- |
| Invert the width guard in `Count` | The call to `FullChunks` fails its precondition. |
| Divide by size instead of width | The divisor can be zero. |
| Start the destination at byte one | The exclusive and shared slices overlap at the call. |
| Return true offline | The first assertion in `Offline` fails. Rocq confirms the two results differ with both inputs false. |
| Ignore readiness online | Both client theorems still pass. Rocq proves that the result changes when online but unready. |
| Return the online flag in the offline branch | Rocq proves equality of both emitted `Send` functions on every Boolean pair. |
| Compare width with a Boolean | The type error precedes the intended call check. This edit is invalid. |
| Return false online with a zero-second audit budget | The expired Rocq audit leaves the result inconclusive. |

The trial passes when it reproduces these outcomes. A survivor identifies a
gap in the client's requirements. The equality proof covers the pure Boolean
result. The replay command regenerates the proof and compares the baseline
and `results.offline-flag` entries with the retained report, including both
locks and the witness digest. A stale witness fails the command.
[Replay and refusal tests](../../tools/tests/test_holdfast_package_mutation.py)

### Selecting affected checks, proofs and tests

Run a complete passing manifest once, then preview edits or execute the
selected cases. Keep the local baseline in a trusted output directory.
[`test --affected`](../../tools/README.md#affected-test-selection) selects
Python tests separately.

```console
python tools/run.py holdfast-parser test-package examples/copy_service.cases.toml --save-baseline out/copy.json
python tools/run.py holdfast-parser test-package examples/copy_service.cases.toml --affected out/copy.json --list
python tools/run.py holdfast-parser test-package examples/copy_service.cases.toml --affected out/copy.json
```

The [selector](../../tools/toolchain/package_selection.py) reports changed
files, declaration paths, removed reads and per-case decisions. Preview can
elaborate changed components and lower to C to compare erased output. It never
executes a harness or replays a proof. The `cases` array contains only fresh
verdicts. The report includes selection and total elapsed time in nanoseconds.
Use `--save-baseline` again to advance the baseline after a complete run.

Compare the current inputs with a complete passing baseline. Use the
[build graph](#build-integration) and [declaration reads](#rechecking-after-an-edit)
to follow dependencies transitively across both revisions, including removed
bindings and new resolutions. For each item, show its endpoint, whether to
rerun it and why. Trace a selection back to a changed input. Explain each skip
by the unchanged inputs it relies on.

| Edit | Development work to select |
| --- | --- |
| Private body | Recheck the definition and any proofs or static computations that read it. Rerun cases that can execute it. Callers relying only on an unchanged signature can reuse typing. |
| Published contract, effect or resource bound | Recheck dependent callers, proof obligations and cases, even when executable bodies are unchanged. |
| Proof body | Recheck the proof and its dependents. Skip native execution only after confirming unchanged erased code and build inputs. |
| [Statically selected provider](../language/application-profile.md#static-service-providers) | Recheck the binding and provider conformance, then rerun affected proofs and cases through the new provider even if its public type matches. |
| Harness, fixture, required observations or expected diagnostic | Select every case consuming that input. A change only to [`observations.c`](../../examples/testing/copy-service/observations.c) selects `copy-service-observations` alone in the copy-service manifest. |
| Documentation | Rebuild affected documentation and check its examples. Refresh source identities and locations for edits inside source files. |

The unit of rechecking is one standalone source or an entire locked closure.
An affected native case still elaborates the source to compile its harness.
The declaration decisions describe which checks the edit invalidated.
The [edit trial](../../tools/tests/test_holdfast_package_selection.py) uses
the copy-service manifest plus the locked scale example. A changed provider
requires a fresh lock. Attached documentation is read at current declaration
sites and examples run as manifest cases. A native skip after a source change
requires identical C and identical location-free syntax outside top-level
proof bodies. Keep native fixtures deterministic and self-contained. Harnesses
with preprocessor directives always run. The baseline binds the declared
inputs and tools on the local development host and carries no release verdict.

To retain per-edit timing and selection measurements, run
`HOLDFAST_SELECTION_TIMINGS=1 python3 tools/run.py test --only holdfast_package_selection --require-toolchain`
in WSL or Linux. The trial compares each edit with a fresh run and writes
`out/package-selection.json`. Failed runs stop at the first failing case.

Bind decisions to both snapshots, the manifest, locks, generators, toolchains,
flags, target, environment and proof policy. Revalidate before execution and
publication. Refuse stale locks. A missing baseline selects the full suite.
Under the [invalidation rules](../language/core-design.md#typed-holes-and-invalidation),
an incomplete or unqualified dependency graph selects the whole component,
or the full suite if the boundary is unknown. Qualify finer selection by
comparing outcomes with fresh runs, including failures.

Run selected cases in manifest order. A skipped item earns no new verdict.
Partial runs cannot replace the baseline or satisfy full validation, required
cold replay or [artifact admission](../assurance/compiler-route-contract.md#equivalent-artifact-endpoint).

## Qualification and delivery

Each adapter needs a named client, an identified producer and supported
subset, exact backend and client pins, resource limits and executable
acceptance fixtures. Advertise only supported capabilities. The
[release contract](../language/first-release.md#qualification) governs the
basic workflow on independent software clients.

| Increment | Required positive and negative controls |
| --- | --- |
| LSP | Exercise the advertised features in two independent clients and a wire harness; unsaved edits, Unicode positions, rename capture, imported-file changes/deletion, configuration changes, cancellation and deliberately late old-generation responses; unfinished proofs never report batch acceptance |
| DAP | Run an image with independently expected stops, stepping, frames and values; test disconnect during startup, target exit, stale handles after continue/restart, source/image mismatch, erased/optimized values, unauthorized reads/evaluation and production-target refusal; distinguish simulator results from physical-target evidence |
| DWARF | Independent verifier/reader plus an end-to-end DAP consumer check unoptimized and optimized images with inlining, generic instances, relocated/removed code, spills, changing locations, CHERI values and unwinding; corrupt/truncate sections and alter source/image/layout to require bounded refusal of false mappings |
| LSP and DAP transport | Fragmented/coalesced frames, byte lengths with Unicode, malformed JSON, unknown requests, unsupported capabilities, limits, cancellation and clean shutdown; logs never corrupt the protocol stream and no rejected input publishes accepted artifacts |

The [pure LSP client qualifier](lsp-prototype.md#acceptance-and-remaining-qualification)
checks the advertised editing features. New coverage needs independently
chosen positive and negative cases, with exact source, tool, client,
backend and image identities as applicable. Source and value observations
must match the artifact actually executed. Protocol qualification covers
the adapter's behavior. [Local validation](../../AGENTS.md#tool-execution-and-validation)
