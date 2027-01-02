<!-- seo-title: HoldFast language server setup and LSP features -->
<!-- description: Connect an editor to HoldFast over LSP 3.17. Check pure source, inspect a proof goal or follow a call across locked packages. -->

# HoldFast host language server prototype

## Connect an editor

Run `python tools/run.py holdfast-lsp` for an LSP 3.17 server that checks
[pure `Nat` and `bool` buffers](pure-prototype.md). To work with other
source, choose one of these modes at startup.

| Mode | What it adds |
| --- | --- |
| `--proof-hover` | Inspect [proof goals](#mathematical-proof-hover) in a standalone buffer and try proof expressions. |
| `--clause-diagnostics` | Show [failed clauses](tooling-protocols.md#standalone-clause-diagnostics) in a standalone buffer. Add `--smt` to try Z3 for counterexamples. |
| `--verification-hover` | Inspect the [mask and guard](tooling-protocols.md#verification-at-a-source-site) in the copy service. |
| `--package-definition WORKSPACE LOCK` | [Navigate locked sources](#locked-mathematical-package-navigation) and [try proofs with imports](#locked-package-proof-attempts). Add `--package-diagnostics` to [check unsaved modules](#diagnosing-a-failed-call-across-packages). |

In the editor, register `.hf` as language `holdfast`. Configure stdio with
`python` (`python3` on Linux or in WSL), the absolute path to `tools/run.py`,
`holdfast-lsp` and any mode arguments. Windows runs these optional modes in
WSL, so use guest paths for the workspace and lock.

For Neovim 0.13, adapt the path in `init.lua` and reopen a `.hf` file.
[Neovim configuration API](https://github.com/neovim/neovim/blob/v0.13.0/runtime/doc/lsp.txt) ·
[Pinned editor qualification](#acceptance-and-remaining-qualification)

```lua
vim.filetype.add({ extension = { hf = 'holdfast' } })
vim.lsp.config['holdfast'] = {
  cmd = { 'python', 'C:/src/HoldFast/tools/run.py', 'holdfast-lsp' },
  filetypes = { 'holdfast' },
  root_markers = { '.git' },
}
vim.lsp.enable('holdfast')
```

Before connecting, use the Python release pinned in the [tool manifest](../../tools/pyproject.toml) and run
`python tools/run.py holdfast check examples/basics/PureFunctions.hf` from the repository root.
This prepares the locked Python environment and exercises the checked parser
that the editor needs. [Native tooling setup](../../tools/README.md#native-tooling) ·
[Checked parser support](parser.md#rocq-support-prerequisite)

In Neovim, `K` shows hover, `grr` finds references, `gO` lists symbols and
`:lua vim.lsp.buf.definition()` jumps to a declaration. The default server
navigates accepted pure source and reports diagnostics on incomplete or
unsupported code.
Clients can also request inferred local types and argument names, semantic tokens
with delta updates, explicit formatting edits, callable or value completion
and signature help.
Selected unfinished expressions get bounded value proposals.
[Hints](#authoring-hints) · [Editor operations](#pure-editor-operations) ·
[Completion and signatures](#callable-discovery) · [Single-expression recovery](#single-expression-recovery-completion)

## Interface and bounds

Start with `initialize` and `initialized`. End with `shutdown` and `exit`.
Requests before initialization return server-not-initialized. The server
rejects repeated initialization and requests after shutdown. Unknown requests
return method-not-found. EOF or an early exit fails the session. Messages
use stdio and logs go to stderr. A document URI identifies a buffer and
grants no file, process or network access.

The [server](../../tools/toolchain/lsp.py) advertises incremental synchronization
and UTF-16 positions. Each immutable snapshot records the URI, document
version, source bytes and an increasing session generation. The server
converts [compiler coordinates](parser.md#bounded-increment) and half-open
UTF-8 byte spans to zero-based UTF-16 positions. It preserves LF, CRLF and
bare CR in the stored text. Offsets inside an encoded character or CRLF
are invalid.

Each change replaces the entire buffer or a range in the preceding edit's
result. Character offsets beyond the end of a line clamp to its end.
The server rejects negative or non-integer coordinates, missing lines,
reversed ranges and positions inside a supplementary character. If supplied,
the deprecated `rangeLength` must equal the number of removed UTF-16 units,
counting CRLF as two.

The server publishes only the final snapshot of a successful notification.
Save rechecks the open buffer. Configuration and watched-file changes
invalidate and recheck all synchronized buffers. Close clears diagnostics.
[Rename previews](#local-rename-previews) and [Boolean comparison fixes](authoring-tools.md#checked-boolean-comparison-previews)
apply to a specific document version.

| Resource | Bound and refusal |
| --- | --- |
| Frame headers | 8,192 bytes; ASCII CRLF lines and exactly one decimal Content-Length; malformed/truncated frames close the session |
| Frame bodies and replies | 1,048,576 bytes; strict UTF-8 JSON objects, unique keys and finite numbers; malformed JSON receives a parse error and valid non-message JSON an invalid-request error |
| JSON nesting | 64 containers, counted outside strings before decoding; over-budget input closes the session |
| Documents | 16 open documents, each at most the pure producer's 65,536 UTF-8 bytes; URI at most 4,096 UTF-8 bytes |
| Changes | At most 64 sequential edits per notification; every intermediate text must fit the document bound; an empty batch advances a synchronized document's version without changing its text |
| Diagnostic output | One producer error per document in pure mode. Clause diagnostics can report one finding per projected search. Each message has at most 4,096 characters. Publications include version and snapshot identity. |
| Work and concurrency | One synchronous check at a time. The isolated pure worker has a five-second timeout. Clause mode uses native elaboration and bounded model search. No queued work or late publication. |

Unsupported language constructs receive the producer's explicit unsupported
diagnostic. An empty diagnostic list can reflect a successful check, a close,
or a refused update that cleared earlier diagnostics.
Every reply, including initialization and errors, must fit the frame bound.
An oversized initialization result returns RequestFailed without initializing the
session. Error replies retain correlation when a bounded refusal can carry the
request ID; if even the shortest correlated refusal cannot fit, return a bounded
RequestFailed with null ID. Either refusal leaves the session usable for later
bounded requests.
Checks run synchronously. Cancellation cannot undo a published notification.
A pure worker timeout produces a diagnostic for that snapshot.

Document versions must strictly increase. A single invalid edit leaves
the previous snapshot and generation intact. The server logs the rejected
notification, remembers the newest received version and clears diagnostics
for the affected buffer. Save and invalidation cannot restore old diagnostics.
To resume, close and reopen the document or send a newer change whose first
edit replaces the full text. Subsequent edits can use ranges again.

## Pure navigation increment

Navigation uses a complete pure check's declaration identities, types and
occurrences. Hover labels plain-text signatures and types as prototype
information. Definition selects the declaration identifier. References stay
within the document and honor `includeDeclaration`. Symbols list functions,
parameters, constants and locals in source order. Each binding has a distinct
identity, even across sibling branches. Half-open identifier ranges exclude
surrounding comments, punctuation and whitespace.

Requests require an initialized session and a synchronized open document.
Malformed parameters and unopened documents return `InvalidParams` (`-32602`).
A document out of synchronization returns `ContentModified` (`-32801`).
Refused source yields null hover and definition results and empty reference and
symbol lists. Worker and resource failures return `RequestFailed` (`-32803`).

The isolated inspection worker has five seconds and a 1,048,576-byte output
limit. Its result binds `source_sha256` to the input and supplies up to 1,024
declarations and 4,096 occurrences, with typed symbol records and one-based
Unicode code-point locations. The server caches one successful inspection per
open document, keyed by the snapshot, inspector and producer generation. Edits,
saves, invalidation, close and shutdown discard the affected facts. Cache hits
use in-memory results.

The [compiler session](tooling-protocols.md#rechecking-after-an-edit) can reuse
resolution work for unchanged declarations when the server requests a fresh
inspection. Each response still binds to the current source bytes. The server
checks the new facts before caching them and converts byte spans to UTF-16
when projecting editor results.

Hover includes directly attached `///` documentation as plain text, up to
8,192 UTF-8 bytes. Inspection rejects missing or forged documentation and facts
that belong to another source snapshot.
[Documentation comments](authoring-tools.md#documentation-comments)

## Authoring hints

`textDocument/inlayHint` shows `: Nat` or `: bool` after an inferred local
identifier. It omits type hints for explicitly typed bindings, parameters
and constants. Constants appear in the outline with symbol kind 14.

At a checked pure call, the server shows the parameter name before each
positional argument whose type occurs more than once in the signature.
It also labels Boolean literals. It skips written labels and a bare name
identical to its parameter. Each hinted identifier or argument must fit
entirely inside the requested range. Hints carry no edits.
[Hint fixtures](../../tools/tests/test_holdfast_lsp_hints.py) · [Wider editor contract](tooling-protocols.md#language-server-protocol)

Use **Add argument names** on the function name in `Groups(17, 5)` to
write `Groups(count: 17, size: 5)`. On the second argument it writes
`Groups(17, size: 5)`. The action targets the innermost enclosing call,
keeps existing labels and only inserts text. It checks the whole module
and the new label references before returning a versioned `refactor.rewrite`.
[Labeled calls](../language/reference.md#expressions-and-operators)

For an unresolved name such as `conut`, request a quick fix on the identifier.
**Did you mean 'count'?** appears only if the corrected reference resolves
and the complete module checks. The pure worker tries up to eight distinct
identifiers from the source within one insertion, deletion, substitution or
adjacent swap. It skips names under three characters, larger candidate sets
and ties. Both actions require literal code actions and versioned document
edits. The client decides whether to apply them.
[Action tests](../../tools/tests/test_holdfast_lsp_actions.py)

## Pure editor operations

- `textDocument/formatting` returns one full-document replacement if the
  compiler's canonical layout differs from the buffer. It can format complete
  pure syntax with semantic errors. Canonical, malformed or unsupported source
  yields an empty edit list. The server validates the client's formatting
  options and uses the compiler's layout. The formatter has a five-second
  worker budget. Worker or output-limit failures return `RequestFailed`.
- `textDocument/semanticTokens/full` uses token types `function`, `parameter`
  and `variable` and modifiers `declaration` and `readonly`. Constants use
  `variable` with `readonly`. Tokens use relative UTF-16 coordinates and
  form an empty stream when checking fails with an ordinary source diagnostic.
  Range tokens are unavailable. Delta-capable clients receive a 64-character
  `resultId` and can ask for integer-interval edits against the last retained
  result for that document. An unrecognized or invalidated base yields a full
  stream. The server retains one complete, bounded stream per document and
  clears it on save, refusal, invalidation, close or shutdown.
  [Editor fixtures](../../tools/tests/test_holdfast_lsp_editor.py)

## Callable discovery

Completion and signature help use the current validated inspection.
When inspection is unavailable for the source, completion returns an empty
incomplete list unless [expression recovery](#single-expression-recovery-completion)
can supply proposals, and signature help returns null. Worker failures return
`RequestFailed`.

- **Callable completion** matches the prefix through the cursor against the
  resolved function and compatible functions declared before it. A candidate
  must match the callable type, `const` qualifiers and parameter labels.
- **Value completion** at a resolved use matches the prefix against same-type
  bindings visible at that site, including parameters, earlier locals and
  unshadowed constants. A required-static context limits candidates to static
  parameters and constants.
- **Literal completion** replaces a complete `Nat` or `bool` literal with
  an eligible same-type value. A cursor from the start through the end of the
  token can request these proposals, including in a numeral with separators.
  The available values follow the same scope and static checks. Literal text
  supplies no prefix filter.
  [Literal completion controls](../../tools/tests/test_holdfast_lsp_literal_completion.py)

A supported site returns `isIncomplete: true` and one explicit replacement
edit per proposal. Completion kinds are 3 for functions, 6 for parameters and
locals, and 21 for constants. Value and literal inventories share a limit of
4,096 sites and 8,192 choices. The server validates inventories before reuse.

### Single-expression recovery completion

For source without a checked inspection, the recovery worker tries replacing
one unfinished value identifier or inserting at an empty expression boundary.
It tests `0` and `false` through the checked parser and resolver in the same
five-second worker. When exactly one succeeds, the server offers the compatible
visible values matching the existing prefix. The incomplete list contains
explicit replacement edits for the original buffer. The worker checks valid
token and UTF-8 boundaries, and its result leaves the buffer and diagnostics
intact. [Recovery controls](../../tools/tests/test_holdfast_lsp_recovery.py)

### Signature help

Opening parentheses and commas trigger signature help. The first request
for a checked snapshot builds a [call index](../../tools/toolchain/lsp_discovery.py#index_calls)
over concrete tokens. Starting outside any call, it records changes to the
innermost resolved call and argument just after each relevant delimiter.
The index has at most 16,384 changes, plus the initial entry. Subsequent
requests binary search the byte offsets. Replacing the snapshot, inspector
or inspection generation discards the index with its facts.
[Invalidation tests](../../tools/tests/test_holdfast_lsp_discovery.py)

The server shows the resolved signature, parameter names and `const`
qualifiers, with plain-text documentation when available. The active parameter
follows the argument position. Zero-argument calls omit `activeParameter` and
a trailing comma selects the last parameter. Requests outside checked calls
return null. Qualification uses stdio, Neovim and Vim.
[Wider requirements](tooling-protocols.md#language-server-protocol)

## Local rename previews

The server advertises `textDocument/prepareRename` and `textDocument/rename`
only to clients that accept versioned `workspace.workspaceEdit.documentChanges`.
The operations cover resolved local `let` bindings. Requests at an unsupported
location return null. Invalid names return `InvalidParams` (`-32602`).

For a new spelling, the server applies the replacements to a candidate buffer
and checks it in the isolated worker. It verifies declaration types and
occurrence identities and positions, rejecting even a type-correct edit that
captures a reference. The reply contains one versioned `TextDocumentEdit`
for the client to apply. A request for the current name returns an empty edit
list. The candidate leaves the live overlay and disk untouched.

Run `python tools/run.py holdfast-lsp --qualify-rename --output rename.json`
on Ubuntu 26.04 ARM64 to exercise Neovim 0.13.0 and GNU Emacs 30.2 with Eglot
on unsaved Unicode buffers. The qualification checks edit application,
declaration lookup after renaming, stale-version refusal and preservation of
parameter bindings and on-disk source. Vim checks refusal when the client
cannot apply versioned document changes. For imported definitions, see
[locked package rename](#locked-package-rename).
[Pinned clients](../../THIRD-PARTY.md#independent-editor-clients)

## Mathematical proof hover

Add `--proof-hover` to the server command to prepare the locked native parser
and enable standard hover on named holes and `assert` keywords in standalone
mathematical modules. In inline `proof` blocks, hover on the operator of a
[`calc` step](../language/reference.md#calculational-proofs) to inspect the
comparison. The server sends the current open buffer to the bounded
mathematical compiler worker. Hover reports the expected proposition and local
context for an open goal, or the proposition and branch facts for a reconstructed
assertion. When [clause replay](tooling-protocols.md#standalone-clause-diagnostics)
finds a counterexample, the unresolved proof also shows which comparison failed
and the values on both sides. Its range selects the hole, keyword or operator in UTF-16 coordinates.
[Mathematical diagnostic rules](../language/core-design.md#typed-holes-and-invalidation)

These observations describe elaboration of the current buffer. Batch proof
acceptance requires separately replayed evidence. Worker timeouts or unavailable
producers return `RequestFailed`. The profile uses the pure server's diagnostics
and other editor features. Its stdio regression checks a changed unsaved goal,
reconstruction after repair, Unicode coordinates, and null hover outside a goal.
[Proof hover controls](../../tools/tests/test_holdfast_lsp_proofs.py)

With this profile, the server advertises `experimental.probeProof`,
`experimental.probeProofMaxCandidates` and `experimental.probeProofPremises`.
Send a `holdfast/probeProof` request with `textDocument` containing the open
URI and current version, a UTF-16 `position` at the question mark, and a
`candidate` expression or a `candidates` array of one to eight expressions.
Standalone and locked requests accept the same optional
[premise selection](agent-proof-playbook.md#checking-which-premises-a-candidate-needs)
as the proof harness.
The [proof probe](agent-proof-playbook.md#trying-a-proof-expression)
returns the buffer version and either one observation or the shared goal
and an ordered `results` array for that occurrence. A stale version or
a buffer changed during the probe returns `ContentModified` (`-32801`).
The request leaves both the buffer and the file unchanged.

Run `python tools/run.py holdfast-lsp --qualify-proof-hover --output FILE`
on Ubuntu 26.04 ARM64 or from Windows with that WSL guest. Pinned Neovim 0.13.0
and Emacs 30.2 with Eglot use their cursor-to-position conversions to request
hover after a supplementary Unicode character. The qualifier replays each
client's wire edits and checks the changed goal, repaired assertion, removed
hole and weakened guard against the expected proof observations. It verifies
that both editors preserve the on-disk file. The schema-1 report retains client
identities, both wire transcripts and both editor observations.
[Proof-hover qualifier](../../tools/toolchain/lsp_proof_clients.py) ·
[Pinned clients](../../THIRD-PARTY.md#independent-editor-clients)

<a id="locked-mathematical-package-definitions"></a>

## Locked mathematical package navigation

Run `python3 tools/run.py holdfast-lsp --package-definition WORKSPACE LOCK`
in the native guest for definitions, references, hover, signature help,
call completion, proof attempts, quick fixes, rename and document and workspace symbols in one
mathematical package closure. The
server uses the ordinary locked builder's navigation facts and returns file
URIs with half-open UTF-16 ranges. Imported aliases and local declarations keep
their compiler identities even when their names agree.
[Locked package build](elaboration-prototype.md#locked-mathematical-packages)

### Diagnosing a failed call across packages

Add `--package-diagnostics` to `--package-definition WORKSPACE LOCK` for
live checks of unsaved mathematical modules. In the
[lookup lesson](../../examples/lookup/README.md#break-and-repair-the-caller),
remove the sortedness requirement from `Locate`. The diagnostic points to
the call and links to the exact requirement in the search provider.
The message also includes both module locations for clients that do
not display related locations.

The [worker](../../tools/toolchain/package_diagnostics.py) checks the
original lock and substitutes the open authored buffers in memory.
It reports the first elaboration failure if the affected module is open.
An unsaved provider change can invalidate a caller without editing that
caller. Each update replaces the diagnostics for the whole open group.
Locations use UTF-16 and the version of the affected document.
The data includes the lock and open module digests.

Save a changed module and the original lock becomes stale. Recreate the
lock and restart with its path or restore the original disk bytes. A stale
lock, ambiguous overlay, changed mapped input, failed synchronization,
worker timeout or oversized request withdraws the findings. The usual
one MiB frame limit applies to the combined request. An empty diagnostic
list carries no proof verdict. Use the [case runner](tooling-protocols.md#package-owned-acceptance-cases)
for kernel replay.

### Navigating the locked sources

For a [mapped input](../extensions/metaprogramming.md#locked-external-inputs-and-replay),
go to definition on a call such as `C.Capacity()` to select the original
JSON value. The elaborator resolves the call before the worker looks up
its origin, so an unrelated `Capacity` still leads to its own declaration.
Workspace symbols and references that include the declaration point to the
same value. Generated definitions have no editable source file.

In package mode, clients can also synchronize local `.json` buffers with
language ID `json`. Send these overlays to let the worker detect unsaved
changes to mapped inputs. Otherwise the worker sees only the retained
files on disk. Hover on a mapped value or its caller to see the checked
signature, value, input file and line. Request references to find its callers.
If multiple declarations cover the cursor, the worker refuses the
ambiguous lookup. JSON buffers support read-only
navigation and document symbols. Renaming a mapped declaration through a
call returns no edit. The same document and synchronization limits apply.
[Mapping controls](../../tools/tests/test_holdfast_lsp_mappings.py)

References check complete authored value-name coverage in every module of the
closure. This covers scalar expression-bodied definitions over `Nat` and `bool`,
positional calls and member uses through explicitly aliased imports. The query
accepts a declaration or resolved use, and `includeDeclaration` controls whether
the result includes the declaration. Results are sorted by module name and source
span. Incomplete coverage and results exceeding 256 locations return
`RequestFailed`. Positions without an authored value binding in the covered
fragment return an empty list. Module aliases and type names are outside the
value-reference scope. Wider syntax can still supply definition locations.
[LSP contract](tooling-protocols.md#language-server-protocol)

In the same scalar fragment, `textDocument/hover` shows a definition's
signature or a parameter's type and name, with the declaring module. The
range selects the name under the cursor, including at an imported call.
`textDocument/signatureHelp` selects the innermost call and its active
parameter. For example, in `P.Count(n, 1)`, a cursor on `1` selects the
second parameter of the definition in the module imported as `P`.
The server uses the checked argument spans to skip commas in comments and
nested calls. A call without arguments has no active parameter. A resolved
use of a mapped definition retains its value and origin hover even in a
module with proofs. Other hover and signature queries return null outside
covered sites or when scalar coverage is incomplete.

If you shorten `P.Count(n, 1)` to `P.Co(n, 1)`, request completion after
`Co` to restore the imported name. The edit replaces just `Co`. This also
works for a local call. You can remove the whole imported name and request
completion after the dot. The worker checks the cursor against a resolved
call and compares the open buffer with the locked bytes minus exactly
the missing suffix. It offers the checked
name only when applying that one edit would restore the entire locked source.
The same check can restore a missing argument or its missing suffix in a
local or imported call. For example, after deleting `1` from `P.Count(n, 1)`,
request completion just before the closing parenthesis. The edit inserts
`1` there. The worker uses the innermost matching argument span, including
for nested calls.

For a missing `(`, `,` or `)`, request completion where the delimiter
belonged. The worker uses the delimiters of resolved calls, including nested
calls, and checks that the insertion restores the entire locked source. You
can also stop after the opening parenthesis or a comma, or at the start of
an argument. Completion restores the remaining arguments and any missing
closing parenthesis. Signature help at the gap shows the active parameter.

To pass a different value, replace one entire argument with the start of a
parameter name. For example, if the caller takes `Nat limit` and `bool live`,
change `P.Count(n, 1)` to `P.Count(n, li)`. With the cursor after `li`, request
signature help or completion. If the second argument needs a `Nat`, the
worker offers `limit` and rules out `live`. A repair that restores the
original argument takes priority. Otherwise, the worker tries up to eight
longer parameter names matching the prefix. It rechecks each candidate in
the locked package scopes, verifies the new binding and checks that all
uses outside that argument still resolve to their original declarations.
More than eight matches returns `RequestFailed`. Applying a different
argument changes the module. Restore it or save and refresh the lock
before requesting navigation.

For these edits and [proof names](#completing-a-proof-name), one request
holds one parser build and keeps at most one raw syntax tree per module.
The [package checker](../../tools/toolchain/packages.py#checked_modules)
reuses a tree only for the same parser object and exact module bytes.
When several alternatives share providers, the worker can
[reuse their elaboration](tooling-protocols.md#locked-edit-alternatives)
within this request. It rechecks the edited module and every later module
in dependency order for each candidate. Before publishing any choices the
worker revalidates all locked inputs, even when the last alternative failed.
Only the navigation snapshot can survive the request.

Clients supporting literal `quickfix` actions and versioned document changes
can also request a quick fix at the same cursor, with an empty selection.
Each action includes the current document version. Another unsaved change,
an ambiguous overlay or a changed dependency prevents the repair. An unchanged
locked module needs no repair and gets an empty list.

Workspace symbol search covers top-level functions, definitions, constants,
theorems and lemmas in the checked closure, including mapped definitions.
Plain queries match a case-insensitive name substring. The empty query lists
all covered declarations. Include a colon to use the
[offline signature and contract filters](authoring-tools.md#search-by-signature-and-contract)
on the same checked declarations. For example,
`module:Sequences.Search sig:"(in Span<byte>, byte) -> usize" effect:reads requires:forall`
finds `LowerBound` and `BinarySearch` in the sequences example package.
Every term must match. Bare terms in a filtered query search the name.
Field values are case-sensitive. Matching is syntactic and implies no proof
of a contract. The server uses the checked snapshot without invoking Node.
Unknown fields, empty values, unbalanced quotes and filtered queries above
32 terms or 2,048 UTF-16 code units return `RequestFailed`.
Results carry the declaring module name and sort by module and source span.
Queries may run with no open document. An unconfigured server omits the
workspace symbol capability. More than 256 matches return `RequestFailed`.
`textDocument/documentSymbol` lists the same kinds of declarations in the
requested module alone, in module declaration order, with the same limit.

The [workspace worker](../../tools/toolchain/lsp_workspace.py) retains one
immutable navigation snapshot. The queries share the same source bytes,
declaration identities, resolved uses and reference coverage check.
Each lookup has 15 seconds. Before reuse, the
worker rechecks the exact lock bytes, parser, compiler, manifests and all
declared files against the lock. A new lock requires a successful package
build before it can replace the snapshot. Worker exit releases the snapshot.

Except for a single checked call edit or [reopened proof](#locked-package-proof-attempts), every open member of the closure
must match its locked bytes on each query.
A changed overlay, out-of-sync dependency, stale lock, failed build or worker
timeout returns `RequestFailed`. An out-of-sync requested document returns
`ContentModified`. Restore the overlay or save the changes and refresh the
lock to resume navigation. Definition queries outside the configured closure
and unresolved definition locations in a current closure return null. References,
hover, completion, signature help and document symbols outside the closure
use the pure prototype. Stdio checks exercise
dependencies, Unicode coordinates and line endings, same-named definitions,
incomplete reference coverage and recovery after refreshing the lock.
[Workspace controls](../../tools/tests/test_holdfast_lsp_workspace.py)

### Locked package proof attempts

To try a different proof of a checked claim, replace one complete expression
after `by` with a named hole in the open buffer. Keep the change unsaved.
The [locked package](elaboration-prototype.md#locked-mathematical-packages)
supplies the declarations, import aliases and public contracts. The worker
checks the rest of the buffer and all other open modules against the lock.

For example, start the server on the [slices package](../../examples/library-clients/slices/Slices.hf)
in the native guest.

```console
python3 tools/run.py holdfast-parser lock-package . slices v1 --output slices.lock
python3 tools/run.py holdfast-lsp --package-definition . slices.lock
```

1. In `SliceIndex`, change `Ranges.OffsetBound(start, limit, offset)` to
   `?bound`. Hover anywhere on the hole to see the expected comparison and
   hypotheses at that calculation step.
2. At the question mark, send the [versioned proof request](#mathematical-proof-hover)
   with `candidates` set to
   `["Ranges.OffsetBound(start, limit, offset)", "Ranges.OffsetBound(start, limit, size)"]`.
   The first proof fits. The second needs a bound on `size` that the caller
   only has for `offset`. Both observations leave the goal unresolved.
3. To recover the original proof, request a quick fix with an empty selection
   on the hole. **Restore proof from locked source** returns a versioned
   edit replacing just the hole with the previous expression. The client
   decides whether to apply it.

The `holdfast/probeProof` reply adds `module` and `lockHash` (SHA-256 of the
exact lock bytes) to the [proof observation](agent-proof-playbook.md#trying-a-proof-expression).
Each proof request builds fresh package contexts, elaborates the caller up to
the selected justification once and checks the alternatives independently.
The package worker's 15-second limit covers the whole request, including a
final check of the locked inputs. The worker retains no goal across requests.
A stale version returns `ContentModified`. A changed provider, another edit
in the caller, an ambiguous overlay or an unsupported site returns
`RequestFailed`. A probe supplies no kernel verdict.

#### Completing a proof name

When you know the goal but need help finding an imported lemma and its
arguments, try [`holdfast-parser suggest-proof`](../../examples/proof-suggestions/README.md)
on the locked source. It reopens the proof in memory, tries applications
against established premises and reports the first fit. No name prefix
or open editor is required.

When the locked justification is a direct call, use the hole name as a
case-sensitive prefix to find other lemmas and theorems that prove the same
goal. For instance, replace `P.Four(n)` with `?Fo` and request completion
after the `o`. An alternative such as `P.FourBound(n)` keeps the original
arguments. A quick fix on the hole also offers these alternatives after
the action that restores the original proof.

The worker searches earlier local declarations and visible imports,
including renamed imports. It compares the prefix with the visible name
after any module qualifier. It tries at most eight alternatives of up to
4,096 UTF-8 bytes each. If more than eight names match, completion returns
`RequestFailed` and the quick fix still offers restoration. Type a longer
prefix to narrow the search.

For each candidate the worker rechecks the package, including the exact
goal and its hypotheses. It verifies the selected declaration, checks
that the other recorded bindings survived and excludes packages with
[solver-trusted obligations](tooling-protocols.md#mathematical-solver-assumptions).
The worker reports elaboration only. After applying an alternative,
save the file, [refresh the lock](elaboration-prototype.md#locked-mathematical-packages)
and replay the proof before relying on it.

#### Qualifying proof attempts

Run `python tools/run.py holdfast-lsp --qualify-package-proof --output FILE`
to exercise hover, comparison and recovery in pinned Neovim and Emacs Eglot.
Both editors distinguish an imported lemma from a local one with the same
name. They inspect two alternative proofs, apply the second and check that
the new buffer cannot be used for navigation with the old lock.
The [qualifier](../../tools/toolchain/lsp_package_proof_clients.py)
checks the UTF-16 positions, stale version and changed provider refusals,
the restored observations and the exact edits against both transcripts.
The native slow test applies a local and an imported proof to a
`proof by` declaration in separate locked builds. Rocq checks the original
claim against both builds in one batch.
[Proof attempt controls](../../tools/tests/test_holdfast_lsp_package_proof.py)

### Locked package rename

Open every file that the rename will edit. In the scalar fragment with
complete references, place the cursor on a definition, parameter or resolved
use and request rename. For example, renaming `Count` in `P.Count(n, 1)`
edits the definition in the provider and the calls bound to it across the
locked closure. A local definition also spelled `Count` keeps its name.

The server rechecks the candidate modules in memory with the locked package
scopes. It compares the declarations and every use with their expected byte
positions after the edit. Incomplete coverage, capture, duplicate declarations,
ambiguous overlays and more than 256 changed sites prevent a preview.
Each changed file receives its own versioned edit. Clients apply the edits.
Save the files and refresh the lock to resume navigation. Review downstream
callers outside this closure separately.
[Versioned edits](tooling-protocols.md#language-server-protocol)

### Locked package client qualification

Run `python tools/run.py holdfast-lsp --qualify-package-definition --output FILE`
on Ubuntu 26.04 ARM64 or from its Windows host. Pinned Neovim and Emacs Eglot
independently convert editor cursor positions and request the imported definition
and its references. They also check the imported signature, active parameter
and hover range, and compare the local outline with a search for a name
exported by two modules. Both clients receive the same UTF-16 ranges,
see refusals after an unsaved edit and recover after restoring the source.
They apply the completion edit and navigate to the imported declaration again.
Both clients also request completion for a missing argument, apply its
versioned quick fix and check that the repaired call needs no further edit.
They restore a missing closing parenthesis. Both editors then inspect
the second parameter with an unfinished argument, check the completion
list, apply a versioned fix and verify that navigation refuses the new
argument until they restore the locked source.
They check refusal when the provider is closed or the new name conflicts,
apply a rename to both open files and check refusal against the stale lock. The
report binds the observations to both client identities, the advertised
capabilities and each request and reply in its wire transcript. It checks that
both locked files retain their original bytes. Controls refuse changed position
encoding, an early overlay close, reused request IDs, an incorrect declaration
toggle and incomplete or dirty reply data.
[Workspace qualifier](../../tools/toolchain/lsp_workspace_clients.py)

## Protocol probe

Extract the [lspdev release](https://github.com/phillarmonic/lspdev/releases/tag/v0.2.1)
for Windows or Linux (ARM64 or x64). Pass its executable to the pure server
probe. For example, on Linux run

```console
python3 tools/run.py holdfast-lsp --check-protocol out/lspdev --output out/protocol.json
```

The [probe](../../tools/toolchain/lspdev.py) verifies the executable digest
and stages private copies of [Constants](../../examples/basics/Constants.hf)
and [Expressions](../../examples/basics/Expressions.hf) with the
`.holdfast` suffix so the client sends the correct language ID. It runs
lspdev's Neovim profile against the stdio server with LSP 3.17 and UTF-16.
Violations, suppressed findings and failed or skipped capabilities fail the
probe even if the tool exits successfully. Coverage is limited to the rules
and messages exercised. The [editor runs](#acceptance-and-remaining-qualification)
check real client behavior separately.

## Acceptance and remaining qualification

Run `python tools/run.py holdfast-lsp --qualify-clients` to check the advertised
pure editor features in Neovim 0.13.0 and Vim with the pinned
`yegappan/lsp` plugin. The qualifier uses Vim 9.2.1600 on Windows and
Vim 9.1.2141 on Ubuntu 26.04. It checks wire transcripts and editor state,
including full and incremental change delivery. Use `--output FILE` to save
its schema-2 report.
[Client qualifier](../../tools/toolchain/lsp_clients.py) · [Behavioral controls](../../tools/tests/test_holdfast_lsp_clients.py) · [Wider requirements](tooling-protocols.md#qualification-and-delivery)
