# HoldFast host language server prototype

## Connect an editor

`python tools/run.py holdfast-lsp` starts a stdio server for the
[pure Nat/bool compiler](pure-prototype.md). It uses LSP 3.17-compatible
messages. Its diagnostics and editing services use the compiler's checked
source and resolution facts.

To connect a host editor, configure its stdio language-server command as `python`
followed by the absolute path to `tools/run.py` and the `holdfast-lsp` argument.
Use `python3` on Linux. Associate HoldFast buffers with language ID `holdfast`
and the `.hf` extension. No editor extension or automatic registration is
installed by this command. The server uses open-buffer text and does not read the
URI's file. Diagnostics and navigation cover only the pure subset linked above.

For Neovim 0.11's built-in LSP client, adapt these absolute paths in `init.lua`
and reopen a `.hf` file. This configuration uses the
[documented client configuration API](https://github.com/neovim/neovim/blob/v0.11.0/runtime/doc/lsp.txt).
The [client qualifier](#acceptance-and-remaining-qualification) checks
interoperability with the pinned editors.

```lua
vim.filetype.add({ extension = { hf = 'holdfast' } })
vim.lsp.config['holdfast'] = {
  cmd = { 'python', 'C:/src/HoldFast/tools/run.py', 'holdfast-lsp' },
  filetypes = { 'holdfast' },
  root_markers = { '.git' },
}
vim.lsp.enable('holdfast')
```

Use the manifest's Python minor version and `python3` on Linux. Prepare the locked
environment once with `python tools/run.py holdfast-lsp --help` before the editor's
first connection. In Neovim, `K` shows hover, `grr` finds references, `gO` lists
document symbols and `:lua vim.lsp.buf.definition()` jumps to a declaration.
Navigation requires a complete source accepted by the pure checker. Incomplete
or unsupported code still receives the producer's diagnostic.
Editors with standard inlay-hint support can also show inferred local `Nat` and
`bool` types through the [authoring-hint provider](#authoring-hints).
The [pure editor operations](#pure-editor-operations) supply semantic tokens
for resolved identifiers, with delta updates for supporting clients, and offer
the compiler's canonical layout as a formatting edit for the client to apply.
The [discovery providers](#callable-discovery) offer explicit callable and value
completion edits and argument-sensitive signature help in completely checked
pure source. [Single-expression recovery](#single-expression-recovery-completion)
also supplies bounded value proposals for selected unfinished pure expressions.

## Interface and bounds

Support initialize/initialized, shutdown/exit, incremental document synchronization
(open/change/save/close), push diagnostics and cancellation notifications over
stdio. Advertise UTF-16 positions and incremental synchronization. Unknown requests
return method-not-found; pre-initialization requests return server-not-initialized.
Refuse repeated initialization and requests after shutdown. EOF or exit before
shutdown is an unsuccessful session. Logs use stderr. Editor commands operate on
open documents. The server exposes no client-selected file, process or network access.

Immutable snapshots bind URI, document version, source bytes and a monotonically
increasing session generation. URIs are opaque identifiers, never authority to
read disk. Diagnostics use the existing checker's one-based Unicode code-point
coordinates after newline normalization, converted explicitly to zero-based
UTF-16 positions. Shared source utilities also convert half-open UTF-8 byte
offsets, rejecting offsets inside encoded characters or CRLF. Handle LF, CRLF,
bare CR and supplementary characters. Full unsaved text replaces earlier text;
ranged edits use zero-based UTF-16 positions in the preceding edit's result.
Convert positions back to exact UTF-8 boundaries without normalizing stored text.
Clamp character offsets beyond a line's end as LSP requires; refuse negative or
non-integer coordinates, nonexistent lines, reversed ranges and positions inside
a supplementary character. An optional deprecated `rangeLength` must match the
removed UTF-16 units, counting CRLF as two units. Apply each notification's edits
in order and publish only its final snapshot. Versions strictly increase, and an
invalid edit anywhere in a notification leaves the previous snapshot and session
generation unchanged.
Remember a newer received version even when its replacement text is refused;
an older later update cannot restore synchronization.
Close clears diagnostics. Save rechecks the overlay. Configuration and watched-file
changes invalidate and recheck all open snapshots conservatively. There are no
import or interactive-proof providers. The [local rename preview](#local-rename-previews)
and [Boolean comparison action](authoring-tools.md#checked-boolean-comparison-previews)
return edits for a specific document version. Navigation consumes the pure
compiler's resolution facts.

| Resource | Bound and refusal |
| --- | --- |
| Frame headers | 8,192 bytes; ASCII CRLF lines and exactly one decimal Content-Length; malformed/truncated frames close the session |
| Frame bodies and replies | 1,048,576 bytes; strict UTF-8 JSON objects, unique keys and finite numbers; malformed JSON receives a parse error and valid non-message JSON an invalid-request error |
| JSON nesting | 64 containers, counted outside strings before decoding; over-budget input closes the session |
| Documents | 16 open documents, each at most the pure producer's 65,536 UTF-8 bytes; URI at most 4,096 UTF-8 bytes |
| Changes | At most 64 sequential edits per notification; every intermediate text must fit the document bound; an empty batch advances a synchronized document's version without changing its text |
| Diagnostic output | One producer error per document; message at most 4,096 characters; include version and snapshot identity, never an acceptance claim |
| Work and concurrency | One synchronous check at a time, isolated worker timeout 5 seconds; no queued/background work or late publication |

Unsupported language constructs receive the producer's explicit unsupported
diagnostic. An empty diagnostic list can reflect a successful check, a close,
or a refused update that cleared earlier diagnostics.
Every reply, including initialization and errors, must fit the frame bound.
An oversized initialization result returns RequestFailed without initializing the
session. Error replies retain correlation when a bounded refusal can carry the
request ID; if even the shortest correlated refusal cannot fit, return a bounded
RequestFailed with null ID. Either refusal leaves the session usable for later
bounded requests.
Cancellation has no outstanding asynchronous work to cancel; it cannot undo a
published notification. A worker timeout produces a diagnostic for that snapshot.
Invalid document notifications clear diagnostics for the affected open document,
are logged and leave overlays unchanged.
Save and invalidation cannot republish diagnostics for a refused edit's old text;
a valid full replacement or close/reopen restores synchronization. A ranged edit
cannot use a desynchronized overlay; a change batch must begin with a full
replacement before any subsequent ranged edits can restore synchronization.

## Pure navigation increment

Navigation uses declaration identities, types and occurrences from a complete
pure check. Hover shows plain-text signatures or types, labeled as prototype
information. Go to definition selects the declaration's identifier.
References stay within the document and honor `includeDeclaration`.
Document symbols list functions, parameters, constants and locals in source
order. Distinct bindings have distinct identities, even in sibling branches.
Identifier ranges are half-open and exclude surrounding comments, punctuation
and whitespace.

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

Hover includes directly attached `///` documentation as plain text, up to
8,192 UTF-8 bytes. Inspection rejects missing or forged documentation and facts
that belong to another source snapshot.
[Documentation comments](authoring-tools.md#documentation-comments)

## Authoring hints

`textDocument/inlayHint` shows `: Nat` or `: bool` at the end of an inferred
local identifier wholly inside the requested range. The server takes the type
from the compiler. Hints omit parameters, constants and explicitly typed
bindings and carry no edits. Constants appear in the outline with symbol kind
14. The producer checks their static values before publishing facts.
[Hint fixtures](../../tools/tests/test_holdfast_lsp_hints.py) · [Wider editor contract](tooling-protocols.md#language-server-protocol)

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

Opening parentheses and commas trigger signature help. The server uses a
bounded delimiter pass over concrete tokens to find the innermost checked call
at the cursor. It shows the resolved signature, parameter names and `const`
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
on Ubuntu 26.04 ARM64 to exercise Neovim 0.11.0 and GNU Emacs 30.2 with Eglot
on unsaved Unicode buffers. The qualification checks edit application,
declaration lookup after renaming, stale-version refusal and preservation of
parameter bindings and on-disk source. Vim checks refusal when the client
cannot apply versioned document changes. Workspace-wide rename remains open.
[Pinned clients](../../THIRD-PARTY.md#independent-editor-clients)

## Acceptance and remaining qualification

Run `python tools/run.py holdfast-lsp --qualify-clients` to check the advertised
pure editor features in Neovim 0.11.0 and Vim 9.1.2141 with the pinned
`yegappan/lsp` plugin. The qualifier checks wire transcripts and editor state,
including full and incremental change delivery. Use `--output FILE` to save
its schema-2 report.
[Client qualifier](../../tools/toolchain/lsp_clients.py) · [Behavioral controls](../../tools/tests/test_holdfast_lsp_clients.py) · [Wider requirements](tooling-protocols.md#qualification-and-delivery)
