# HoldFast browser playground

## Scope and launch

Open the [hosted playground](https://symbiogenesis.github.io/HoldFast/) for a
browser-only preview. Launch `python tools/run.py holdfast-playground` to use the
native compiler, then open the printed loopback URL. The command runs in WSL on
Windows. On Linux use `python3`. Use `--port 0` for an available port and
Ctrl+C to stop the server.

<a id="single-source-unification-and-worker-efficiency"></a>

The hosted and local pages share [index.html](../index.html),
[app.mjs](../app.mjs) and [style.css](../style.css). They load pinned Monaco
assets from jsDelivr and fall back to a plain-text editor if those assets fail.
Authored source is evaluated in the browser or sent to the authenticated
loopback service. [Browser editor asset terms](../../THIRD-PARTY.md#browser-editor-assets)

## Language guides and discovery

The playground links to guides for [borrow checking](../borrow-checking/index.md),
[graded types](../graded-types/index.md), [dependent types](../dependent-types/index.md),
and [formal verification](../formal-verification/index.md). The guides show
HoldFast source and link to native checks or browser exercises. Links with
`?example=<id>#playground` open an example from the editor's catalog. Unknown
IDs open the default example.

The [Pages workflow](../../.github/workflows/pages.yml) builds and publishes
standalone HTML from the tracked Markdown under `docs/` and the
[project plan](../../PLAN.md). The [documentation index](../README.md) lists
guides, references, and tool contracts. Generated pages use the shared
playground styles, render without JavaScript, and link to the Markdown source
on GitHub. The build preserves explicit anchors and maps relative links to
other published Markdown files to their site URLs.

Use relative Markdown links when editing an article. Keep existing explicit
anchors when renaming a heading. A guide can set its page title and search
description using the `seo-title` and `description` comments before its first
heading. Label HoldFast code fences `hf`. The build highlights HoldFast syntax
and uses pinned Pygments for other recognized languages. Unlabeled and `text`
fences display as plain text.

Run `python tools/run.py holdfast-site --output out/site` to build a local
copy in a new directory. The native playground builds the same site on the
first page request and serves it from memory. [Tool commands](../../tools/README.md#commands)

The generated sitemap lists the public canonical URLs. Example URLs share
the home page's canonical URL.

After a Pages deployment, fetch the [public sitemap](https://symbiogenesis.github.io/HoldFast/sitemap.xml)
and verify that it and each listed URL return HTTP 200. Check that each page's
canonical URL matches the sitemap entry before submitting the sitemap in the
Search Console URL-prefix property for `https://symbiogenesis.github.io/HoldFast/`.
A `robots.txt` file would be read at the host root, above the project's Pages
directory. [Sitemap submission](https://developers.google.com/search/docs/crawling-indexing/sitemaps/build-sitemap#submit-your-sitemap-to-google) ·
[Crawler file location](https://developers.google.com/crawling/docs/robots-txt/robots-txt-spec#file-location-and-range-of-validity)

Use [URL Inspection](https://support.google.com/webmasters/answer/9012289) to
check crawl and canonical selection for each guide. Use the
[Performance report](https://support.google.com/webmasters/answer/7576553) to
compare impressions, clicks, and average position for each page and query,
including `borrow checking`, `graded types`, `dependent types`, and
`formal verification`.

## Dependent mathematics increment

The native service uses the cached Menhir surface parser and the
[mathematical elaborator](elaboration-prototype.md) to check the complete
buffer (including `distinct` wrappers, `|>` / `$` pipelines, `using` resource
scopes, and `effect` set / `effects (...) { ... }` confinement blocks). It displays Gallina from the pure compiler when that compiler also
accepts the buffer, and from the mathematical elaborator otherwise. The hosted
page shows pure Gallina for the pure profile and an evaluation preview with
located unchecked claims for wider source; WebAssembly GC and the Component Model
remain a separate candidate [hosted application target](../language/application-profile.md)
rather than replacing the browser evaluator. Interface constraints require the
native compiler. Each playground compiles one buffer. To resolve imports from
other HoldFast files, use the [locked package builder](elaboration-prototype.md#locked-mathematical-packages).

The console checks a closed expression in the source context and returns a
`Nat` or `bool` compile-time value. For example, with
`public Nat Square(Nat x) => x * x;`, evaluate
`At(VCons(Square(7), VNil<Nat>()), FZero<0>())` to get `49`. The native
worker checks that the expression forms exactly one synthetic typed constant
initializer. It refuses declaration injection, runtime dependencies and
exhausted evaluation budgets. Kernel acceptance requires separate replay.
[Replay command](elaboration-prototype.md#commands-and-acceptance)

## Browser behavior

The page offers examples, live diagnostics, source editing, Gallina output and
a compile-time console. It also offers explicit downloads of the buffer and
successful Gallina output. Editing invalidates output and downloads along with
old diagnostics and inspection. Asynchronous replies bind the source and
connection, and console replies also bind the expression and result type.

The local Problems panel highlights each [named goal](elaboration-prototype.md#named-goals)
and shows its status, expected type and available context. An inline assertion
that remains unproved has an unresolved marker at `assert`. The marker shows
the proposition and available local facts, and gives the search limit when it
was reached. An edit to a premise withdraws the previous result even when the
assertion text is identical. The native service
checks its prepared parser, bytecode interpreter, Python executable and
mathematical frontend inputs around each compile or evaluation. The connected
page checks that generation every three seconds. A dependency change clears
the diagnostics and output and expires pending replies. Restart the local
service to prepare a changed compiler.

Lexical highlighting uses a syntax-only Monarch projection. For sources with
pure editor support, the page synchronizes versioned overlays with a separate
LSP session. Formatting returns an edit for the requested buffer version.
Hover, definition, references, symbols, inlay hints and semantic tokens use
the [pure language server's capabilities](lsp-prototype.md). Source-derived
text is rendered as text. Monaco failure leaves compile and evaluate available.

## Local transport

The server binds IPv4 loopback and checks the exact Host and any supplied
Origin. It serves the site files generated at launch from an in-memory
allowlist and applies no-store, no-referrer and framing protections. The
startup URL carries a random bearer token in its fragment. The page removes
the fragment and sends the token on every same-origin API request. The
service accepts source text, with no client selection of executables or disk
paths.

Send API requests as UTF-8 JSON POSTs with `Content-Type: application/json`
and `Authorization: Bearer TOKEN`.

| Path | Request | Successful response |
| --- | --- | --- |
| `/api/session` | `{}` | `{ "session": "opaque-id" }` |
| `/api/compiler-generation` | `{}` | Prepared compiler input digest `generation` and Boolean `current` |
| `/api/close` | `{ "session": "opaque-id" }` | `{ "closed": true }` (idempotent) |
| `/api/lsp` | `{ "session": "opaque-id", "message": LSP_OBJECT }` | `{ "messages": [LSP_OBJECT] }` |
| `/api/compile` | `{ "source": "UTF-8 text" }` | `ok`, `sourceHash`, `module`, `gallina`, `editorServices`, `findings` |
| `/api/evaluate` | `{ "source": "UTF-8 text", "expression": "text", "valueType": "Nat or bool" }` | `ok`, `sourceHash`, `valueType`, `value` (decimal or Boolean text) |
| `/api/authoring` | `{ "source": "UTF-8 text" }` | `ok`, `sourceHash`, `findings`, `bindingPreview` |

Compiler refusals return `ok: false`, the source hash, and an `error` object
with `kind`, `message`, `line` and `column`. Compile refusals also return
`editorServices`. Position fields use one-based compiler coordinates.
Named-goal refusals carry an ordered `goals` array. Its entries have
`name`, `line`, `column`, `status`, nullable `expected` and `context`.
An unresolved inline assertion can carry `assertionGoal` with `status`,
`expected` and `context`. Its location comes from the `error` object and
identifies the `assert` keyword. The goal stays `unresolved` when the error
kind is `limit`.
Compile and evaluation replies carry the prepared input digest in the
`X-HoldFast-Compiler-Generation` header.
Expression diagnostics identify expression context. Transport refusals use
an unsuccessful HTTP status and an `error` string.

A finding has `code`, `message`, `line` and `column`. Compilation returns
[mathematical lint findings](authoring-tools.md#lint-policy) in source order,
with at most 8,192 entries. Malformed, unordered, duplicate or oversized
findings fail result validation. Advisory findings do not prevent Gallina
output.

The server handles requests sequentially and bounds HTTP read time, request
and response sizes, open sessions and idle lifetime. Closing or reconnecting
releases the preceding session. Isolated compiler workers have bounded input,
output and time. The server validates request shapes and checks the prepared
parser and response bindings before publishing compile and evaluation results.
[Server](../../tools/toolchain/playground.py) · [Worker](../../tools/toolchain/playground_worker.py)

## Authoring and inspection increment

The authoring check reports the pure naming, documentation and Boolean
comparison lints. It can return a candidate with explicit `let` bindings for
bare typed declarations. Checking preserves the buffer, and applying the preview
is an explicit editor action. Static formatting checks
token and comment preservation, documentation attachment and idempotence
before returning an edit. The outline and symbol inspector show plain-text
hover and resolved references for the current overlay, with exact UTF-16
navigation ranges. [Authoring contract](authoring-tools.md)

## Extended expression examples

The examples and console exercise Boolean logic, comparisons, guarded natural
subtraction and `Nat.SaturatingSub`. [Pure expressions](pure-prototype.md#extended-pure-expressions)

## Division and remainder examples

The arithmetic example exercises grouping, precedence and guards for natural
division and remainder. The guard establishes a nonzero divisor before the
operation runs.
[Operation semantics](pure-prototype.md#natural-division-and-remainder)

## Acceptance

The [published page controls](../../tools/tests/test_holdfast_playground_search.py)
check routes, canonical URLs, the sitemap, internal links and fragments, and
code rendering.
The [HTTP controls](../../tools/tests/test_holdfast_playground.py) exercise
authentication, session isolation, real editor requests, bounded failures
and stale-result handling. The
[mathematical controls](../../tools/tests/test_holdfast_playground_math.py)
exercise compile/evaluate, injection refusal, response validation and the
browser assets. They check a proof through the native HTTP worker with
sufficient and exhausted search budgets, a changed premise, and an explicit
repair under the same limit. Rocq independently replays the emitted assertions.
The controls require every built-in example to pass the browser and
native mathematical lints, as well as the pure authoring lints where the pure
compiler supports the example. Browser interaction and independent editor
interoperability use their own checks. [Local validation](../../AGENTS.md#tool-execution-and-validation) · [Editor qualification](lsp-prototype.md#acceptance-and-remaining-qualification)
