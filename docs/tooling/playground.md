<!-- seo-title: HoldFast Playground setup and local compiler guide -->
<!-- description: Run the HoldFast Playground in a browser or with the native compiler. Explore editor setup, compile and evaluation modes, and proof diagnostics. -->

# HoldFast browser playground

## Scope and launch

Open the [hosted Playground](https://symbiogenesis.github.io/HoldFast/) for
**Browser** mode. It runs entirely in the browser. For **Local compiler**
mode, install the [native toolchain](../../tools/README.md#native-tooling),
run `python tools/run.py holdfast-playground` from the repository root and
open the printed URL. The page sends source to the authenticated loopback
service. Windows runs the compiler in WSL. Use `python3` on Linux or in WSL.
Add `--port 0` to choose an available port. Press Ctrl+C to stop the service.

<a id="single-source-unification-and-worker-efficiency"></a>

The hosted site includes Monaco. To use the same editor locally, run
`python tools/run.py holdfast-site --prepare-monaco` before starting the
service. It verifies the input archives and builds the editor module,
stylesheet, font and worker into a cache shared with WSL. Both pages serve
the assets from their own origin and fall back to a plain-text editor if the
bundle is missing or fails to load.
[Shared HTML](../index.html) · [Script](../app.mjs) · [Styles](../style.css) ·
[Browser editor asset terms](../../THIRD-PARTY.md#browser-editor-assets)

## Use the playground

1. Choose an example, select [New program](../index.html?example=new#playground)
   for an editable module, or paste a complete module into the editor.
2. In **Console**, enter an expression and select **Run**. The Console
   selects **Result type** for recognized direct calls. For other expressions,
   choose `Nat` or `bool` yourself. You can override the selection before
   running a call. A suggestion fills both fields and runs immediately.
3. Select **Compile** to see the translation or preview in **Gallina**. A
   compiler refusal opens **Problems** with the diagnostic. Select a located
   diagnostic to move the editor to its source position.

On narrow screens, **Hide source** makes more room for the Console.
**Show source** and links to source positions reopen the editor.
Running a call brings its result into view.

### Save and recover edits

**Save** downloads the current source as `playground.hf`. After editing,
select **Keep draft in this tab** to store a copy of the source, expression
and result type in the browser's session storage for that example. On reload
or when you choose the example again, select **Restore** to load the draft or
**Discard draft** to delete it. In Local compiler mode, restoring sends the
source to the loopback compiler for checking.

Clear the checkbox to remove the stored copy. Reverting to the original
example also clears an active draft. Switching examples updates the address
with the example name. It never adds your source or expression. The page
requests a warning before you leave with edits you haven't downloaded.
Browsers can suppress this warning or disable storage. Download your file
before closing the tab.

### Adjust a call

In Browser mode, open the [division example](../index.html?example=division#playground).
After the source check, **Function** shows `Groups`. Set `count` to `20` and
leave `size` at `5`. Select **Run** to see `4`. Switch to `Leftover` and run
again to see `0`. The picker keeps arguments whose names and types match.
It starts other arguments at `0` or `false`.

When you edit a module, the Console removes the example's suggestions.
After the source check it offers calls to up to four eligible functions
without declared preconditions. If the original default no longer fits,
the Console can fill in a new call. It preserves expressions you entered
and inputs you copied from Problems.

The picker uses public functions and definitions with bodies, no generic
parameters, `Nat` or `bool` results and ordinary or `const` parameters of those
types. In a [browser preview](#dependent-mathematics-increment), these are
the declared types. Proof obligations remain unchecked. Direct calls using
decimal and Boolean literals show editable fields, including a checkbox for
each Boolean. You can still type a more complex expression in **Expression**.
For Local compiler mode the picker needs a pure module the browser can parse.

Some [examples](../app.mjs) also supply sliders. To go beyond a slider's
range, type the exact decimal value in its number field. The ranges apply
only to the unedited example. They impose no bounds on the program.
Editing an argument updates the expression and clears the previous result.
**Run** uses the same evaluator and limits as a typed expression.

<a id="language-guides-and-discovery"></a>

## Documentation and discovery

The [Playground documentation directory](../index.html#specifications) and
[full documentation index](../README.md) group guides and reference documents by
subject. The guides pair HoldFast source with native checks or browser
exercises. `?example=<id>#playground` selects a catalog example and falls back
to the default for unknown IDs.

Pages publishes tracked Markdown under `docs/` and the plan as standalone
HTML with shared styles and source links. It preserves explicit anchors,
rewrites relative links to published routes and renders without JavaScript.
[Workflow](../../.github/workflows/pages.yml) · [Plan](../../PLAN.md) · [Documentation index](../README.md)

The site publishes a [Markdown overview](https://symbiogenesis.github.io/HoldFast/index.md)
for the homepage and an `index.md` copy alongside each generated HTML article.
The overview includes a complete runnable example and explains what Browser,
Local compiler, and Rocq replay each check. Both formats resolve links to the
published routes. Each HTML page links to its Markdown companion and advertises
it with `rel="alternate"`. Each page also points to the curated `llms.txt` index
with `rel="describedby"`. The index links directly to the Playground overview
and Markdown documentation.
[Agent index](https://symbiogenesis.github.io/HoldFast/llms.txt) ·
[llms.txt proposal](https://llmstxt.org/)

Use relative links and keep explicit anchors when renaming headings. Write a
page-specific summary in a `description` comment before the first heading.
Use a `seo-title` comment there if the heading needs context in search results.
The [site builder](../../tools/toolchain/site.py) adds the HoldFast name to
titles that omit it. It generates the visible breadcrumb links and their
[structured data](https://developers.google.com/search/docs/appearance/structured-data/breadcrumb)
from the same path through the documentation index.

The initial HTML includes the examples, tour and documentation links.
Their visibility is independent of scroll position and JavaScript.
The editor workspace uses `data-nosnippet` to keep its
controls and transient diagnostics out of Google search snippets. The pages
allow large image previews.
[Search preview controls](https://developers.google.com/search/docs/crawling-indexing/robots-meta-tag)

Label HoldFast fences `hf` for custom highlighting. Pinned
Pygments handles other recognized languages. Unlabeled and `text` render plain.

Build into a new directory with `python tools/run.py holdfast-site --output out/site`.
To reproduce the Pages artifact, prepare Monaco and add `--require-monaco --minify`
to the build command. The builder uses the pinned esbuild to minify the app, its compiler
modules and both assembled stylesheets. It compacts HTML indentation after rendering each
page, preserving code examples and the embedded license notice. The native
playground builds on first request and serves from memory.
[Tool commands](../../tools/README.md#commands)

With the bundle prepared, check the editor in an installed Chromium or Edge.

```text
python tools/run.py holdfast-site --smoke-browser PATH --browser-sha256 SHA256
```

The smoke check serves the generated site under a Pages-style subdirectory.
Fresh sessions verify that the homepage and direct Playground link show
syntax highlighting before any interaction. The example link and failed
download tests check that an early edit, selection and focus survive startup.
The check also verifies that editor assets transfer once and that Monaco
exchanges messages with its worker. A test hover checks that Monaco retains
bold text and strips an unsupported HTML element. The narrow plain-text
session checks result visibility and collapses and reopens the editor. Each session checks
section visibility before scrolling, compiles and evaluates
the default example using same-origin assets and checks the featured
examples against the homepage. [Smoke harness](../../tools/toolchain/playground_browser.py)

The sitemap lists public canonical URLs. Example URLs share the home canonical.

After deployment, verify HTTP 200 for the sitemap and every listed URL. Match
each page's canonical URL to its sitemap entry, then submit in the Search
Console URL-prefix property for `https://symbiogenesis.github.io/HoldFast/`.
Search engines read `robots.txt` above the project directory, at the host root.
[Public sitemap](https://symbiogenesis.github.io/HoldFast/sitemap.xml) ·
[Sitemap submission](https://developers.google.com/search/docs/crawling-indexing/sitemaps/build-sitemap#submit-your-sitemap-to-google) ·
[Crawler file location](https://developers.google.com/crawling/docs/robots-txt/robots-txt-spec#file-location-and-range-of-validity)

Check each guide's crawl and canonical selection in URL Inspection. Compare
impressions, clicks and average position by page and query in the Performance
report, including `HoldFast programming language`, `HoldFast tutorial`,
`borrow checking`, `graded types`, `dependent types` and `formal verification`.
[URL Inspection](https://support.google.com/webmasters/answer/9012289) ·
[Performance report](https://support.google.com/webmasters/answer/7576553)

## Dependent mathematics increment

**Browser** checks [pure modules](pure-prototype.md#source-fragment) in
declaration order and translates them to Gallina. A pure type, name or
required-static error stops compilation. The Console evaluates pure
expressions against the same checked declarations. Wider syntax and
unresolved mathematical builtins use the mathematical preview. If a
module declares its own `Succ`, calling it before that declaration is a
name error. The editor can highlight an unfinished block while you type.
Compile and Run require its closing brace.
Both paths use the [shared scalar rules](tooling-protocols.md#portable-scalar-rules).

The [preview checker](../compiler/math-check.mjs) visits both branches,
short-circuited operands, match arms, loops and contracts without choosing
sample arguments. It checks names, binding scopes and known types. For
example, a numeric return in a Boolean function is an error even if it
appears only when the argument equals 37. The checker leaves unknown types
and symbolic indices to the native elaborator. It cannot establish general
arithmetic preconditions, exhaustive nested patterns or proof validity.

Properties use the names in scope at their declaration. A record property
also sees its receiver and fields. A caller's local variables cannot change
the result. A constant in a vector length constrains the argument. The
preview can infer a missing length only for a declared `Nat` index parameter.

The preview treats [UTF-8 literals](elaboration-prototype.md#values-and-control-flow)
as vectors of bytes. For example, `"é".Count` is `2` and
`At("é", FZero<1>())` returns the first byte, `195`.

The [evaluator](../compiler/math-eval.mjs) follows a concrete path when you
run a call. Compilation can also reduce closed definitions and assertions
without supplied arguments. A false closed assertion can stop the preview.
A successful preview shows the locations of unchecked proof obligations
and supplies no Gallina translation.

Browser mode can update a local `var`. It cannot write back to a caller's
storage, so it refuses to evaluate calls that use
[`ref` or `out`](../language/reference.md#loans-and-parameter-modes).
Use **Local compiler** to check those calls.

When the Console lists unchecked proofs, follow the count to **Problems**.
The claims appear alongside any warnings. Select one to visit its declaration.
For example, [grid offsets](../index.html?example=grid#playground) returns
`19` for `Offset(2, 3, 4, 8)`. Try `Offset(2, 8, 4, 8)` to see which
requirement fails. The column must be smaller than the width, and `8 < 8`
is false. Follow the source link or run the suggested call with column 7.
For direct literal calls the browser can suggest changing one natural
number if that change passes a replay within the remaining evaluation budget.
To check the claims on a saved module, [verify it with Rocq](testing.md#verify-claims).

**Local compiler** parses the full buffer with Menhir and runs the mathematical
elaborator, including its checks for contracts, loans, natural usage grades
and interface constraints. Use this mode to check the supported concise
authoring forms. It shows the pure translation when available and the
elaborator's Gallina otherwise. Kernel acceptance requires replay in Rocq.
[Concise authoring forms](../language/surface-grammar.md#concise-syntax-refinements) ·
[Mathematical elaborator](elaboration-prototype.md) ·
[Source and proof qualification](../formal-verification/index.md#kernel-replay)

The playground compiles one buffer. Use the locked package builder for imports
from other files. The hosted application target has its own runtime contract.
[Locked packages](elaboration-prototype.md#locked-mathematical-packages) · [Application profile](../language/application-profile.md)

With the default example loaded, set the console result type to `Nat` and run
`At(VCons(Square(7), VNil<Nat>()), FZero<0>())` to get `49`. The native
worker requires exactly one synthetic typed constant initializer and refuses
declaration injection, runtime dependencies and budget exhaustion.

## Browser behavior

Monaco starts loading when the page opens and highlights the initial example
automatically. You can type in the text area while it loads. Monaco keeps
your text, selection and focus. If the download fails, the text area stays
usable.

The editor updates diagnostics as you type. Edits clear results for the old
source, including diagnostics, inspection, console results and the downloadable
Gallina translation. Replies bind source and connection. Console replies also
bind the expression and result type.

In Browser mode, a failed `Nat` subtraction, division or remainder check
in a pure function can show a counterexample. The browser evaluates
the function from entry, following local bindings, calls to earlier
functions, branches and short-circuit conditions. It reports a call only
when evaluation reaches and fails at the same operation. For example,
[changing the guard in Groups](../getting-started/index.md#see-how-holdfast-prevents-division-by-zero)
shows which test passed before the zero divisor. The browser tries at
most 128 assignments to up to eight parameters, sharing 4,096 evaluation
steps across trials. When a scan of up to 128 syntax nodes covers the
whole body, the browser fixes unused arguments at `0` or `false` so it
can try more values for the others. Every reported call still includes
all the arguments. It shows up to eight active guards. When search
finds no example the original compiler refusal still applies.

When **Problems** shows a failing call, **Try this input** copies the call and
its declared result type into **Console** without running it. Repair the source
and select **Run** to evaluate the saved expression. Editing the source clears
the diagnostic and its action immediately. The input stays in the Console
as editable text. A successful evaluation checks that one call.

In **Local compiler** mode, **Problems** shows the goal's position,
status, expected type and context. A failed clause can also show
[which values made the comparison fail](tooling-protocols.md#standalone-clause-diagnostics).
The local compiler uses the default search budget without an external solver.

Unproved assertions are marked at `assert` with their proposition, local facts
and exhausted search limit when applicable. When a single guard line changes
above an unchanged assertion, the panel can show branch facts lost since the
previous successful check. The earlier facts are labeled as history and the
current assertion stays unresolved. Premise edits invalidate the result even
for identical assertion text. The service checks the [native parser and its libraries](parser.md#ordinary-build-cache),
Python and mathematical frontend inputs around compile and evaluate.
The page polls that generation every three seconds. Dependency changes clear
diagnostics and output and expire pending replies. Restart to prepare the changed
compiler. [Named goals](elaboration-prototype.md#named-goals)

Monarch supplies lexical highlighting. A separate pure LSP session syncs
versioned overlays for hover, definition, references, symbols, inlay hints and
semantic tokens. Choose **Type and argument hints** to see inferred local types
and parameter names. In Monaco, open Code Actions on a checked call for
**Add argument names** or on a misspelled name for a
[checked spelling suggestion](lsp-prototype.md#authoring-hints).
Formatting and code actions return versioned edits. Source-derived content
renders as text. Compile and evaluate survive Monaco failure.

### Repair an inline assertion

In the local Playground, replace the editor contents with the
[proof repair example](../../examples/proofs/ProofRepair.hf) and select **Compile**.
Once the check succeeds, replace `enabled && Flip(Flip(flag)) == flag` with
`enabled` in the guard of `EnabledFlag`. Leave the assertion as written.
Compile again and read the assertion's current context in **Problems**. The
earlier branch fact from the conjunction appears below it as history.

Change the assertion to `assert Flip(Flip(flag)) == flag by DoubleNegation(flag);`
and compile again. The lemma proves double negation by cases, so the check
succeeds under the shorter guard and the history clears. The diagnostic-session
control replays the saved repair in Rocq with proof search off.
[Replay control](../../tools/tests/test_holdfast_diagnostic_session.py) ·
[Fedorin on proof repair](https://danilafe.com/blog/verifiable_language/#proof-repair)

## Local transport

The server binds IPv4 loopback, checks exact Host and any supplied Origin,
and builds an in-memory site-file allowlist at first request. It applies
no-store, no-referrer and framing protections. The page removes the startup
URL's random bearer token fragment and sends the token on every same-origin API
request. Clients supply source text only, with no executable or disk path selection.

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

Successful compile replies can include `checkedAssertions`, an ordered list of
inline assertion locations and contexts. Entries have `line`, `column`,
`expected` and `branchFacts`. Positions use one-based compiler coordinates.
The list is advisory and can omit locations that exceed diagnostic limits.

Compiler refusals return `ok: false`, the source hash, and an `error` object
with `kind`, `message`, `line` and `column`. Compile refusals also return
`editorServices`.
Named-goal refusals carry an ordered `goals` array. Its entries have
`name`, `line`, `column`, `status`, nullable `expected` and `context`.
An unresolved inline assertion can carry `assertionGoal` with `status`,
`expected`, `context` and optional `branchFacts`. Its location comes from the
`error` object and identifies the `assert` keyword. The goal stays `unresolved`
when the error kind is `limit`. A loan or cleanup refusal can carry
`loanConflict` with `conflictSpans` (pairs of UTF-8 byte offsets) and
`exitObligations` (descriptions of checks still required on exit).
[Loan diagnostics](../language/loan-analysis.md#using-the-diagnostic)

HTTP 200 compile and evaluation replies, including compiler refusals, carry
the prepared input digest in the `X-HoldFast-Compiler-Generation` header.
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

For supported pure source, select **Format** to apply canonical layout,
**Inspect** to see symbols and references, or open the style panel to check
naming, documentation and Boolean comparisons. A style check can preview
explicit `let` bindings for bare typed declarations. If adding `let` restores
pure syntax, **Check style** stays available after the syntax error. Format and
Inspect wait for a supported buffer. Review the checked candidate and select
**Apply preview** to edit the buffer. Editing or reconnecting clears the preview.
Findings point to the original buffer until you apply the preview.
Use **Tools** to undo the latest tool edit. Formatting checks token and
comment preservation, documentation
attachment and idempotence before returning an edit. The inspector uses exact
UTF-16 ranges for navigation.
[Authoring contract](authoring-tools.md)

## Extended expression examples

The examples and console exercise Boolean logic, comparisons, guarded natural
subtraction and `Nat.SaturatingSub`. [Pure expressions](pure-prototype.md#extended-pure-expressions)

### Search a vector by position

In [Indexed vector loops](../index.html?example=iteration#playground),
`Find(Samples(), 7)` returns `1`, the first matching position in
`[3, 7, 7]`. Try `Find(Samples(), 9)` to get `3`, the length of the vector.
The browser evaluates the collection once and binds a read-only element
and zero-based position for each iteration. The loop can return early or
update a local `var`. Use the native compiler for exclusive element loans,
[span access and restoration](../language/loan-analysis.md#indexed-collection-iteration).

### Distinguish two frame errors

In [Frame sizes and typed errors](../index.html?example=frames#playground),
`Fits(254, 1)` returns `true`. The payload and header fit in 255 bytes.
Try the two `Size` comparisons to see which `Err` case a caller can match.
With a payload of 255, adding the header makes the frame too large. A
payload of 256 is already too large before the addition. This example
uses a tuple of natural numbers. The [native frame client](elaboration-prototype.md#encoding-a-field)
uses checked integer conversions and propagates errors with `?`.

## Division and remainder examples

The arithmetic example exercises grouping, precedence and guards for natural
division and remainder. The guard establishes a nonzero divisor before the
operation runs.
[Operation semantics](pure-prototype.md#natural-division-and-remainder)

## Acceptance

The [published page controls](../../tools/tests/test_holdfast_playground_search.py)
follow HTML links from the homepage to every canonical page. They check the
sitemap, titles, descriptions, breadcrumb markup, example IDs, fragments,
code rendering and Markdown discovery and link resolution.
The [HTTP controls](../../tools/tests/test_holdfast_playground.py) exercise
authentication, session isolation, real editor requests, bounded failures
and stale-result handling. The
[mathematical controls](../../tools/tests/test_holdfast_playground_math.py)
exercise compile/evaluate, injection refusal, response validation and the
browser assets. They check a proof through the native HTTP worker with
sufficient and exhausted search budgets, a changed premise, and an explicit
repair under the same limit. Rocq independently replays the emitted assertions.
The browser control checks historical facts across a guard edit, and clears the
comparison after a dependency change or an edit outside that guard.
It exercises signature selection, named arguments, exact numbers beyond the
slider range, stale replies and a failing call through guard repair and rerun.
The controls require every built-in example to pass the browser and
native mathematical lints, as well as the pure authoring lints where the pure
compiler supports the example. Browser interaction and independent editor
interoperability use their own checks. [Local validation](../../AGENTS.md#tool-execution-and-validation) · [Editor qualification](lsp-prototype.md#acceptance-and-remaining-qualification)
