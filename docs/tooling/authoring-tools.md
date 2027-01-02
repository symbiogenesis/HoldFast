<!-- description: Format HoldFast code, attach documentation comments, run the linter, and preview checked edits for Boolean comparisons and bitwise expressions. -->

# HoldFast formatting, documentation and lints

Both compilers offer formatting and advisory lints. Checked formatting requires
accepted source. Editor formatting and `holdfast-parser fmt --syntax-only`
require a complete supported syntax tree.
[Pure compiler](pure-prototype.md) · [Mathematical compiler](elaboration-prototype.md) ·
[Surface grammar](../language/surface-grammar.md)

## Common style

- Indent four spaces. Use LF and one terminal newline. Put each block brace
  and `else` on its own line, except for a comment-free empty
  [lemma or theorem proof](../language/reference.md#proof-mode), which
  stays on one line as `proof {}`. Separate top-level declarations by one
  blank line and attach documentation directly above its declaration.
- Use one statement per line, with spaces around binary operators and after
  commas and control keywords. Omit space before call parentheses and inside groups.
  Preserve return blocks and expression bodies as authored. Prefer unsuffixed
  literals where the [checked context](../language/first-release.md#contextual-inference)
  uniquely determines their type. Keep explicit widths where they resolve
  ambiguity or communicate a chosen representation.
- In a [calculation](../language/surface-grammar.md#assertions-and-calculations),
  put the starting operand and each step on separate lines. Indent them
  equally and put a space after each leading comparison operator.
- Use PascalCase for public functions, constants and user-defined types and
  camelCase for parameters and locals. Naming is a suppressible lint. Formatters
  preserve all names, including primitive, lifetime, grade and foreign names.
- Indent each contract on its own line before the body. A short expression-bodied
  function can keep its sole `~>` clause on the signature line, as in
  `public u32 Step() ~> none => 1u32;`. Wrap a long effect list at commas,
  indenting continuation entries one level. Long signatures and calls may
  wrap at argument boundaries with one extra indentation level.
  Width is advisory. Keep ownership, loan, effect and proof annotations visible
  in authored order.
- Preserve token spellings, literal representations, comments and documentation
  contents. Do not sort imports, declarations or arguments, insert conversions,
  change parentheses or synthesize proof, resource or disposal operations.

```hf
module Example;

/// Sets the configured capacity.
public const Nat Capacity = 1_024;

/// Scales a count by the configured capacity.
public Nat Scale(Nat count)
{
    return count * Capacity;
}
```

## Numeric separators

Put a single `_` between digits of the same base, as in `1_024` or `0xFF_00`.
The [lexer](../../tools/toolchain/parser/lexer.mll) rejects `1__024`,
`0x_FF` and `10_u8`. Only digits count toward the literal limit.
Formatters retain the spelling. See [literal types and suffixes](../language/first-release.md#primitive-semantics)
and the [pure decimal subset](pure-prototype.md#source-fragment).

## Documentation comments

Consecutive `///` lines directly above a declaration attach as documentation.
A blank line, ordinary comment or token breaks attachment. Unattached lines
remain comments. Presentation strips `///` and at most one space. Formatting
preserves attachment and comment contents, with original source and positions
retained for display.

Pure hover shows attached documentation for resolved public functions and constants
at declarations and references. It renders bounded plain text, including XML-like
content. Documentation has no semantic or proof authority.
[LSP projection](lsp-prototype.md#pure-navigation-increment)

### Checked examples in Markdown

Mark a complete pure module with `holdfast-check` to require a successful
translation. To check an example call, put a comment such as
`// expect Nat Runtime(1) => 32` on its own line inside the fence.
The [pure evaluator](pure-prototype.md#source-fragment) checks the expression
against the given type in that module and compares the result with the
written value. Use a decimal natural without separators or leading zeros,
or `true` or `false` for `bool`. Each example can check up to eight results.
Each check covers just the written expression.

Use `holdfast-reject syntax`, `holdfast-reject name` or `holdfast-reject type`
for refusals. The gate checks the expected verdict and locates discrepancies.
Append a [rule ID](tooling-protocols.md#package-owned-acceptance-cases)
to distinguish failures in the same category. For example, a type error
in the return value alone cannot satisfy this example.

```holdfast-reject type refinement.nonzero-divisor
module UnsafeDivision;
public Nat Groups(Nat count, Nat size) => count / size;
```

Use ordinary fences for fragments and illustrations. Keep minimized generated
failures as replayable regressions in the owning tests.
[Pure compiler](pure-prototype.md#source-fragment)

## Offline library reference

Build a searchable copy of the [standard library](../../stdlib/README.md)
from the checkout with the
[native tools](../../tools/README.md#native-tooling). Choose a new output
directory. On Linux use `python3`.

```console
python tools/run.py holdfast-parser build-reference out/library
```

Open `out/library/reference/index.html` in a browser. You can move the entire
output directory. Search and navigation work without a server, network
connection or compiler. The default build checks the examples and marks
the page as diagnostic. Add `--replay-rocq` to check the proof units with
Rocq and `rocqchk`. The [release bundle](../../tools/README.md#offline-release-closure)
includes the installer and publishes the reference under `artifacts/reference`.

- Choose **Look up a key** to find `Sequences.Search.BinarySearch`.
  Follow `LowerBound` for the sorted input requirement and
  `Settings.Lookup.FirstMatch` for a proof that earlier keys are smaller.
- Choose **Fill a buffer** for a writable span example. Inspect the
  `ensures` clause and expand the implementation to see the imported search.
- Choose **Decode bytes** to read a two-byte field. The linked
  `Client.Encoding.Transcode` example writes the opposite byte order and
  returns the untouched byte past the destination. From `Core.UInt16Codec.Transcode16Into`,
  follow `Sequences.Selection.ReversePair` to see the same byte order on a pure
  vector. `ReverseTwice` proves that two swaps restore the original pair.
- Choose **Find a proof** to see why an in-range offset stays within a
  slice. Search for `SliceIndex` to compare the model and the caller.

The [lookup exercise](../../examples/lookup/README.md) uses a separate
`settings@v1` lock for the smaller graph needed by the caller. Both
`build-reference` and the installed starter's `new` command copy the
[suite template](../../examples/lookup/holdfast.tests.template.toml)
to `holdfast.tests.toml` at the project root. The suite can then refer
to the library, harness and lock with paths inside that directory.
Run the [suite](testing.md#organize-a-suite) or just its caller proof.

```console
python tools/run.py holdfast test out/library
python tools/run.py holdfast verify out/library
```

For a release bundle, follow the
[installation instructions](../../examples/lookup/README.md#install-the-starter)
using the producer's installer and manifest digests. The installed
commands use the original locked inputs without locating a Git checkout. The
[editor check](lsp-prototype.md#diagnosing-a-failed-call-across-packages)
links a failed call to its provider.

The [catalog](../../examples/library-clients/guide/catalog.toml) belongs
to the same lock as its providers and importing examples. The
[generator](../../tools/toolchain/offline_reference.py) takes names and
spans from the checked public interface, displays the authored clauses
and [attached comments](#documentation-comments), and checks the public
inventory in both directions. Law links must point to a public lemma or
theorem. They express editorial relationships. Only the checked statements
supply proof evidence. The refusal example removes sortedness from
`Settings.Lookup.Locate`. The checker must identify the edited call and
the exact [sortedness requirement](../../stdlib/sequences/byte-sequences/Search.hf)
of `Sequences.Search.LowerBound` in the locked provider.

The bundle verifier regenerates the page from the locked sources and
compares its exact bytes. A diagnostic build with `--no-rocq` labels the
skipped replay on the page. The normal build checks the linked proof units
with Rocq and `rocqchk`. This evidence covers source contracts. The
[public library](../language/first-release.md#public-standard-library)
also has independent execution and representation requirements.

### Quick guides

Open **Quick guides** in the [offline reference](#offline-library-reference).
Each question opens a worked example. Follow its declaration link to inspect
the module, related laws and full contract. In the lookup guide the linked
example also shows the diagnostic from removing the sorting requirement.

For the same guides in a terminal with Node.js, run these commands from
the directory containing `index.html`.

```console
node search.mjs --guide
node search.mjs --guide ownership
```

Choose `ownership`, `contracts`, `proofs`, `errors` or `traps`. The generator
reads the lesson from the locked [catalog](../../examples/library-clients/guide/catalog.toml)
and takes the entire declaration from the checked source span. It rejects a
missing topic, a stale example or a guide over 24 lines of 96 characters.
The CLI verifies the same index and lock as search. The replay status refers
to the source declarations. The explanatory text is editorial.

### Search by signature and contract

In the [offline reference](#offline-library-reference), choose **Try a signature**
or paste the following query into **Search the library**.

```text
module:Sequences.Search sig:"(in Span<byte>, byte) -> usize" effect:reads requires:forall
```

Compare the two results in the [search module](../../stdlib/sequences/byte-sequences/Search.hf).
Looking for 6 in the sorted bytes 3, 8, 8 gives an insertion point of 1 with
`LowerBound`. The same lookup with `BinarySearch` returns the length, 3, to
signal a miss. Append `ensures:"result <= keys.Length"` to find the explicit
bound on `LowerBound`. Remove both contract filters to include `Find`, which
also works with unsorted input.

Combine any number of filters. Bare words search names, documentation and
displayed headers without regard to case. Filter values preserve case.
Use double quotes around values with spaces.

| Filter | Match |
| --- | --- |
| `module:Sequences.Search`, `package:byte-sequences@v1`, `kind:lemma` | Exact module, package with optional revision, or declaration kind |
| `mode:in`, `type:Span<byte>`, `returns:usize` | A parameter modifier, a parameter type without its modifiers or the result type, or just the result type |
| `sig:"(Option<?x>, Fn(?x) -> ?y) -> Option<?y>"` | Ordered parameter types with modes and result. Each distinct placeholder names a different declared type parameter. This query finds [MapOption](../../stdlib/core/values/Values.hf). |
| `effect:reads`, `effect:reads(keys)` | An individual declared effect by name or full spelling |
| `requires:forall`, `ensures:"result <="`, `restores:owner` | Consecutive tokens in one clause of that kind |

The [reader](../../tools/toolchain/offline_search.mjs) compares written types
and clauses from the public interface. It ignores spacing between tokens.
It does not infer that one contract implies another or check the caller.
The query limit is 2,048 UTF-16 code units.

For a JSON result in PowerShell or a Linux shell, run this command with
Node.js in the directory containing `index.html`, such as
`out/library/reference`.

```console
node search.mjs 'module:Sequences.Search sig:"(in Span<byte>, byte) -> usize" requires:forall'
```

The page embeds the same reader and `search.json` data. The CLI checks the
index digest and guide lock. Each result identifies the package instance,
module, source digest and half-open UTF-8 byte span. The report carries the
lock digest and tells you whether the build replayed the proofs. Use the
[bundle verifier](../../tools/README.md#offline-release-closure) to check the
reader and the underlying sources. Search results have no proof authority.

## Compiler commands and publication

The default build of a [locked root package](#locked-package-authoring)
checks canonical layout and reports advisory lints. Editors can send buffers to
the same formatter on demand.

| Command or mode | Source policy |
| --- | --- |
| `holdfast check SOURCE` and `holdfast emit SOURCE` | Read an immutable snapshot, run required checks and advisory lints, and preserve source bytes. Emission may publish its explicitly requested output only after successful checking. |
| [`holdfast eval SOURCE "EXPRESSION"`](pure-prototype.md#try-the-prototype) | Check the complete pure module and evaluate one closed expression. Print its value after confirming the input is unchanged. |
| [`holdfast verify SOURCE`](testing.md#verify-claims) | Replay the mathematical claims in a standalone source and print a human-readable report. |
| `holdfast fmt SOURCE` | Explicitly request canonical source formatting. |
| `holdfast fmt SOURCE --check`, `--format check` on check/emission | Report formatting differences without writing source; differences fail the formatting check. |
| `--format off` on check/emission | Explicitly select the ordinary source-preserving default. |
| `--format write` on check/emission | Explicitly opt into formatting this invocation; this mode is never inherited as a hidden build or dependency setting. |
| `holdfast lint SOURCE` | Report the supported lint set without rewriting. |
| `holdfast audit SOURCE [--show NAME] [--freeze-contracts BASELINE] [--ratchet LEDGER] [--no-cache]` | Check a standalone mathematical source and emit a reusable audit report. Pass `--no-cache` to bypass persistent Rocq caches for clean-room replay. |
| Editor formatting | Offer layout for a complete supported syntax tree, including buffers with semantic errors. The editor applies the proposed edit. |

Pure `check` and `emit` accept `--no-lint`. Syntax, type and constant evaluation
still run. Style differences fail only with `--format check` or `fmt --check`.
Source-preserving commands accept read-only inputs with writable output locations.
Unsaved editor snapshots have their own identity. The editor owns source writes.

For checked formatting writes, validate the full source and reparse and recheck
the candidate for token/comment preservation and idempotence. Publish atomically
to the same unchanged regular source file. Refuse symlinks and changed inputs.
Syntax/type failures, denied lints and invalid destinations preserve source and
output. Recompute semantic facts and emission from formatted bytes. Diagnostics
and emitted hashes bind the compiled snapshot. A later I/O failure can leave
formatted source with failed output publication.

`holdfast audit` runs the mathematical checker and replays its exports with
Rocq and `rocqchk`. It rejects open holes, solver trust, unapproved assumptions,
missing proof exports and public caller domains the checker proves empty
(`HOLDFAST116`). The JSON report binds the checked source and Gallina bytes.
Read the per-declaration tiers in its `ledger` to distinguish established
claims from deferred obligations and uncontracted declarations.

An initial audit creates the ledger. Pass a retained successful audit or an
`obligations` ledger to `--ratchet` to reject lost evidence on the next run.
With `--freeze-contracts BASELINE`, supply a reviewed source file. The audit
checks the existing public signatures, `requires`, `ensures`, `restores`,
`~>`, invariants and specification dependencies before replay. It checks
the candidate against the baseline obligations as well. Executable bodies,
loop invariants and private proof steps can change. For an intentional
interface change, review the [directional comparison](../language/first-release.md#public-api-evolution).

### Reviewing a checked statement

```text
python tools/run.py holdfast audit examples/contracts/NamedContracts.hf --show Reserve
python tools/run.py holdfast-parser check-assurance WORKSPACE LOCK --replay-rocq --show MODULE.NAME
```

Select a public callable or theorem by name. The first command adds
`statement_review` to a successful audit. The second adds it under
`coverage` in the [locked inventory](../extensions/assurance-profiles.md#evidence-beside-the-declaration).
Cold verification with `--verify-report` reconstructs the selected review.
In the [reservation example](../../examples/contracts/NamedContracts.hf), find
`Space` among the preconditions and follow `AddsOne` and `Fits` to their
respective proof obligations. Select `ReservationFits` to inspect the theorem
and the definition of `Next` that gives its guarantee meaning.

Read `clauses` for the authored names and byte spans. A guarantee's `target`
identifies its checked statement in `declarations`. Follow `reads` from
`roots` to inspect the emitted Gallina types and transparent definitions,
including helpers reached through imports. Proof terms and ordinary function
bodies stay out of the view. The review refuses an unsupported emitted
declaration in this graph. The audit and package checks also reject a private
lemma or theorem referenced by a public specification or a transparent helper
it uses. Proof steps may still apply private lemmas.

`instances` lists recorded generic arguments in the selected contracts.
`assumptions` lists the selected declaration's package assumptions, including
propagated ones. Standalone audits require an empty assumption set.
`statement_sha256` hashes the displayed declaration graph without source
positions. A proof edit can preserve that digest, while changing a helper
body can change it. Compare the full report for assumptions and use
`--freeze-contracts` to enforce an approved source baseline.

## Lint policy

Lints preserve source and require a complete check. Each finding has a stable
ID, location and message. The mathematical checker uses checked facts for
contract, proof, guard, effect and loan findings. Pure lints cover naming,
documentation and Boolean comparisons.

| ID | Advisory finding |
| --- | --- |
| `HOLDFAST100` | A public member name does not use a capital initial and ASCII alphanumeric words |
| `HOLDFAST101` | A parameter or local name does not use a lower-case initial and ASCII alphanumeric words; `_` is exempt |
| `HOLDFAST102` | A public function or constant has no attached documentation |
| `HOLDFAST103` | An equality comparison has a Boolean literal operand |
| `HOLDFAST105` | A generic type parameter name does not use a capital initial and ASCII alphanumeric words |
| `HOLDFAST107` | An unparenthesized bitwise expression is an operand of a comparison in checked mathematical source |
| `HOLDFAST108` | An otherwise legal binding pattern differs only in its initial capitalization from a constructor of the scrutinee type. A confusable whole match pattern is a [type error](../language/reference.md#lexical-structure). |
| `HOLDFAST109` | A contract repeats or restates a checked descriptor-preservation fact |
| `HOLDFAST111` | An `old` selects a snapshot of a stable value |
| `HOLDFAST112` | A clause repeats a fact supplied by its checked type, invariant or library law |
| `HOLDFAST113` | A contract conjunct repeats the same resolved fact |
| `HOLDFAST114` | A stronger requirement or guarantee already implies this fact |
| `HOLDFAST115` | A contract expression is tautological or repeats a fact across exhaustive outcomes |
| `HOLDFAST116` | Entry conditions are contradictory, or a guard or quantified range makes its guarantee vacuous |
| `HOLDFAST117` | An implementation clause repeats its checked inherited contract |
| `HOLDFAST118` | An effect entry is duplicated or adds nothing to the effect set |
| `HOLDFAST119` | A private declaration has an unused effect allowance |
| `HOLDFAST120` | A postcondition repeats a frame fact supplied by the callable's checked loan and effect boundary |
| `HOLDFAST121` | A lifted invariant stays established across the checked scope |
| `HOLDFAST122` | A shared loan suffices at this borrow, private parameter or iteration |
| `HOLDFAST123` | An initialization-only private scalar parameter can use `out` |
| `HOLDFAST124` | An immutable binding suffices at this `var` |
| `HOLDFAST125` | Checked path facts make a branch, short-circuit operand or loop body unreachable |
| `HOLDFAST126` | A verdict match reconstructs its scrutinee unchanged |
| `HOLDFAST127` | Checked arithmetic or conversion always succeeds within its represented bounds |
| `HOLDFAST128` | An intermediate assertion repeats existing proof evidence |
| `HOLDFAST130` | A nonrecursive definition declares a termination measure |
| `HOLDFAST131` | A loop invariant or measure repeats a fact already supplied by its context or range |
| `HOLDFAST132` | A ghost parameter is unused in the checked declaration |
| `HOLDFAST133` | Local type or explicit generic arguments can be inferred with equivalent elaboration, opt-in |
| `HOLDFAST134` | A public declaration allows effects beyond its checked footprint, opt-in |

The mathematical CLI and native playground report `HOLDFAST107` for accepted
expressions such as `flags & mask == 0u8`. Write `(flags & mask) == 0u8` to
show the existing grouping explicitly. The warning locates the bitwise
operator and leaves the source unchanged.

Use `python tools/run.py holdfast-parser lint-preview SOURCE --line LINE --column COLUMN`
with the one-based warning coordinates to preview a pair of parentheses around
that operand. The JSON gives the half-open UTF-8 byte span, replacement text
and original and candidate digests. Every original byte stays in order,
including comments within a multiline operand. An already grouped operand
produces no warning or edit.

The mathematical parser and elaborator check both snapshots. The full syntax
trees must agree after adding the selected group and dropping locations.
The generated Gallina must agree byte for byte apart from the source digest.
The [preview validator](../../tools/toolchain/mathematical_preview.py) rechecks the
retained edit against the current source, compiler dependencies and
[native parser, loader and shared libraries](parser.md#ordinary-build-cache).
The command reads the source again before printing the preview.

<a id="compiler-verified-assist-dont-coerce-tooling"></a>

### Authoring diagnostics and suggestions

Syntax errors can identify an invalid nullary constructor call or explain
how `?` propagates an error. The generic authoring helpers also
construct suggestions from supplied loan modes, effect sets and numeric types.
Check a suggestion in the source context before relying on it.
[Authoring helpers](../../tools/toolchain/authoring.py)

Before publishing a checked fix, apply its edits to the exact in-memory source
snapshot and recheck the candidate with the same compiler, options and dependency
closure. For a lint, require the selected finding to be addressed and preserve
checked meaning using a rule-specific equivalence check. For a diagnostic repair,
require that the intended judgment succeeds and that the candidate passes its
declared checker endpoint. Such a repair may supply missing information, for
example a dependent match motive. Bind the preview to its producer, inputs,
candidate bytes and editor document versions. Stale, ambiguous, incomplete or
failed rechecks prevent publication of a checked edit.

#### Shorten a proof

To remove a repeated postcondition from a standalone lemma or theorem,
ask for a preview by name.

```console
python tools/run.py holdfast-parser shorten-proof stdlib/math/arithmetic/Arithmetic.hf AreaBound
```

In [AreaBound](../../stdlib/math/arithmetic/Arithmetic.hf), the sole assertion repeats
`rows * columns <= maxRows * maxColumns`. The command offers `proof {}`.
If the assertion ends in `by e;`, it offers `proof by e;` with the same
expression. Both [concise forms](../language/surface-grammar.md#concise-syntax-refinements)
require a single `ensures` clause. The preview compares the parsed expressions,
so spacing may differ. It declines proof comments, extra steps, justification
blocks and multiple guarantees such as those in `RecoverOffset`.

The command prints a replacement and its half-open UTF-8 byte range without
editing the file. The [validator](../../tools/toolchain/mathematical_preview.py#validate)
rechecks both snapshots and compares the complete generated Gallina after
removing each source digest. A changed proof term or stale preview fails.
After applying the edit, [audit the edited file](#compiler-commands-and-publication)
for a kernel verdict.

#### Other suggestions and lint options

The mathematical compiler reports both the conflicting read and where the
exclusive loan starts. For a first formatting hole that reads the built-in
`builder.Written` count directly with a fixed-width hexadecimal format,
it can show an expression-local snapshot.
For example, write `(let count = builder.Written in builder.Write($"{count:x4}"))`
to evaluate the count before `Write` borrows the builder.

Repeatable `--allow ID` suppresses optional findings. `--deny ID` enables a
finding and makes it an error. The mathematical commands accept repeatable
`--warn ID` to enable opt-in findings as warnings. Combining suppression and
explicit enablement for the same ID is a command error. Unknown IDs are command
errors. Defaults and rule identities are compiler-versioned; disabling an optional
lint cannot waive a language error. Findings go to stderr, keeping emitted Gallina
on stdout usable. A denied finding prevents any requested formatting and output writes.
If bounded compiler inspection cannot supply complete lint facts, normal advisory
compilation reports lints unavailable and continues. Explicit `holdfast lint` and a
command with denied lints require complete findings and refuse without writes.

## Formatting and linting mathematical source

Run `python tools/run.py holdfast-parser fmt FILE --check` to check a standalone
mathematical module's layout. A style difference yields a failing exit code.
`holdfast-parser fmt FILE` writes the checked layout. Ordinary `holdfast-parser elaborate FILE`
reads the authored bytes. Its explicit `--format check` and `--format write` modes
check the requested layout before emitting Gallina. All three modes enforce the
same lint policy. With [`--infer-grades`](elaboration-prototype.md#pure-graded-source-replay),
the compiler infers grades in both the source and candidate edits. A denied lint, an invalid
program or a concurrent edit prevents publication. Emission after a formatting
write identifies the formatted source. `holdfast-parser fmt FILE
--syntax-only` applies layout to a complete mathematical syntax tree, including
one with an unresolved name, type error or broken proof. Add `--check` for a
read-only style verdict. This mode gives no elaboration or proof verdict.

The formatter works from Menhir's complete original token ranges. It preserves
literal spellings, nested block comments, line comments and the groups of
`///` comments attached to declarations. It keeps line breaks inside
[tuple patterns](../language/surface-grammar.md#concise-authoring-syntax)
so each nested pattern retains the correct trailing comma. Raw and interpolated
string tokens retain their contents. The formatter keeps a separator between a propagation
`?` and an immediately following `?` or `.`. Byte-identical layout reuses the
original parse and any checked elaboration. When layout changes, the formatter
compares the complete location-independent syntax and ordered spellings and
checks that a second formatting pass yields identical bytes. Both compilers use
the same source identity checks and atomic file replacement. [Formatter](../../tools/toolchain/mathematical_authoring.py)

`holdfast-parser lint FILE` reports mathematical expression, pattern and contract
findings alongside public member naming, local and parameter naming, and missing
documentation on public functions, definitions and constants. Use `--allow ID`
to suppress a rule or `--deny ID` to fail on its findings. The locations identify
the original source. The [bitwise grouping preview](#lint-policy) consumes the
reported operator coordinates.

`HOLDFAST109` uses checked metadata preservation for `ref Span<byte>` and
`ref Slots<T, capacity>`. It recognizes `buf.Base == old(buf.Base)` and
`buf.Base == old(buf).Base`, including reversed operands, preserved entry
permissions and bounds, and equivalent old and current bounds under scoped
guards. Loan-mode, effect and type rules apply to the resolved resource or
declaration at the finding's source site. [Descriptor preservation](../language/reference.md#contracts)

The `HOLDFAST133` check reuses the checked source and elaborates each omission
candidate in the same context. It requires identical emitted terms and matching
resolved call targets, inferred literal types and integer operations across the
edit. When comparing terms it ignores the source digest and source-dependent
hashes in graded replay comments.

Public contract and effect findings are advisory by default. An exported bound or
guarantee can carry compatibility obligations for dependent clients.
[Public API evolution](../language/first-release.md#public-api-evolution)

### Locked package authoring

`holdfast-parser build-package WORKSPACE LOCK` checks the declared modules of
every locked root package (`edition = "math-2"`) for canonical layout by
default. It elaborates the locked graph in its own import context and reports
advisory lints using those checked facts. The checks preserve package inputs
and lock bytes. A layout difference fails the build before bundle publication
and prints the command to format the affected source file from the Linux or
WSL checkout. Regenerate the lock after applying a source edit.
[Locked builds](elaboration-prototype.md#locked-mathematical-packages)

The authoring trial uses this marked module as a package dependency. The
repository gate checks the same source through the pure compiler.
[Locked authoring trial](../../tools/tests/test_holdfast_package_authoring.py)

```holdfast-check
module TrailUnits;

/// Gives the distance covered by one step.
public const Nat Step = 2;
```

For an editor formatting request, send the unsaved buffer as UTF-8 on standard
input to `python tools/run.py holdfast-parser fmt - --syntax-only` on Windows,
or use `python3` on Linux. Standard output carries the complete replacement
on success. A rejected buffer produces a diagnostic on standard error. The
editor owns application of the result to the matching buffer version. Syntactic
formatting works for files with imports and gives a layout verdict.

## Checked Boolean comparison previews

`python tools/run.py holdfast lint-preview SOURCE --line LINE --column COLUMN`
prints one explicit `HOLDFAST103` edit as JSON. Coordinates are the one-based
compiler location of the first `=` in `==`, as reported by the lint. The command
preserves the source file and its modification time. It emits no preview if the
source changes during checking.

The bounded pure compiler's complete syntax and concrete-source snapshot select
the comparison and its original byte spans. Comparing `value == true` or
`true == value` proposes `(value)`; comparing with `false` proposes `!(value)`.
Grouping around a literal is supported. Parentheses retain precedence and the
operand occurs exactly once. One request changes one comparison; it preserves
every byte outside that span. Comparisons containing comments refuse the edit.
Naming, documentation and other lint findings remain independent.

Both original and candidate must pass the existing parser and pure checker.
The checker compares their complete syntax modulo grouping and the two Boolean
equality identities, retaining calls, arguments, bindings and control flow.
The schema-2 preview binds the original inspection snapshot, exact source,
producer/configuration/target, replacement span and candidate SHA-256. The
`authoring_preview.validate` library operation rechecks all fields against the
current source and producer before returning candidate bytes. Unknown fields,
changed candidates, stale bindings and malformed coordinates refuse. This is a
development preview; it supplies no checked source or artifact correspondence.

Independent expected edits and exhaustive two-variable truth tables cover both
literal sides, negation, nested comparisons, precedence, Unicode and CRLF.
Refusal controls cover comments, invalid source, nonliteral comparisons, changed
source/producer and tampered fields; CLI controls verify source preservation and
concurrent-edit refusal.

In the pure language server, place the caret on either character of `==`, or
select a range intersecting exactly one equality operator, and request the
**Simplify Boolean comparison (HOLDFAST103)** refactoring. The editor must support
literal `refactor.rewrite` actions and versioned `documentChanges`. The server
checks the current unsaved text in a bounded worker and returns a single edit
for that document version. The editor chooses whether to apply it. Comments,
ambiguous selections and excluded action kinds yield no edit. An invalidated
generation or a failed worker prevents publication.

`python tools/run.py holdfast-lsp --qualify-actions --output actions.json`
checks application in the same [pinned editors](lsp-prototype.md#local-rename-previews)
as the local rename qualification. Each editor requests one checked action
against an unsaved Unicode buffer and applies the returned versioned edit.
The next request checks the rewritten source, and replaying the earlier edit
preserves the newer buffer. The report validates both bidirectional transcripts
against the expected request, edit, source and document versions. The probes
also check that the on-disk fixture retains its original bytes.

## Generic type parameter naming

The [mathematical playground](playground.md#dependent-mathematics-increment)
and CLI report `HOLDFAST105` for generic type parameter names that fail the
PascalCase check. `T`, `TValue` and `Element` qualify. In `Copy<T, ghost Nat n>`,
`T` follows the type-parameter rule and `n` follows the camelCase rule for
value bindings.

The lint uses the checked binder role, including in nested callable signatures,
and reports the original identifier location. It runs after complete semantic
checking and is advisory by default.

`holdfast-parser elaborate SOURCE` reports `HOLDFAST105` warnings by default;
`--allow HOLDFAST105` suppresses the rule and `--deny HOLDFAST105` makes it an error
before stdout emission or atomic output publication. Conflicting options refuse
before compilation.
The mathematical playground shows findings from successful compilation as
warning markers and Problems entries. It refuses invalid, stale, oversized or
mislocated findings.

<a id="pure-formatting-and-lint-disposition"></a>

## Qualification

The formatter checks a fingerprint of ordered tokens and comments, documentation
attachment, location-independent syntax and idempotence. The
[formatting fixtures](../../tools/tests/test_holdfast_format.py) independently specify
canonical bytes. The [lint fixtures](../../tools/tests/test_holdfast_lint.py) check
findings, original positions and refusal when inspection is unavailable.

The [documentation fixtures](../../tools/tests/test_holdfast_documentation.py) check
direct attachment, orphan and broken attachment cases, Unicode and mixed
newlines, bounded plain text, declaration/use hover agreement, forged facts and
invalidation after unsaved edits over stdio. They compare translation and
attachment before and after formatting. An oversized orphan is ordinary trivia.

The [CLI fixtures](../../tools/tests/test_holdfast_authoring_cli.py) check immutable
defaults, read-only source, exact snapshot provenance, explicit formatting, lint
policy and publication failures. The
[editor fixtures](../../tools/tests/test_holdfast_lsp_editor.py) check edit ranges,
worker refusal and recovery and stdio. Independent client qualification follows
the [LSP contract](lsp-prototype.md#acceptance-and-remaining-qualification).

The [mathematical authoring fixtures](../../tools/tests/test_holdfast_mathematical_authoring.py)
compare independently specified canonical bytes, preserve attached and orphan
Unicode documentation, reject detached token ranges and stale writes, and
replay the original and formatted bitmask lemma in Rocq.
