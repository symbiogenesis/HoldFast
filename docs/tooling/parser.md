<!-- seo-title: HoldFast parsing with Menhir and Rocq -->
<!-- description: Build the Rocq-extracted parser for the pure HoldFast compiler, parse wider syntax with Menhir, and inspect source locations in the JSON output. -->

# HoldFast development parser qualification

The [pure compiler](pure-prototype.md) uses a parser extracted from Rocq.
The [mathematical elaborator](elaboration-prototype.md) uses Menhir's code
backend with a wider grammar. To inspect syntax directly, use
[`holdfast-parser parse`](#acceptance-and-commands). This command uses
the code backend for both [grammar entry points](../language/surface-grammar.md#entry-points).

## Bounded increment

Both parser entry points consume a complete file. Parsing can succeed for
duplicate declarations or `true + 1`. The compiler checks names and types
after parsing. Unsupported keywords, invalid UTF-8, incomplete input
and resource exhaustion produce errors with source locations. The surface
parser uses a [bounded lookahead](../language/surface-grammar.md#bindings-match-arms-and-generic-calls)
to distinguish generic calls from comparisons.

The Menhir grammar and OCaml AST define nodes with half-open source byte spans.
Diagnostics use one-based lines and code-point columns, recognizing LF, CRLF and
bare CR. The envelope binds the original bytes by digest and preserves decimal
spelling, including leading zeros within the digit limit. Comments accept UTF-8
and identifiers use ASCII.

The development parser builds the [pinned Menhir fork](../../tools/toolchain/menhir_fork.py)
with Dune and OCaml from the [locked tool switch](../../tools/README.md#native-tooling).
Menhir uses `ocamlc` for type inference. `ocamlopt` compiles and links the
development parser. Schema-2 build receipts bind authored inputs, tools,
arguments, generated files, the executable and its [native runtime](../../tools/toolchain/native_runtime.py).
Generated parser source and binaries stay in native build directories.
[Generator terms](../../THIRD-PARTY.md#development-parser-generator)

The driver bounds source bytes and literal digits and caps delimiter and raw
tree depth at 256, including groups, files, functions, blocks and returns.
Stack exhaustion is a limit refusal. The pure decoder caps expression and
block/binding depth at 64. The wrapper bounds file reads and runtime. Successful
parses emit complete, deterministic located JSON.

### Parentheses in surface expressions

To distinguish `(x) => x` from `(x) + x`, the [lexer](../../tools/toolchain/parser/lexer.mll)
looks for an arrow after the matching parenthesis and any comments or spaces.
As it scans, it records the byte offsets of nested parenthesis pairs. When the
parser reaches an inner opening, the lexer can inspect the text after its
closing match directly. For example, in `Call((x) => x, (y))`, the outer
scan finds both pairs. Each opening still consumes the usual nesting budget.

Only balanced pairs enter the index. Unmatched delimiters and possible
type annotations such as `(Nat) x` keep the full annotation check.
The index belongs to one parse and its input bounds. Speculative grammar
probes share it, while each interpolation hole gets its own bounded view.
[Parser tests](../../tools/tests/test_holdfast_parser.py) check roles and
byte spans across edits, nested comments and literals, and the first reported
error when delimiters or limits fail.

## HoldFast-authored parser experiment

Run `python tools/run.py holdfast-parser parse-native examples/constants.hf`
to inspect a schema-1 tree from the experimental
[pure parser](../../tools/toolchain/parser/Pure.hf). Its scanner reads
original bytes and recognizes a keyword only if the entire identifier matches.
The predictive rules inspect at most two tokens. They distinguish calls from
names, labelled arguments from expressions and constant functions from
constant declarations. Binary operations reduce left to right within each
precedence level. A comparison permits only one operator.

The seed [reads tokens](../../tools/toolchain/parser/Pure.hf#ReadInput)
from an exact-length byte span. Peeks past the end yield zero. Only a
shift moves the token window. The [pending stack](../../tools/toolchain/parser/Pure.hf#NextAction)
starts with room for 131,072 symbols. Each prediction checks that the
whole expansion fits before pushing one symbol per step in reverse order.
The initial budget is 64 times the input length plus 64. Each step must
spend budget or decrease the number of symbols still to push at the same
budget. A failed [progress check](../../tools/toolchain/parser/Pure.hf#Advances)
or exhausted stack produces a limit refusal.

The [HoldFast driver](../../tools/toolchain/parser/Pure.hf#Parse) fills the
token window, advances the stack and [emits](../../tools/toolchain/parser/Pure.hf#Emit)
shifts, marks, reductions and a terminal verdict. Each reduction specifies the
[field layout](../../tools/toolchain/parser/Pure.hf#Fields) for its production,
including punctuation, optional fields and lists. A
[transcript](../../tools/toolchain/parser/Pure.hf#Append) record uses seven
bytes for the code and two little-endian offsets. Marks and reductions
add eight field bytes. The output span holds at most 8 MiB. If it fills
before the verdict, the driver reports a limit and publishes zero bytes.

The [C11 adapter](../../tools/toolchain/parser/pure_driver.c) provides disjoint
spans in one allocation, calls the selected driver once, checks the guard
bytes and writes the returned prefix. The
[host reader](../../tools/toolchain/native_parser.py) checks UTF-8, token
coverage between comments and whitespace, reduction balance and field names.
It assembles the located schema-1 tree from the postorder events.

Run `python tools/run.py holdfast audit tools/toolchain/parser/Pure.hf`
to replay the contracts. The scanner contract bounds a step to three bytes
and requires a positive advance on every step without an output. A successful
progress check implies the stack height fits and the budget or push count
decreases as described above. The [publication check](../../tools/toolchain/parser/Pure.hf#Publishable)
requires a nonzero verdict and a positive byte count within capacity.
For each mutable span the [loop checker](../../tools/toolchain/elaborate_statements.py#_loop_preserves_span)
retains the entry descriptor when every branch preserves its fields and
uses the loop's final store. [Controls](../../tools/tests/test_holdfast_parser_loops.py)
exercise conditional writes, descriptor changes and an overlapping returned
view. These local guarantees leave grammar correctness and completeness open.

Use `python tools/run.py holdfast-parser check-native-parser` for the
[migration corpus](#pure-parser-comparison) and additional lexical controls.
Each parser module goes through synchronous lowering once. Both host
builds link the results, at `-O0` and `-O2` respectively. The report
compares the entire located tree with Menhir, including spellings and spans.
The same semantic consumer checks the trees. The comparison requires matching
Gallina bytes on acceptance and matching categories and positions on refusal.
It records the input, executable and output digests. A separate control
parses one constant declaration with space for 0, 7, 8, 12 and 13 pending
symbols. It checks refusal offsets on the first four runs and the complete
Menhir tree at capacity 13. That tree takes exactly 197 transcript bytes.
At capacity 196 the caller receives a limit.

### Surface index

Run the following to inspect a file with a selective import.

```text
python tools/run.py holdfast-parser parse-native examples/math-packages/helpers/v1/Bounds.hf --surface-index
```

The [surface driver](../../tools/toolchain/parser/Pure.hf#Surface)
returns the original byte ranges of tokens and comments in `layout`.
The [header rules](../../tools/toolchain/parser/Pure.hf#ReadHeader) identify the
module and top-level imports. In `names`, a qualified name has one spelling
and its full source interval, including any intervening trivia. The `import`
role starts a new path with its own optional alias or selection list.
An `item_alias` renames the preceding `item`. The `pairs` entries give the
byte ranges of parentheses and classify the following text.

The index helps locate dependencies before resolving them. It checks path
and selection structure and [numeric separators and digit limits](../../tools/toolchain/parser/Pure.hf#Number).
The [declaration pass](../../tools/toolchain/parser/Declarations.hf#Outline)
then reads the token transcript and the original source. It emits declarations
in source order with each container before its members. The `parent` field
is a zero-based index into `declarations` or `null` at file scope. For example,
a constructor points to its union and a method to its record. The `name`
field gives the original byte range. A declaration's `span` runs from the
first modifier or token through the final semicolon or closing brace.

Each [header](../../tools/toolchain/parser/Declarations.hf#Identify)
selects the signature grammar. The `generics` and `parameters` entries
retain the ranges of names, type annotations and grades. Each generic
has a [mode](../../tools/toolchain/parser/Declarations.hf#BinderMode).
A ghost annotation precedes its name. A grade annotation follows the
colon. For function parameters, `const` is separate from the type range.
The [outer type category](../../tools/toolchain/parser/Declarations.hf#TypeShape)
distinguishes named, modified, callable, computed and parenthesized types.
Groups and tuples share the parenthesized category in the binder summary.
The `contracts` entries preserve clause order, roles and labels. A
[quantified clause](../../tools/toolchain/parser/Declarations.hf#ClauseEnd)
consumes its own arrow. The index reports the result or field type, the
implementation target and interface, expression or block bodies and the
separate cancellation block where applicable.

The [type grammar](../../tools/toolchain/parser/Types.hf#Types) expands
declaration types, generic and parameter annotations, implementation
targets and interfaces, associated kinds, domain carriers and `where`
constraints. The `types` array lists each node before its children. A
`parent` is an index in that array. A root has a null parent. In a
signature it covers the exact range of its declaration field.
For example, `Box<type (A, B), (n)>`
has an explicit `type_argument` containing a `tuple_type` and a separate
value `group`. A callable lists its generic binders, parameters, result,
optional captures and effect types in order. An unnamed parameter and
its type can have identical ranges.

Inside a declaration body or cancellation block, an explicitly typed
[local binding](../../tools/toolchain/parser/Types.hf#Annotated) adds
a root from `let`, `var` or `const` through the binder name. Its child
is the annotation. This includes `using` bindings, nested lambda blocks
and [expression-local bindings](../language/surface-grammar.md#expression-local-bindings).
The pass skips inferred locals and constructor and tuple patterns.

An [iteration binding](../../tools/toolchain/parser/Types.hf#Iterate)
adds a root from `foreach` through the final binder field, before
the separating `in`. Its children in order are the mode
(`iteration_value`, `iteration_in` or `iteration_ref`), optional type,
element name, optional grade and optional position name. The grade
excludes `@`. [Parameter](../../tools/toolchain/parser/Declarations.hf#GradeEnd)
and [iteration grades](../../tools/toolchain/parser/Types.hf#GradeStep)
skip the commas and `in` modifiers of recognized generic applications.
An ordinary comparison such as `a < b` leaves the next comma visible.
The [full grammar](../language/surface-grammar.md#ergonomic-authoring-and-bounded-collection-iteration)
decides whether an untyped value loop iterates over a range.

The [template scanner](../../tools/toolchain/parser/Pure.hf#Interior)
keeps each [format template](../language/surface-grammar.md#ergonomic-authoring-and-bounded-collection-iteration)
as one token in `layout`. In `templates`, each template has its own
ordered `holes`. A hole's `span` includes both braces. Its `expression`
excludes surrounding trivia and the optional `specifier` excludes the
colon. The hole's `layout` lists token and comment ranges in original
byte coordinates, including one token for each nested template.
The [expanded stream](../../tools/toolchain/parser/Declarations.hf#TokenAfter)
lets the body pass find annotated bindings and loops in the holes
without interpreting literal text or format codes as program tokens.

In `controls`, the [control pass](../../tools/toolchain/parser/Expressions.hf#Control)
reports the keyword through the closing parenthesis of each `if`,
`while` and `match` header or the semicolon of each `return`, `break`
and `continue` statement. The `operand` is the inner expression or
`null` on a bare exit. A handler's `return_clause` ends at its binder,
which is also its operand. A returned lambda instead includes the
terminating semicolon. Entries follow keyword order, including nested
control inside a condition, scrutinee or return value. These ranges
do not distinguish conditional expressions from statements.

Each nonempty operand except a handler binder has an `expression` field.
The [expression parser](../../tools/toolchain/parser/Expressions.hf#ExprStep)
emits a tree in postorder. Its last node is the root and `children`
gives zero-based indices into the same array. A `token` locates a unary
or binary operator, member name or argument label. For `shared ref`
the range includes both words and any intervening trivia. In
`return f(x + y * z);` the product precedes the sum, which precedes
the argument and the call. The call's children are the callee and the
argument.

The parser uses the [operator table](../language/reference.md#expressions-and-operators)
for prefix operations, arithmetic, bitwise operations, ranges, pipelines,
comparisons, logical connectives and right-associative implication.
A [chain](../../tools/toolchain/parser/Expressions.hf#Extend) has one child
per operand and an ordered list of operator spans. Equality preserves the
direction of the chain. A direction change or `!=` in a chain fails at
the first operand. A single comparison remains binary.

For `Outer(F < A, B > 7)`, the [probe](../../tools/toolchain/parser/Types.hf#Application)
reads two possible type arguments but rejects `7` as a
[follower](../language/surface-grammar.md#bindings-match-arms-and-generic-calls).
The call has two comparison arguments. Replacing `7` with `&value` gives
the call one argument, a bitwise expression whose left child is `F<A, B>`.
The type parser saves each argument's outer category and source range
in a separate table. The [postfix parser](../../tools/toolchain/parser/Expressions.hf#Specialize)
uses those entries only after a complete list and an allowed follower.
Each `generic_application` has the callee followed by its `generic_argument`
children. The table uses seven bytes per source byte plus one slot for
end of input. Probing from right to left makes inner decisions available
when reading grades in callable type arguments. Probes share a budget
of 200,000 tokens over the file, counting failed attempts, nested
argument ranges, separators and followers.

The parser also recognizes literals, names, holes, groups, tuples, unit,
operator values, member and index projections, propagation, calls with
optional labels, `out let` and `out var` arguments, conditional expressions
and expression lambdas with unannotated parameters. An operand outside
this fragment gets `"unsupported"` in place of the tree. For example,
the index still checks the return inside a block lambda even though
the enclosing call has no tree. No partial tree survives.
At 256 consecutive prefix operators the stack is full. A 257th
operator reports a limit at that operator. The
[reader](../../tools/toolchain/native_parser.py#_expression)
checks child order, source tokens, list separators, chain directions,
application followers and the boundaries of calls, labels, members and indices.

The parser reads [classified tokens](../../tools/toolchain/parser/Declarations.hf#Symbols)
without trivia. It saves up to 256 continuations in three-byte slots,
each holding a rule and the opening source offset. Overflow reports a
limit at the next child. The [reader](../../tools/toolchain/native_parser.py#_types)
checks nesting, child categories, named argument separators and root
ownership before publishing the index.

### Statement trees

The `statements` array gives each declaration block and cancellation
block a tree. The [statement pass](../../tools/toolchain/parser/Expressions.hf#Statements)
emits children before their parent. Each entry gives its kind, byte
span and indices of its direct children, in source order. A block lists
its statements. A loop has one body. A match lists its cases and each
case has one statement, which can itself be a block. The case excludes
any trailing comma.

For `if (a) if (b) return 1; else return 2;`, the inner `if` has
both returns as children. The outer `if` has one child. The
[reader](../../tools/toolchain/native_parser.py#_statements) checks
the matching condition parentheses and rejects an `else` attached to
the outer `if` when the inner one can still accept it. A block closes
that choice. With the outer block occupying one stack slot, the
[capacity check](../../tools/toolchain/native_parser.py#_statement_stack)
accepts 255 nested unbraced conditions and refuses the next one.

The tree distinguishes resource blocks, assignments, guarded locals,
proofs, assertions and calculation statements. A pattern binding has
the same statement role as an ordinary binding. The pass skips grouped
expression interiors, including block lambdas. Its children exclude
expressions, patterns, grades and individual calculation steps. Look
up conditions and returned expressions by keyword offset in `controls`.

### Surface comparison

The index tracks balanced groups inside computed types, value arguments,
grades, callable contracts, expressions and blocks.
Use the [full grammar](../language/surface-grammar.md#entry-points)
to validate their contents and resolve ambiguous expression boundaries.
A successful index can include a malformed expression. The compiler checks
name resolution, types and effects separately.

`check-native-parser` compares these [names](../../tools/toolchain/native_parser.py#_reference_names),
token and comment ranges, [parenthesis pairs](#parentheses-in-surface-expressions),
the first nontrivia follower, the [declaration projection](../../tools/toolchain/native_parser.py#_reference_declarations),
[nested types](../../tools/toolchain/native_parser.py#_reference_types),
[statement trees](../../tools/toolchain/native_parser.py#_reference_statements),
[control operands](../../tools/toolchain/native_parser.py#_reference_controls)
and [expression trees](../../tools/toolchain/native_parser.py#_reference_expression)
against Menhir on the examples, [fixtures](../../tools/tests/fixtures/)
and all four parser sources. Run
`python tools/run.py holdfast audit tools/toolchain/parser/Declarations.hf`,
`python tools/run.py holdfast audit tools/toolchain/parser/Expressions.hf`
and `python tools/run.py holdfast audit tools/toolchain/parser/Types.hf`
to replay the local contracts. The type stack and publication checks
cover capacity and completion. Grammar agreement uses differential tests.
The [HoldFast index](../../tools/toolchain/parser/Pure.hf#IndexPair)
stores the expected delimiter and two bytes of opening offset in each of
256 slots. It delays publication until it can distinguish an arrow, a
possible binder and other followers. The [controls](../../tools/tests/test_holdfast_native_parser.py)
include quoted delimiters, nested comments, malformed delimiters, long
trivia, an opening at byte 65,532 and a lambda inside an interpolation
hole. The [comparison](../../tools/toolchain/native_parser.py#_reference_templates)
reparses each expression located by Menhir to check the hole's interior
tokens and every parenthesis pair, including those in nested templates.
An arrow after a parameter list still needs grammar context to distinguish
a function declaration from a lambda.

This experiment uses the existing surface parser and checked elaborator
to build the seed. The [checked pure parser](#checked-parser-boundary)
remains the compiler default. The [self-hosting requirements](../extensions/unified-source-contract.md#bootstrap-and-qualification)
also cover the wider grammar, compiler and executable correspondence.

## Acceptance and commands

Run `python tools/run.py holdfast-parser build` to compile a fresh development
parser in Linux or WSL. Use `holdfast-parser parse SOURCE` for the pure
grammar (schema-1 JSON) or add `--surface` for the wider grammar (schema 2).
Both report source locations.

`holdfast-parser qualify` compares two fresh builds, including executable
bytes and native runtime identity. Independent fixtures check whole files,
expected trees, spans across newline conventions, UTF-8 comments, decimal
spelling, precedence and associativity. They cover invalid encoding,
incomplete editor input, excessive nesting and oversized files. They also
check that name and type errors still parse. The receipt identifies the
surface oracle and the exact examples it checked. See the
[checked parser boundary](#checked-parser-boundary) for the separate proofs.

### Ordinary build cache

`holdfast-parser parse`, `holdfast-parser elaborate`, `holdfast-parser model-check`,
and `holdfast-playground` reuse a development parser across worktrees under
`holdfast-parser-cache` in the native build root. Each lookup checks the
build-input hashes, toolchain versions and executable hashes, generation and
compilation arguments, receipt scope and directory, and all generated-output
hashes. Each lookup and batch worker start also verifies the ELF loader and
the paths and hashes of its selected shared libraries. The loader must match
the host Python loader. A missing, outdated or damaged entry is rebuilt.
The receipt records only `built` syntax tooling. A cache hit supplies no
qualification or kernel verdict.
Editing parser qualification fixtures alone reuses the executable generation.

Builders wait up to 120 seconds for the cache lock. A successful build
atomically updates the pointer to the current generation. A failed build
leaves the previous pointer in place.
Independent OS-lock leases let CLI readers share immutable generations and
keep a running playground's parser available after a grammar edit.

The cache keeps the current generation and any older generation still in use.
It reclaims unused older generations and interrupted entries on lookup or lease
release. A reader crash releases its OS lock. Explicit `holdfast-parser build` and qualification
build fresh outside the cache and retain their evidence.

## Generated syntax campaigns

`python tools/run.py holdfast-parser syntax-campaigns` includes parser qualification
and the [pure parser comparison](#pure-parser-comparison). It uses the locked
Menhir generator and deterministic seeds to exercise interactions among multiple
declarations, precedence, trailing commas and trivia. A bounded renderer turns
terminal sentences into source with canonical, UTF-8 comment and newline variants.
The requested sentence length guides generation. Independent caps bound tokens,
bytes, elapsed time, memory and interpreter output.

Menhir's interpreter and CST exercise the grammar. An independent oracle checks
native syntax trees and source spans, including cases the automaton accepts
and an action refuses. Seeded action and span faults exercise the oracle.
The reducer preserves the rendering variant and failure category, including
which refusal field changed. A shorter input that corrupts the syntax tree
cannot replace one that changed only a span. The report records the
`failure_identity` reproduced by the minimized input.
Reports bind the exact tools, grammar, seeds and rendered inputs. Reduced
failures replay without random generation. [Campaign implementation](../../tools/toolchain/syntax_campaigns.py) · [Fixture checks](../../tools/tests/test_holdfast_syntax_campaigns.py)

<a id="promotion-and-retirement"></a>

## Checked parser boundary

Both backends generate their pure productions from the same Menhir source.
The checked generator binds a separate set of Rocq actions to those productions
and refuses production changes against a reviewed fingerprint. The checked
route uses conflict-free grammar generation, replays the concrete
correctness and completeness theorems, and checks the extracted runtime's
identity before use. The theorems concern parsing a token stream. Source spans,
diagnostics, lexical correctness and checked source correspondence have separate
obligations. [Verification strategy](../assurance/verification-strategy.md)

The [self-hosting contract](../extensions/unified-source-contract.md#bootstrap-and-qualification)
governs retirement of Menhir from the required build and migration of syntax consumers.

<a id="executable-migration-preparation"></a>

### Pure parser comparison

The [checked runtime](../../tools/toolchain/parser_checked.py) serves pure
compilation, evaluation, inspection, formatting and linting through its framed
batch protocol on Linux and through WSL on Windows. The
[shared AST decoder](../../tools/toolchain/ast.py) validates each envelope's
schema, exact source digest, token spelling, child spans and resource bounds
before semantic checking.

`python tools/run.py holdfast-parser migration` compares the checked route with the
Menhir code-backend route. They must agree on independently categorized fixtures,
source edits, diagnostic categories and positions, resource boundaries and full
emitted Gallina bytes. Differences are recorded in `migration.json` and fail the
command. The receipt binds source, tools and generated parser bytes.

### Rocq support prerequisite

`python tools/run.py holdfast-parser support` authenticates the pinned Menhir
fork. It builds the generator with the [locked Menhir switch](../../tools/opam/menhir.lock),
builds Rocq support from the same fork revision under the [locked proof switch](../../tools/opam/rocq.lock),
and generates the concrete pure grammar with `menhir --rocq --strict`.
Supply `--archive FILE` to use a [filtered archive](../../tools/README.md#native-tooling).
The fork includes the `Interpreter.v` proof-command fix, keeps the item map
abstract in `Validator_complete.v` and optimizes the safety and completeness
validators. The version control accepts `require_unreleased` and refuses
`require_20260209`.
[Support build](../../tools/toolchain/parser_checked.py) · [Support library terms](../../THIRD-PARTY.md#holdfast-parser-support-library)

The build checks deterministic grammar generation and extraction and replays
`holdfast_file_safe`, `holdfast_file_complete_validator`, `holdfast_file_correct`,
`holdfast_file_complete`, `holdfast_file_unambiguity` and the concrete precedence,
bare-local, empty-module and zero-fuel controls. The assumption audit requires
a closed global context and recursive `rocqchk` validates the support closure.

Extraction links the checked OCaml parser with the authored AST, lexer and
driver. Runtime builds are keyed by the digest of their checked inputs,
including the generated Rocq-action grammar and lexer token stub, so
worktrees with identical inputs can share a receipt-verified executable.
The lexer, framing and JSON decoder remain outside the token-parser theorem.
