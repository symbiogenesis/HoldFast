<!-- seo-title: Compiling pure HoldFast functions to Gallina -->
<!-- description: Compile a HoldFast module that uses natural numbers and booleans, inspect the Gallina output, and evaluate expressions in the Playground. -->

# Pure HoldFast translation prototype

The pure compiler translates explicit `Nat` and `bool` functions and constants
to Gallina, which interprets accepted expressions as mathematical values.
The checked parser supplies syntax for resolution, typing, evaluation and
emission. Kernel replay, source correspondence and machine evidence have
separate checks. [Checked parser](parser.md#checked-parser-boundary) ·
[Wider mathematical elaborator](elaboration-prototype.md)

## Source fragment

Write return and parameter types before names, immutable locals with optionally
typed `let`, and required-static values with typed `const`. Functions use
return blocks or expression bodies. The pure checker marks contracts, grades,
effects, loans and machine representations unsupported.
[Wider surface grammar](../language/surface-grammar.md)

UTF-8 source accepts `//` comments and ASCII identifiers matching
`[A-Za-z_][A-Za-z0-9_]*` except keywords. Reserved extension keywords report
unsupported features. Decimals match `[0-9](?:_?[0-9])*` and allow leading zeros.
Parsed syntax keeps spelling and positions. Emission normalizes separators and
leading zeros. Each file has one named module with at least one function or
constant. The compiler resolves declarations in source order, so a call to
another function in the module must follow that function's declaration.

```holdfast-check
module Example;

public const Nat Twice(Nat x) => x + x;

public const Nat Limit = Twice(x: 8);

public Nat Scale(const Nat factor, Nat value)
{
    const Nat multiplier = Twice(factor);
    return multiplier * value;
}

public Nat Runtime(Nat value) => Scale(factor: Limit, value: value);

public Nat Select(bool flag, Nat x)
{
    const Nat fallback = Twice(x: 0);
    let result = Twice(x: x);
    if (flag)
    {
        return result;
    }
    else
    {
        return fallback;
    }
}

// expect Nat Runtime(1) => 32
// expect bool Select(false, 8) == 0 => true
```

```text
file      := 'module' name ';' declaration+
declaration:= function | 'public' constant
function  := 'public' 'const'? type name '(' parameters? ')' body
body      := block | '=>' expression ';'
parameters:= parameter (',' parameter)* ','?
parameter := 'const'? type name
type      := 'Nat' | 'bool'
block     := '{' binding* exit '}'
binding   := 'let' type? name '=' expression ';' | constant
constant  := 'const' type name '=' expression ';'
exit      := 'return' expression ';'
           | 'if' '(' expression ')' block 'else' block
expression:= disjunction
disjunction:= conjunction ('||' conjunction)*
conjunction:= comparison ('&&' comparison)*
comparison:= sum (('==' | '!=' | '<' | '<=' | '>' | '>=') sum)?
sum       := product (('+' | '-') product)*
product   := unary (('*' | '/' | '%') unary)*
unary     := '!' unary | atom
atom      := decimal | 'true' | 'false' | name
           | name '(' arguments? ')' | '(' expression ')'
           | 'Nat' '.' name '(' arguments? ')'
arguments := argument (',' argument)* ','?
argument  := (name ':')? expression
```

An expression body works like a single return. A block must end in a
return or an `if` with two returning branches. The condition must be Boolean.
The compiler checks both branches against the declared return type, even
when the condition is a literal.

Calls must match the declared arity and parameter types. Use
[argument labels](../language/surface-grammar.md#concise-authoring-syntax)
in declaration order. Labels leave the emitted application unchanged.
The only qualified call, `Nat.SaturatingSub(a, b)`, takes two positional
`Nat` arguments. Nonempty parameter and argument lists allow a trailing comma.

Use `let` for a local. A type annotation must match the initializer exactly.
Without it, the compiler infers `Nat` or `bool`. A local cannot reuse an
active local or parameter name. Duplicate functions, duplicate parameters
and unbound values are errors. Functions and values have separate namespaces.

The [required-static contract](../language/surface-grammar.md#required-static-constants)
defines `const` on values, functions and parameters. Here, `Scale` checks
symbolically. At the call from `Runtime`, the compiler substitutes `Limit`
(16) for `factor` and computes `multiplier` (32). When a condition is known
at instantiation, only the reachable branch needs its local constants
evaluated. Logical templates can retain symbolic static expressions.
This prototype makes no claim about erasure on a target.

The [scalar checker](tooling-protocols.md#portable-scalar-rules) keeps
known values and bounds when specialization returns an expression directly.
For example, if `Id(const Nat n)` returns `n`, the checker can establish
that `x + Id(1)` is a safe divisor. A retained `let` or conditional closes
the scope of facts from its body. The expression depth limit applies
after specialization too, including bindings for runtime arguments.

The return type is checked before Gallina emission. This complete example
reaches a type error at the Boolean result.

```holdfast-reject type
module ReturnType;
public Nat Count() => true;
```

The emitter maps user names to fresh identifiers so Gallina keywords and
library names cannot capture source references. There is no raw Gallina escape.
Types and constructors come from `Corelib.Init.Datatypes`. Natural arithmetic
and comparisons use `Corelib.Init.Nat`. Boolean equality uses nested conditionals.

The development frontend reports limit diagnostics for excessive source bytes,
block and expression nesting, binding depth or decimal-literal length. Target
resource bounds and integer widths belong to the target profile.

## Extended pure expressions

The [pure grammar](#source-fragment) defines precedence. Comparisons require
parentheses to nest. Repeated negation is permitted within the existing
expression bounds.

`!`, `&&` and `||` require Boolean operands. Equality and inequality require
two operands of the same supported type. Ordering and arithmetic require
naturals. For `a - b` the checker establishes `b <= a` using a known
operand bound or a matching fact from a branch or short-circuit condition.
The true branch of `if (used <= total)` can return `total - used`. For intentional truncation,
`Nat.SaturatingSub(2, 5)` evaluates to zero. Both forms emit
`Corelib.Init.Nat.sub`. Ordering emits `.ltb` and `.leb`, while Boolean
negation and short-circuit logic emit conditionals. Reversed ordering
must preserve left-to-right once-only operand evaluation through fresh bindings.
All generated binders remain disjoint from mapped source names.

Both logical operands undergo name/type and required-static dependency checks,
including dead operands. Evaluation and emitted conditionals evaluate the left
operand once and evaluate the right only when needed. Thus
`false && (huge * huge == 0)` can avoid a static arithmetic limit, while
`false && runtimeFlag` still cannot initialize a required-static constant.
The evaluator applies its work, depth, output and numeric limits.

The [expression fixtures](../../tools/tests/test_holdfast_expressions.py) check
expected values, emitted terms, refusal cases and original-source spans.
`holdfast-parser elaborate-qualify` replays independently expected constant
and runtime equalities with the kernel and assumption auditor.
[Playground examples](playground.md#extended-expression-examples)

## Hosted adapters

[The adapter generator](../../tools/toolchain/hosted.py) links trusted build
inputs to the synchronous C11 lowering on LP64. Append its output to the
checked translation in the same compilation unit after verifying the lowering
receipt. The adapter is additional host code outside that receipt. Compile
and exercise the complete unit. C11 type checks reject mismatched entry
signatures. The caller is responsible for source preconditions and for
matching loan modes to the declared permissions.

- `span_export` exposes `hf_<entry>` with one contiguous allocation and a
  length for each adjacent byte span, then scalar arguments. Zero spans
  omits the backing pointer. Select at most one mutable span by index or
  set `writable` for the last span. Provide a live allocation covering the
  sum of lengths, exclusive during mutation. Null pointers, length sum
  overflow and invalid Boolean values return minus one converted to the
  result type. Reserve that value when a distinct failure code is needed.
- `decimal_driver` accepts unsigned decimal fields on standard input,
  separated by ASCII spaces, tabs or carriage returns, one row per line.
  Empty lines are ignored. A final newline is optional. The entry takes and
  returns a single unsigned width. The driver prints one result per row.
  Overflow, malformed rows, stream failure and a configured rejection value
  terminate the process with failure. Consumers must also check row counts.
- `truth_table_driver` enumerates Boolean inputs in lexicographic order and
  writes one byte per result to standard output.
- `protocol_driver` runs a bounded sequence of calls on one zero-initialized
  external receiver shared across rows. HoldFast selects a zero-based method
  with `Operation(step)`, computes each unsigned argument with
  `Argument(step, column, firstResult, ...fields)` and checks each return
  with `Accept(step, result, ...fields)`. All values except the Boolean
  verdict use `u64`. The saved result starts at zero for each row. Foreign
  results convert to unsigned long. Callers supply a trusted method table
  with the correct argument widths. Unknown operations, narrowing failures
  and rejected observations stop execution. Earlier effects remain visible.

For pure sources, pass a checked module and the names of Boolean properties
to `boolean_proofs`. Each property takes zero through ten Boolean arguments.
The generated unit states universal truth and requests proof by case analysis
and reduction. Replay it with the exact source translation, check the kernel
profile and audit assumptions for every named theorem. Generation alone
provides no verdict.

Use `predicate_proofs` for Boolean results over up to 24 natural numbers
and Booleans. Each input ranges over its entire type. Optional case depths
name the initial natural values to split off, with a final successor case
for every larger value. Pass zero for Booleans, which split automatically.
An explicit case split has at most 4,096 branches and depth 64 per input.
The generated proof unfolds the translated definitions, follows branches,
and tries integer arithmetic and quotient and remainder laws. A failed
proof can mean an incomplete tactic. It gives no passing evidence.
[Collection contracts](hosted-collections.md) lift scalar results to lists.

[Ordered scans](../../tools/toolchain/hosted_scan.py) use natural states, a
fixed context of one to eight natural fields and list items of one to eight
natural fields. The named transition reads the current state, context and
item. `Valid` tests a state in context, `Clear` checks one more item,
`Ordered` compares two items and `Accept` tests a state in context against a
limit. Supply these four Boolean laws over the same definitions.

- `Progress` proves a step preserves validity, never decreases the state
  and clears the current item.
- `Minimal` bounds the step by every valid later state clearing that item.
- `Stable` shows that a step preserves clearance of each earlier item.
- `Down` transfers acceptance to a smaller valid state at the same limit.

The kernel checks the shape of each law by conversion. For a strongly
sorted list and valid initial state, `scan_spec` gives the least valid
state at or above the start that clears every item. From a valid zero,
`fit_exists` equates acceptance of that result with existence of any
valid accepted state clearing the list. These theorems concern the
mathematical fold. External iteration needs separate checks.
[Examples and rejection tests](../../tools/tests/test_holdfast_hosted_adapters.py)

## Offline host bindings

Use [the host emitter](../../tools/toolchain/pure_host.py) during packaging
when a Python caller must run without the HoldFast compiler. Pass the result
of `toolchain.check_source(source)` to `toolchain.pure_host.emit`. It returns
Python source for ordinary pure functions with positional calls, immutable
locals and conditional returns. Integer division rounds down. Logical
operators preserve short-circuit evaluation. The emitter rejects named
calls, constant declarations and names that could capture generated calls.

Callers validate that arguments are nonnegative integers or actual Booleans.
The generated functions use arbitrary-precision arithmetic. The emitter
imposes no evaluator work budget on the host program. Use trusted build
inputs, bind the exact HoldFast bytes to the distribution, compare generated
bytes during qualification and test the shipped functions against independent
results. A proof about the Gallina translation does not establish correctness
of Python emission or execution.

## Hosted surface functions

To package trusted functions that use host collections and control flow,
pass the [development parser](parser.md) response from
`parser.parse_source(compiled, source, surface=True)` to
[`surface_host.emit`](../../tools/toolchain/surface_host.py). This experimental
backend returns Python function definitions. It emits no imports. Bind each
simple namespace named by an `import` in the host module before calling the
generated functions. A declaration such as `import Host;` permits
`Host.Record` in a type and `Host.read(key: index)` in an expression.
Only use trusted source and bindings. A call can perform any operation
available through its receiver.

The emitter checks name resolution, lexical scope and the syntax of
assignments. Use `let` for a fixed binding and `var` to permit rebinding.
Member and index updates mutate the host object. Tuple unpacking,
conditionals, half-open ranges, collection loops and `while` are supported.
The [executable example](../../tools/tests/test_surface_host.py) also tests
rejection of unsupported syntax, shadowing and writes to immutable bindings.

This path uses Python semantics. `Int` and `Nat` annotations both map to
`int`. The caller enforces any natural-number domain. Integer division
rounds down. `Text`, `Bytes` and `Buffer` map to `str`, `bytes` and
`bytearray`. Collection types use host generics, `Maybe<T>` includes
`None`, and comparison to `None` uses identity. Check the generated module
together with the supplied namespaces using a host type checker. Run
application tests against the packaged output and bind the source, emitter
and generated bytes to the build. This syntax-only path supplies no HoldFast
elaboration, ownership checks, effect checking or proof evidence.

## Boolean web output

Export one function from a checked pure module as a default ECMAScript module
function. For example, build the playground's `Changed` comparison, then
import the resulting file in an ES module. [Example source](../../examples/basics/Expressions.hf)

```console
python tools/run.py holdfast-parser emit-web examples/basics/Expressions.hf Changed --output changed.mjs
```

```js
import changed from "./changed.mjs";
changed(false, true); // true
```

The selected public function takes zero to eight ordinary `bool` parameters and
returns `bool` in a single expression or return statement. The expression may use
its parameters, Boolean literals, grouping, `!`, `&&`, `||`, `==` and `!=`.
Every declaration in the file must pass the pure checker. Only the selected
function is exported. Calls with the wrong arity or a nonprimitive Boolean
argument return `undefined`. Parameters receive positional JavaScript names.
Equality uses strict Boolean comparison. [ECMA-262, 16th edition](https://262.ecma-international.org/16.0/)

For each export the [backend](../../tools/toolchain/web_output.py) runs the
exact generated bytes in the pinned Node.js executable on Ubuntu ARM64 or WSL.
Both `emit-web` and `qualify-web` accept `--node PATH` to select the executable.
Without this option they verify the first `node` on PATH.
Each Boolean tuple, in order from all-false to all-true, produces one primitive
result. For every tuple, `rocq c` checks an equality between the existing pure
Gallina interpretation and that observed result by conversion. `rocqchk`
independently checks the compiled library. The command then rereads the source
and atomically publishes the executed bytes. Its JSON result identifies the
source, exported function, JavaScript, Gallina, engine and Rocq switch and
includes the truth table. The correspondence covers this file and function under
the pure parser and Gallina interpretation.

The input limit is 65,536 bytes. The entry expression permits at most 128
syntax nodes within the pure compiler's depth limits. Its execution visits
at most those 128 nodes, with at most eight parameter type tests and one arity
check per call. The emitted module is at most 16,384 bytes. Qualification runs
at most 256 in-domain tuples, tests invalid callers, and allows ten seconds
for Node with a 32 MiB old-space limit and thirty seconds for each kernel tool.
The bounds describe this generated expression and qualification process.
Browser engine memory allocation and execution time depend on the host.

Run `python tools/run.py holdfast-parser qualify-web` to exercise four independent
truth tables and require the kernel to reject two changed JavaScript expressions.
[Runtime pin](../../THIRD-PARTY.md#boolean-web-execution-engine) ·
[Qualified client](../../tools/toolchain/web_output_check.py)

## Natural division and remainder

Division `/` and remainder `%` take two `Nat` operands and return `Nat`.
They share multiplication's precedence and associate left to right.
For example, `20 / 3 * 2` is `12`, `20 % 6 * 2` is `4` and
`20 / (3 * 2)` is `3`.

The checker must establish a nonzero divisor. A nonzero literal suffices,
and the true branch of `if (size != 0)` can use `count / size` or
`count % size`. Accepted expressions emit `Corelib.Init.Nat.div` and
`.modulo` for the natural quotient and nonnegative remainder. The static
evaluator uses the same mathematical operations. Both operands are checked
and evaluated once in source order.

The [division fixtures](../../tools/tests/test_holdfast_division.py) exercise
values, rendering, operand types and static dependency checks. Native kernel
replay also checks emitted terms. [Playground examples](playground.md#division-and-remainder-examples)

## Command and publication

[`holdfast check` and `holdfast emit`](#try-the-prototype) report the
location and kind of each failure. With `--output FILE`, `emit` publishes
Gallina atomically after a successful check. The parent directory must
exist and the destination cannot alias the source.
The [authoring policy](authoring-tools.md#compiler-commands-and-publication)
governs formatting and lints.

The emitter generates deterministic Gallina definitions with fully qualified
CIC operations. The source SHA-256 binds the exact input used for emission,
including formatted bytes after an explicit formatting write.
[Source correspondence](../extensions/unified-source-contract.md)

## Acceptance

Behavioral fixtures check expected translations, types, lexical scope, syntax
and resource refusals, exact source provenance and output publication.
The [parser comparison](parser.md#pure-parser-comparison) exercises both syntax
routes. [Kernel replay](elaboration-prototype.md#commands-and-acceptance) checks
generated terms and their assumptions. [Unified-source acceptance](../extensions/unified-source-contract.md)
governs production correspondence.

## Try the prototype

Install the [native tools](../../tools/README.md#native-tooling) and run
these commands from the repository root. Use `python3` on Linux or in WSL.

```console
python tools/run.py holdfast check examples/basics/PureFunctions.hf
python tools/run.py holdfast emit examples/basics/PureFunctions.hf
python tools/run.py holdfast eval examples/basics/PureFunctions.hf "Choose(true, 1)"
python tools/run.py holdfast eval examples/basics/Expressions.hf "Groups(17, 5)"
```

The second command prints the Gallina definitions. To save them, add
`--output out/Pure.v` after creating the `out` directory.
The [example](../../examples/basics/PureFunctions.hf) defines a cube and a Boolean guard.
`Choose(true, 1)` evaluates to `true` and `Choose(true, 2)` to `false`. The
emitted `HoldFast_PureFunctions` module contains `f_Cube`, `c_Base` and `f_Choose`. The
[expression example](../../examples/basics/Expressions.hf) adds Boolean
logic, comparisons and checked natural arithmetic.

The last two commands print `true` and `3`. Quote the expression to pass it
as one argument. The evaluator infers `Nat` or `bool`, checks the full source
and requires a single closed expression of at most 4,096 UTF-8 bytes.
Diagnostics point to the file for source errors and to `<expression>` for
errors in the supplied expression. For contracts, lemmas and theorems,
[verify the source with Rocq](testing.md#verify-claims). A single evaluation
establishes the value for that input only.

## Bounded compiler traces

For a packet compiler timeline, run
`python tools/run.py holdfast-parser first-slice --trace`. The receipt's
`compiler_trace` points to a Chrome Trace Event recording from surface
parsing through C lowering. It covers resolution, elaboration, Gallina emission
and three proof processes. Separate child tracks record the parent wait for
each proof process and identify its PID. The interval ends before the C
controls and Sail replay.

A complete packet recording has 12 events. Missing phases, clock faults,
cancellation and truncation fail validation. The receipt recheck verifies
the trace digest, event nesting, timings and child identities against the
bound source, outputs and proof-tool closure. That closure includes the
compiler and proof executables, loader dependencies, plugins and load roots.
[First-slice qualification](../language/first-release.md#first-slice-qualification) · [Trace format](tooling-protocols.md#compiler-decisions-and-performance-traces)

Run `python tools/run.py holdfast trace-qualify-packet-viewer --trace-processor PATH --output out/packet-viewer.json`
to import the deterministic packet fixture with the
[pinned Perfetto reader](../../THIRD-PARTY.md#independent-trace-importer). The
qualifier checks 11 nanosecond spans, track nesting, source byte counts and
three proof process IDs. Use
`holdfast trace-packet-viewer-validate out/packet-viewer.json --trace-processor PATH`
to recheck its receipt.

Create the destination directory and run these commands to record, render or
qualify a pure compiler trace.

```console
python tools/run.py holdfast trace examples/basics/PureFunctions.hf --output out/pure-trace.json
python tools/run.py holdfast trace-validate out/pure-trace.json --source examples/basics/PureFunctions.hf
python tools/run.py holdfast trace-render out/pure-trace.json --source examples/basics/PureFunctions.hf --output out/pure-timeline.html
python tools/run.py holdfast trace-benchmark examples/basics/PureFunctions.hf --output out/pure-trace-comparison.json
python tools/run.py holdfast trace-benchmark-validate out/pure-trace-comparison.json --source examples/basics/PureFunctions.hf
python tools/run.py holdfast trace-qualify-viewer --trace-processor /path/to/trace_processor_shell --output out/trace-viewer.json
python tools/run.py holdfast trace-viewer-validate out/trace-viewer.json --trace-processor /path/to/trace_processor_shell
```

`trace` records parsing and syntax decoding under `compile`, then
elaboration and emission with one span per source declaration. Declaration
spans carry the name, kind and one-based Unicode code-point location. Static
specialization stays in its calling declaration's span. Trace events use
microseconds from `perf_counter_ns` and logical process and thread ID 1.
`C` events count source bytes and `X` events record intervals.
[Perfetto formats](https://perfetto.dev/docs/getting-started/other-formats)

The schema-3 manifest binds source bytes, Python, compiler and parser inputs,
locks and the exact runtime closure, including the checked parser worker and
its loaded images. Windows also binds the WSL transport and guest Python.
Identity hashing runs outside timed intervals. `--max-events` sets the event
limit, up to 4,096. Dropped events are counted. Publication is atomic and
refuses source aliases. Refused source can publish a diagnostic trace and
still exits nonzero. `trace-validate` requires a fresh, complete recording.
[Trace controls](../../tools/tests/test_holdfast_compiler_trace.py)

[`trace-benchmark`](../../tools/toolchain/trace_benchmark.py) alternates plain
and traced translation in one host process. It times translation including
the wait for the parser. Recorder setup, identity hashing, trace export and
validation, and report publication run outside the timed interval.
Both modes must emit identical Gallina and every trace must be complete.
The schema-1 report records sample order, elapsed and bookkeeping
nanoseconds, summary statistics and signed overhead. Recorder bookkeeping
cannot exceed the elapsed time of its own traced run.

By default the benchmark warms up once and measures seven pairs. Use
`--warmups` for 0 to 5 warmup pairs and `--samples` for 1 to 31 measured
pairs. To qualify against `--max-overhead-ppm N`, use at least one warmup
pair and seven measured pairs. Both durations in every measured pair must
be positive. The budget limits the increase in total elapsed time relative
to the plain total, in parts per million, before rounding. The published
qualification tests the pure and expression examples with a 250,000 ppm budget.
[Benchmark controls](../../tools/tests/test_holdfast_trace_benchmark.py)

`trace-qualify-viewer` checks the provisioned Perfetto executable
against the pinned digest for its platform. It runs two SQL queries and
checks six expected spans, depths, worker IDs and counters. It also exercises
seven controls for stale, malformed or incomplete recordings. The reader has
a 30-second deadline and the report publishes atomically.
`trace-viewer-validate` verifies receipt bindings without rerunning the reader.
[Reader pins](../../THIRD-PARTY.md#independent-trace-importer) · [Viewer controls](../../tools/tests/test_holdfast_trace_viewer.py)

### Offline browser timelines

`trace-render` validates a complete current schema-3 recording and writes a
self-contained HTML timeline. The timeline includes keyboard-focusable tooltips,
a searchable table of exact microsecond values and SHA-256 bindings. Its content
security policy pins the inlined assets. The input is limited to 2 MiB and the
atomic HTML output to 4 MiB. Qualify the renderer with a provisioned Chromium
executable.

```console
python tools/run.py holdfast trace-qualify-browser --browser /path/to/browser --browser-sha256 <sha256> --output out/trace-browser.json
```

The qualifier opens a temporary file in headless Chromium with a 30-second
deadline. It checks layout, colors, keyboard focus, tooltips, source counters
and filtering, and binds the exact browser, renderer, harness and HTML bytes.
[Browser controls](../../tools/tests/test_holdfast_trace_html.py)
