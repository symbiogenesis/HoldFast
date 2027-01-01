<!-- seo-title: Borrow conflicts and loan lifetimes in HoldFast -->
<!-- description: Use the HoldFast loan analyzer to trace shared and exclusive borrows, locate conflicting accesses, and see where each path must restore access. -->

# HoldFast loan-analysis diagnostic

Given explicit flow facts, the diagnostic proposes where loans can end
and reports conflicts and outstanding obligations. To accept source code,
the checker must also [relate those facts to the program](core-design.md#borrow-analysis-promotion).

## Input and composition

The Python API accepts a finite control-flow graph with named owners, field
projections, named invariant clauses and parent-linked shared or exclusive
loans. `lower_function` and `lower_module` build graphs from schema-2 ASTs.
`analyze_function` and `analyze_module` combine lowering and analysis.
Events cover loans, receiver reservation and activation, accesses, moves,
capture bindings, uses, per-conjunct invariant opening and closing
(`open ... lifts`), outcome-specific returns and unsupported suspension.
Boxes, optional values, cells, callbacks and protocol wrappers use the same
explicit loan and capture facts. Call names, source spelling and pointer
inequality give no authority, owner identity or field partition. Unknown
overlap leaves an obligation.

With `replay_regions=True`, `analyze`, `analyze_function` and `analyze_module`
run the [region proof](../assurance/source-theory.md#finite-analyses) before
using each solution. This option requires the [native proof tools](../../tools/README.md#native-tooling).
A failed replay stops analysis. The default keeps analysis in memory.
[Conditional return](../../tools/tests/test_holdfast_region_replay.py#_parsed) ·
[Replay controls](../../tools/tests/test_holdfast_region_replay.py#_region_tables)

A higher-ranked origin can travel from one local to another and back at
a later program point. The [solver](../../tools/toolchain/regions.py#RegionSolver)
records each source and destination once per point. Reusing a local name
in an explanation cannot suppress an [escape through a later binding](../../tools/tests/test_holdfast_region_replay.py#_revisit).

For supported implicit `ref` calls such as `buf.Update(buf.length)`, reserve
before the read and activate after it. A live overlapping view conflicts
at activation. Fixed-field receiver views reserve and activate one loan for
each selected field. Indexed and growth-sensitive views require a separate
range proof.
[Receiver timing](core-design.md#two-phase-receiver-borrows) ·
[Fixtures](../../tools/tests/test_holdfast_loans.py#_located_receiver_timing)

When argument evaluation conflicts with a reserved receiver, the checker
links the receiver selection to the conflicting operation. For a second
invocation of the same `FnOnce` callback, it links the first and second
calls. The diagnostic session reports these sites in execution order and
highlights the conflicting operation.
[Receiver conflicts](../../tools/tests/test_holdfast_loan_returns.py#_two_phase_receiver_replay) ·
[Callback reuse](../../tools/tests/test_holdfast_loan_returns.py#_lending_iterator_gat_and_hrtb)

### When a write invalidates a fact

A stale fact diagnostic highlights the rejected use and links it to the
earlier fact and the operation that invalidated it. For example, after
`var s = Span.AllocZeroed(4usize);` the assignment
`s = s.Slice(0usize, 1usize);` reduces the length to one. The diagnostic on
`s[2usize]` points to both statements. Index five would have failed even
before the assignment, so its error omits that explanation.

The [source checker](../../tools/toolchain/elaborate_refinements.py) uses the
checked operand and its preceding value. It can explain a changed span or
index, an assertion about an earlier literal, or a division or remainder
whose nonzero check predates a write. An earlier argument or operand can
write through a loan before the next read. Recheck the current value or
save the earlier value before the call if the calculation needs it.
[Evaluation order](#two-phase-receiver-trial) ·
[Source controls](../../tools/tests/test_holdfast_fact_loss.py)

In a supplied graph, `AssumeRefinement` records a fact about a place.
A write or move with possible overlap or a change to a dependent index
invalidates it. `UseRefinement` then reports the origin, first invalidation
and use on that path. A fresh assumption replaces the earlier history.
`DropRefinement` clears it. The source checker and graph use separate
evidence. Neither may use the explanation to discharge an obligation.
[Graph controls](../../tools/tests/test_holdfast_loans.py#_ante_stable_vs_unstable_and_refinements)

### Output loans and control flow

For [inline outputs](surface-grammar.md#concise-syntax-refinements), argument
evaluation precedes the fresh initialization loans. Each output has its own
owner. The call writes through the loan and closes it before the first local
read. The checker takes any [verdict duties](reference.md#errors-and-failure)
from the checked output type, including individual fields in a record. A later
`out` call on a mutable local requires the previous verdicts to have been
handled and leaves the replacement verdicts due.
[Output controls](../../tools/tests/test_holdfast_concise.py)

Names must be unambiguous per path. Children stay within parent footprints
and shared parents grant only shared children. Validation rejects missing
references, duplicate node identities, malformed edges, self-loops, irreducible
cycles and nodes without a path to an exit. Supported natural loops reach a
header fixpoint by propagating demand and state across back edges. Diagnostic
locations follow forward edges within a traversal. Source termination has
separate requirements. [Loop rules](core-design.md#loans-and-control-flow)

The analyzer combines backward demand with forward abstract interpretation.
Joins and loop headers merge states with equal handles, loan routes and
footprints, invariant debts, owner availability and relevant binder history.
Conditionals with only ended local loans therefore need one state per join.
`Limits` bounds owners, nodes, captures and work. Its path limit bounds
distinct join states and terminal reports. Exhaustion raises
`AnalysisRefusalError` before publication.
[Analyzer](../../tools/toolchain/loans.py) ·
[Promotion contract](core-design.md#borrow-analysis-promotion)

The [iteration-local view check](../../tools/tests/test_holdfast_loans.py#_iteration_local_views)
models a fallible read into a scoped place. A helper reads a pair of shared
views through a second wrapper. Computing a count ends both child loans and
their parent before the loop reuses the buffer. Moving a use past that write
reports the write and later use. Returning the wrapper instead reports the
scoped parent at the return. These are graph diagnostics. The language still
requires a place for an explicit [`in` argument](reference.md#loans-and-parameter-modes).

### Ownership loop transfers

For an [ownership loop](core-design.md#ownership-loops), map each
incoming argument to its header binder. On `recur`, follow demand for that
binder back to the corresponding argument on that edge. A move consumes the old
binding. Installing the successor preserves the transferred owner's identity,
captures and outstanding duties. Compare states at the header using binder
positions so a fresh iteration needs no growing history of local names.
Distinct loan origins and restoration routes must still remain distinct.

For `break move current;`, send the owner straight to the result. There is
no path on which that transfer also supplies the next iteration. Report a
second move at its use and a missing transfer at the responsible exit. For a
loan surviving the transfer, show the loan origin, move and later demand.
The [two bounded clients](../tooling/ownership-loops.md) have a separate checker from the
[lending replay](#lending-filtering-loops-with-borrowed-returns).

## Inference and obligations

States track captures, active and suspended loans and per-conjunct debts.
A handle with different incoming grants retains distinct states. Equivalent
states share subsequent flow and combine prior issues and restoration evidence.
Backward demand follows transitive captures and loan ancestry. Forward analysis
detects competing access, use before creation or after move, and invalid
reborrows. Infer ends at last use, descendants first. Each end records a
restoration obligation with path and location. Restoration proof, cleanup,
tracked disposal and verdict handling remain separate duties.

For a symbolic bound such as `a + m <= b`, the diagnostic needs an earlier
proof that `m > 0` on the same path before it records `a` and `b` as
distinct. Whole-value writes to `m`, including through a mutable argument,
invalidate that positivity fact. Dynamic offset guards involving shadowed
names leave separation to a separate proof.

The diagnostic records strict index separation where a non-strict comparison
is false, for example on the continuation after `if (i >= j) { return ...; }`.
Each short-circuit failure edge carries only the facts established along that
edge. For `i <= j && i >= j`, either failure proves the indices distinct.
If an unrelated conjunct can fail with equal indices, the diagnostic retains
an overlap obligation on that path.
Each link of a [comparison chain](reference.md#expressions-and-operators)
adds facts to its own success or failure edge. The next operand is evaluated
once and only after the preceding comparison succeeds. A later operand can
use separation established by an earlier link, and writes to either index
invalidate the fact before the next comparison or the branch body.
Every `while` guard runs before either successor. The true edge contributes
facts to the loop body, and the false edge contributes facts to normal exit.
An explicit `break` carries the facts at the break site to the exit join.
[Control-flow cases](../../tools/tests/test_holdfast_loans.py#_lowered_proved_facts_and_richer_guards)

Access needs a grant unsuspended by overlapping descendants. Disjoint fields
stay accessible, and unknown projections or aliases leave overlap obligations.
Nested member and index accesses retain the route of the originating handle
through grouping. Index expressions are evaluated in projection order.
A copied scalar can outlive the loan, and a competing grant before the last
projected read reports the original grant, the competing grant and the use.
[Core loan rules](core-design.md#loans-and-control-flow) ·
[Source and Rocq replay](../../tools/tests/test_holdfast_loan_returns.py#_nested_projection_loans)

An explicit return summary can transfer a shared view of a declared borrowed
parameter, retaining ancestor restoration duties and suspending overlapping
parent access. Scoped ancestry survives moves, nested reborrows, wrapper
captures and unscoped descendant returns. The error sibling restores locally.
Local-owner or exclusive escapes produce diagnostics. Returned closures must
include transitive captures. Suspension and open invariants leave unsupported
cases or open obligations.

Reports record conflicts, obligations and path-specific ends and escapes.
Source acceptance requires checked restoration, captures, effects and interpretation.

## Using the diagnostic

[loans.py](../../tools/toolchain/loans.py) exposes immutable graph/event
records and `analyze(owners, graph, limits)`. Run its focused behavioral checks
with `python tools/run.py test --only test_holdfast_loans --jobs 1` on Windows
or `python3 tools/run.py test --only test_holdfast_loans --jobs 1` on Linux.
The graph below models one path that returns a view and another that writes
to its backing after the view becomes dead.

```python
from toolchain.loans import Access, Borrow, Graph, Loan, Node, Owner, Place, Return, analyze

input_place = Place("input")
report = analyze((Owner("input", borrowed=True),), Graph("lend", (
    Node("lend", Borrow(Loan("view", "input", input_place)), ("ready", "error")),
    Node("ready", Return("Ready", ("view",))),
    Node("error", Access(input_place, "write"), ("rejected",)),
    Node("rejected", Return("Rejected")),
)))
```

The `Ready` path retains the shared view and suspended parent footprint. On
`Rejected`, no later use demands the view: its proposed end precedes the write,
and its restoration remains an unresolved obligation. `PathReport` keeps those
outcomes separate. `Issue` describes a detected conflict or unsupported operation;
`Obligation` and `Restoration` retain unresolved premises. `AnalysisRefusalError`
means malformed input or incomplete exploration and returns no report.

`Use` reads through a handle's retained loans or reads an owner root. `Bind`
retains captures without accessing their contents. `Move` transfers a
descriptor's availability.
`Drop` removes availability without running resource disposal or extending a
dead loan's demand. Moving an owner root is an explicit `Access(..., "move")`;
partial owner moves remain unsupported. Array projections use `"*"` and retain
explicit overlap/containment obligations. Whether a `Graph` is constructed
directly or lowered from a schema-2 surface AST via `lower_function` /
`lower_module`, its owner and projection facts remain explicit inputs rather
than proved source semantics.

<a id="diagnostic-disposition"></a>

## Acceptance

The [loan tests](../../tools/tests/test_holdfast_loans.py) check structural refusals,
path-local demand, move and transitive capture accounting, symbolic overlap,
restoration order and returned outcomes. The
[join fixtures](../../tools/tests/test_holdfast_loans.py#_correlated_loan_origins_at_join)
exercise three alternative exclusive routes and a write that conflicts with
only one incoming footprint. An
[independent branch-demand oracle](../../tools/tests/test_holdfast_loans.py#_generated_branch_demand_oracle)
checks conflict and restoration locations while varying each branch's reads and
writes. Unsupported operations and budget exhaustion have distinct refusal cases.

The [abstract resource certificate](../../tools/rocq/loan_soundness.v) supplies
successor points from the graph entry to a declared exit. Replay checks each
edge and executes the instruction stored at its source point. The
[scoped lending replay](../../tools/tests/test_holdfast_loan_returns.py#_replay_lending_source_graph)
checks the last write and restoration on connected paths of the explicit
`else` variant of the [mixed-exit fixture](#lending-filtering-loops-with-borrowed-returns).
With a fixed abstract owner element and frame, it refuses a regrant after
removing either back-edge restoration and refuses an exit after removing either
break restoration. Controls also remove edges and attempt an overlapping direct
owner write while the element loan is active.

## Conditional borrowing comparison

The first release requires proof-backed separation and path-sensitive loan
analysis in ordinary builds. These comparisons exercise the current
mathematical frontend and measure precision and cost on specific workloads.
[Default borrow checking](first-release.md#default-borrow-checking)
A comparison under [client qualification](first-release.md#qualification) freezes independently
reviewed client behavior, expected decisions and the compared guarantee
endpoints. Pin the compiler/analyzer revision and configuration, explicitly
distinguishing original Polonius from Polonius Alpha. Pin the selected
[Ante design](../extensions/interior-mutability.md#ante-as-a-candidate-for-static-invalidation)
and identify its implemented subset; a design example supplies no compiler
verdict. Supplied graph diagnostics and source checking have different endpoints.

Run `python tools/run.py holdfast-borrow-compare` with the pinned Rust nightly
installed through rustup and its host linker available. The command checks the
compiler revision, replays the default and the explicit NLL, legacy Polonius
and Polonius Alpha modes, and validates diagnostic codes and source lines. It runs
the observation tests for accepted configurations and records the fixture
digests and compiler flags. The higher-ranked callback replay also runs with the
next-generation trait solver. [Recorded comparison](../assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients)

### Held-out sample rack

The [comparison](#conditional-borrowing-comparison) starts each call with
four numbered bins containing `[6, 17, 39, 84]`. The independent baseline and
a separate review fixed these observations before adapting any implementation.
Check all four bins both before and after caller reuse. All indices are
zero-based. A write changes exactly one bin.

| Operation | Inputs and observation | Invalid neighbor |
| --- | --- | --- |
| Peek or rotate | For each distinct `i, j` below four, borrow bin `i`. Peek reads it before replacing it with 115. Rotate replaces bin `j` with 115 while the borrow is live, then reads bin `i`. Both return the original value of bin `i`. | Move the peek read after replacement. Separately change the rotate target to `i`. |
| Select or reset | For each `i` below four, success returns a read-only one-byte view of bin `i` without writes. Failure replaces bin `i` with 115 and returns an error without a view. | Overwrite the selected bin before returning the live view. |
| Lend a pair | Lend bins in order from 1 up to an exclusive end of 1, 2 or 3. Empty and partial cursors return no pair and leave the bytes intact. A full pair returns the original second byte (39). Only when the copy flag is set does the second bin receive the first byte (17). Test both flags at every end. | Read the first item after granting the second. Independently overwrite the owner while the second item is live. |

After the last use of a view or item, overwrite bin `i` (bin 2 for the cursor)
with 222. In the distinguishing rotate case `i = 2, j = 0`, expect 39,
then `[115, 17, 39, 84]` and finally `[115, 17, 222, 84]`. For peek with
the same indices the intermediate bins are `[6, 17, 115, 84]`.

Require acceptance and model replay on ordinary HoldFast elaboration.
Expect all invalid edits to fail at the conflict or live use. For Rust,
expect direct rotation to fail, checked disjoint access to pass and the
associated-item cursor to pass. Compare all four pinned modes and check the
cursor with the next trait solver as well. For Ante, compare replacement of
one-element rows by clearing and refilling them. Expect invalidation of the
live read and acceptance with separate owners. Restrict this comparison to
the shared invalidation operation. Record unsupported constructs separately.
Run accepted peer programs against the same bytes. Give each compiler or
program 60 seconds per case and the kernel 180 seconds. A timeout gives no
decision. Keep measured checking times separate from proof and execution
times. These trials make no claim about speed or final-image behavior.

Run the following commands from the same revision. Supply the
[pinned Ante checkout](../../tools/README.md#ante-borrow-comparison) in
the guest. Each command checks the expected decisions and prints a JSON
report with fixture digests and timings.

```console
python tools/run.py holdfast-borrow-compare --rack-holdfast
python tools/run.py holdfast-borrow-compare --rack-rust
python tools/run.py holdfast-borrow-compare --rack-ante /path/to/ante
```

The [HoldFast replay](../../tools/toolchain/sample_rack.py) checks the
[whole module](../../tools/tests/fixtures/sample-rack.hf) in Rocq.
It also lowers the span declarations before `RackCursor` and runs the
[C11 caller](../../tools/tests/fixtures/sample_rack.c) with guard bytes and
different cursor and base offsets. The lending cursor uses the model only.
The [Rust controls](../../tools/tests/fixtures/sample_rack.rs) isolate each
invalid edit from the rejected direct rotation. The
[Ante rewrite](../../tools/tests/fixtures/sample_rack_rewrite.an) dispatches
on the two indices and gives the helper separate owners.
See the [sample rack results](../assurance/completion-log.md#q25cc-compare-borrow-checking-alternatives-on-held-out-clients).

### Nested row invalidation

The nested-row client starts with three nonempty rows. It borrows row `i`,
clears row `j` and observes the first byte of the borrowed row after the
clear. The indices must be below two and different. The observation includes
all three rows after the operation, with a third row to check the frame.
Equal or out-of-range indices leave every row unchanged and produce no byte.

On the default mathematical frontend, the `Nat` inequality justifies the
shared `in rows[i]` and exclusive `ref rows[j]` arguments to the helper. The
coincident and guard-free controls are refused at the exclusive argument.
Rocq checks the returned byte and restored vector for arbitrary row contents
and indices in the emitted model. The pinned Rust modes and Ante reject the
direct and coincident forms. Rust's `split_at_mut` rewrite and Ante's
separate named row owners pass the 16 observation pairs. The HoldFast result
ends at the mathematical model. [HoldFast fixture](../../tools/tests/fixtures/nested-indexed-invalidation.hf) ·
[Rocq replay](../../tools/tests/test_holdfast_borrow_comparison.py) ·
[Rust fixture](../../tools/tests/fixtures/nested_indexed_invalidation.rs) ·
[Ante direct fixture](../../tools/tests/fixtures/nested_indexed_invalidation.an) ·
[Ante rewrite](../../tools/tests/fixtures/nested_indexed_invalidation_rewrite.an)

You can also borrow an element locally with `let x = in coll[i];` or
`let x = ref coll[i];`. The mathematical elaborator checks both forms
directly on `Vec<T, n>`, `Seq<T>`, `Span<byte>` and `Slots<T, capacity>`.
At each later access through `x`, it checks that reachable owner updates
preserve the index. It also requires proof that any conflicting loan created
since the borrow uses a separate index, including on paths that have joined.
[Direct indexed fixture](../../tools/tests/fixtures/direct-indexed-borrows.hf) ·
[Direct indexed replay](../../tools/tests/test_holdfast_borrow_comparison.py)

With Cargo and a C compiler installed, add `--ante-checkout CHECKOUT` to the
comparison command. It verifies the pinned checkout and submodule,
builds the compiler from an isolated copy with its lockfile and C backend,
checks both invalidation diagnostics at the live read and executes the
accepted rewrite. Run
`python3 tools/run.py test --only holdfast_borrow_comparison --require-toolchain`
on the guest for the HoldFast verdict and kernel replay.
[Ante prerequisite](../../tools/README.md#ante-borrow-comparison)

### Branch-local view use

A shared one-byte slice of `values[i]` is created before a branch. On one
path the caller reads through the slice, overwrites `values[i]` and returns
the saved byte. On the other path the guard `i != 0` proves that the write to
`values[0]` preserves the slice before the caller reads it. When `i == 0`
on that path the caller skips the write. The default mathematical frontend
checks the reachable owner write history at each read. Using the view after
the first path's overwrite or changing the second write to `values[i]` is
refused at the affected read.
[HoldFast fixture](../../tools/tests/fixtures/branch-view-last-use.hf) ·
[Checked replay](../../tools/tests/test_holdfast_loan_returns.py#_branch_view_last_use)

The four pinned Rust modes reject the direct spelling at the disjoint write
and reject both overlapping controls. The safe rewrite splits at `i` on the
path where the view remains live. It uses `split_at_mut`'s usual bounds
check and passes the shared returned-byte, writeback and frame observations
for all 16 tested inputs.
[Rust fixture](../../tools/tests/fixtures/view_last_use.rs)

### Lending filtering loops with borrowed returns

The range-loop fixture marks skipped elements on the continue path and can
return early with a read-only `Span<byte>` borrowed from its `ref` owner.
The mathematical elaborator checks the loop invariant at entry and on each
iteration. It checks that writes on the returning path preserve the slice.
The generated `NatFold` uses a `Unit + R` tag to freeze the result and owner
writeback after an early return and includes the fallthrough exit.
[Lending filter source](../../tools/tests/fixtures/lending-filter-return.hf) ·
[Lending filter replay](../../tools/tests/test_holdfast_loan_returns.py#_lending_filter_return)

A lending filter can return a view and initialize a separate `out` parameter.
The hit initializes the selected index before returning the view. Exhaustion,
including an empty range, initializes the index on the fallthrough path. The
checker applies the same initialization obligation to early and fallthrough
returns in a `while` loop.
[Parameter modes](reference.md#loans-and-parameter-modes) ·
[Initialization replay](../../tools/tests/test_holdfast_loan_returns.py#_returning_loop_out_initialization)

For the [filter with a starting index](../../tools/toolchain/lending_loop_lowering.py#QUALIFICATION_SOURCE),
the [core execution proof](../../tools/rocq/lending_loop_resources.v#correspondence)
starts from a finite store, initialized owned bytes, a separate writable
output location and a fresh loan identifier and duty. Other nonlocal loans
may remain in the caller's frame. At every length and valid start, core
reads and writes agree with the [C operation model](../../tools/rocq/lending_loop_lowering.v#c_lending_filter).
Each skipped zero is read and overwritten once. The filter reads the first
nonzero byte once, leaves it unchanged and writes its index to the output.
At exhaustion it writes the length. The [visit budget](../../tools/rocq/lending_loop_resources.v#budget)
is the skipped count plus one, including the last guard on exhaustion.

On a hit the caller can read the selected byte through the returned view.
The [caller proof](../../tools/rocq/lending_loop_resources.v#resume) rules
out an owner write while the view is live. Closing it restores the caller's
loan table and duties, permits a write and invalidates the old view.
The error exits return the caller's resources immediately. The output
location is initialized on both paths. The proof assumes a valid mapping
from the span cursor to store locations and representable address arithmetic.
It covers the operation model before compilation to target instructions.

Run `python tools/run.py holdfast-parser check-lending-loops` to compare
the [generated Gallina and core results](../../tools/rocq/lending_loop_replay.v#executions)
with the C model and [recorded C calls](../../tools/toolchain/lending_loop_trace.c#trial).
For lengths zero through four the replay enumerates every zero mask,
valid start and accept flag. It checks the returned descriptor, selected
byte, output index, owner and frame. The instrumented builds also report
the ordered reads and ordered writes separately. These probes observe
span helper calls and assignments to the output, before optimization.
The [controls](../../tools/tests/test_holdfast_lending_loop_lowering.py#_trace_controls)
change the cursor, repeat a read whose result is discarded and remove
an expected output site. `--no-rocq` omits the kernel comparison.

A lending range with explicit branches checks the current index against the
range bounds. On `break`, it checks the invariants at that index. On a
continuation, it checks them at the next index and proves that any declared
measure decreases. A conditional `continue` skips the remainder of its
iteration, including a later `break`, and carries its writeback to the next
iteration. Separate `continue`, `break` and early `return` guards before a
borrowed return retain their writeback on exit. The statements that follow
each guard are checked under its false condition. An exhaustive Boolean match
with unguarded `true` and `false` arms uses the same path checks, regardless
of arm order. When one arm always exits through `break`, `continue`, or
`return`, the remaining body is checked under the surviving arm's guard and
writeback. This includes nested blocks and
nested conditionals whose arms both exit. The surviving arm's local names
expire and its `using` resources are disposed before the remaining body.
A symbolic `break` or `continue` crossing an iteration-local `using` boundary
is refused at the resource declaration. A `using` scope that encloses the
whole loop permits those loop exits.
A borrowed return must survive the writes on its path.
[Scoped cleanup](first-release.md#scoped-cleanup-and-receiver-calls)

Rocq checks the view, descriptor restoration, byte writeback and frame for
a hit, a break, an early error return, exhaustion and an empty range starting
at the upper bound.
[Source](../../tools/tests/fixtures/lending-range-exits.hf) ·
[Replay](../../tools/tests/test_holdfast_loan_returns.py#_lending_range_exits)

A `while` loop can carry a shared borrowed input while updating a separate
record. Its early return checks the borrow's declared region. Returning an
input from an unrelated region is refused at that return. Rocq checks the
returned byte, record writeback and untouched field in the emitted model on
early, ordinary and zero-trip exits.
[Source](../../tools/tests/fixtures/returning-while-view.hf) ·
[Replay](../../tools/tests/test_holdfast_loan_returns.py#_returning_while_view)

A returning `while` can also carry a mutable `Span<byte>` parameter. Active
iterations require a positive termination measure. Each continuing path must
preserve the invariant and strictly decrease that measure. The mathematical
replay checks descriptor restoration, the updated prefix and untouched bytes,
and caller reuse on early, ordinary and zero-iteration exits.
[Source](../../tools/tests/fixtures/returning-while-span.hf) ·
[Replay](../../tools/tests/test_holdfast_loan_returns.py#_returning_while_span)

For `foreach (ref byte element in values)` over a symbolic-length `Span<byte>`,
the [iteration rules](first-release.md#sequence-models-and-iteration) apply
independently on each path. Rocq checks the count, owner bytes and frame
on early exit, exhaustion and empty input.

| Replay | What the checker exercises |
| --- | --- |
| [Element loan](../../tools/tests/test_holdfast_loan_returns.py#_lending_span_iteration) and [early break](../../tools/tests/test_holdfast_loan_returns.py#_lending_span_break) | Writeback, restoration and the exit invariant. Competing accesses and retained views fail. |
| [Guarded continue](../../tools/tests/test_holdfast_loan_returns.py#_lending_span_continue) | Only fallthrough executes the rest of the body. The loan graph records each path's last write. |
| [Guarded break](../../tools/tests/fixtures/lending-span-guarded-break.hf) and [mixed exits](../../tools/tests/fixtures/lending-span-mixed-exits.hf) | Successive top-level Boolean guards ending in `break` or `continue`. The [replay](../../tools/tests/test_holdfast_loan_returns.py#_lending_span_mixed_exits) also pairs those exits with an explicit `else`. |

### Indexed collection iteration

The [sequence search](../../examples/math-packages/sequences/v1/Search.hf)
can return the [current position](first-release.md#sequence-models-and-iteration)
directly. In `foreach (ref item, let i in dst)`, the checker suspends `dst`.
Access to a second span requires proof of disjointness. The unconditional
copy `item = src[i];` also needs read access and `dst.Length <= src.Length`.

The mathematical prototype requires a direct span, vector or slots owner
for mutable iteration. Pure sequences are immutable. Native C11 lowering
supports named byte spans in all three element modes.
[Loop syntax](surface-grammar.md#ergonomic-authoring-and-bounded-collection-iteration) ·
[Source](../../tools/tests/fixtures/indexed-lending.hf) ·
[Rocq and C11 replay](../../tools/tests/test_holdfast_indexed_iteration.py#_lending)

### Symbolic Span separation

For indexed call arguments into the same collection, any exclusive loan needs
proved index separation from overlapping candidates. For two slice views, the
checker compares their footprints relative to the same owner. The guard
`i < j && j < 4` allows a shared loan at `i` and an exclusive loan at `j`.
Rocq checks the result, writeback, preserved frame, and unchanged failure
state. The pinned Rust modes reject the direct call and its coincident neighbor.
Their `split_at_mut` rewrite passes.
[HoldFast replay](../../tools/tests/test_holdfast_loans.py#_mixed_indexed_loans) ·
[Rust fixture](../../tools/tests/fixtures/mixed_indexed_loans.rs)

For `view[i]` beside `owner[j]`, the checker adds every slice offset to `i`.
`.ReadOnly()` preserves the offset and extent. For example, after two slices
starting at offset 1, separation from owner index `j` requires
`j != 2usize + i`. An earlier write or fill must preserve a slice on every
reachable branch. A pending update from another mutable argument can leave
the check unresolved.
[Owner-coordinate replay](../../tools/tests/test_holdfast_loans.py#_owner_coordinate_indexed_loans)

If different branches select different slices, the checker verifies
readability, bounds, and owner-relative separation on every path reaching the
call. A conditional return checks that intervening writes miss the returned
slice and that an error exit restores the owner.
[Correlated call replay](../../tools/tests/test_holdfast_loans.py#_correlated_indexed_loans) ·
[Conditional return replay](../../tools/tests/test_holdfast_loan_returns.py#_conditional_view_return)

When a joined path keeps a view of `values[i]`, the checker checks each branch's
writes against the branch facts. Writing index 1 when `i == 0` and index 0
otherwise preserves the view. Writing index `i` fails. Rocq checks the result,
writeback, and frame. The pinned Rust modes reject the direct form and
accept a rewrite with a runtime `get_disjoint_mut` check.
[HoldFast replay](../../tools/tests/test_holdfast_loan_returns.py#_joined_view_return) ·
[Rust fixture](../../tools/tests/fixtures/joined_view_return.rs)

The correlated-return fixture selects the slice at index 0 on one branch and
index 1 on the other. A write to the opposite index preserves each slice.
A write to the selected index or a write controlled by an independent
condition fails. The pinned Rust modes reject the direct form and accept moving
view creation into each branch.
[Correlated return replay](../../tools/tests/test_holdfast_loan_returns.py#_correlated_view_return) ·
[Rust fixture](../../tools/tests/fixtures/correlated_view_return.rs)

A range loop can write 9 to every index in `[0, n)` while a shared view at
index 3 remains live. The bound `n <= 3` establishes separation.
With only `n <= 4`, the return fails because the loop can overwrite index 3.
`.Fill` follows the same half-open interval rule for empty and adjacent ranges.
Rocq checks the original byte, updated bytes, and unchanged error state.
[HoldFast fixture](../../tools/tests/fixtures/loop-view-return.hf) ·
[Kernel replay](../../tools/tests/test_holdfast_loan_returns.py#_loop_view_return)

A type-qualified interface call that returns an exclusive associated item
from one named `ref` argument retains that argument's loan until the item's
last use. The pair cursor writes through one item, lends again, and writes
through the next item. Rocq checks the complete owner state for either
starting step. Moving the first write after the next lend is refused at the
second grant. The four pinned Rust modes agree on both decisions, with Ante
outside the implemented comparison subset for this case.
[HoldFast replay](../../tools/tests/test_holdfast_borrow_comparison.py#_lending_pair_cursor) ·
[Rust fixture](../../tools/tests/fixtures/lending_pair_cursor.rs)

The mathematical elaborator counts reads and writes through `shared ref`
parameters against the declared effect bounds. An interface call uses a
type-qualified method and an explicit writable argument, as in
`byte.Reset(shared ref slot)`. A later read of `slot` observes the write.
[Shared mutation replay](../../tools/tests/test_holdfast_loan_returns.py#_shared_mut_and_ante_beat_proofs)

While an exclusive element loan is live, an indexed read through the owner
needs separation from that loan at the read site. A guard `i <= j` permits
equality, and a guard from a sibling branch supplies no evidence. Writes
through a collection alias or a reborrowed element field update the owner
and preserve the untouched fields.
[Indexed owner reads](../../tools/tests/test_holdfast_borrow_comparison.py#_indexed_owner_reads) ·
[Nested writeback](../../tools/tests/test_holdfast_loan_returns.py#_nested_projection_loans)

The mathematical elaborator, [region solver](../../tools/toolchain/regions.py),
and [loan analyzer](../../tools/toolchain/loans.py) also exercise these cases.

| Case | What the fixture checks |
| --- | --- |
| Locations and regions | Location-sensitive origins and subsets, covariance for `in`, invariance for `ref` and `shared ref`, explicit `Outlives<'a, 'b>`, and disambiguation between region parameters. |
| Higher-ranked callbacks and associated items | `FnMut` and `FnOnce` bind fresh regions. A result cannot escape through an outer capture. A lending iterator resolves its associated item through its implementation. [Callback replay](../../tools/tests/test_holdfast_loan_returns.py#_higher_ranked_view_callback) · [Iterator and callback replay](../../tools/tests/test_holdfast_loan_returns.py#_lending_iterator_gat_and_hrtb) |
| Exclusive returns and nested writes | Prophecy and writeback for conditional and loop returns, nested reborrows, and partial field moves with reinitialization. [Exclusive return replay](../../tools/tests/test_holdfast_loan_returns.py#_exclusive_conditional_return_and_prophecy) · [Loop cursor replay](../../tools/tests/test_holdfast_loan_returns.py#_loop_cursor_reborrow) · [Partial move replay](../../tools/tests/test_holdfast_loan_returns.py#_partial_field_move_and_loop_cursor) |
| Aliased mutation | `shared ref` and the store-threaded cell models invalidate facts about overlapping storage and preserve disjoint facts. The checks cover shape-stable scalars, fields and elements, union updates that preserve the tag, and a `Slots.Push` with available capacity. [Shared mutation replay](../../tools/tests/test_holdfast_loan_returns.py#_shared_mut_and_ante_beat_proofs) |
| Symbolic separation | Preconditions and assertions establish index separation. Distinct branches keep their own facts. Disjoint subslices and two-dimensional indices allow independent writes, including under `r1 != r2 \|\| c1 != c2`. [Subslice writeback replay](../../tools/tests/test_holdfast_loan_returns.py#_subslice_disjoint_writeback) · [Field and two-dimensional replay](../../tools/tests/test_holdfast_loan_returns.py#_field_and_multidim_borrows) |
| Reservations and diagnostics | Two-phase receiver calls check reservation and activation. Conflicts identify the loan origin, competing use, and last use or proposed end. [Receiver replay](../../tools/tests/test_holdfast_loan_returns.py#_two_phase_receiver_replay) |
| Resource certificates and comparisons | Rocq replays the loan certificates and audits the soundness statements. The comparison matrix records the Rust and Ante configurations and decisions for paired cases. [Certificate replay](../../tools/tests/test_holdfast_loan_returns.py#_loan_certificate_rocq_soundness_replay) · [Soundness audit](../../tools/tests/test_holdfast_loan_soundness.py) · [Comparison suite](../../tools/tests/test_holdfast_borrow_comparison.py#_comparison_fixture_contracts) |

A `while` loop can carry an exclusive loan of a fixed nested record field.
The mathematical replay checks the returned byte and full restored owner on
the empty, early-return and ordinary exits. A caller writes through the restored
owner after each outcome. Writing the enclosing record field
while the loan remains live is refused at the write. Rebinding a loan declared
outside the loop requires a represented loan route across the back edge. The
frontend reports that case at the rebinding assignment.
[Carried loan replay](../../tools/tests/test_holdfast_loan_returns.py#_carried_loop_loan)

The [finite store replay](../../tools/rocq/lending_loop_cursor.v#carried)
places the leaf, sibling and enclosing flag at consecutive addresses.
The loop acquires the exclusive field once. Each iteration uses the
[child access rule](../assurance/source-theory.md#mixed-ranges-across-opaque-calls)
to increment the leaf modulo 256. On early return, exhaustion or an
empty loop, closing the child restores the entry resource table. The
old handle then fails and the owner can write again. The check compares
the result and fields with the C operation model at every step count.

For loop restructuring comparisons, keep the original loop and move one use past the write for the conflicting case (freezing place, last use, and expected restoration per path). Recent 2025–2026 analyses and proof-engineering comparators include:

- MoveLight regex path summaries ([OOPSLA 2026](https://2026.splashcon.org/details/oopsla-2026/147/Tracking-Borrows-with-Regular-Expressions) · [Lean artifact](https://zenodo.org/records/21850968)) summarize structural projections across borrows. Retain explicit control-flow liveness and checked index and range arithmetic.
- Wu, Wang, and Chen forward Polonius abstract interpretation ([Nov 2026 preprint](https://arxiv.org/abs/2611.06319v1)): compare write-site alias decisions on the common fragment and record preserved places/CFG edges.
- Local commutation diagrams ([Reynaud Michez, JFLA 2026](https://hal.science/hal-05428143)): structural proof-engineering comparator for HoldFast's mechanized CFG soundness (`tools/rocq/loan_soundness.v`).
- Creusot's scaled prophecy encoding ([Denis et al., HAL `hal-04816198`](https://inria.hal.science/hal-04816198v1/document)): reference for preventing ghost-state and prophecy causality loops when combining `ghost`/`tracked` state with `restores`/`final` contracts.
- RefinedRust OOPSLA 2026 ([Gäher et al., DOI `10.1145/3839484`](https://doi.org/10.1145/3839484)): Iris/Rocq comparator for traits, closures, and iterators composed over low-level memory.

Record unexpressible features (e.g., HoldFast-specific resource exits), replay exit restorations, and benchmark against the same budgets. Separate loan reasoning from generic resolution across:

| Client | Required distinction |
| --- | --- |
| Returned view on one branch, owner updated on its sibling | Update after view's last use succeeds; update before view use conflicts. |
| Iterator lending a mutable element from its receiver | Next iteration proceeds after prior loan ends; overlapping element loans conflict. |
| Generic callback valid for each fresh input lifetime | Noncapturing identity view returns input loan; storing view in longer-lived state violates callback contract. |
| Generic iterator with an associated item | Resolve item equality via independently imported instance, report genuine ambiguity, and preserve both outcomes under import reordering. |

Pin the Rust edition, revision, flags, and dependency closure. Use ordinary
receiver rules for receiver cases, the pinned Polonius modes for loan cases,
and the next-generation solver for generic cases. Record required proofs,
annotations, `unsafe`, runtime checks, and rewrites.
[Rust two-phase borrowing](https://rustc-dev-guide.rust-lang.org/borrow-check/two-phase-borrows.html) ·
[Rust trait solving](https://rustc-dev-guide.rust-lang.org/solve/trait-solving.html)

Report accepted, semantically rejected, unsupported, and incomplete cases.
An open obligation remains incomplete even when the diagnostic finds no
conflict. A parse or unrelated type failure gives no borrowing verdict.
Claim a precision gain only when HoldFast accepts a matched case that the
baseline rejects on borrowing grounds, replays the required guarantees, and
rejects the corresponding conflict. Record graph size, branches, captures,
budgets, and cases that exhaust a budget. Limit findings to the tested
workloads and evidence endpoints.
[Measurement and sampling](../assurance/workflow-contract.md#measurement-record-and-sampling)

### Borrow research trials

`holdfast-borrow-compare --loan-joins [CHOICES]` compares ordinary finite-graph
analysis with reduced decision diagrams over branch choices on a generated
acyclic graph. Each choice swaps two exclusive field grants. The second
workload writes to a place overlapped by a grant on one incoming route.
Analysis compares path-specific conflicts, grant and use locations, and
restoration destinations. The compact witness records a branch choice for
the conflict and retains a guard for each restoration. The report samples
time, peak Python allocations, and serialized witness bytes on the same graph.
The solvers count different operations and the expanded witness comparison
still enumerates paths. The trial supports one to eight choices.
[Map family decision diagrams](https://www.jot.fm/issues/issue_2026_01/a14.pdf) ·
[Place Capability Graphs](https://arxiv.org/html/2503.21691v3) ·
[Trial](../../tools/toolchain/loan_join_trial.py)

`holdfast-borrow-compare --loan-origins` compares derivatives of
`tree.next*.payload` against explicit field loans for enclosing, nested,
and sibling writes. It also compares the region solver with a forward
analysis that reports invalidation at a later use. Both recover the invalidating
write when a transferred loan is used on that branch. Both accept a write
on the sibling branch that exits without another use. The trial covers a
fixed field repetition and local origin transfer.
[Projection and origin trial](../../tools/toolchain/loan_research_compare.py) ·
[Forward abstract interpretation](https://arxiv.org/html/2611.06319v1#S7)

`holdfast-parser build-package WORKSPACE LOCK --borrow-origins` includes
possible input roots observed at each source exit.
Direct calls to the resolved built-in `Ok` and `Err` constructors identify
their corresponding exits. Unclassified exits have a null outcome. An empty
`observed_inputs` list supplies no negative provenance guarantee. Alternative
routes at one source span can contribute to the same observation. The build
checks the source, loan analysis, and locked module graph before publication.
Callers rely on the declared region and restoration contracts for permission.
[Return-origin report](../../tools/toolchain/borrow_origins.py) ·
[Vx borrow clauses](https://arxiv.org/html/2611.32217v1#S3.SS5)

`holdfast-borrow-compare --swiftc PATH` checks
an input-derived view, sequential iterator access, and attempted escape or
overlap of a view whose lifetime depends on the iterator. The tool reports
an unavailable or different compiler as unsupported.
[Swift comparison runner](../../tools/toolchain/swift_lending_trial.py) ·
[Swift borrowing iteration](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0516-borrowing-sequence.md)

The [movable owning handle trial](../../tools/rocq/borrowability_trial.v)
models transferring a release duty to a cleanup holder while a child loan
remains live. The child grants determine when the holder can dispose of the
fixed backing. The trial checks normal and early exits, writeback and frame,
and refuses early disposal, relocation, and duplicate cleanup. The
source rules for transferring a release duty through a closure require
their own capture and lowering derivations.
[Borrowability calculus](https://arxiv.org/html/2611.31798v1)

### Opaque loan interfaces

For a record with two shared fields returned by a locked package,
the [indexed window trial](indexed-windows.md#replay-and-interpretation)
checks a fixed interval for each field against later writes to its input.

The [minimum outcome tag study](loan-disclosure.md) derives how many public
cleanup orders a caller needs and how that number changes when a producer
combines independent returns.

The model treats a callee and a caller that exchange view descriptors with a
fixed public layout while keeping the route choice private. For one public
outcome, the callee has a fixed inventory of returned handles and its contract
accounts for every feasible route. The caller may branch on an already
represented outcome. Each branch checks all routes with that outcome. If the
caller can observe a route distinction and branch on it, the model needs that
observation in the public outcome.

**Restoration.** A closed handle stays closed. Closing a handle requires its
dependent handles to be closed first. Direct owner access requires the handles
blocking that access to be closed. Each command has a fixed public target and
the script accumulates the same closed handles on every feasible route where
it can run. Access leaves the inventory and routes fixed. Consequently, the
pointwise union of prerequisite sets accepts a script exactly when every
route accepts it, provided the outcome has at least one feasible route.
The [joint checker](../../tools/rocq/opaque_loan_trial.v#safe_close_order_accepted_all_routes)
rejects an unknown tag even for an empty script. With a feasible tag, this
check allows safe prefixes. A [complete cleanup](loan-disclosure.md#the-contract)
also requires a permutation of the inventory. If two private routes disagree
about which of two handles must close first, the combined interface permits
neither initial close. If a public tag identifies the route, both the
per-tag prerequisite union and the full joint summary recover its valid
order. Comparing them requires giving both checkers the same tags.
When every prerequisite is a public handle, each deduplicated
requirement list has at most as many entries as the public inventory.
[Restoration theorem](../../tools/rocq/loan_restoration_interface.v#summary_script_exact) ·
[Size bound](../../tools/rocq/loan_restoration_interface.v#summary_requirements_bounded)

**Source-event budgets.** For one backing owner, each feasible route gives
the subset of returned handles that refer to that backing. A query assigns
each handle a nonnegative integer count of a named event, such as a source
read, and fixes those counts across routes. The budget holds if the sum over
each route's subset stays within it.

Two finite, nonempty summaries agree for **every** choice of counts and
budget exactly when their downward closures agree. The downward closure
contains every subset of a feasible handle set. Removing handles cannot
increase the sum, so retaining only inclusion-maximal sets preserves every
answer. Conversely, if only one closure contains a set `S`, assign one event
to each handle in `S` and zero elsewhere. The tight bound is the size of `S`
in that summary and strictly smaller in the other. Track feasibility
separately because an empty summary and a summary containing only the empty
set both admit every nonnegative budget.
[Budget characterization](../../tools/rocq/loan_trace_interface.v#budgets_characterize_downward_closure) ·
[Maximal sets](../../tools/rocq/opaque_loan_trial.v#downward_closure_maximal_subsets_exact)

For example, two shared views can select different buffers in either order,
or they can both select the same buffer, choosing either one. The two
contracts agree on each view's possible and required origins. Reading once
through each view gives a tight bound per buffer of one event for the first
contract and two for the second. Independent origins give a bound of two
in both cases.
[Marginal comparison](../../tools/rocq/loan_trace_interface.v#swaps_and_aliases_agree_on_marginals) ·
[Budget comparison](../../tools/rocq/loan_trace_interface.v#swaps_and_aliases_differ_on_joint_budget)

Even [adding a single private branch](../../tools/rocq/opaque_loan_trial.v#private_branch_preserves_origins_violates_joint_bound)
to the first contract can break its bound. Let that branch choose the first
buffer for both views without changing the public tag. Each view could
already select that buffer. The new branch lets the buffer receive both reads
in one call. The finite model records a [required origin](../../tools/rocq/opaque_loan_trial.v#required_origin_iff)
only for a nonempty route family in which every route has that origin.

**Composition.** A caller may bind two shared formal inputs to the same
actual backing. A query asks whether a single feasible forwarding map sends
every selected handle into a given set of origins. Two forwarding contracts
compose by passing an intermediate subset between their queries, provided
every pair of feasible maps for the two calls is jointly feasible.
Contracts with identical weighted bounds for every singleton formal origin can
give bounds of one and two when two formals share a backing. If the two calls
instead share a private choice, their joint feasibility relation determines
the composition. [Composition theorem](../../tools/rocq/loan_route_composition.v#composed_support_exact) ·
[Aliased actuals example](../../tools/rocq/loan_route_composition.v#merged_backing_distinguishes) ·
[Shared choice example](../../tools/rocq/loan_route_composition.v#independence_matters)

**Exact balance.** A route is a string of `n` bits, one independent choice
of left or right for each pair of lanes. The continuation charges one event
to the opposite lane in each pair. To finish with exactly one event per lane,
the callee must charge one event to each selected lane and zero to its
partner. This rule also suffices. It describes the joint relation in linear
space by sharing each choice bit between the route and its charge.

A summary case that specifies a route set and a charge set independently
admits their entire Cartesian product, called a rectangle. If it covers two
different routes with their correct charges, it also admits the first route
with the second route's charge. Wherever their bits differ, one lane gets
two events and the other gets none. Thus a sound rectangle covers at most
one route. Covering all `2^n` routes takes exactly `2^n` rectangles. To
attain the bound, give each route its own rectangle containing just that
route and its unique charge.
[Balance criterion](../../tools/rocq/loan_route_rectangles.v#route_closed_exact) ·
[Lower bound](../../tools/rocq/loan_route_rectangles.v#complementary_lane_rectangle_lower_bound) ·
[Matching cover](../../tools/rocq/loan_route_rectangles.v#complementary_lane_rectangle_bound_attained)

The restoration trial models public handles and fixed close and access
scripts. The budget trial fixes event demands across routes within each
public outcome. The exact balance trial allows route-dependent charges and
models the arithmetic of a complementary continuation. Its execution
would need a represented descriptor that supports the complementary operation
and a checked proof of disjointness. These event counts belong to HoldFast's
trace dimension. Relating them to a binder's `NatExact` or `NatBound` demand,
or to a machine observation, requires its own correspondence proof.
[Resource dimensions](../extensions/graded-foundation.md#dimensions-and-lawful-domains) ·
[Package trial](../assurance/completion-log.md#q25fg-evaluate-opaque-loan-interfaces-in-separate-checked-packages)

**Paired package comparison.** The [provider](../../tools/tests/fixtures/loan-pairs.hf)
returns two shared byte spans and one Boolean. Its cleanup protocol closes
a returned subslice before the parent returned alongside it. This is a
condition of this interface. Two direct views of the same input impose no
such order. The provider chooses the tag while it still knows which field
holds the subslice. The decoder uses one fixed script per tag. The public
summary omits the mapping from input flags to routes. Neither those flags
nor the descriptor addresses or lengths select a script. Under this rule
hiding the tag makes complete cleanup impossible. The C probe checks lengths
after dispatch to detect parent-first cleanup. A caller allowed to inspect
other fields to select its order would need a separate minimality proof.
The [observer](../../tools/tests/fixtures/loan-observer.hf) counts one byte
read through each field when both are readable and nonempty. The fallback
performs no byte reads. The budget comparison uses the successful path.

The [projector](../../tools/toolchain/loan_pair_routes.py) enumerates Boolean
choices and checks the return site and set of inputs against the loan analysis.
Rocq checks field order, slice, tag and sampler against the generated functions.
The client equations keep those functions opaque when checking argument aliases
and forwarding through the [relay](../../tools/tests/fixtures/loan-relay.hf).
The two choices in the forwarding trial are independent. A shared private
choice would require a joint feasibility relation. The trial supports fixed
two-field returns, literal tags and a single immediate subslice. It supplies
no inference rule for unbounded inventories or arbitrary branch conditions.

The [C11 probe](../../tools/tests/fixtures/loan-pair-abi.c) replays those routes
with a separately compiled caller and a two-slot descriptor. It measures
layout, table size and observations at the host ABI. It does not establish
correspondence between the HoldFast compiler and a target executable.

The comparison targets the precision and size of independently published
loan summaries. Place Capability Graphs already encode path choices and
modular borrow flows. Viper handles quantified permissions, Outcome Separation
Logic can express joint outcomes, and RaRust uses prophecy potentials for
amortized costs through borrows. Granule integrates ownership with graded
typing, and dependent multiplicities already express value-indexed demand.
The downward-closed summary is a finite instance of the lower powerdomain
for possible outcomes.
[Place Capability Graphs](https://arxiv.org/abs/2503.21691v5) ·
[Viper quantified permissions](https://arxiv.org/abs/1603.00649) ·
[Outcome Separation Logic](https://arxiv.org/abs/2305.04842) ·
[RaRust](https://arxiv.org/abs/2502.19810) ·
[Granule ownership](https://arxiv.org/abs/2310.18166) ·
[Dependent multiplicities](https://arxiv.org/abs/2507.08759v4) ·
[Powerdomains and modality](https://doi.org/10.1016/0304-3975(85)90037-4)

In Linux or WSL, run the [interface laws](../../tools/tests/test_holdfast_loan_interfaces.py)
and the [opaque loan trial](../../tools/tests/test_holdfast_opaque_loan_trial.py)
with the native toolchain required. Each suite audits the named theorems
and their kernel dependencies.

```text
python3 tools/run.py test --only holdfast_loan_interfaces --require-toolchain
python3 tools/run.py test --only holdfast_opaque_loan_trial --require-toolchain
```

<a id="two-phase-receiver-trial"></a>

### Two-phase receiver qualification

The [value argument rule](core-design.md#judgments-and-interpretations)
also applies to direct calls. In the [argument model](../../tools/rocq/two_phase_lowering.v#value_arguments_agree)
with no outstanding loans, source evaluation and C temporaries agree on
values, propagated errors and the resulting store. The
[read followed by a write](../../tools/rocq/two_phase_lowering.v#read_before_bump)
distinguishes a saved value from a late reload whenever the byte changes.
The [source replay](../../tools/tests/test_holdfast_value_order.py#_value_before_call)
checks the elaborated result and writeback in Rocq and exercises every
initial byte in C11 at `-O0` and `-O2`. A [shared argument](../../tools/tests/test_holdfast_value_order.py#_shared_loan)
must reject the overlapping write.
The [reverse order and repeated calls](../../tools/tests/test_holdfast_value_order.py#_later_read)
check later reads, selected branches and short-circuit writeback.
[Span stores](../../tools/tests/test_holdfast_value_order.py#_span_arguments)
save the index before the value expression changes it.
A [division refusal](../../tools/tests/test_holdfast_value_order.py#_stale_precondition)
checks that a fact about the old denominator cannot justify a later division.

[Release qualification](../../PLAN.md#q25cd) checks the
[two-phase receiver rule](core-design.md#two-phase-receiver-borrows) with
`buf.Update(buf.ReadCount())` on a whole-object receiver and a by-value count.
Compare traces with a count snapshot where the earlier read observes the same
state. Include a computed receiver, an effectful argument before the read, and
a failure before activation after an earlier ownership transfer. Check that the
receiver and each reached argument are evaluated once in source order, and
replay the resource predicate on each exit.

Use neighboring calls with an overlapping mutation or move during argument
evaluation, a shared argument or capture live at activation, and an explicit
`ref` argument followed by an overlapping read. Each fails at its responsible
permission check. The corresponding disjoint named-view case succeeds even
when the shared loan is retained. Promotion requires source correspondence and
the [core borrow obligations](core-design.md#borrow-analysis-promotion).

A record can declare a fixed view such as `view Payload = Left, Right;`.
An executable method with `in this.Payload` receives a shared grant for
each field. A method with `ref this.Payload` reserves an exclusive grant
for each field before argument evaluation and activates the grants before
entry. The body accesses the receiver through explicit selected fields.
Writeback updates only those fields in the caller. The mathematical slice
checks scalar results and exclusive receivers on records with independent
fields and no declared record invariants.
[Fixture](../../tools/tests/fixtures/compound-receiver-view.hf) ·
[Frame replay](../../tools/tests/test_holdfast_loan_returns.py#_compound_receiver_view)

The [transfer fixture](../../tools/tests/fixtures/two-phase-transfer.hf) pairs
the direct update with an explicit snapshot. Its fallible statement reserves
a fixed `ref` parameter, moves a ticket and increments a separate log in the
first argument. On `Err` the move and log update stand. The later read,
activation and receiver write are skipped. On success the read precedes
activation. A computed receiver can also be a fresh by-value record from
a direct function call. For this case the mathematical slice checks an
integer result, excludes borrowed results and observes factory writes in
subsequent arguments. The local receiver has no caller writeback.

Run `python tools/run.py holdfast-parser check-two-phase-lowering` on Windows
or use `python3` in Linux or WSL. The
[transfer check](../../tools/toolchain/receiver_transfer.py) compares seven
paths from the elaborator with the required moves, permissions and
restorations. Six equations on the generated Rocq definitions check return
values and post-states. The check matches ten source calls to C intervals
and exercises all byte pairs for the count and data fields. It derives the
audit byte by XOR and reuses the receiver immediately after success and
both Boolean failures. Eight invalid source variants check diagnostic
locations. Separate [mutation tests](../../tools/tests/test_holdfast_receiver_transfer.py)
change call metadata and C operations while preserving line numbers.
These checks cover this fixture through C execution. Target resource
bounds and a general lowering proof are outside their scope.
