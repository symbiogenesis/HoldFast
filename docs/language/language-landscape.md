<!-- seo-title: Effect handlers, async and ownership across languages | HoldFast -->
<!-- description: Compare approaches to effect handlers and async cancellation across languages, then see how C# unions and Swift spans relate to HoldFast. -->

# Handler, async and surface design comparisons

These comparisons connect published designs to HoldFast's
[surface grammar](surface-grammar.md), [handler and async rules](../extensions/handlers-async.md)
and tooling. Each claim concerns its cited proposal, example or paper.

## When the shorter form has one meaning

**Updating one place.** [C#](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/operators/bitwise-and-shift-operators#compound-assignment),
[Rust](https://doc.rust-lang.org/reference/expressions/operator-expr.html#compound-assignment-expressions)
and [Zig](https://ziglang.org/documentation/master/#Table-of-Operators)
all spell an in-place XOR as `^=`. In HoldFast, `data[Next()] ^= mask;`
[reads and writes](reference.md#statements-and-control-flow) the same byte.
Writing out the indexed expression twice could call `Next` twice.
HoldFast evaluates the target first and uses its integer width.
To produce a new record, [F#](https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/copy-and-update-record-expressions)
and HoldFast both support [nested field paths](surface-grammar.md#concise-syntax-refinements)
in a `with` expression.

**Editing lists.** [Kotlin](https://kotlinlang.org/docs/coding-conventions.html#trailing-commas)
and [Swift](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0439-trailing-comma-lists.md)
illustrate why an item should keep its comma when it moves to the end.
HoldFast [requires the comma](surface-grammar.md#concise-authoring-syntax)
in multiline tuple patterns and forbids it in single-line patterns such as
`let (x, y) = point;`. It stays optional in tuple types and values,
ownership loop bindings and local effect lists.
[Rust](https://doc.rust-lang.org/reference/expressions/tuple-expr.html)
gives `(x,)` a distinct type. HoldFast has no one-element tuple, so
`(x,)` remains an error and `(x)` still groups an expression.

**Proving the stated goal.** [Dafny](https://dafny.org/latest/DafnyRef/DafnyRef.html)
can verify a lemma with an empty body. [F*](https://fstar-lang.org/tutorial/book/part1/part1_lemmas.html)
can express a lemma as a function returning unit with a postcondition.
HoldFast's [`proof {}`](reference.md#proof-mode) asks the checker to
prove the sole postcondition. Intermediate steps remain explicit.
Like [Lean's `calc`](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/),
HoldFast's [`calc` block](reference.md#calculational-proofs) lets
[`SumToAddition`](../../stdlib/math/arithmetic/TriangularNumbers.hf) write each intermediate term
once. Each step starts with the relation and accepts the usual `by` proof.

**Binding and transferring resources.** [Goose](https://github.com/aardappel/goose)
distinguishes copying a value from binding a reference with `.=`.
HoldFast uses [parameter and loan modes](reference.md#loans-and-parameter-modes)
to make access visible. [Ante's `while … is`](https://antelang.org/docs/language/#while-is-loops)
can bind the result of a destructive pop. Extending HoldFast's
[pattern scope](surface-grammar.md#pattern-test-scope) to that loop would
require accounting for the last failed pop and deciding where the binding
is visible in the invariant. The [Blood example](#blood) shows how an
explicit transfer makes each iteration's inputs visible.

**Counting uses.** [Idris 2](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html)
and [Linear Haskell](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/linear_types.html)
expose multiplicity in types. [Granule](https://github.com/granule-project/granule)
allows more general grades, and [Gerty](https://github.com/granule-project/gerty)
separates computation use from type use. HoldFast can infer type use for
`ghost Nat count` because `ghost` fixes computation use at zero.
Inferring a permission or a security label from a use count would conflate
[different properties](../assurance/verification-strategy.md#reading-the-graded-type-claims).

## Rust libraries and tools

Niko Matsakis's [2027 outlook](https://smallcultfollowing.com/babysteps/blog/2026/12/21/reflecting-on-2026/)
asks how library authors could prove low-level code safe while callers use
ordinary interfaces. It also calls for shorter development builds, better
performance visibility and a compiler that supports independent tools.
These are design goals. The Rust projects below describe experiments and
plans.

| Rust direction | What to test in HoldFast |
| --- | --- |
| [Ownership assertions](https://goals.rust-lang.org/2026/contracts-ownership-assertions.html) for contracts and dynamic checks in Miri | Let an independent caller [sort and search](first-release.md#composing-sort-and-lookup) through public laws alone. Keep [safety obligations](../extensions/assurance-profiles.md#default-obligations) in force even when the caller writes no proof. |
| [Fast builds](https://goals.rust-lang.org/2026/roadmap-fast-builds.html) for fresh checkouts and small edits | Time the [first actionable diagnostic](../assurance/workflow-contract.md#locked-lookup-feedback-rehearsal) separately from replay. Show the [runtime work](../tooling/tooling-protocols.md#runtime-costs-at-a-source-site) that remains after verification. |
| [First-class code analysis](https://goals.rust-lang.org/2026/roadmap-first-class-code-analysis.html) by third parties | Let an [independent tool](../tooling/tooling-protocols.md#independent-proof-suggestions) suggest an imported lemma through a versioned interface. The package must replay without the tool. |

The [indexed windows comparison](indexed-windows.md#peers) includes an
idiomatic Rust rewrite. A separate [Rust caller trial](systems-profile.md#rust-caller-trial)
asks what a Rust user must trust to consume a HoldFast component.

## Nimony

[Nimony](https://nimony.org/) groups variant tags that share a payload
pattern. In the [retry example](../../examples/basics/GroupedMatchers.hf),
`{Throttled, Unavailable}(seconds)` binds the delay once in the source.
HoldFast [checks each constructor](surface-grammar.md#concise-syntax-refinements)
and requires the bindings to agree before the arm can use `seconds`.

| Design reference | HoldFast behavior |
| --- | --- |
| [Aliasing and facts across calls](https://nimony.org/language.html) | When a write invalidates a fact needed later, the [diagnostic](loan-analysis.md#when-a-write-invalidates-a-fact) can point to the earlier check, the write and the rejected use. |
| [Temporary elimination with `avoidtemps`](https://nimony.org/language.html) | The [builder lowering](../tooling/elaboration-prototype.md#values-and-control-flow) reuses private results. A [checked bound](../../tools/rocq/runtime_primitives.v#tb_write_bounded_equivalent) lets it append several chunks directly while preserving rollback. |
| [Phase-aware NIF validator](https://nimony.org/tools.html) | The [Stage 0 reader](../extensions/unified-source-contract.md#stage-0-offline-validation) checks retained IR against the selected phase. A proof node is legal before erasure and an error afterwards. |

## Valk

Valk's [indexed borrows](https://valk-lang.dev/docs/borrows) let one loop
bind an element and its position. HoldFast's [indexed collection loop](loan-analysis.md#indexed-collection-iteration)
exposes the index used by the iteration proof. In the
[search client](../../stdlib/sequences/byte-sequences/Search.hf),
`foreach (in item, let i in keys)` returns the first matching position
without maintaining a separate counter.

Several other conveniences have a natural home in libraries and tools.

| Valk design | HoldFast decision |
| --- | --- |
| [Error wrapping](https://valk-lang.dev/docs/errors) | [Map the error](reference.md#errors-and-failure) at the layer that understands it, then propagate with `?`. Distinguish a bad length from overflow when computing the frame size. |
| [In-place map updates](https://valk-lang.dev/docs/maps) | [Increment a frequency](../tooling/bounded-collections.md#counting-by-key) with one scan. Missing keys, exhausted capacity and overflow have explicit outcomes. |
| [Buffer reuse](https://valk-lang.dev/blog/valk-0-11) | [Transcode into caller storage](../tooling/elaboration-prototype.md#encoding-a-field) with disjoint spans. Preserve the destination on short input or insufficient space. |
| [Modes](https://valk-lang.dev/docs/modes) | Pass an [explicit key policy](../extensions/metaprogramming.md#named-dictionaries-and-explicit-selection) so equality and bucket selection agree across a package boundary. |
| [Arenas and links](https://valk-lang.dev/docs/arenas) | [Publish a self-link](first-release.md#typed-links-in-a-bounded-pool) with the initialized node. Check pool identity and generation on traversal, even when the index still fits. |
| [Compile-time field iteration](https://valk-lang.dev/docs/compile-time) | Visit [visible descriptors](../extensions/metaprogramming.md#frozen-schema-1-description-protocol) in declaration order and check a separate wire format against them. |
| [Test failures and benchmarks](https://valk-lang.dev/docs/testing) | Show [replayed operand values](../tooling/tooling-protocols.md#standalone-clause-diagnostics) on failed checks. Separate setup, copy counting and proof replay from [timed operations](../tooling/elaboration-prototype.md#measuring-bounded-updates). |

## Rattle and AnTT

[Rattle](https://github.com/anthropics/rattle) and HoldFast both let a
reviewer inspect claims made by code and proofs written with an agent.
The following comparisons describe HoldFast's own implementations.

| Design reference | HoldFast behavior |
| --- | --- |
| [AnTT's trusted base](https://github.com/anthropics/rattle/blob/main/antt/README.md#trusted-base) and [Rattle's adversary](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL_DETAILS.md#the-adversary) | [Statement review](../tooling/authoring-tools.md#reviewing-a-checked-statement) follows the checked types into their definitions. A public specification cannot rely on a private proof in that graph. |
| [Clause names](https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md#each-clause) | [Contract review](../assurance/workflow-contract.md#reviewing-a-public-contract-change) follows a name when the clause moves. The predicate and its position still matter. |
| [Interactive proof attempts](https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md#proofs) and [premise selection](https://github.com/anthropics/rattle/blob/main/antt/docs/primer.md#L803) | [Retry a candidate](../tooling/agent-proof-playbook.md#checking-which-premises-a-candidate-needs) at a hole with selected facts or without provisional evidence from earlier holes. |
| [Observable I/O history](https://github.com/anthropics/rattle/blob/main/rattle/tests/programs/cat/src/main.rt) | [Machine properties](../tooling/model-checking.md#checking-every-event) can inspect every event and replay a recorded prefix. |
| [Empty slots and snapshots](https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md#empty-slots-and-snapshots) | A [bounded FIFO](../tooling/bounded-collections.md) uses head and count to locate live bytes without a run-time flag per slot. |
| [Interpreter comparison](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md#testing) | [Stage 0 replay](../extensions/unified-source-contract.md#stage-0-optimizer-replay) runs generated programs and the actual Python optimizer's output in the same Rocq evaluator. |
| [An always-failing solver](https://github.com/anthropics/rattle/blob/main/rattle/tests/programs/variants.sh#L179-L212) | [Packet progress](../../tools/rocq/packet_residue.v#abort_control) rules out an additional abort even when every ordinary return is correct. |
| [Compression with an arbitrary suffix](https://github.com/anthropics/rattle/blob/main/rattle/examples/zlib/common/specs/Claims.antt#L13-L26) | The [packet caller](../tooling/packet-walkthrough.md#successive-packets) can process consecutive valid packets and keep the precise remaining span. |
| [Separate compilation](https://github.com/anthropics/rattle/blob/main/rattle/compiler/backend/README.md#steps) | [Caller reuse](../extensions/unified-source-contract.md#reusing-optimized-callers) accounts for provider bodies copied into the caller even when the call disappears. |
| [Test isolation](https://github.com/anthropics/rattle/blob/main/rattle/tests/runner/README.md#tests-dont-ship) | A [locked test client](../tooling/tooling-protocols.md#package-owned-acceptance-cases) can check that production resolution, proof units and emitted C stay identical. |
| [Word size](https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md#a-crate) | [Portable arithmetic replay](../tooling/elaboration-prototype.md#checking-arithmetic-at-two-word-widths) checks the same source with both 32-bit and 64-bit `usize`. |

## Cinch

[Cinch's language tutorial](https://cinch.systems/learn/00-tutorial/) connects
protocol specifications to executable transition functions. It also describes
declared rewrite justifications, scoped compile-time inputs, target-specific
primitive selection and state migrations. HoldFast uses those patterns to
shape its own contracts.

| Design idea | HoldFast contract |
| --- | --- |
| Executable transition functions and model checking | Keep the [finite-state machine checker](reference.md#finite-state-model-checking) tied to its exact transition subject and use independent evidence for the production interpretation. |
| [Model traces](https://github.com/iand675/cinch/blob/main/reference/01-using-the-compiler.md#model-inspection-cinch-model) | Require a [single reachable history](../tooling/model-checking.md#finding-states-and-deadlocks) for the arena scenario and an enabled action before completion. |
| [Type search](https://cinch.systems/reference/28-documentation/) | Search [locked exports](../tooling/authoring-tools.md#search-by-signature-and-contract) by modes, signature, effects and written contracts. |
| [Structural comparison](https://github.com/iand675/cinch/blob/main/reference/01-using-the-compiler.md#format-verification-and-diffing) | [Compare two retained lowerings](../tooling/semantic-inspection.md#compare-retained-lowerings) with separate views for runtime code, erased sites and outstanding evidence. |
| [Indexed families](https://github.com/iand675/cinch/blob/main/reference/08-dependent-types-and-proofs.md#indexed-families) and [refinements](https://github.com/iand675/cinch/blob/main/reference/06-refinements.md) | [Check a position or divisor](../tooling/elaboration-prototype.md#gathering-vector-elements) once, then pass the bounded index or positive value to callers. |
| [Type-level multiplicities](https://github.com/iand675/cinch/blob/main/reference/10-ownership-and-memory.md#type-level-multiplicities) | Preserve [pending verdicts](reference.md#errors-and-failure) through checked generic transfers and require the recipient to examine or forward them. |
| Rewrite rules and packed representations | Replay [opt-in rewrite lemmas](../extensions/proof-automation-kernel-diversity.md#opt-in-rewrite-lemmas) and discharge the lowering obligations of [packed representations](../extensions/quotients-relational-sessions.md#packed-representations). |
| Explicit compile-time inputs and instance policies | Bind [snapshots](../extensions/metaprogramming.md#locked-external-inputs-and-replay) and [named dictionaries](../extensions/metaprogramming.md#named-dictionaries-and-explicit-selection) to locked package inputs. |
| Feature selection and emitted evidence | Compare [qualified target variants](systems-profile.md#qualified-target-variants) using one portable baseline and [audits](systems-profile.md#emitted-code-audits) for declared hot regions. |
| Foreign contracts and state evolution | Account for [refined foreign results](application-profile.md#refined-foreign-results), [blocking](application-profile.md#blocking-foreign-calls) and [consuming state migration](../extensions/quotients-relational-sessions.md#consuming-state-migration) in their own evidence closures. |
| Incremental compiler and fast development route | Measure [storage and latency](../extensions/unified-source-contract.md#compiler-latency-and-storage-trials) with deterministic identities, diagnostics and rebuilds. |

## Blood

Blood's [directory walker](https://blood-lang.org/bfd) passes a job to the
next iteration with `recur(move next_act)` and returns the outstanding job
when stopped. HoldFast's [ownership loop](reference.md#ownership-loops)
adds a checked bound on repetition. The [publication example](../assurance/verification-strategy.md#bounded-publication-retries)
uses the same transfer for an erased permission.

The [disk usage tool](https://blood-lang.org/bdu) separates required
services from possible errors. The [search tool](https://blood-lang.org/bgrep)
uses an in-memory filesystem in tests and illustrates a bounded SIMD load.
HoldFast uses closed call effects and explicit results for
[provider substitution](application-profile.md#static-service-providers).
The [vector trial](systems-profile.md#bounded-byte-search) checks exactly
which bytes a load may touch.

Blood describes [check elimination](https://blood-lang.org/) and
[per-definition rechecking](https://github.com/anomalyco/blood#why-blood).
In HoldFast, inspect [what the compiler proved and emitted](../tooling/tooling-protocols.md#verification-at-a-source-site)
and [why an edit selects a proof or test](../tooling/tooling-protocols.md#selecting-affected-checks-proofs-and-tests).
Performance and proof claims for HoldFast need independent evidence.
The [checksum trial](first-release.md#checking-a-generated-schedule)
illustrates how to [match the work](../assurance/workflow-contract.md#measurement-record-and-sampling)
by reporting the algorithm and worker count for each run.

The [v0.0.19 release](https://github.com/anomalyco/blood/releases/tag/v0.0.19)
documents a call whose second argument mutates a value read by its first.
HoldFast's [left-to-right rule](core-design.md#judgments-and-interpretations)
requires the first argument to retain the original value. A later read must
see the update. The same release ships signatures and migration notes.
HoldFast's [offline review](first-release.md#offline-upgrade-reviews) also
replays a frozen caller and reports changes in trusted premises.

Blood's [conformance checks](https://github.com/anomalyco/blood/blob/v0.0.19/pkg/verify/README.md#conformance-and-refinement)
exercise implementations from reset. The HoldFast
[copy observer](../tooling/model-checking.md#checking-every-edge) checks
outputs and state on every reachable edge, including explicit refusals.
Bounded sequences can distinguish earlier calls that left identical model
states. Blood's [verification drivers](https://github.com/anomalyco/blood/blob/v0.0.27/pkg/verify/README.md#drivers)
also address missed observations and overlapping calls. HoldFast checks
[declared observations](../tooling/tooling-protocols.md#required-native-observations)
for each native build and searches for a
[sequential explanation](../tooling/model-checking.md#checking-overlapping-calls)
of recorded replies.

The [loop example](https://github.com/anomalyco/blood/issues/8021) distinguishes
two locally held views from an escaping one. The HoldFast
[loan graph](loan-analysis.md#input-and-composition) follows the parent
through both wrappers. Blood's [performance guide](https://github.com/anomalyco/blood/blob/v0.0.27/docs/guide/perf.md)
compares saved measurements. HoldFast compares [packet counters](../tooling/tooling-protocols.md#catching-packet-cost-regressions)
for each source site and build. Its [quick guides](../tooling/authoring-tools.md#quick-guides)
use the locked library as the source of examples, adapting the idea of
[offline cards](https://github.com/anomalyco/blood/blob/v0.0.27/docs/guide/README.md).

Blood separates [package capabilities](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/packages.md)
from [foreign interfaces](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/ffi.md).
HoldFast requires [root approval](../extensions/assurance-profiles.md#root-approval-for-foreign-dependencies)
for each path to a locked foreign premise, with distinct grants for native
operations and callbacks.

## Effect-handler disposal routes

OCaml's `discontinue` resumes at the effect site by raising an exception.
An abandoned continuation can retain its captured resources.
[OCaml effect handlers](https://ocaml.org/manual/5.4/effects.html)

Dynamic Wind pairs a suspend clause that releases resources on capture with a
resume clause that reacquires them. Its resource-safety argument concerns a
paper machine instrumented to close resources. That strategy requires
resources that can be released and reacquired, which excludes a loan still
held by a device or in-flight DMA. HoldFast's handler design requires explicit
[disposal on every relevant exit](../extensions/handlers-async.md#handler-lookup-capture-and-return).
[Dynamic Wind for Effect Handlers](https://pl.cs.uni-tuebingen.de/publications/voigt2025dynamic.pdf)

## Handler scoping and continuation copying

Nearest-handler lookup can route an operation to an unrelated dynamically
enclosing handler. Effekt and Lexa select handlers through lexically scoped
capabilities. Continuation cloning also needs to rebind references into the
copied frames. Virtualizing Continuations uses virtual handler addresses.
HoldFast's candidate design uses delimiter-relative frame references.
[Virtualizing Continuations](https://cs.uwaterloo.ca/~yizhou/papers/multilexa-pldi2026.pdf) ·
[HoldFast handler representation](../extensions/handlers-async.md#handler-lookup-capture-and-return)

Yang and Wu study laws for higher-order scoped operations. Whiting and
Germane's HMCFA provides a control-flow analysis to compare when specializing
handlers.
[Judgmental monadic laws](https://doi.org/10.1145/3776678) ·
[HMCFA](https://doi.org/10.1145/3828703)

## Automatic resource analysis for handlers

RaML+ annotates operations with potential, uses explicit forwarding and
analyzes linearly typed continuations. HoldFast can treat an inferred bound for its
one-shot fragment as a candidate for kernel checking. Multi-shot bounds require
separate composition laws. [Handling Exceptions and Effects with Automatic Resource Analysis](https://arxiv.org/abs/2603.02260)

## Async and await design space

Gray, Krishnamurthi and Crichton compare async systems by eagerness, suspension,
extent, reference strength, destruction, propagation and cancellation behavior.
They test a Redex model against language runtimes with generated programs. HoldFast's
[structured async design](../extensions/handlers-async.md#frames-child-ownership-and-reaction-execution)
uses these dimensions to state its own lifecycle and resource rules.
[A Design Space Exploration of Async/Await](https://arxiv.org/html/2608.20677v1)

## Structured-concurrency runtimes

| System | Relevant behavior in the cited design |
| --- | --- |
| Java | Closing a structured scope waits for subtasks. A subtask that fails to respond to interruption can delay closing indefinitely. [JEP 533](https://openjdk.org/jeps/533) |
| Python | `TaskGroup` cancels siblings on failure, waits for them and aggregates non-cancellation exceptions, with special handling for `KeyboardInterrupt` and `SystemExit`. [`asyncio.TaskGroup`](https://docs.python.org/3/library/asyncio-task.html) |
| Swift | A cancellation shield delays observation of cancellation within a lexical block. An awaited `defer` runs before leaving its scope. [Cancellation shields](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0504-task-cancellation-shields.md) · [Awaited `defer`](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0493-defer-async.md) |
| Kotlin | Prompt cancellation can supersede a ready result. A resource in that result needs an explicit cancellation handler. [Prompt cancellation](https://kotlinlang.org/api/kotlinx.coroutines/kotlinx-coroutines-core/kotlinx.coroutines/suspend-cancellable-coroutine.html) |
| C++ | Execution distinguishes stopped, value and error completions. An unjoined used `simple_counting_scope` terminates on destruction. [Scope specification](https://eel.is/c++draft/exec.scope) · [Spawn proposal](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2025/p3149r11.html) |
| Rust | The async roadmap describes immovable types and guaranteed destructors as prerequisites for scoped spawn and async drop. [Move-trait project goal](https://goals.rust-lang.org/2026/move-trait.html) |

HoldFast's [cancellation contract](../extensions/handlers-async.md#cancellation-commit-and-all-exits)
requires accounting for ready results and bounded cancellation. The
[frame rules](../extensions/handlers-async.md#frames-child-ownership-and-reaction-execution)
assign static storage and track each child's exit resources.

## C# unions and Swift spans

C#'s proposed type union `union Pet(Cat, Dog, Bird)` wraps existing case types
and boxes value-type cases. HoldFast uses [nominal tagged unions](reference.md#declarations)
with explicit cases and exhaustive matching.
[C# union proposal](https://devblogs.microsoft.com/dotnet/csharp-15-union-types/)

Swift's `Span` is a copyable shared view and `MutableSpan` is a noncopyable
exclusive view. The source lifetime bounds both views.
[Swift `MutableSpan`](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0467-MutableSpan.md)

Hylo uses projection subscripts with `let`, `inout`, `set`, and `sink` to
support in-place mutation. OxCaml infers mode information such as locality,
uniqueness, and contention. Its mode-crossing rules include deeply immutable
types.
[Hylo mutable value semantics](https://doi.org/10.5381/jot.2022.21.2.a2) ·
[OxCaml modal axes](https://doi.org/10.1145/3704859) ·
[Mode Crossing](https://doi.org/10.1145/3828681)

HoldFast exposes `in`, `ref`, `out`, and `move` at call sites. Its design
combines place-named lifetimes and two-phase receiver loans with functional
and resource proofs. Values that cross ownership modes require checked laws.
[Loan modes](reference.md#loans-and-parameter-modes) ·
[Mode-crossing qualification](../extensions/graded-foundation.md#inference-specialization-and-admission)
