# HoldFast Tools

Run commands from the repository root. Use `python tools/run.py` on Windows and
`python3 tools/run.py` on Linux or in WSL. The runner lists commands with
`--help` and runs the behavioral tests when invoked without arguments. Windows
dispatches guest commands to WSL, so pass paths the guest can read.

## Commands

Start with [native setup](#native-tooling), [validation profiles](#validation-profiles)
or the [GitFanout workflow](fanout.md). In the tables below, `guest` means
Linux or WSL. Commands marked `host / guest` can also run directly on Windows.
The [command registry](toolchain/commands.py) selects the environment for each invocation.

- [Repository checks and worktrees](#repository-checks-and-worktrees)
- [Writing and checking programs](#writing-and-checking-programs)
- [Editor and Playground](#editor-and-playground)
- [Packages and interfaces](#packages-and-interfaces)
- [Library and application tests](#library-and-application-tests)
- [Borrowing and storage](#borrowing-and-storage)
- [Language experiments](#language-experiments)
- [Elaboration and proofs](#elaboration-and-proofs)
- [Lowering and native code](#lowering-and-native-code)
- [Build and debug protocols](#build-and-debug-protocols)
- [FreeHold and packet checks](#freehold-and-packet-checks)
- [Release and assurance checks](#release-and-assurance-checks)

### Repository checks and worktrees

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py validate` | host / guest | Run the static checks, then the behavioral tests |
| `python tools/run.py validate --candidate [--no-cache]` | host / guest | Validate a committed integration candidate and retain its [landing evidence](#validation-profiles) |
| `python tools/run.py validate --full` | host + guest | Include [native qualification](#validation-profiles) and slow tests |
| `python tools/run.py validate --static` | host / guest | Run the portable static gate used in CI |
| `python tools/run.py worktree` | host / guest | Provision, list, and verify isolated Git worktrees under `.worktrees/` ([fan-out contract](fanout.md#provisioning-worktrees)) |
| `python tools/run.py fanout` | host / guest | [Merge, validate and retire worktrees](fanout.md#fan-out-usage) on local `main` |
| `python tools/run.py gate` | host / guest | Run `check`, `markdown`, and `typecheck` in one verdict |
| `python tools/run.py gate --portable` | host / guest | Run the static checks that work without the native parser |
| `python tools/run.py check` | host / guest | Check the [GitFanout pin](fanout.md#shared-gitfanout-manager), [CheriAsm pin](#shared-cheri-assembler), [MarkGuard pin](#shared-licensing-checks), [licensing](../COPYRIGHT.md#file-markings), encoding and whitespace, source-comment links, pure source and Markdown examples, JavaScript and editor assets, and plan-summary arithmetic |
| `python tools/run.py licensing` | host / guest | Inspect SPDX markings and assignments or run the [independent REUSE audit](#shared-licensing-checks) |
| `python tools/run.py check --fix` | host / guest | Refresh only the generated estimate table in [PLAN.md](../PLAN.md#current-summary), then run all `check` rules |
| `python tools/run.py markdown` | host / guest | Validate `tools/rumdl.toml` and check tracked Markdown, including local links and anchors |
| `python tools/run.py typecheck` | host / guest | Typecheck and lint `tools/` under pinned `ty` (`linux` + `win32`) and `ruff` |
| `python tools/run.py dependencies` | host / guest | Audit the dependency inventory and optionally apply validated upgrades |
| `python tools/run.py prepare scalar` | host / guest | Regenerate the [shared browser rules](../docs/tooling/tooling-protocols.md#portable-scalar-rules) from the native source. Use `--check` to detect drift. |
| `python tools/run.py prepare plan` | host / guest | Refresh the generated estimate table for [fan-out](fanout.md#fan-out-usage) without running the gate |
| `python tools/run.py prepare python --path FILE` | host / guest | Order imports in the selected Python files under `tools/` with locked `ruff` |
| `python tools/run.py prepare markdown --path FILE` | host / guest | Format the selected `.md` files with locked `rumdl` |
| `python tools/run.py test [--no-cache]` | host / guest | Run the `test_*.py` behavioral test suite, reusing verified unchanged [cached verdicts](#test-and-digest-caching) unless `--no-cache` is passed |
| `python tools/run.py test --affected [--list]` | host / guest | Run or preview [local test selection](#affected-test-selection) against the last complete passing run |
| `python tools/run.py test --canary [--list]` | host / guest | Run or preview [regression canaries](#regression-canaries) and local full-suite failures |

### Writing and checking programs

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py doctor` | host + guest | Check the [local prerequisites](#native-tooling) before installing packages or building the parser |
| `python tools/run.py holdfast` | host / guest | [Check, format, lint or translate pure source](../docs/tooling/authoring-tools.md#compiler-commands-and-publication) or run generated tests |
| `python tools/run.py holdfast eval SOURCE "EXPRESSION"` | host / guest | [Evaluate a closed expression](../docs/tooling/pure-prototype.md#try-the-prototype) in a pure program and infer its `Nat` or `bool` result type |
| `python tools/run.py holdfast test [TARGET] [--list] [--case NAME] [--format text\|json\|junit]` | guest | [Discover HoldFast tests or run a package suite](../docs/tooling/testing.md) with unit, property, integration, rejection and proof cases |
| `python tools/run.py holdfast test [MANIFEST] --mutation` | guest | [Change checked operations](../docs/tooling/mutation-testing.md) and replay proofs and executable cases. Use `--all` for the full suite including mutation. |
| `python tools/run.py holdfast verify [TARGET]` | guest | [Cold replay proof cases or audit one HoldFast source](../docs/tooling/testing.md#verify-claims) |
| `python tools/run.py holdfast audit SOURCE [--show NAME] [--freeze-contracts BASELINE] [--ratchet LEDGER] [--no-cache]` | guest | [Review a checked statement](../docs/tooling/authoring-tools.md#reviewing-a-checked-statement), replay proofs and compare retained obligations and the public interface. Use `--no-cache` for clean-room Rocq replay. |
| `python tools/run.py holdfast-parser` | guest | Build and test the parser, elaborate mathematical source or replay proofs in Rocq |
| `python tools/run.py holdfast-parser --no-cache ...` | guest | Bypass [persistent proof caches](../docs/assurance/threat-model.md). The equivalent `HOLDFAST_NO_CACHE=1` setting travels to WSL through `WSLENV`. |
| `python tools/run.py holdfast-parser support` | guest | Build the [Rocq-extracted pure parser](../docs/tooling/parser.md#rocq-support-prerequisite) |
| `python tools/run.py holdfast-parser elaborate SOURCE [--output FILE]` | guest | [Translate one mathematical module](../docs/tooling/elaboration-prototype.md#elaboration-boundary) to Gallina |
| `python tools/run.py holdfast-parser parse SOURCE [--surface]` | guest | Emit the development parser's [located JSON syntax](../docs/tooling/parser.md#acceptance-and-commands) using the pure grammar by default or the wider grammar with `--surface` |
| `python tools/run.py holdfast-parser model-check SOURCE MACHINE [OPTIONS]` | guest | Check a [finite-state machine](../docs/language/reference.md#finite-state-model-checking), [find states and deadlocks](../docs/tooling/model-checking.md#finding-states-and-deadlocks), [exercise every reachable edge](../docs/tooling/model-checking.md#checking-every-edge) or replay a recorded prefix |
| `python tools/run.py holdfast-parser model-refine SOURCE MACHINE SPEC NAME [OPTIONS]` | guest | [Compare two finite machines](../docs/tooling/model-checking.md#comparing-two-machines), hide internal steps and transfer a response under explicit fairness assumptions |
| `python tools/run.py holdfast-parser fmt FILE --check` | guest | Check [canonical mathematical layout](../docs/tooling/authoring-tools.md#formatting-and-linting-mathematical-source). Omit `--check` to apply the checked formatting. |
| `python tools/run.py holdfast-parser fmt FILE --syntax-only` | guest | Apply canonical mathematical layout during semantic or proof repair. Add `--check` to leave the source untouched. |
| `python tools/run.py holdfast-parser fmt - --syntax-only` | guest | Read a UTF-8 editor buffer from standard input and return its canonical layout on standard output. |
| `python tools/run.py holdfast-parser lint FILE` | guest | Inspect mathematical source for declaration, binding, documentation, pattern, expression and contract warnings |
| `python tools/run.py holdfast-parser shorten-proof SOURCE DECLARATION` | guest | [Preview a shorter proof](../docs/tooling/authoring-tools.md#shorten-a-proof) when one assertion repeats the sole postcondition |
| `python tools/run.py holdfast-parser suggest-proof WORKSPACE LOCK SOURCE --line N [--column N] [--human]` | guest | [Try imported lemmas](../examples/proof-suggestions/README.md) at a locked proof step using the established premises |
| `python tools/run.py holdfast-parser diagnose-clauses SOURCE [--format json\|sarif] [--max-models N] [--smt]` | guest | [Inspect failed clauses](../docs/tooling/tooling-protocols.md#standalone-clause-diagnostics) with checked counterexamples or residual goals |
| `python tools/run.py holdfast-parser diagnose-session [SOURCE \| --qualify \| --qualify-extensions] [--no-rocq]` | guest | Inspect [source diagnostics](../docs/language/core-design.md#typed-holes-and-invalidation) or replay the core or extension qualification. Use `--synchronous-controls` on source to check the first-release control restrictions. |
| `python tools/run.py holdfast-parser check-grades SOURCE DEFINITION [--domain DOMAIN] [--infer-grades]` | guest | Report [graded computation and type demand](../docs/tooling/elaboration-prototype.md#pure-graded-source-replay). The default domain is `NatExact`. |
| `python tools/run.py holdfast sarif` | host / guest | Export source-bound pure batch diagnostics and optional format previews as [SARIF 2.1.0](../docs/tooling/tooling-protocols.md#qualified-pure-batch-sarif), with an explicit external schema |

### Editor and Playground

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py holdfast-lsp` | host / guest | Serve pure HoldFast editor features over stdio, with optional wire-transcript recording |
| `python tools/run.py holdfast-lsp --proof-hover` | guest | Add [read-only mathematical proof hover](../docs/tooling/lsp-prototype.md#mathematical-proof-hover) for standalone unsaved buffers |
| `python tools/run.py holdfast-lsp --clause-diagnostics [--smt]` | guest | Publish [clause diagnostics](../docs/tooling/tooling-protocols.md#standalone-clause-diagnostics) for unsaved standalone source |
| `python tools/run.py holdfast-lsp --verification-hover` | guest | Show [mask and guard evidence](../docs/tooling/tooling-protocols.md#verification-at-a-source-site) for the current copy-service buffer |
| `python3 tools/run.py holdfast-lsp --package-definition WORKSPACE LOCK [--package-diagnostics]` | guest | [Navigate locked sources](../docs/tooling/lsp-prototype.md#locked-mathematical-package-navigation) and optionally [check unsaved modules](../docs/tooling/lsp-prototype.md#diagnosing-a-failed-call-across-packages) |
| `python tools/run.py holdfast-lsp --qualify-proof-hover` | Ubuntu ARM64 / WSL | Check [proof-hover observations](../docs/tooling/lsp-prototype.md#mathematical-proof-hover) in pinned Neovim and Emacs Eglot |
| `python tools/run.py holdfast-lsp --qualify-verification-hover` | Ubuntu ARM64 / WSL | Check the verification hover in pinned Neovim and Emacs Eglot |
| `python tools/run.py holdfast-lsp --qualify-package-proof` | Ubuntu ARM64 / WSL | Inspect [imported proof attempts](../docs/tooling/lsp-prototype.md#locked-package-proof-attempts) and apply [checked alternatives](../docs/tooling/lsp-prototype.md#completing-a-proof-name) in pinned Neovim and Emacs Eglot |
| `python tools/run.py holdfast-lsp --qualify-package-definition` | Ubuntu ARM64 / WSL | Check [locked workspace services and overlay freshness](../docs/tooling/lsp-prototype.md#locked-mathematical-package-navigation) in pinned Neovim and Emacs Eglot |
| `python tools/run.py holdfast-lsp --qualify-clients` | host / guest | Check [editor interoperability](../docs/tooling/lsp-prototype.md#acceptance-and-remaining-qualification) with pinned Neovim and Vim clients |
| `python tools/run.py holdfast-lsp --check-protocol LSPDEV [--output FILE]` | host / guest | Run the [LSP 3.17 protocol probe](../docs/tooling/lsp-prototype.md#protocol-probe) on two examples |
| `python tools/run.py holdfast-lsp --qualify-rename` | Ubuntu ARM64 / WSL | Check that Neovim and Emacs Eglot apply [current renames](../docs/tooling/lsp-prototype.md#local-rename-previews) and refuse stale ones |
| `python tools/run.py holdfast-lsp --qualify-actions` | Ubuntu ARM64 / WSL | Check that Neovim and Emacs Eglot apply [current Boolean comparison edits](../docs/tooling/authoring-tools.md#checked-boolean-comparison-previews) and refuse stale ones |
| `python tools/run.py holdfast-highlight` | host / guest | Check or regenerate [syntax assets](../docs/tooling/highlighting.md). Qualify Tree-sitter and TextMate consumers in the guest. |
| `python tools/run.py holdfast-playground` | guest | Launch the [local Playground](../docs/tooling/playground.md#scope-and-launch) |
| `python tools/run.py holdfast-site --output out/site` | host / guest | Build the [GitHub Pages site](../docs/tooling/playground.md#language-guides-and-discovery) into a new directory |

### Packages and interfaces

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py holdfast-parser lock-package WORKSPACE NAME REVISION --output LOCK` | guest | Resolve and bind the explicit local dependency closure for the [mathematical batch target](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages) |
| `python tools/run.py holdfast-parser check-freehold-interfaces WORKSPACE LOCK` | guest | Replay the [FreeHold interface comparison](../docs/tooling/elaboration-prototype.md#checking-a-freehold-export) against a standalone `freehold@v1` lock |
| `python tools/run.py holdfast-parser build-package WORKSPACE LOCK [--output BUNDLE] [--borrow-origins] [--explain]` | guest | Elaborate the locked graph, publish a Gallina bundle, report [observed return origins](../docs/language/loan-analysis.md#borrow-research-trials) or [locate an unproved requirement](../examples/lookup/README.md) |
| `python tools/run.py holdfast-parser analyze-package-facts WORKSPACE LOCK MODULE ENTRY [--human] [--against WORKSPACE LOCK] [--max-work N]` | guest | Trace [reachable imports](../docs/tooling/tooling-protocols.md#reachable-imports-from-a-locked-definition) through local helpers. Use `--human` for a tree and `--against` to see which imports changed. |
| `python tools/run.py holdfast-parser diff-contract BASELINE CANDIDATE [--semantic] [--human]` | guest | Compare [public contracts](../docs/language/first-release.md#public-api-evolution) and optionally replay both directions in Rocq or render a plain-text summary |
| `python tools/run.py holdfast-parser check-assurance WORKSPACE LOCK [--preset safe\|contracted\|complete\|--policy FILE] [--replay-rocq [--show MODULE.NAME]\|--verify-report FILE]` | guest | Check [root grants](../docs/extensions/assurance-profiles.md#root-approval-for-foreign-dependencies) and publish or cold-verify the locked [proof inventory](../docs/extensions/assurance-profiles.md#evidence-beside-the-declaration) |
| `python tools/run.py holdfast-parser compare-package-evidence BASELINE_WORKSPACE BASELINE_LOCK CANDIDATE_WORKSPACE CANDIDATE_LOCK [--no-rocq] [--human] [--client-module MODULE\|--client-source FILE] [--publish-upgrade DIR\|--verify-upgrade DIR]` | guest | Compare locked package guarantees, transitive assumptions and opaque client Rocq replay. Publish or verify an [offline upgrade review](../docs/language/first-release.md#offline-upgrade-reviews) with a frozen caller. |
| `python tools/run.py holdfast-parser qualify-retained-caller` | guest | Cold-replay the same opaque caller proof with two locked providers and report the proof and provider identities |
| `python tools/run.py holdfast-parser qualify-stable-lookup` | guest | Cold-check the [independent settings caller](../docs/tooling/elaboration-prototype.md#settings-table) against both locked comparison networks |
| `python tools/run.py holdfast-parser qualify-retained-native-caller` | guest | Replay two copy-service layouts and [link the same frozen native caller](#retained-native-caller-trial) against both |
| `python tools/run.py holdfast-parser test-package MANIFEST [--case NAME] [--list]` | guest | Run or list [package-owned cases](../docs/tooling/tooling-protocols.md#package-owned-acceptance-cases) and [required native observations](../docs/tooling/tooling-protocols.md#required-native-observations) |
| `python tools/run.py holdfast-parser test-package MANIFEST --save-baseline FILE` | guest | Save a complete passing baseline for [package selection](../docs/tooling/tooling-protocols.md#selecting-affected-checks-proofs-and-tests) |
| `python tools/run.py holdfast-parser test-package MANIFEST --affected FILE [--list]` | guest | Explain and rerun affected cases or preview decisions with `--list` |
| `python tools/run.py holdfast-parser inspect-fields SOURCE MODULE.TYPE --requester-module MODULE [--variant NAME]` | guest | Visit [visible fields](../docs/extensions/metaprogramming.md#frozen-schema-1-description-protocol) of a record or selected union case in source order |
| `python tools/run.py holdfast-parser build-reference OUTPUT [--replay-rocq]` | guest | Build the [searchable reference](../docs/tooling/authoring-tools.md#search-by-signature-and-contract) in a fresh directory. |
| `node OUTPUT/reference/search.mjs --guide [TOPIC]` | host / guest | List or read the [quick guides](../docs/tooling/authoring-tools.md#quick-guides) from the checked reference |
| `python tools/run.py holdfast-parser measure-lookup-feedback [--smoke]` | guest | Compare selected and clean runs of the [three locked edits](../docs/assurance/workflow-contract.md#locked-lookup-feedback-rehearsal). Smoke runs one pair per edit without a timing verdict. |

### Library and application tests

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py test --only holdfast_hosted_recovery` | host / guest | Check [recovery across providers](../docs/language/application-profile.md#testing-recovery-across-providers) in memory and on SQLite. The guest adds locked binding and effect checks. |
| `python3 tools/run.py test --only holdfast_stdlib --require-toolchain` | guest | Build every [standard library](../stdlib/README.md) revision independently and check that the offline reference uses the same providers |
| `python3 tools/run.py test --only holdfast_cuts --require-toolchain` | guest | Check the [duplicate range](../stdlib/sequences/sorted-ranges/README.md), iteration bound and native read counts |
| `python3 tools/run.py test --only holdfast_rank --require-toolchain` | guest | Check [Fenwick tree](../stdlib/collections/fenwick-tree/README.md) updates, conversion, range counts, selection and the median caller |
| `python3 tools/run.py test --only holdfast_queues --require-toolchain` | guest | Replay [persistent FIFO](../stdlib/math/queues/README.md) order, work bounds and branching costs |
| `python3 tools/run.py test --only holdfast_tries --require-toolchain` | guest | Replay [prefix map](../stdlib/math/tries/README.md) edits, pruning, longest matches and routing |
| `python3 tools/run.py test --only holdfast_matrices --require-toolchain` | guest | Replay [typed contractions](../stdlib/math/matrices/README.md) and reject incompatible axes |
| `python3 tools/run.py test --only holdfast_common_laws --require-toolchain` | guest | Replay [half-open ranges and comparison laws](../stdlib/core/ranges/Ranges.hf) and an importing client |
| `python3 tools/run.py test --only holdfast_key_policies --require-toolchain` | guest | Replay [exact and folded key comparisons](../docs/extensions/metaprogramming.md#named-dictionaries-and-explicit-selection), bucket laws and collision checks |
| `python tools/run.py holdfast-parser benchmark-word-count [--replay-rocq]` | guest | Measure [bounded word updates](../docs/tooling/elaboration-prototype.md#measuring-bounded-updates), key copies, code, static frame and optional source proof costs |
| `python3 tools/run.py test --only holdfast_encoding --require-toolchain` | guest | Check [optional lookup, conversions, byte order, text and capacity](../examples/library-clients/encoding/Encoding.hf) |
| `python3 tools/run.py test --only holdfast_bounded_collections --require-toolchain` | guest | Replay [vector, ring, map and set laws and costs](../docs/tooling/bounded-collections.md) |
| `python3 tools/run.py test --only holdfast_deque --require-toolchain` | guest | Check [deque](../docs/tooling/bounded-collections.md#double-ended-queue) order, wraparound and access bounds |
| `python3 tools/run.py test --only holdfast_priority_queue --require-toolchain` | guest | Check [minimum priority](../docs/tooling/bounded-collections.md#priority-queue), payloads, ties and scan bounds |
| `python3 tools/run.py test --only holdfast_hashmap --require-toolchain` | guest | Check [32-bit hash map](../docs/tooling/bounded-collections.md#hash-map-for-32-bit-keys) collisions, deletion and access bounds and time optimized operations |
| `python3 tools/run.py test --only holdfast_offline_reference --require-toolchain` | guest | Check [export coverage, example verdicts and the lookup exercise](../docs/tooling/authoring-tools.md#offline-library-reference) |
| `python3 tools/run.py test --only holdfast_settings_lookup --require-toolchain` | guest | Check the [settings caller](../docs/tooling/elaboration-prototype.md#settings-table), native lookup bounds and private sort change |
| `python3 tools/run.py test --only holdfast_streaming_checksum --require-toolchain` | guest | Replay [streaming checksum laws and native controls](../docs/language/first-release.md#sequence-models-and-iteration) |
| `python tools/run.py holdfast-parser check-streaming-scan [--measure]` | guest | Check [ordered checksum scans](../docs/language/first-release.md#checking-a-generated-schedule) and optionally compare five routes with GCC and Clang, including a single-threaded C++ loop |
| `python3 tools/run.py test --only holdfast_paired_sort --require-toolchain` | guest | Replay [paired sort laws and native controls](../docs/language/first-release.md#bounded-paired-sort) |
| `python tools/run.py holdfast-parser check-find-byte` | guest | [Search read-only spans](../docs/language/systems-profile.md#aarch64-search-replay) on AArch64 Linux, compare scalar and vector routes, audit the linked leaf and check device grants |
| `python tools/run.py holdfast-parser check-hosted-rain --node PATH [--measure FILE] [--maintenance FILE]` | guest | Check the [rain gauge](../docs/language/application-profile.md#rain-gauge-application) with pinned Linux ARM64 Node.js and its distribution headers. Measure 30 paired HTTP runs or run the [maintenance comparison](../docs/language/application-profile.md#application-maintenance-comparison). |

### Borrowing and storage

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py holdfast-borrow-compare` | host / guest | Replay pinned Rust and optional Ante decisions and execute accepted observations for the [borrowing comparison](../docs/language/loan-analysis.md#conditional-borrowing-comparison) |
| `python tools/run.py holdfast-borrow-compare --rack-holdfast`, `--rack-rust` or `--rack-ante CHECKOUT` | guest (Rust also on host) | Replay the [sample rack](../docs/language/loan-analysis.md#held-out-sample-rack) with the checked model and emitted C11, pinned Rust modes or the pinned Ante compiler |
| `python tools/run.py holdfast-borrow-compare --indexed-windows-holdfast`, `--indexed-windows-rust` or `--indexed-windows-ante CHECKOUT` | guest (Rust also on host) | Check [two indexed windows](../docs/language/indexed-windows.md) across locked packages, pinned Rust modes or the Ante indexed-row fragment |
| `python tools/run.py holdfast-borrow-compare --loan-joins [CHOICES]` or `--loan-origins` | host / guest | Run the [bounded join, projection and origin comparisons](../docs/language/loan-analysis.md#borrow-research-trials) |
| `python tools/run.py holdfast-borrow-compare --cleanup-tags FILE` or `--cleanup-batch WIDTH CHILD ...` | host / guest | Synthesize a minimum cleanup alphabet for explicit loan routes or encode an [independent batch of rings](../docs/language/loan-disclosure.md) |
| `python tools/run.py holdfast-borrow-compare --swiftc PATH` | host / guest | Replay the [Swift 6.4.2 lending comparison](../docs/language/loan-analysis.md#borrow-research-trials) |
| `python tools/run.py arena-lifetimes SOURCE [--plan CHECKOUT PLACEMENT]` | guest | Export [verified lifetimes](../docs/assurance/arena-lifetimes.md) and optionally check offsets from the pinned ArenaPlan binding |
| `python tools/run.py arena-placement INSTANCE PLACEMENT [--emit-header FILE]` | guest | Check [arena placement and consumption](../docs/assurance/arena-placement.md) |
| `python tools/run.py holdfast-parser check-arena-trial [--ccomp FILE] [--no-rocq]` | guest | Exercise a fixed-capacity bump arena, model-check the device-grant lifecycle and replay [packet transfers](../docs/extensions/interior-mutability.md#packet-transfers-through-the-arena). [Driver and target qualification](../PLAN.md#q25bs) |
| `python tools/run.py holdfast-parser check-opaque-loans [--no-rocq]` | guest | Compare independent and joint summaries of [paired views](../docs/language/loan-analysis.md#opaque-loan-interfaces) under two package locks and replay their cleanup schedules in C11. `--no-rocq` skips the kernel audits. |

### Language experiments

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py holdfast-parser derive-codec [SOURCE TYPE_NAME --wire-format SPEC \| --qualify [--ccomp FILE] [--no-rocq]]` | guest | Reify a union descriptor and hygienically derive and elaborate a bounded codec under the [metaprogramming contract](../docs/extensions/metaprogramming.md#typed-introspection-and-derivation) |
| `python tools/run.py holdfast-parser check-hygiene [--no-rocq]` | guest | Qualify [Q25cy](../docs/assurance/completion-log.md#q25cy-qualify-hygienic-typed-construction-and-generated-evidence) hygienic typed construction, dependent telescopes, exit obligations, and receipt verification |
| `python tools/run.py holdfast-parser check-modal` | guest | Check five-axis modal crossing and capture escape rules ([modal algebra](../docs/extensions/modal-staged-polymorphism.md#modal-and-adjoint-unification)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser specialize-staged` | guest | Check and monomorphically specialize a 2LTT mode/effect-row template ([staged polymorphism](../docs/extensions/modal-staged-polymorphism.md#two-level-staged-polymorphism)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-quotient [--source FILE] [--no-rocq]` | guest | Check PER quotient respectfulness and Trocq transfer class sufficiency, or lower a surface `.hf` quotient module ([quotients and Trocq](../docs/extensions/quotients-relational-sessions.md#surface-quotients-adaptt-and-trocq-transfer)) |
| `python tools/run.py holdfast-parser run-proof-transfer-trial [--no-rocq]` | guest | Compare explicit Rocq proofs with HoldFast's [FIFO transfer proofs](../docs/assurance/workflow-contract.md#bounded-fifo-ring-trial-and-disposition) and check plugin compatibility |
| `python tools/run.py holdfast-parser check-ifc` | guest | Check [relational IFC](../docs/extensions/quotients-relational-sessions.md#relational-and-information-flow-contracts) with optional `--spec FILE`. Use `--stateful --replay-rocq` to audit [typed lowering](../docs/extensions/quotients-relational-sessions.md#typed-lowering) for a loop over two memory regions. |
| `python tools/run.py holdfast-parser check-session` | guest | Check priority-ordered session duality, choreography EPP, and linear exit ([session choreographies](../docs/extensions/quotients-relational-sessions.md#dependent-session-types-and-choreographies)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-credits` | guest | Check linear resource credit conservation and amortized potential budgets ([linear credits](../docs/extensions/credits-reactive-layouts.md#unified-linear-resource-credits)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-credits --infer-potential --spec FILE` | guest | Infer a natural potential coefficient and replay affine transition inequalities in Rocq |
| `python tools/run.py holdfast-parser check-itree` | guest | Check cofixpoint-free copattern guardedness and finite-horizon ITree traces ([guarded ITrees](../docs/extensions/credits-reactive-layouts.md#guarded-interaction-trees)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-layout` | guest | Check declarative bitfield disjointness and CHERI 128-bit granule alignment ([bit-level layouts](../docs/extensions/credits-reactive-layouts.md#declarative-bit-level-layouts)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-handlers [--spec FILE \| --progress FILE \| --choice FILE \| --choice-source SOURCE]` | guest | Check [handler laws](../docs/extensions/handlers-async.md#proof-and-admission-obligations), prove [checkpoint distances](../docs/extensions/handlers-async.md#checkpoint-progress) or replay [graded snapshot choices](../docs/extensions/graded-foundation.md#snapshot-choice-replay) from a JSON tree or a closed source module |
| `python tools/run.py holdfast-parser check-handlers --request-source tools/tests/fixtures/handler-request.hf` | guest | Check the [bounded request](../docs/extensions/handlers-async.md#bounded-request-replay), replay [paired dispatch and restart](../docs/extensions/handlers-async.md#dispatch-and-cooperative-restart) in C11 and exhaust both slots |
| `python tools/run.py holdfast-parser check-cells [--spec FILE]` | guest | Check `LocalCell`, `BorrowCell`, `Snapshot`, `Share`, and `CountCell` interference laws ([mutation contract](../docs/extensions/interior-mutability.md#qualification-cases-and-rejection-neighbors)) |
| `python tools/run.py holdfast-parser check-cells --source tools/tests/fixtures/borrow_cell.hf --max-readers 2` | guest | Replay [scoped byte-cell callbacks](../docs/extensions/interior-mutability.md#scoped-byte-cell-replay) and their outcomes in Rocq |
| `python tools/run.py holdfast-parser check-pool [--spec FILE] [--replay-rocq]` | guest | Check explicit bounded-pool allocation, quiescence and checkpoint reclamation. For a specification, `accepted` means the trace matched the specification. Compare `observed_accepted` with `expected_accepted` for the trace itself. Built-in Rocq replay includes [typed links](../docs/language/first-release.md#typed-links-in-a-bounded-pool). |
| `python tools/run.py holdfast-parser check-extension-clients [--ccomp FILE] [--no-rocq]` | guest | Check [handlers](../PLAN.md#q25bg), the [counter](../PLAN.md#q25bi) and [cell protocols](../docs/assurance/completion-log.md#q25bl-check-selected-cell-protocols-and-snapshot-invalidation). Only the counter runs a C11 test and supports optional CompCert compilation. |

### Elaboration and proofs

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py holdfast-parser inspect-math SOURCE [--workspace WS --lock LOCK [--module NAME]] [--output FILE] [--snapshot FILE --gallina MODULE.v --query REQ]` | guest | Export or offline-verify mathematical [compiler inspection snapshots](../docs/tooling/tooling-protocols.md#mathematical-generated-origins) and query authored locations from exact Gallina bytes |
| `python tools/run.py holdfast-parser saturate-slotted` | guest | Run binder-aware slotted e-graph alpha/beta equality saturation ([slotted e-graphs](../docs/extensions/proof-automation-kernel-diversity.md#slotted-e-graphs-for-binders)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-minicic SOURCE [--dependency UNIT ...] [--reference\|--shadow] [--jobs N] [--dual]` | guest | Check a [minimal-CIC Gallina unit or package](../docs/extensions/proof-automation-kernel-diversity.md#local-gallina-packages). Compare [ordinary and optimized reduction](../docs/extensions/proof-automation-kernel-diversity.md#conversion-and-parallel-checking) or require exact-byte Rocq replay. |
| `python tools/run.py holdfast-parser trace-elaboration SOURCE [--measure-terms] [--shadow]` | guest | [Trace definition unfoldings](../docs/tooling/elaboration-prototype.md#tracing-elaboration), measure term sharing or compare speculative inference and normalization with fresh replay. |
| `python tools/run.py holdfast-parser check-source-theory [--section NAME] [--check REPORT]` | guest | Rebuild the [source theory and independent statements](../docs/assurance/source-theory.md) and recheck them with Rocq and `rocqchk`. |
| `python tools/run.py holdfast-parser check-finite-contract SOURCE [--check REPORT]` | guest | [Check finite contracts](../docs/assurance/source-theory.md#replay-a-finite-contract) against the emitted functions, public calls and proof types. |
| `python tools/run.py holdfast-parser check-transports SOURCE [--check REPORT]` | guest | Replay [indexed branch evidence](../docs/tooling/elaboration-prototype.md#checking-indexed-branches) against the elaborated terms. |
| `python tools/run.py holdfast-parser check-refinement SOURCE [--max-models N] [--check REPORT]` | guest | [Replay arithmetic obligations](../docs/assurance/source-theory.md#replay-arithmetic-obligations) from emitted word proofs or a residual scalar clause. |
| `python tools/run.py holdfast-parser parse-native SOURCE [--surface-index]` or `check-native-parser` | guest | Inspect a [HoldFast-authored pure tree or surface index](../docs/tooling/parser.md#holdfast-authored-parser-experiment) or compare trees, token ranges, imports, declarations, binders, nested types, local annotations, grades, clauses, generic applications, statement trees and parenthesis windows against Menhir. |
| `python tools/run.py holdfast-parser check-core-soundness [--spec FILE \| --packet-validator]` | guest | Check synchronous core judgments, inline proof isolation, kinded authority, and all-exit loan restoration. `--packet-validator` replays the packet exit models in Rocq. [Core obligations](../docs/language/core-design.md#proof-obligations-and-proposed-work-packages) |
| `python tools/run.py holdfast-parser run-repair-trial [--spec FILE] [--replay-rocq]` | guest | Run the `PrepareAndInspect` positive oracle, intended negative neighbors, and 3-scenario repair trial ([composed fixture](../docs/language/core-design.md#composed-qualification-fixture)) |
| `python tools/run.py holdfast-parser check-arithmetic SOURCE [--portable]` | guest | Replay partial word-operation equations and audit their kernel assumptions, optionally [at both word widths](../docs/tooling/elaboration-prototype.md#checking-arithmetic-at-two-word-widths) |
| `python tools/run.py holdfast-parser proof-harness [--qualify \| --serve-mcp] [--no-rocq]` | guest | Qualify the [proof harness](../docs/tooling/agent-proof-playbook.md) or start its MCP server to search premises, try proof steps and check candidates |
| `python tools/run.py holdfast-parser smt-trial [--qualify \| --verify-bundle FILE] [--smt-bin-dir DIR] [--no-rocq]` | guest | Run the [Q25fe](../docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) Apache-2.0 reflective SMT certificate checker trial (`SmtReflect`) plus WSL `cvc5`/`Carcara`/`Ethos`/`Z3` qualification, or replay a retained bundle |
| `python tools/run.py holdfast-parser check-map-replay [--measure] [--output DIR]` | guest | Replay the [locked map and retained roster](../docs/tooling/map-replay.md) in both kernels and test [export mutations](../docs/tooling/map-replay.md#export-mutations). Use `--measure` to [check work limits and cache pressure](../docs/tooling/map-replay.md#measuring-checker-work) on accepted and rejected inputs. |
| `python tools/run.py holdfast-parser check-rocq4all --runtime DIR [--output DIR]` | guest | Compare the map proofs and rejection controls with the [offline Rocq4All worker](../docs/extensions/proof-automation-kernel-diversity.md#rocq4all-trial). Requires the [two external assets](../THIRD-PARTY.md#rocq4all). |

### Lowering and native code

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py holdfast-copy-trial` | Linux / WSL | Replay the [frozen Q25bb public observations](#copy-service-trial-replay) with a native C compiler |
| `python tools/run.py holdfast-parser inspect-verification examples/copy_service.hf [--no-rocq]` | guest | Inspect the [SlotIndex mask proof and emitted guard](../docs/tooling/tooling-protocols.md#verification-at-a-source-site) |
| `python tools/run.py holdfast-parser check-primitives [--no-rocq] [--output FILE]` | guest | Qualify represented scalars, [ordered UTF-8 validation](../docs/language/first-release.md#ordered-utf-8-validation), `TextBuilder<cap>`, `IFormat<T>` and `WordCount` laws ([primitive semantics](../docs/language/first-release.md#primitive-semantics)) |
| `python tools/run.py holdfast-parser check-ownership [--no-rocq] [--output FILE]` | guest | Qualify represented sequence, `Slots<T, capacity>`, bounded iteration, capacity-invariance, and relocation laws ([ownership libraries](../docs/language/first-release.md#ownership-libraries)) |
| `python tools/run.py holdfast-parser check-ownership-loops [SOURCE]` | guest | Replay the [worker and publication loops](../docs/tooling/ownership-loops.md) against the Rocq model and C11 baseline |
| `python tools/run.py holdfast-parser lower-sync SOURCE [--output FILE] [--receipt FILE] [--ccomp FILE]` | guest | Lower a checked synchronous module to freestanding C11/Clight with `source_map` and schema-1 per-operation receipts ([Q25az](../PLAN.md#q25az)) |
| `python tools/run.py holdfast-parser qualify-copy-service [--ccomp FILE] [--no-rocq]` | guest | Check the [copy service](#copy-service-trial-replay), ring laws, live IDs, fault controls and package changes. Run the C11 tests and optionally compile them with CompCert. |
| `python tools/run.py holdfast-parser check-two-phase-lowering [--ccomp FILE] [--no-rocq]` | guest | Replay [receiver borrowing](../docs/language/loan-analysis.md#two-phase-receiver-trial) through reservation, argument effects, activation, cancellation and reuse in Rocq, C11 and CompCert emission |
| `python tools/run.py holdfast-parser check-release-effects [WORKSPACE LOCK [--receipt FILE] [--bundle FILE]] [--no-rocq]` | guest | Run the built-in release effect trial, recheck correspondence for a [locked package](../docs/language/first-release.md#package-effect-contracts), or publish the replayed Gallina and receipt together |
| `python tools/run.py holdfast-parser inspect-lowering SOURCE [--output FILE \| --snapshot FILE --c-source FILE] [--query-json JSON]` | guest | Export or offline-query a [bounded C11/Clight lowering snapshot](../docs/tooling/tooling-protocols.md#retained-lowering-snapshots) |
| `python tools/run.py holdfast-parser diff-lowering --base OLD.hf OLD.json OLD.c --head NEW.hf NEW.json NEW.c` | guest | [Compare verified snapshots](../docs/tooling/semantic-inspection.md#compare-retained-lowerings) and locate the first difference in each view. |
| `python tools/run.py holdfast-parser check-frontend-correspondence [--ccomp FILE] [--no-rocq]` | guest | Compare inferred and explicit widths in the packet and numeric boundary fixtures. Report Rocq replay, C11 observations, CompCert checks and [outstanding frontend evidence](../PLAN.md#q25at). |
| `python tools/run.py holdfast-parser check-lending-loops [--ccomp FILE] [--no-rocq]` | guest | Check [loans across loop iterations and exits](../docs/assurance/completion-log.md#q25fa-qualify-carried-loans-and-represented-lending-exits) with Rocq and compare [emitted code and observed accesses](../docs/assurance/completion-log.md#q25yx-replay-emitted-lending-filters-against-core-and-c-observations) at both C11 optimization levels. CompCert compilation is optional. |
| `python tools/run.py holdfast-parser check-graded-erasure [--ccomp FILE] [--no-rocq]` | guest | Check [graded erasure](../PLAN.md#q25be), strict folds, byte exchanges through cancellation and zero-use noninterference in C. Run C11 tests and optionally compile with CompCert. |
| `python tools/run.py holdfast-parser check-graded-core [--no-rocq] [--full-tree]` | guest | Qualify [Q25fd](../docs/assurance/completion-log.md#q25fd-close-the-mechanized-graded-core-review-limits) mechanized graded core closure (`GradedCoreClosure`), clean-tree Rocq audit, carrier binding, and prior-work comparison |
| `python tools/run.py holdfast-parser check-secret-tag [--ccomp FILE] [--no-rocq]` | guest | Check tag equality, modeled execution traces, zeroization and disclosure policy. [Target timing and leakage requirements](../PLAN.md#q25ek) |
| `python tools/run.py holdfast-parser check-native-ir [--no-rocq]` | guest | Lower the validator and copy service to stage-0 capability IR. Check coverage of nine rule families and report proof erasure and Rocq replay. [Native backend acceptance](../PLAN.md#q25dd) |
| `python tools/run.py holdfast-parser check-native-ir --slots` | guest | Run the [schema 2 slot replay](../docs/extensions/unified-source-contract.md#stage-0-copy-service-slots) in Rocq and audit its assumptions. |
| `python tools/run.py holdfast-parser check-native-ir --packet [--frames-output FILE]` | guest | Replay the [Stage 0 packet validator](#stage-0-client-exports) and optionally save the exact Rocq frame proof input. Use `--service` in place of `--packet` for the copy service. |
| `python tools/run.py holdfast-parser emit-native-ir SOURCE` | guest | Export [Stage 0 schema 2](#stage-0-client-exports) with constants and executable match arms for consumer review |
| `python tools/run.py holdfast-parser optimize-native-ir SOURCE` | guest | Apply verified `NativeStage0Opt` passes to a Stage-0 schema 2 IR export |
| `python tools/run.py holdfast validate-ir --stage STAGE FILE [--source SOURCE] [--input EXPORT]` | host / guest | Check a [retained Stage 0 module or report](../docs/extensions/unified-source-contract.md#stage-0-offline-validation) offline at `pre-erasure`, `erased` or `optimized`. Supply the original export with `--input` to replay optimization. |
| `python tools/run.py holdfast-parser check-native-opt [--no-rocq]` | guest | Check [Stage 0 translations](../docs/extensions/unified-source-contract.md#stage-0-optimizer-replay) on generated pairs and both clients, including the packet and slot proofs |
| `python tools/run.py holdfast-parser emit-web SOURCE FUNCTION --output MODULE.mjs [--node PATH]` | guest | Export one [Boolean function](../docs/tooling/pure-prototype.md#boolean-web-output) after exhaustive Node execution and kernel replay |
| `python tools/run.py holdfast-parser qualify-web [--node PATH]` | guest | Check four independent Boolean web-client tables and two corrupted output modules |

### Build and debug protocols

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py holdfast-parser emit-sync-dwarf SOURCE --output DIR [--ccomp FILE]` | guest | Emit and verify an ELF64 RISC-V DWARF v4 sidecar and manifest for general synchronous lowering ([Q25cq](../PLAN.md#q25cq)) |
| `python tools/run.py holdfast-parser verify-sync-dwarf SOURCE DIR` | guest | Recheck the [synchronous debug bundle](../docs/tooling/tooling-protocols.md#synchronous-mapping-control) against fresh lowering and the control executable |
| `python tools/run.py holdfast-parser emit-dwarf --control CONTROL --output DIR` | guest | Emit and verify an exact-image DWARF v4 debug sidecar and bound manifest for a packet control ([DWARF contract](../docs/tooling/tooling-protocols.md#dwarf-native-debug-information)) |
| `python tools/run.py holdfast-parser verify-dwarf SIDECAR MANIFEST EXECUTABLE` | guest | Verify an exact-image DWARF v4 sidecar, build-id, `SHF_ALLOC == 0`, and optional `readelf` output against an ELF |
| `python tools/run.py holdfast-parser dap` | guest | Serve read-only Debug Adapter Protocol over `simulator_debug` and exact-image DWARF sidecars ([DAP contract](../docs/tooling/tooling-protocols.md#debug-adapter-protocol)) |
| `python tools/run.py holdfast-parser qualify-dap-clients --simulator SIMULATOR --profile PROFILE` | Ubuntu ARM64 / WSL | Check the [packet debugger](../docs/tooling/tooling-protocols.md#packet-debugger-editor-qualification) in pinned Neovim and Emacs DAP clients |
| `python tools/run.py holdfast-parser scip WORKSPACE LOCK --output DIRECTORY` | guest | Export the [offline mathematical package index](../docs/tooling/tooling-protocols.md#locked-mathematical-package-index) and its exact source and generated files |
| `python tools/run.py holdfast-parser scip-check WORKSPACE LOCK DIRECTORY [--require-complete]` | guest | Recheck all SCIP bundle bytes and optionally require full authored-reference coverage |
| `python tools/run.py holdfast-parser qualify-scip-reader READER` | guest | Exercise imported definitions, references, implementations and freshness in the pinned independent SCIP reader |
| `python tools/run.py holdfast-parser qualify-remarks READER` | guest | Read [specialization decisions](../docs/tooling/tooling-protocols.md#compiler-decisions-and-performance-traces) through the pinned LLVM bitstream converter and remark counter |
| `python tools/run.py holdfast-parser bsp WORKSPACE LOCK [LOCK ...]` | guest | Serve the [locked package graph](../docs/tooling/tooling-protocols.md#locked-mathematical-package-builds) over BSP 2.1.1 stdio |
| `python tools/run.py holdfast-parser qualify-bsp-client` | guest | Run the pinned Neovim build client against successful, failed, cancelled and stale builds |
| `python tools/run.py holdfast-parser debug-simulator --qualify` | guest | Check the [packet assembly simulator](../docs/tooling/tooling-protocols.md#packet-assembly-simulator) against expected stops, registers, capability observations and fault paths |
| `python tools/run.py holdfast-parser source-map SOURCE --output NEW_DIRECTORY` | guest | Export mathematical Gallina and its [generated-source map](../docs/tooling/tooling-protocols.md#generated-source-maps) for source and proof lookup |

### FreeHold and packet checks

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py freehold-ready prepare --freehold DIR --lane DIR` | guest | [Coordinate a frozen review](#coordinating-a-holdfast-update-with-freehold) with the existing pin, fresh guest tests, Q35 and the combined bundle |
| `python tools/run.py freehold-ready tests [--jobs N] [--output FILE]` | guest | Run the [focused guest suite](#coordinating-a-holdfast-update-with-freehold) with per-module coverage checks |
| `python tools/run.py holdfast-parser prepare-freehold --output DIR --ccomp FILE [--base COMMIT [--with-replays [--with-clight] [--with-native]]]` | guest | Replay the [FreeHold pilot](#freehold-packet-pilot-replay) and optionally bundle [supplemental reports](#freehold-supplemental-reports) for pin review |
| `python tools/run.py holdfast-parser freehold-handoff [--output FILE] [--verify FILE] [--packet-receipt FILE] [--protected-entry-report FILE] [--ccomp FILE] [--simulator FILE] [--profile FILE] [--live] [--no-rocq]` | guest | Build or verify a [FreeHold readiness handoff](#freehold-packet-pilot-replay) with the tracked source closure, local producer statuses, external blockers and optional packet evidence |
| `python tools/run.py holdfast-parser packet-example HEX [--source FILE]` | guest | Run the [packet walkthrough](../docs/tooling/packet-walkthrough.md) on up to eight input bytes using a local C11 compiler |
| `python tools/run.py holdfast-parser first-slice [--ccomp FILE]` | guest | [Replay the packet pilot](#individual-packet-checks) and optionally retain compiler evidence |
| `python tools/run.py holdfast-parser packet-costs [--source FILE] [--path PATH] [--operation NAME]` | guest | Compare [source operations](../docs/tooling/tooling-protocols.md#runtime-costs-at-a-source-site) with four instrumented C walkthrough runs |
| `python tools/run.py holdfast-parser packet-costs --save-baseline FILE` | guest | Retain all paths and operations for a [cost comparison](../docs/tooling/tooling-protocols.md#catching-packet-cost-regressions) |
| `python tools/run.py holdfast-parser packet-costs --ratchet FILE` | guest | Reject increases in a measured counter for any operation, path or build |
| `python tools/run.py holdfast-parser check-packet-rust [--receipt FILE]` | Ubuntu ARM64 / WSL | Run the [Rust caller trial](../docs/language/systems-profile.md#rust-caller-trial) with a compiler-backed first-slice receipt. Omitting it gives an unbound development run. |
| `python tools/run.py holdfast-parser check-packet-source-core [--no-rocq]` | guest | Check the [packet validator and helper bodies](#freehold-packet-pilot-replay) against their projected operations and report the Rocq replay status. |
| `python tools/run.py holdfast-parser check-packet-clight RECEIPT --ccomp FILE` | guest | Check the [typed packet operands, sums, guards and checksum read offset](#packet-clight-additions) using the contained compiler's Clight semantics |
| `python tools/run.py holdfast-parser check-packet-representation RECEIPT --ccomp FILE` | guest | Check the [internal Clight expressions and packet memory proofs](#packet-clight-representation) against the same compiler-backed packet receipt |
| `python tools/run.py holdfast-parser check-packet-read RECEIPT --ccomp FILE` | guest | Replay the [checksum call and byte return](#packet-clight-call) in Clight under explicit external operation laws |
| `python tools/run.py holdfast-parser check-packet-caller RECEIPT --ccomp FILE` | guest | Replay both paths of the [checksum payload test](#packet-clight-caller) and the selected read through the byte cast |
| `python tools/run.py holdfast-parser check-packet-loop RECEIPT --ccomp FILE` | guest | Replay the [complete checksum function](#packet-clight-loop) from entry through the fourth iteration and return |
| `python tools/run.py holdfast-parser check-packet-decision RECEIPT --ccomp FILE` | guest | Check the [validator's checksum decision](#packet-clight-decision) against its source exit |
| `python tools/run.py holdfast-parser check-packet-header RECEIPT --ccomp FILE` | guest | Replay the [validator](#packet-clight-header) from its internal call through all five returns under explicit operation laws |
| `python tools/run.py holdfast-parser check-packet-instance RECEIPT --ccomp FILE` | guest | Check all five returns with the typed dispatcher in a [private Q39 instance](#packet-compiler-instance) |
| `python tools/run.py holdfast-parser audit-packet-entry [--ccomp FILE] [--simulator FILE] [--profile FILE] [--all-branches] [--no-rocq]` | guest | Audit [protected entry](#protected-packet-histories) across Rocq, ELF symbols, the scalar profile and Sail. Add a caller for every conditional refusal with `--all-branches`. |
| `python tools/run.py holdfast-parser packet-protected-entry --ccomp FILE [--all-exits \| --verify-histories FILE]` | guest | Retain the three [handoff cases](#freehold-packet-pilot-replay) or produce and recheck [protected packet histories](#protected-packet-histories) for every validator outcome |

### Release and assurance checks

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py holdfast-parser qualify-release-closure [--output DIR \| --verify DIR] [--no-rocq]` | guest | Qualify the [offline release closure](#offline-release-closure) or verify a retained bundle and cold-replay its locked package claims |
| `python tools/run.py holdfast-parser rehearse-maintenance [--no-rocq]` | guest | Rehearse [Q25bd](../PLAN.md#q25bd) supported-release upgrade, semantic cache invalidation, Rocq advisory triage, package diff, and rollback |
| `python tools/run.py holdfast-parser spec-closure SOURCE [--format json\|text] [--write GOLDEN \| --check GOLDEN]` | guest | Extract, write, or drift-check a [canonical golden specification closure](../docs/assurance/workflow-contract.md#two-phase-soundness-bug-containment) |
| `python tools/run.py holdfast-parser obligations --scope NAME [--source FILE ...] [--receipt FILE ...] [--audit-assumptions] [--format json\|text] [--ratchet BASELINE]` | guest | Build a per-declaration [evidence ledger and monotonic CI ratchet](../docs/assurance/workflow-contract.md#two-phase-soundness-bug-containment) |
| `python tools/run.py holdfast-parser check-guard-mutation [--suite all\|python\|rocq] [--catalog FILE]` | guest | Change each listed soundness or policy guard and verify the tests detect every change |
| `python tools/run.py holdfast-parser check-package-mutation [--replay-equivalence FILE]` | guest | Replay [typed dispatch edits](../docs/tooling/tooling-protocols.md#replaying-the-dispatch-trial) against the locked client and optionally recheck an earlier equivalence report |
| `python tools/run.py holdfast-parser check-tripwires [--mode tree\|phase1-cleanup] [--resolved-bug ID] [--test-ref FILE]` | guest | Enforce [two-phase soundness bug containment](../docs/assurance/workflow-contract.md#two-phase-soundness-bug-containment) |
| `python tools/run.py holdfast-parser redteam [--list-scenarios \| --self-test \| --scenario NAME --submission-dir DIR] [--sandbox auto\|require\|off]` | guest | Run [adversarial red-teaming scenarios](../docs/assurance/workflow-contract.md#two-phase-soundness-bug-containment) against pinned broken targets |
| `python tools/run.py holdfast-parser statement (--receipt FILE [--spec-closure FILE] [--obligations FILE] [--dual-kernel FILE] [--unbound-notes FILE] [--passive] \| --diff --base FILE --head FILE [--no-regressions]) [--format json\|markdown]` | guest | Render or diff [provenance-tagged verification statements](../docs/assurance/workflow-contract.md#two-phase-soundness-bug-containment) |

### Running focused checks

Pass `--path` once per file to `prepare python` or `prepare markdown`.
Add `--check` to report differences without rewriting the files.

Use `test --only SUBSTRING` to run matching test modules without reusing
cached verdicts. Repeat `--only` to run the sorted union in one pool. Each
filter must match and overlapping modules run once. Include slow cases with `--slow`. The runner reports
skipped cases separately, including other platforms and missing toolchains.
Run `python3 tools/run.py test --require-toolchain` inside WSL for guest and
kernel cases. The flag makes a missing native toolchain an error.

By default, the [test runner](toolchain/cli/test.py#_worker_budget) uses the
available CPUs, up to eight workers on Windows or twelve on Linux. If it
cannot determine the count, it uses one worker. On Windows, unfiltered
runs give timed editor and [Playground runtime](tests/playground_runtime.py)
tests a separate first pool of at most two workers when listing Git worktrees
takes at least 100 ms. Other modules retain the
ordinary limit. Use `--jobs N` to override both. Unfiltered runs report module, worker and cache
counts before launching workers.

For repeated checkout and fixture operations, Windows test workers use the
native Git executable when the [launcher probe](toolchain/proofenv.py) finds
it in the same Git for Windows installation. Other layouts and an explicit
`GIT_EXEC_PATH` retain the configured command.

The [Playground behavior tests](tests/test_holdfast_playground_math.py) use
Node.js on PATH, then an installed Chromium browser such as Edge or Chrome,
then Node in WSL on Windows. Set `HOLDFAST_PLAYGROUND_RUNTIME` to `browser` or
`node` to select one, or `both` to compare the complete example and authoring
results. The default is `auto`. A missing requested runtime or failed check
fails the test. Run `python tools/run.py test --only holdfast_playground_math`
for a fresh result with the runtime identity. The suite uses mock controls
and shares its assertions across runtimes. Run the [live editor check](../docs/tooling/playground.md#language-guides-and-discovery)
separately. Full validation also needs a Playground runtime in the guest.
The source-map, Boolean web-output, syntax and rain gauge qualifiers
require the [pinned Linux ARM64 Node.js executable](../THIRD-PARTY.md#independent-nodejs-runtime).
Pass the same `--node PATH` to all four. The Boolean web commands also accept
that executable on PATH when the flag is omitted.

`python tools/run.py holdfast-borrow-compare --measure` samples each pinned Rust
configuration in sequential fresh processes with uncontrolled OS caches. It
records the first invocation, discards a warm-up and records five more samples.
Each reports monotonic elapsed nanoseconds, raw pass seconds and resident bytes
at pass boundaries. Accepted cases link and run observations outside sampling.

### Finite-state model checking

```text
python tools/run.py holdfast-parser model-check examples/model-checking/ArenaLifecycle.hf ArenaLifecycle
python tools/run.py holdfast-parser model-check examples/model-checking/CopyHistory.hf CopyHistory
python tools/run.py holdfast-parser model-check examples/model-checking/CopyHistory.hf CopyHistory --leads-to published=1 firstOutcomes=1 --weak-fair Deliver --replay-rocq
```

The third command [checks progress](../docs/tooling/model-checking.md#checking-progress)
under a scheduler assumption. Omit `--weak-fair Deliver` to see a replayed
cycle that can postpone the first outcome indefinitely.

The default search explores a named [`machine`](../docs/language/reference.md#finite-state-model-checking).
The JSON report includes the source digest and counts distinct states
discovered and enabled transitions evaluated, including transitions to
states already seen.

| Verdict | Exit | Meaning |
| --- | ---: | --- |
| `safe` | 0 | All reachable states satisfy the invariants and every transition was enabled at least once. |
| `counterexample` | 1 | The report names the failed invariant and gives a shortest trace from the initial state. |
| `unreachable-transitions` | 1 | Search finished without an invariant failure. `unreachable_transitions` lists never-enabled transitions in declaration order with names and one-based lines and columns. |
| `incomplete` | 2 | The report identifies the exhausted budget for states, evaluation work or trace size. |

The checker accepts up to 256 packed state bits. Set `--max-states N` to
limit distinct states (default 100,000, maximum 1,000,000). Source and
evaluation errors exit 1 with a diagnostic at the failure site.

Use `--reach FIELD=VALUE` to find a shortest path to a state and
`--deadlock-free FIELD=VALUE` to require a way forward in selected states.
Repeat either flag to match several fields together. The
[arena example](../docs/tooling/model-checking.md#finding-states-and-deadlocks)
shows how to replay a successful path and a deadlock.

Add `--profile-frontier` to a search to measure [layer widths and search cost](../docs/tooling/model-checking.md#profiling-reachability).
This also works with `--leads-to`. The timings exclude the progress analysis.

Use `--trace FILE` to check a [recording](../docs/tooling/model-checking.md#checking-every-event).
Replay returns `prefix-checked` (exit 0), `mismatch` for a disabled action or
incorrect snapshot, `counterexample` for a failed property (both exit 1), or
`incomplete` (exit 2) on work exhaustion. Exploration and replay both check
`always` clauses on every transition, including repeated states.

Use `--history FILE` for [overlapping calls](../docs/tooling/model-checking.md#checking-overlapping-calls)
with observed results and optional lost replies. A successful report includes
an order and a full sequential recording you can replay with `--trace`.

Use `--observer EXE` with a trusted executable to [check every reachable edge](../docs/tooling/model-checking.md#checking-every-edge).
Each run starts from reset and follows a shortest prefix to one edge.
Add `--observer-depth 2` to exercise every adjacent pair after the prefix,
including different refusals that leave the same visible state.
The observer reads action names and prints one JSON snapshot per line,
including the reset state. A mismatch identifies the first divergent step.
See the [copy example](../docs/tooling/model-checking.md#checking-every-event)
for the C11 observer and the recording format.

The arena example models two generations of device grants. Run
`python3 tools/run.py test --only holdfast_model_check_arena --require-toolchain`
in Linux or WSL to compare every reachable edge with the
[C11 arena trial](../docs/language/systems-profile.md#fixed-capacity-arena-trial).
See the [extension contract](../docs/tooling/model-checking.md#extension-contract)
for requirements on future model checks.

Use [`model-refine`](../docs/tooling/model-checking.md#comparing-two-machines)
to compare different representations. Both machines must pass exploration.
With `--preserve-progress --leads-to TRIGGER GOAL --replay-rocq`, one
kernel audit checks the projection, hidden steps, terminal states,
scheduler obligations, trigger reachability and the transferred response.
The [SQLite trial](../docs/language/application-profile.md#testing-recovery-across-providers)
uses this check for queued work during a provider upgrade.

### Regression canaries

Use `test --canary` for quick feedback while changing a checker. The
[pinned cases](toolchain/test_canaries.py) exercise packet evidence,
erasure, optimizer traps, incremental reads and conversion. Linux and WSL
also run the native cases, including left-to-right argument evaluation,
locked map clients, stale provider inputs and proof probes.
Run `python3 tools/run.py test --canary` inside
WSL for that coverage. Add `--list` to check the case names and prerequisites
without executing the cases.

After an unfiltered behavioral suite fails, the runner adds the failing
module and case names to `out/test-canaries/host-v1.json` or
`out/test-canaries/guest-v1.json` in that checkout. A shared final check
retains every contributing case. Each subsequent canary run includes
these cases even after repair, including slow cases. Workers also read
the primary checkout's history for the same platform. Promote a recurring
failure to the pinned list to cover other checkouts. When renaming or
retiring a test, review and update its entry in the list and local history.

Canaries require exactly one match and a runnable lane for every case.
Missing or ambiguous cases, unreadable history and incomplete execution
fail the run. Canaries always run fresh and leave the complete suite's
timing hints, passing verdicts and affected-test baseline alone.
Keep using [candidate validation](#validation-profiles) for landing.

### Affected test selection

Run the complete test profile successfully once to record its local baseline.
Use `test --affected --list` to preview selection and `test --affected` to
run it. A complete passing run records its eligible
[verdict digests](#test-and-digest-caching) under `out/test-baselines/`. Each
digest identifies the exact passing dependency record for one module. Both
fresh and cached passes count. Selection rechecks only those records. A
missing, changed or evicted verdict, an uncacheable module or an unavailable
lane selects that module for fresh execution. A different passing verdict
cannot substitute for the one recorded in the baseline.

A missing or unusable baseline selects the full profile. So do changes to
shared compiler sources, locked tools, the Python environment or the lane
configuration. The preview gives the reason for each decision. Filtered runs,
failed runs and `--affected` leave the baseline untouched. Use the full test
profile for validation.

<a id="test-and-digest-caching"></a>

### Test and digest caching

Unfiltered `test` and `validate` runs reuse content-addressed passing verdicts
under the native guest build root (or `out/test-verdict-cache/` in the primary
checkout on Windows). Each passing module's cache entry binds the platform,
runnable lanes, Python runtime, relevant environment variables, tracked and
untracked repository manifests, its transitive top-level and runtime-lazy Python
imports, all opened or hashed repository/external files, scanned directories,
and allowlisted external tool fingerprints. Any module that writes inside the
repository, launches an unallowlisted subprocess, opens non-loopback network
connections, or runs under an extra `PYTHONPATH` fails closed and is never
cached. The runner resolves Git paths relative to each successive `-C`
directory, so an isolated temporary repository can use its own files without
invalidating a verdict for the checkout. The
[worktree process checks](tests/test_worktree_process.py) run separately
from [reusable Git fixtures](tests/test_worktree.py). Pass `--no-cache` to
`test` or `validate` (or run `validate --full`) to execute every selected
module fresh. A full `--no-cache` run records fresh verdict identities in the
affected baseline without reading or writing the verdict cache. A later
`--affected` run executes modules whose exact entries are unavailable.

The [verdict cache](toolchain/test_cache.py) uses a 16-digit directory prefix
to find candidates. Before consulting their dependencies it checks the full
context key and recomputes each entry's SHA-256 over the context, module,
dependency records and case counts. Timing only affects scheduling. These
checks detect corruption and misplaced entries. Local caches assume trusted
writers.

The [Rocq support cache](toolchain/rocq_cache.py#materialize_units) builds a
dependency graph before scheduling independent units. Among ready units,
the [scheduler](toolchain/rocq_cache.py#_schedule_units) favors the path with
the most remaining source bytes. It submits at most one task per available
worker. The estimate affects scheduling alone. For deterministic unit
failures the reported error is the first in serial dependency order, even
if another worker fails sooner. An independent unit may populate its cache
before the failure is reported. Clean-room replay keeps the supplied serial
order. New cache entries retain the unit's own outputs and receipt. Its
prerequisites have their own verified entries. [Scheduler tests](tests/test_holdfast_rocq_schedule.py) ·
[Cache trust boundary](../docs/assurance/threat-model.md)

File SHA-256 and Git blob+SHA-256 digests are also cached persistently across
processes (`HOLDFAST_DIGEST_CACHE`, defaulting to `file-digest-cache/` under
the native build root on Linux or `out/file-digest-cache/` on Windows). Every
lookup re-stats the file and ignores entries within the racily-clean timestamp
window. A stored digest with the wrong width or alphabet counts as a miss.

To measure whether static Rocq tree-audit caching would agree with fresh runs
without skipping any check, pass `--shadow-audit DIR` to
`holdfast-parser check-graded-core` (or set `HOLDFAST_ROCQ_AUDIT_SHADOW=DIR`).
Each invocation still executes the fresh static audit of every tracked
`tools/rocq/*.v` file while recording predicted reuse vs actual verdict
agreement and lookup/audit timings in `DIR`.

### Choosing a hash

Use the [shared hashing helpers](toolchain/hashing.py) for content identities.
They use Windows CNG when available and Python's `hashlib` elsewhere.
Full SHA-256 provides [128 bits of collision resistance](https://csrc.nist.gov/projects/hash-functions).
When combining variable-length fields, preserve their boundaries with
[canonical JSON](toolchain/jsonutil.py) or explicit lengths.

| Use | Identity and collision handling |
| --- | --- |
| Source, proof and artifact bindings | Keep all 64 SHA-256 hex digits. Reuse the digest of an [immutable snapshot](toolchain/source.py) within its lifetime. Recheck newly read bytes at verification boundaries. |
| [Git source closure](toolchain/corpus.py) | Compute Git's SHA-1 or SHA-256 over the blob header and bytes. In the same pass compute a separate SHA-256 over the bytes alone for HoldFast. |
| Upstream integrity checks | Use the publisher's algorithm and exact encoding, including [npm SHA-512](toolchain/dependency_browser.py). |
| [FreeHold trace reports](toolchain/commit_trace.py) | Preserve the 16-digit SHA-256 prefix for interoperability. The [cold-branch control](toolchain/packet_entry_audit.py) compares every normalized record. |
| [Generated grammar names](toolchain/highlight.py) | Keep short suffixes stable. Reject distinct rules that produce the same name. |
| [In-memory terms](toolchain/elaborate_types.py) | Cache Python's structural hash for dictionary lookup. Equality still compares the terms. |

### Ante borrow comparison

Rust uses rustup's `nightly-2026-11-20`. For Ante on Linux or WSL, put Cargo and a
C compiler on PATH and check out upstream outside tracked HoldFast files.

```sh
git clone https://github.com/jfecher/ante.git /path/to/ante
git -C /path/to/ante checkout --detach 3916c257dd01e23a05564f925ea15b1f70a7435e
git -C /path/to/ante submodule update --init --recursive
python3 tools/run.py holdfast-borrow-compare --nested-rows-only --ante-checkout /path/to/ante
python3 tools/run.py test --only holdfast_borrow_comparison --require-toolchain
```

The report binds Rust and Ante build identities, direct and coincident refusals,
passing rewrite observations and fixture hashes. The behavioral case runs the
default HoldFast elaborator and Rocq. [Nested-row trial](../docs/language/loan-analysis.md#nested-row-invalidation)

The Ubuntu ARM64 replay builds Ante with the Rust toolchain's bundled LLD
wrapper directory `lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld` on PATH,
`RUSTFLAGS=-Clink-arg=-fuse-ld=lld`, `CARGO_PROFILE_DEV_CODEGEN_UNITS=1` and
`CARGO_PROFILE_DEV_DEBUG=0`.

### Offline release closure

Open `artifacts/reference/index.html` in the bundle or `reference/index.html` in the installation for the
[searchable library and proof reference](../docs/tooling/authoring-tools.md#offline-library-reference).
From a source checkout, run `python tools/run.py holdfast-parser build-reference out/library`
and open `out/library/reference/index.html` for a diagnostic copy.
Its package lock binds the [workspace roots](../holdfast-workspace.toml),
catalog, [standard library](../stdlib/README.md) and importing examples.
The verifier rebuilds the index and rechecks the documented failure.
For [signature and contract queries](../docs/tooling/authoring-tools.md#search-by-signature-and-contract)
in scripts, use Node.js to run `search.mjs` in the same directory.
The page works offline without Node.js.

To use the [starter](starter.py), retain the producer's `installer_sha256`
and `manifest_sha256` from the full qualification report and follow the
[installation guide](../examples/lookup/README.md#install-the-starter).
The installer copies only listed artifacts to a new directory. It refuses
diagnostic builds. `verify` compares the installation with its saved manifest.
Keep the installer, manifest digests, host and native caches trusted as
described in the [threat model](../docs/assurance/threat-model.md#trusted-computing-base-tcb).
The manifest alone cannot authenticate its own producer.

With the installation as the working directory, run
`python -I tools/starter.py packet-example "56 02 6B 01 11 22"` for the
successful [packet walkthrough](../docs/tooling/packet-walkthrough.md).
Run `python -I tools/starter.py new lesson` to create a project from the
manifest's `starter_sources` and the generated settings lock. The producer
selects the caller's declared inputs and dependencies with the
[package resolver](toolchain/packages.py#resolve). The starter copies
the [suite template](../examples/lookup/holdfast.tests.template.toml)
to `lesson/holdfast.tests.toml`. Use `python -I tools/starter.py holdfast test lesson`
for the suite or `python -I tools/starter.py holdfast verify lesson` for the proof.
Both use the [standard runner](../docs/tooling/testing.md).
The starter also provides `lock-package`, `build-package` and a stdio
`lsp WORKSPACE LOCK` command for the
[locked lesson](../docs/tooling/lsp-prototype.md#diagnosing-a-failed-call-across-packages).
Run the editor in Linux or WSL so its file URIs match the native workspace.
The [automated rehearsal](toolchain/starter_replay.py) times the installed
commands and compares the native observations and proof reports after
offline recovery. The [participant trial](../PLAN.md#q25hn) measures
developer time separately.

Read `artifacts/reference/signatures.json` for the compiler-matched public
interfaces. The [upgrade review](../docs/language/first-release.md#offline-upgrade-reviews)
in `artifacts/reference/finite-maps/UPGRADE.md` explains how a changed public
definition affects compatibility even when the frozen caller still passes.
For your own package pair, add `--client-module MODULE --publish-upgrade DIR`
to `compare-package-evidence`. Keep `signatures.json`, `api-diff.json` and
`UPGRADE.md` together. Repeat with `--verify-upgrade DIR` to check the
retained files against fresh replay.

Run `holdfast-parser qualify-release-closure --output DIR` to compare two cold
builds, exercise the packet walkthrough, and publish the offline bundle. The
manifest includes the `Contracted` claim inventory and locks for the bundled
mathematical packages. Both the build and the offline verifier check that
every exported runtime function and method has an explicit effect bound.
Each report identifies its `source-verified` endpoint,
assumptions and declaration bindings. Run
`holdfast-parser qualify-release-closure --verify DIR` at the producer revision to
check the artifact and conformance inventories and cold-replay the package
claims from the bundled sources. Verification also reruns the four packet
walkthrough cases and the three edited-program refusals against the bundled
validator and C driver. It recomputes the locked trusted computing base and
first-slice Gallina digest from the bundled inputs and compares the proof
report, including which units it replays in Rocq.
Diagnostic bundles built with `--no-rocq` carry locks, empty claim records and
a diagnostic-only source endpoint. Verify them with `--no-rocq`. Regenerate
older diagnostic bundles that claimed a source proof verdict for skipped replay.
[Claim inventory contract](../docs/extensions/assurance-profiles.md#evidence-beside-the-declaration) ·
[Release acceptance](../PLAN.md#q25bc)

### Shared licensing checks

The [HoldFast adapter](toolchain/licensing.py) runs the pinned
[MarkGuard package](https://github.com/symbiogenesis/MarkGuard) with the tracked corpus and its cached
text. The [local policy](../licensing.toml) specifies the expected
license, holder, opening comment and reviewed text digests independently
of the [REUSE manifest](../REUSE.toml). The check rejects unsupported
manifest features, unclassified file kinds, obsolete exemptions and
conflicting declarations. The evidence JSON rule reserves a path that
can be empty. HoldFast also verifies the [Octicons notice](../docs/github.svg)
and the canonical example in the [licensing rules](../COPYRIGHT.md#file-markings)
in the repository gate.

```console
python tools/run.py licensing check
python tools/run.py licensing check --path tools/run.py
python tools/run.py licensing explain docs/github.svg
python tools/run.py licensing inventory --json
python tools/run.py licensing audit --json
```

The [loader](toolchain/markguard_pin.py) checks the [pinned Git revision
and module digests](markguard.json) before importing MarkGuard. It caches
the package outside the checkout under `~/.cache/markguard/<revision>`.
Set `MARKGUARD_CACHE` to choose another cache directory. On a cache miss,
Git fetches the pinned commit from GitHub by default. To use a local
checkout, set `MARKGUARD_REPO` to its path. Set `MARKGUARD_OFFLINE=1`
to require a populated cache or an explicit local checkout.
The first four commands then need only Git and the Python standard library.

The audit also runs [FSFE REUSE](https://reuse.software/dev/) 6.3.0 and
compares its effective metadata with the local expectations. Use a clean
checkout and put the separate audit environment's executable directory
on PATH. From a trusted MarkGuard checkout at the
[pinned revision](markguard.json), `uv sync --locked --group audit`
provisions that environment. It stays outside HoldFast's runtime and
[starter](#offline-release-closure).

Review the upstream [license and notices](../THIRD-PARTY.md#markguard)
before updating the pin. From a HoldFast worktree, generate the pin from
a trusted MarkGuard checkout and compare it with the same Git objects.
Commit only the updated pin.

```console
python <MarkGuard>/scripts/sync.py tools --revision <full-commit> --pin-only
python <MarkGuard>/scripts/sync.py tools --revision <full-commit> --pin-only --check
python tools/run.py test --only holdfast_checks
```

### Shared CHERI assembler

The [assembler adapter](toolchain/asm.py) binds [CheriAsm](https://github.com/symbiogenesis/CheriAsm) to
HoldFast's [encoding table](generated/dialect-table.json). The
[compiler harness](toolchain/compiler_diff.py) exports every symbol in its
development images. The [protected caller](toolchain/packet_entry_audit.py)
exports only symbols declared global and independently reads the ELF symbol
table to check the guard and raw entry bindings. The
[exact-image requirements](../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
still apply to each deployed executable.

HoldFast tracks the [source pin](cheriasm-pin.json). Before importing the
assembler, the [runner](run.py) uses the [bootstrap](toolchain/cheriasm_pin.py)
to read that commit from a sibling CheriAsm Git clone or fetch it from GitHub.
Set `CHERIASM_REPO` to select another local Git clone. Set `CHERIASM_OFFLINE=1`
to disable the GitHub fallback. The runner verifies file membership and SHA-256
digests in the ignored `tools/cheriasm/` directory on every use. A warm cache
needs no network or sibling clone.

The portable gate rejects tracked assembler sources. First-slice receipts,
the [offline starter](#offline-release-closure) and the test cache use
CheriAsm's `verified_paths()` to include the pin and all package files,
including `py.typed`, alongside HoldFast's encoding table.

For the [packet handoff](#freehold-packet-pilot-replay), check the receipt's
`inputs` against the manifest's `source_closure`. Both must contain the
digests of `tools/cheriasm-pin.json` and `tools/generated/dialect-table.json`.
Read the pin at the recorded HoldFast revision. Each `files[name]` must
equal `inputs["tools/cheriasm/" + name]`. These are the only external paths.
The [receipt check](toolchain/first_slice.py#verify_committed_inputs) verifies
the complete cached package against those pin bytes and rejects tracked
copies. Every other input must match the HoldFast Git inventory directly.
When comparing with a revision that tracked the assembler, the old paths
appear as deletions in `changed_sources`.

Review the selected commit and its
[license and notices](../THIRD-PARTY.md#cheriasm) under the
[incorporation rules](../AGENTS.md#before-incorporating-an-upstream).
Update the pin from a local CheriAsm clone in a fresh HoldFast worktree.
If the package has already been prepared, move the old ignored directory
aside before using a pin with different file digests.

```console
python <CheriAsm>/scripts/sync.py tools --revision <full-commit> --pin-only
python <CheriAsm>/scripts/sync.py tools --revision <full-commit> --pin-only --check
python tools/run.py test --only test_cheriasm
python tools/run.py test --only test_holdfast_assembly
python tools/run.py test --only test_holdfast_packet_entry_audit
```

### FreeHold packet pilot replay

**Check the existing pin first.** Run these commands from FreeHold with
`holdfast` set to the absolute HoldFast repository path. For a retained
pilot, set `review` to its original review directory.

```sh
python3 tools/run.py holdfast-pin check
python3 tools/run.py holdfast-pin status --holdfast "$holdfast" --json
python3 tools/run.py holdfast-pin readiness --portable-bundle "$review/handoff" --json
```

If `already_current` is true, use the readiness result for that revision.
If the revisions differ, inspect `impact` for changed packet, copy-service
and machine inputs. Readiness checks the selected pin. It cannot qualify
a newer checkout. Without the bundle, omit `--portable-bundle` and its
argument to check only the retained evidence. The [FreeHold scorecard](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/vos/holdfast_readiness.py)
lists the remaining dependencies separately from the local results.

#### Coordinating a HoldFast update with FreeHold

Use one frozen HoldFast commit for the review. Keep the handoff record
beside the evidence so writing it leaves the reviewed commit unchanged.

1. **Agree on the inputs.** Record the full HoldFast candidate ID, the
   FreeHold review commit, its selected HoldFast pin and the previous full
   packet replay. Check readiness at the existing pin first. Record any
   baseline failure separately. Confirm the target profile, compiler, Sail
   build and private Q35 inputs are available before starting a long build.
2. **Build once in HoldFast.** Use the [combined bundle](#freehold-supplemental-reports)
   in a dedicated guest directory. Share its absolute path, the compiler
   path, the SHA-256 of `bundle.json`, local validation results and any
   deferred checks. Keep `source/`, `build/` and `evidence/` together.
   A portable copy supports inspection. Replay also reads the original runs.
3. **Review in FreeHold.** Compare the source and license changes, package
   inputs, [interface exports](../docs/tooling/elaboration-prototype.md#checking-a-freehold-export),
   generated code and proof inventories independently. Record which checks
   passed and which inputs the readers refused. Matching traces alone cannot
   approve a changed provider or proof. Recheck the selected pin and target
   inputs if FreeHold has moved. Give any new HoldFast candidate its own run.
4. **Let one FreeHold integrator stage the replay.** Follow the
   [FreeHold procedure](https://github.com/symbiogenesis/FreeHold/blob/4714dcaa137787d5a457d05fac6c497ea07da776/tools/README.md#holdfast-development-clients)
   for the packet, copy service and Q35 together. Pass only the combined
   digest among the prepared options. After review and publication, use the
   returned `prepared_native_sha256` for the native checks. Record the
   selected revision, readiness verdict and remaining deployment claims.

Agree on who retains each guest directory before cleaning up. Check which
paths the active receipts and private replay still read. Keep those inputs
available through later rechecks, including after worktree retirement.

##### Scripted review

From clean HoldFast on Windows, run the [candidate profile](#validation-profiles)
with the [guest driver](toolchain/cli/freehold_ready.py). Use absolute guest
paths for the clean FreeHold checkout and a new persistent Linux directory
outside both repositories. Choose a lane name without spaces or a suffix.

```powershell
python tools/run.py validate --candidate --qualify "freehold-ready prepare --freehold /path/to/FreeHold --lane /root/build/holdfast-review-01"
```

The same `--qualify` argument works with [GitFanout](fanout.md#fan-out-usage).
After Windows validation for the same commit, run the guest command directly
to avoid repeating the host suite. Keep the Windows `candidate.json` and logs
with the guest record. The guest command alone supplies no Windows verdict.
Use `--ccomp FILE` and `--simulator-build DIR` for nonstandard locations.
The driver sets `HOLDFAST_CCOMP` so guest tests that discover the compiler
use the selected binary. An explicit `--ccomp` takes precedence. The
[Q39 switch](#packet-clight-representation) and local Git dependencies
must be available in the guest. If FreeHold flags a licensing or Menhir
change, review the diff before passing `--acknowledge-license-change`.

1. The driver binds both clean commits, the pin, the last full packet
   comparison, the compiler, target, simulator and profile. It runs FreeHold's
   pin check, status and readiness. An already-current pin stops here. An
   existing readiness failure stays separate and makes the command fail
   even if the new candidate produces a complete bundle.
2. FreeHold's `holdfast-pin replay --only q35` checks the private inputs,
   controls and focused tests before the long build. It prepares the
   standalone `source/` checkout and `build/` directory. The Q35 staging
   directory is for this check only. The integrator still reviews and
   stages the three scopes together.
3. The [guest inventory](freehold-tests.json) covers the original 499 cases
   in 72 modules and the added review controls. The runner includes
   newly matching modules and slow cases. It requires the toolchain, fresh
   results, each module's minimum and zero skips. To run just this check,
   use `python tools/run.py freehold-ready tests`.
4. The [combined producer](#freehold-supplemental-reports) runs once with
   both supplemental groups. The driver checks the combined index and
   [ten retained histories](#protected-packet-histories), then records
   their digests. It rechecks inputs and logs before reporting success.
5. After all checks pass, the driver compares the staged Q35 report and
   test logs with the originals in `q35/`. It removes the duplicate files
   and their staging manifest under the lane lock and records
   `q35-staging` in `coordination.json` under `removed`. Unexpected files,
   redirected paths or mismatched copies stop cleanup. The driver keeps
   the originals, `checks/` and all [replay inputs](#preparing-a-new-pilot).
   It leaves earlier reviews and FreeHold's retained evidence untouched.

Read `coordination.json` in the lane for the input identities, commands,
times, return codes and output hashes. See `checks/` for each command's
stdout and stderr. Only `prepared` with matching Windows validation is a
new candidate for independent review. A failed or interrupted run retains
its directory. Use a new one for another attempt. The driver never publishes
a pin, changes the three-case handoff or closes deployment claims.

#### Preparing a new pilot

Use the candidate HoldFast checkout in Linux or WSL with the [native toolchain](#native-tooling)
and the [contained FreeHold compiler](https://github.com/symbiogenesis/FreeHold/blob/main/docs/implementation/contracts/contained-compiler-reuse.md).
The [FreeHold target settings](https://github.com/symbiogenesis/FreeHold/blob/main/tools/holdfast-target.json)
supply the Q39 typed compiler option and the Sail build and profile names.
HoldFast checks the file's SHA-256 before using it. It looks for the settings
in the FreeHold checkout containing `VOS_MODEL` or next to the HoldFast checkout.
Set `HOLDFAST_TARGET` to the absolute path of the settings file for other layouts.
Compiler replay and verification of compiler receipts require the same settings.
Set `VOS_BUILD_DIR` to the matching Sail build directory and `VOS_MODEL` to
the FreeHold model source. Run the replay from the committed HoldFast
checkout. Use absolute guest paths.

For pin review, set `base` to the full HoldFast commit ID from the last
complete packet replay in [FreeHold's pin](https://github.com/symbiogenesis/FreeHold/blob/main/tools/holdfast-pin.json).
If the selected packet replay reused a previous run, follow `reused_from`
in its `comparison.json`. Use the [Q39 observer prerequisites](#packet-clight-representation).
Choose one of the following commands and a new output directory.

**Prepare the review and both supplemental replays.** For reuse in
[FreeHold's replay lane](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/README.md#holdfast-development-clients),
set `lane` to its absolute guest directory and `output` to a new directory.
Run from a clean standalone HoldFast clone at `$lane/source`. FreeHold
[uses this path](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/vos/holdfast_pin_replay.py#L957)
when [rechecking the source path in the original receipt](toolchain/first_slice.py#_verify_retained_proof).
A linked worktree adds a subdirectory to the expected build path. Set
`HOLDFAST_Q39_SWITCH` to the reviewed switch if it lives outside the lane's
build root. For an offline clone set `CHERIASM_REPO` to the absolute guest
path of the [assembler repository](#shared-cheri-assembler) and set
`CHERIASM_OFFLINE=1`. `--with-replays` requires `--base`. To include Clight
or native reports in the same run, use the [combined bundle procedure](#freehold-supplemental-reports)
instead of the following command.

```sh
export VOS_BUILD_ROOT="$lane/build"
python3 tools/run.py holdfast-parser prepare-freehold --with-replays \
    --base "$base" --output "$output" --ccomp "$ccomp"
review="$output/review"
sha256sum "$output/replays.json"
```

Check the following files against the index in `replays.json`. Record the
SHA-256 of that file as `index_sha`. FreeHold's [index reader](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/vos/holdfast_pilot.py#L48)
checks the exact bytes, both revisions, the absolute review path, all three
digests and the pending deployment claims.

| File in the output directory | SHA-256 field in the index |
| --- | --- |
| `review/review.json` | `review_sha256` |
| `packet-header.json` from [`check-packet-instance`](#packet-compiler-instance) | `prepared_header_sha256` |
| `protected-history.json` from [`packet-protected-entry --all-exits`](#protected-packet-histories) | `prepared_history_sha256` |

For the replay index alone, run the following from FreeHold's
integration worktree after independent review. Use the same lane, the
original HoldFast repository path and the full candidate commit ID.
Leave both individual digest options unset.

```sh
python3 tools/run.py holdfast-pin replay --holdfast "$holdfast" \
    --revision "$revision" --lane "$lane" \
    --prepared-pilot "$review" --prepared-replays-sha256 "$index_sha"
```

FreeHold's [receipt reader](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/vos/holdfast_pin_replay.py#L2034)
requires the original run directories under `$lane/build/holdfast-first-slice`,
including the proof input, assembly, ELFs and simulator logs. Keep these runs in place.
For a fresh FreeHold replay, use `--fresh` in place of both prepared options.

**Prepare just the review.** This form writes the review directly to
`$review`. Omit `--base` to skip source comparison for a local check.

```sh
python3 tools/run.py holdfast-parser prepare-freehold --ccomp "$ccomp" --output "$review" --base "$base"
```

For either form, this command rechecks the portable handoff.

```sh
python3 tools/run.py holdfast-parser freehold-handoff --verify "$review/handoff" --ccomp "$ccomp"
```

The [producer](toolchain/freehold_pilot.py) runs the compiler-backed first
slice and protected entry, runs the live checks with Rocq, verifies the
exported bundle and replays the [checksum decision](#packet-clight-decision)
against its packet receipt. It publishes the directory only after all checks
pass. Keep these files together under `$review`.

| Output | What to check |
| --- | --- |
| `review.json` | Producer commit, manifest and report digests, pending claims and, with `--base`, the new SHA-256 of each path whose bytes changed. A deletion has value `null`. Renames list both paths. Mode-only changes have the same bytes and are omitted. |
| `handoff/` | Portable schema 1 manifest, packet receipt and artifacts, three-case protected report, compiler logs, ELFs and Sail traces. The verification command above checks this directory. |
| `packet-decision.json` | Q39 observations, typed operations, seven proof units, per-theorem assumptions and controls. Check the revision, source closure and receipt against the handoff. |
| `packet-ir.json`, `copy-ir.json` | [Schema 2 exports](#stage-0-client-exports) for both clients, including the proof-erased modules. |
| `emitted_slots.v`, `copy-slots.json` | Exact Rocq projection, source and erased-module digests, functions and theorems for the [copy-service slot replay](../docs/extensions/unified-source-contract.md#stage-0-copy-service-slots). |

Before publication the producer checks both clients' source identities before
and after erasure, the slot proof inventory, the live producer verdicts and
the decision's compiler and proof identities. After the last proof, every
mode checks the compiler digest, Git revision and tracked file contents
again. It rereads the staged reports, projection and receipts to detect
changes during replay.
The schema 1 verifier checks the `handoff/` directory. FreeHold's
[pilot reader](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/vos/holdfast_pilot.py#L184)
checks the index and adjacent reports against the prior handoff.
The supplemental reports leave the schema 1 review index and the
three-case handoff unchanged. FreeHold independently checks changed producer inputs,
proof inventories and target observations before selecting a pin.
The [deployed claims](../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
remain open.

#### FreeHold supplemental reports

**Prepare one bundle.** From the same clean `$lane/source` and environment
described [above](#freehold-packet-pilot-replay), run the following once
with a new evidence directory. Omit either optional flag to skip that
group. Both flags require `--with-replays` and its full `--base` commit.

```sh
export VOS_BUILD_ROOT="$lane/build"
output="$lane/evidence"
python3 tools/run.py holdfast-parser prepare-freehold --with-replays \
    --with-clight --with-native --base "$base" --output "$output" --ccomp "$ccomp"
review="$output/review"
sha256sum "$output/bundle.json"
```

The producer publishes the directory only after every selected group
passes. Up to three independent replays run at once. The producer collects
their results in fixed order. Each Clight replay retains its private rebuild
and recursive kernel checks. The producer prints the same index it writes to `bundle.json`. Schema 1
(`holdfast-freehold-replay-bundle`) binds the base and candidate commits,
source closure, compiler, packet receipt and handoff manifest. The
[existing replay index](#freehold-packet-pilot-replay) still binds the
review, instance and history. Keep the original guest runs.
The sibling `protected-recheck.json` retains the ten-case verifier result
and the original report's path and digest. The guest coordination record
binds this extra file separately from FreeHold's fixed indexes.

**Check the package locks.** Compare `package_frontend.inputs_sha256`
with FreeHold's [independent input list](https://github.com/symbiogenesis/FreeHold/blob/main/tools/vos/holdfast_copy.py#L147).
Each key is relative to `tools/`. Resolve it when looking up the file in
the handoff's `source_closure`. Keep the literal key, including any `../`,
when hashing the map as sorted compact ASCII JSON. The result must equal
`package_frontend.frontend_sha256` and `producer.frontend_sha256` in
both copy-service locks and the [interface locks](../docs/tooling/elaboration-prototype.md#checking-a-freehold-export).
The [package builder](toolchain/packages.py#_producer) uses the same keys.
Review each added or removed input before changing the consumer's list.

**Replay the bundle in FreeHold.** After independent review, set `bundle_sha`
to the SHA-256 of `$lane/evidence/bundle.json`. From FreeHold's integration
worktree, use the combined digest as the only prepared option.

```sh
python3 tools/run.py holdfast-pin replay --holdfast "$holdfast" \
    --revision "$revision" --lane "$lane" --prepared-bundle-sha256 "$bundle_sha"
```

FreeHold's [bundle reader](https://github.com/symbiogenesis/FreeHold/blob/4714dcaa137787d5a457d05fac6c497ea07da776/tools/vos/holdfast_pilot.py#L49)
checks the package inputs and selected reports against the pilot. With
native reports, save the returned `prepared_native_sha256` as `native_sha`.
After publication, use the native command below with `evidence="$output"`
and `review="$output/review"`.

For separate replay, check the following fields against the files before
using the individual options. The optional sections appear only when selected.

| Index field | FreeHold option |
| --- | --- |
| `prepared_replays_sha256` over `replays.json` | `holdfast-pin replay --prepared-replays-sha256` |
| `sections.clight.inventory_sha256` | `holdfast-pin replay --prepared-clight-sha256` |
| `sections.native.inventory_sha256` | `holdfast-pin native-ir --prepared-native-sha256` with `--prepared-native "$output"` |

Each section lists the SHA-256 of each sibling file in `files_sha256`.
Its inventory digest covers the candidate commit and a newline followed
by the sorted filenames in the format used by `sha256sum` below. Clight
reports must match the decision's receipt, compiler, source and assembly.
Native frame proofs and optimizer reports must match both annotated and
erased exports. The payload proof uses the copy-service export. FreeHold
still reviews the producer revision and independently checks the evidence.

**Prepare groups separately.** For an existing replay without the optional
flags, use the following commands from the same clean `$lane/source`.
Use a fresh evidence directory and stop on any error.

```sh
set -e
revision=$(git rev-parse HEAD)
evidence="$lane/evidence"
mkdir "$evidence"
```

**Clight.** Use the pilot's exported packet receipt and compiler. Check
each report's revision, receipt and compiler digests against the decision.
The [Clight reader](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/vos/holdfast_pilot.py#L77)
looks in `$lane/evidence`. Add `--prepared-clight-sha256` with the resulting
digest to the [replay command](#freehold-packet-pilot-replay) alongside
`--prepared-replays-sha256`.

```sh
for kind in caller clight loop read representation; do
    python3 tools/run.py holdfast-parser "check-packet-$kind" \
        "$review/handoff/packet" --ccomp "$ccomp" > "$evidence/packet-$kind.json"
done
(
    cd "$evidence"
    sha256sum packet-caller.json packet-clight.json packet-loop.json \
        packet-read.json packet-representation.json > clight.sha256
    { echo "$revision"; cat clight.sha256; } | sha256sum
)
```

**Native clients.** Run the [two frame commands](#stage-0-client-exports)
with the same `evidence` directory. Check the frame digests against the
proof files and both exports. Keep the exact pilot bytes when copying
the exports. The [native reader](https://github.com/symbiogenesis/FreeHold/blob/6901213b75c42be3e61d5db8530f79ff9a4cc3e6/tools/vos/holdfast_native_replay.py#L88)
compares them with the active packet review.

```sh
cp "$review/copy-ir.json" "$review/packet-ir.json" "$evidence/"
python3 tools/run.py holdfast-parser check-native-ir > "$evidence/native-stage0-ir.json"
python3 tools/run.py holdfast-parser check-native-ir --payload > "$evidence/native-payload.json"
python3 tools/run.py holdfast-parser check-native-opt > "$evidence/native-opt.json"
(
    cd "$evidence"
    sha256sum copy-ir.json copy_service-frames.v first_slice-frames.v \
        native-opt.json native-packet.json native-payload.json native-service.json \
        native-stage0-ir.json packet-ir.json > native.sha256
    { echo "$revision"; cat native.sha256; } | sha256sum
)
```

After FreeHold selects this packet replay, set `native_sha` to the reviewed
digest and run the following from FreeHold. The consumer regenerates the
projections and checks bounded execution. Reuse supplies no new proof run.

```sh
python3 tools/run.py holdfast-pin native-ir --holdfast "$holdfast" \
    --prepared-pilot "$review" --prepared-native "$evidence" \
    --prepared-native-sha256 "$native_sha"
```

#### Individual packet checks

To run individual checks, use an existing directory for redirected reports.

```sh
python3 tools/run.py holdfast-parser first-slice --ccomp /path/to/ccomp
python3 tools/run.py holdfast-parser check-packet-source-core > /path/to/evidence/packet-source-core.json
```

Keep `packet-source-core.json` with the packet replay. The live handoff records
its results under `local_producers.Q25at.live_check.packet_source_core`, omitting
the Rocq timing measurements. The report's
`rocq.unit_sha256` identifies the replayed validator, classifier, layout and
execution proofs, authored core and generated binding. The binding checks the
following source bytes against the projected operations. The report lists
evidence under `core` and checked theorems under `rocq`.

| Authored source | Core evidence | Checked Rocq theorems |
| --- | --- | --- |
| Framing, header, length and checksum conditions | `guard_headers` | `predicate_syntax_theorems` |
| Destination scrub and four ordered header writes | `destination_write_statements` | `destination_write_syntax_theorems` |
| Four error returns and the success return with its copied count and read-only view | `return_statements` | `return_syntax_theorems` |
| Checksum and payload-copy helpers, including both calls | `helper_bodies`, `helper_call_statements` | `helper_syntax_theorems` |
| Complete validator body, including the guard inputs, braces and whitespace between its 21 fragments | `validator_body`, `guard_input_bindings` | `validator_body_syntax_theorems` |
| Error union, returned record and the validator and two helper signatures through their declared effects | `declaration_headers` | `declaration_syntax_theorems` |
| The validator and both helper contracts, from the end of each signature to the start of its body | `contract_blocks` | `contract_syntax_theorems` |
| Complete file, ordered declaration spans and comparison with the four outcome definitions | `packet_file` | `package_theorems`, `outcome_theorems` |
| Resolved operands, modes and typed erasure of the validator and its helpers | `packet_file`, `steps` | `package_theorems` |
| Auxiliary functions, loop annotations, scenario post-states and views, validator guarantees and byte restoration | `packet_file`, `contract_blocks`, `steps` | `package_theorems`, `reconstruction_theorems` |
| All three partial additions and their exact operands and emitted C spans | `guarded_usize_add_sites`, `lowered_c_hex` | `guard_site_theorems` |

The [file checker](rocq/packet_package_syntax.v) accounts for the module,
32 declarations and all intervening bytes. The [outcome reader](rocq/packet_outcome_syntax.v)
interprets the four definitions and checks the validator's last guarantee.
Changing the specification's payload limit to three leaves the validator
intact. Replay shows the two disagree on a valid four-byte payload.

The offline verifier reconstructs the source records and proof-unit identities.
`core.runtime_projection_sha256` identifies the executable syntax of four
functions. Adding six pure proof statements preserves their projections,
normalized C11, elaborated results and three mutable-argument post-states.
Four control edits each change a runtime expression in a different function.
All four fail the projection check.
The separate `module_erasure` record identifies the source without the 19
theorem declarations and its elaboration. It lists 24 equalities between
computational exports and the 35 contract witnesses audited in each version.
`contract_equalities` lists the Rocq proofs that each pair of witnesses
inhabits equal propositions. The [validator guarantees](rocq/packet_contract.v)
apply to the execution resolved from the remaining 13 declarations.
`binding_reconstructed_packet` joins the exact erased bytes and resolved
operations to the re-elaborated validator, header and scenarios. The same
kernel audit includes `PacketWithoutTheorems.v` and `PacketModuleErasure.v`.
`contract_statements_sha256` binds the matching statements after renumbering.
The verifier regenerates the proof units and checks the recorded replay mode.
Whole-file correspondence, general erasure and deployed behavior have separate
acceptance criteria. [Packet proof and receipt contract](../docs/language/first-release.md#qualification-and-receipt-binding)

In `rocq.reconstruction_theorems`, `binding_guarded_resources` applies the
[caller history proof](rocq/packet_guarded_resources.v#guarded_execution)
to the erased validator. `binding_stored_result` checks the
[result fields](rocq/packet_result_storage.v#stored_result) and caller
rights after publication. `binding_entry_scenarios` checks all nine
[caller scenarios](toolchain/packet_entry.py). These results require the
guard inputs and writes in the model. The installed caller and canonical
machine still have to supply them.

The live handoff also retains the abstract guard-to-layout bridge audit under
`local_producers.Q25ap.live_check.entry_bridge`, with its three proof source
digests and explicit entry premises. Its `store_history` record names the
additional premises and proofs for decoding the caller's descriptor writes.
The same live entry records the paths
and hashes of the compiler, simulator and model profile used by the audit in
`target_tools`. They must agree with `freehold_tools` and with the attached
packet receipt. If the receipt is supplied, its three target-tool paths
select the live audit inputs even when the ambient defaults differ.
Conflicting explicit tool identities refuse.
The installed caller still owes the descriptor-validity proof.

Use the retained `holdfast-first-slice/qualification.json` under the guest
build directory for this checkout. Keep its associated output directory and
tools available for verification.

```sh
python3 tools/run.py holdfast-parser freehold-handoff --live \
    --packet-receipt /path/to/holdfast-first-slice/qualification.json \
    --output /path/to/freehold-handoff.json
python3 tools/run.py holdfast-parser freehold-handoff --verify /path/to/freehold-handoff.json
```

The compiler-backed receipt supplies the CompCert, simulator and profile
identities. `--verify` repeats its [binding check](../docs/language/first-release.md#qualification-and-receipt-binding).
Both the manifest and the verification result include `packet_replay.source_proof_audit`
with the checked export count, solver-trust count, statement digest, and the
theorem lists and statement digests for the classifier and layout proofs.
`packet_replay.proof_replayed` describes the receipt binding check. The
`--live` producer entries record their own replay modes.
When another checkout at the same pinned revision uses different local paths,
export a portable packet or handoff bundle from the verified producer receipt or
manifest and run the binding check against that bundle directory (passing
`--ccomp /path/to/ccomp` when the consumer compiler path differs).

```sh
python3 tools/run.py holdfast-parser first-slice-bindings /path/to/holdfast-first-slice/qualification.json \
    --export-bundle /path/to/portable-packet
python3 tools/run.py holdfast-parser first-slice-bindings /path/to/portable-packet \
    --ccomp /path/to/ccomp
python3 tools/run.py holdfast-parser freehold-handoff --verify /path/to/freehold-handoff.json \
    --export-bundle /path/to/portable-handoff
python3 tools/run.py holdfast-parser freehold-handoff --verify /path/to/portable-handoff \
    --ccomp /path/to/ccomp
```

Portable bundle checks continue to report `proof_replayed: false`, verify the
producer revision, exact tool/image digests, and retained proofs/traces, and do
not replace explicit fresh or cold replay when required. Regenerate the receipt
and manifest when inputs or tool digests differ. The manifest reports the
packet's pending deployed claims and external blockers.

Run without `--packet-receipt` for the inventory of sources, producers and
blockers. `--live` records the Q25as packet core model checks and the Q25at
frontend qualification verdict. Both entries report whether Rocq replay ran.
With `--live --no-rocq`, run the local cases and record Rocq as skipped.
Handoff verification recomputes the core model's expected cases, outcomes and
refusals and checks the recorded Rocq unit names for the selected mode.
For accepted frontend qualification, verification requires the committed
example digests, contextual literal comparisons, guarded operators, proof
erasure verdict and refusal cases. It also checks the exact Rocq theorem list
for replay and an empty list when Rocq was skipped. The verifier regenerates
the authored packet projection, erasure and refusal controls, and the generated
Rocq binding digest from the pinned validator. It returns the matched audit as
`packet_source_core` and checks that its reported kernel verdict agrees with
the producer replay mode.
For Q25as, the replayed `packet_core_erasure` unit compares the two
returned-view commands across all initial synchronous-core states.
The [packet caller](rocq/packet_caller.v) connects the five modeled exits to
destination reuse. On success a live view blocks the write until close.
The source-core binding applies this law to the extracted validator.
It also applies the [arena restoration theorem](rocq/packet_resources.v)
under explicit byte-store and initialization premises. With represented
spans and a bounded arena the [span proof](rocq/packet_resources.v#span_resources)
connects the elaborated result, destination and returned loan to the backing
bytes. The `reconstruction_theorems` inventory includes those laws and their controls.
For Q25bb it reconstructs the committed copy-service source and ring-law
digests, elaborated Gallina and generated live-ID binding, both theorem
inventories, empty assumption inventories and recorded replay mode. The
verification result returns this bounded audit as `copy_service_source_laws`.
It does not establish the installed copy-service image or its admission. When the live audit and first-slice receipt are both
present, handoff creation and verification match the audit's source, syntax,
Gallina and lowered C digests to the receipt's checked lowering provenance.
This check also applies to portable bundles. Run `--live` for kernel replay,
or verify a retained handoff using the verifier at its producer revision.
The deployed-claims ledger requires the declared Q25ba and Q25bb keys with
Boolean `false` values and their pinned descriptions. Unexpected client and
claim keys fail verification even if the manifest digest matches.
Q25ba reports the packet inventory. Verification checks its carrier-law count
and missing deployed claims against the checkout. The separate
`first-slice --ccomp` run supplies the compiler-backed receipt.

To include the protected-entry evidence in the live handoff, run
`packet-protected-entry`. It writes `report.json` and its component, ELFs and
Sail logs under the `directory` it reports.

```sh
python3 tools/run.py holdfast-parser packet-protected-entry --ccomp /path/to/ccomp
```

Set `protected_report` to the original `report.json` path. Creation and
verification check the report against the committed validator, target tools
and retained replay files. The packet receipt binding regenerates the protected
entry C component from the same checked elaboration. The report and retained
component must both match its digest. For the independent FreeHold replay,
use the verified `protected_entry.report_sha256` for `report_sha256` and
`git_revision` for `holdfast_revision`.
[FreeHold Python environment](https://github.com/symbiogenesis/FreeHold/blob/main/tools/README.md#python-environment) ·
[FreeHold reader](https://github.com/symbiogenesis/FreeHold/blob/main/tools/vos/holdfast_q25ba.py)

Keep the protected component's preprocessing and assembly logs when moving
the report. The bundle exporter copies both. Verification checks the ordered
compiler invocations, their input and output paths, exit status and retained
output streams. Export a fresh bundle for this revision.

The producer's `execution_scope` names the linked guard, the branch to the
validator or refusal, and the return for each exact ELF digest. It also lists
the instruction bound and machine, caller, and linkage premises. Handoff
creation and verification reassemble the images from retained assembly and
check the retained Sail logs against those images. The `--verify` result
prints the recovered scope as `protected_entry_scope` with
`retained-trace-replay` validation. Fresh compiler and Sail execution use
`packet-protected-entry`. For the short and overlapping spans, the
[observer](toolchain/packet_protected.py) requires fresh stores for
all 52 result bytes, reads of initialized descriptor fields and no
descriptor writes or arena access. A truncated descriptor must fail
in the guard before the validator runs.

```sh
python3 tools/run.py holdfast-parser freehold-handoff --live \
    --packet-receipt /path/to/holdfast-first-slice/qualification.json \
    --protected-entry-report "$protected_report" \
    --output /path/to/freehold-handoff.json
python3 tools/run.py holdfast-parser freehold-handoff --verify /path/to/freehold-handoff.json
/path/to/venv-linux/bin/python /path/to/FreeHold/tools/vos/holdfast_q25ba.py \
    --protected-entry "$protected_report" --report-sha256 "$report_sha256" \
    --producer-revision "$holdfast_revision"
```

### Protected packet histories

Run the compiled guard and validator on the nine [packet inputs](toolchain/packet_entry.py)
and one truncated descriptor. Keep the reported directory intact. Set
`histories` to the path of its `report.json` and use the same clean checkout,
compiler, simulator and model configuration for verification.

```sh
python3 tools/run.py holdfast-parser packet-protected-entry --ccomp /path/to/ccomp --all-exits
python3 tools/run.py holdfast-parser packet-protected-entry --ccomp /path/to/ccomp --verify-histories "$histories"
```

The [linker](toolchain/packet_protected.py#_history_image) makes the checked
entry global and the raw entry local. It checks their addresses and every
executable word against the compiler scalar profile, including untaken
branches. The [observer](toolchain/packet_protected.py#observe) checks the
memory-free guard, register effects, stack accesses, input and result bytes
and the return sentry. The [proof](rocq/packet_history.v#observed_sound)
uses the observed guard fields, caller writes and ordered reads and writes
to the four argument objects. It compares even overwritten bytes, including
the success path's temporary write bit and its subsequent clear.

The [instruction replay](toolchain/packet_machine.py#cross_check) fetches
each executed word from the linked text and independently predicts the next
PC, register values, capability bits and memory effects through the final
host store. Each case reports counts by mnemonic in `replayed_instructions`.
The replay assumes the harness's initial data and code roots and covers its
exactly representable bounds, permission masks and sentries. Unexpected
instructions, unsupported bounds and tagged transfers through scalar-only
permissions refuse replay.

Each case's `retirements_by_word` lists visit counts starting at
`0x80000000`, with one entry per four-byte word in the executable segment.
Zero means the word did not retire in that run. The [coverage proof](rocq/packet_observation.v#certify)
checks each count against the normalized transcript. At every retirement
boundary it recovers registers, spill tags and memory from the initial
state and all preceding effects. The [decoder](rocq/packet_capability_bits.v#exact_encoding)
recovers supported capabilities from a tag and eight bytes. A cleared tag
makes the same bytes scalar. The proof assumes the
[development encoding](rocq/packet_caller_words.v#encoded).

For a separate check of every conditional refusal, run
`python3 tools/run.py holdfast-parser audit-packet-entry --ccomp /path/to/ccomp --all-branches`.
This requires the typed compiler and Sail. The [27 callers](toolchain/packet_guard_matrix.py#probes)
exercise each argument's tag, sealing, cursor, alignment, length and
permissions, plus the ordering of each adjacent pair. The
[proof](rocq/packet_guard_matrix.v#complete) checks one linked refusal per
conditional branch in program order. It compares every retirement with
Sail, checks that the guard and reply make no memory accesses and requires
status 1 at the caller with no visit to the raw entry. The
`guard_branches.directory` contains each ELF, log and `GuardBranches.v`.
With `--no-rocq` the command generates the proof input and skips kernel replay.

On a well-formed simulator log, a failed [instruction comparison](toolchain/packet_machine.py#cross_check)
in either fresh run saves `<case>.disagreement.json` beside the log.
Inspect the zero-based retirement index, expected and observed rows,
effects and pre-instruction registers, initialized bytes, tagged spills
and return stack. Missing registers and bytes are unknown. An unsupported
step has no predicted effects. The report describes a development-model
disagreement. It cannot establish a deployed machine fault.

The [publication proof](rocq/packet_publication.v#isolation) allows context
reads and writes between any two validator accesses. The context must stay
outside the four argument objects for the whole call. Under this premise
the same context reads are possible in isolation, and the caller receives
the checked result and loan rights. The [alias control](rocq/packet_publication.v#exposed)
reads the temporary write permission just before the final clear.

Rocq compiles a [separate statement](rocq/packet_history_claim.v#expected)
before the publisher. It spells out the nine result values, read-only
payload bounds and caller loan obligations. The [symbolic check](rocq/packet_history_review.v#reviewed_history)
requires the general proof at that type. A [second projection](toolchain/packet_history.py#_review)
constructs the expected types directly from the ten histories, including
the truncated guard for every value of the unread permission.

Verification recompiles the checked component, reassembles each ELF, checks
the retained Sail records and rebuilds `ObservedPacket.v`, `ReviewedPacket.v`,
[`CallerPacket.v`](#linked-packet-caller), [`LinkedPacket.v`](#linked-packet-control-flow)
and both [execution proofs](#linked-packet-execution), `ExecutedPacket.v`
and `StoredPacket.v`.
It repeats the kernel and assumption checks. It never executes a command
from the report or reruns Sail. Use `--all-exits` for fresh simulations.
With at least two workers, the assumption audit reads an isolated copy
while the kernel checks every root. The audit verdict comes first. One
worker and [clean-room replay](../docs/assurance/threat-model.md#clean-room-replay-commands)
keep serial order.
These histories have their own report scope. Use the default three-case
report with `freehold-handoff`. The [deployed claims](../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
still require the installed caller, machine interpretation and admitted image.

#### Linked packet execution

The [Rocq evaluator](rocq/packet_steps.v#execute) fetches the linked words
from startup through the final host store. It computes register changes,
capability tags, saved links, memory traffic and control flow. The
[comparison](toolchain/packet_execution.py#render) checks each retired PC,
instruction and ordered effect against the normalized Sail transcript.
The transcript supplies no operands. The [return proof](rocq/packet_execution.v#to_memory)
checks the erased validator's postcondition in the stack memory at return
on nine images. The [truncated descriptor](rocq/packet_execution.v#no_metadata)
returns status 1 without a guard or validator memory access.

The [stored-state evaluator](rocq/packet_storage.v#step) keeps a word and
tag for each initialized register and a bit per eight bytes of memory.
It decodes spills from those bytes. Even a [scalar write](tests/test_holdfast_packet_execution.py#_storage)
of an unchanged byte clears the containing tag. At [each instruction budget](rocq/packet_storage_replay.v#agreement)
both representations agree on retired effects and distinguish a halt,
exhaustion, failed fetch and refusal. [Linked replay](rocq/packet_storage_replay.v#certify)
fixes register zero and the initial data root. It preserves the recorded
trace for arbitrary prior scratch words, bytes and tags and checks every
defined private byte on return.

In `StoredPacket.v`, [entry replay](rocq/packet_storage_call.v#before_metadata)
uses only the startup and guard instructions. On all nine calls the four
tagged argument words match the checked arena, result and descriptor
capabilities. Both descriptors decode and the backing bytes are initialized
in that same stored state. These facts hold for arbitrary prior words,
including malformed encodings. On the [truncated call](rocq/packet_storage_call.v#refusal)
the guard returns the untagged value 1 without accessing either descriptor.
The [missing permission control](tests/test_holdfast_packet_execution.py#_startup)
keeps all four words unchanged but fails descriptor initialization.

The [stored return proof](rocq/packet_storage_owner.v#through) continues
from those argument words through the linked validator. It checks the
source postcondition on the bytes at the return PC. Two separate ABI
routines then use the retained argument words and those returned bytes
and tags. The [reader](rocq/packet_storage_reader.v#issue) sets the success
flag and supplies a tagged read-only word for a nonempty payload. The
[two-instruction probe](rocq/packet_storage_reader.v#payload) reads each
payload byte and fails one past the end. With no grant, the reader leaves
the grant register empty.

Every [consumer prefix](rocq/packet_storage_reader.v#confinement) preserves
all bytes and tag bits, including on refusal or exhaustion. Any load is
untagged and within the grant. On success, including an empty payload,
the [owner](rocq/packet_storage_owner.v#ownership) cannot obtain a writable
word until the caller clears the consumer bank. After that wipe or on
validator failure, a byte write at each valid destination index produces
the source update and clears just its granule's tag. The
[controls](tests/test_holdfast_packet_execution.py#_stored_owner) widen the
grant, omit the final register clear and remove the owner branch separately.
The caller protects the saved arguments and controls the handoff.

Several packed readers can hold grants at once. The
[dispatcher](rocq/packet_storage_dispatch.v#histories) serializes
requests against private register banks. The [reply proof](rocq/packet_storage_dispatch.v#privacy)
allows arbitrary memory tags and arbitrary bytes outside the grant.
The [switcher](rocq/packet_storage_switch.v#on_return) saves 32 register
words with tag and initialization state, the PC, return links and halt
state. It restores each bank against current memory between batches.

A [wipe](rocq/packet_storage_cleanup.v#continuation) can pause between
instructions. The caller must retain the bank until all 31 clears have
retired. Readers may [close in any order](rocq/packet_storage_sharing.v#completion).
Only the last close restores [owner access](rocq/packet_storage_sharing.v#recover).
The model assumes protected context slots. Installed interrupt handling
and correspondence with the canonical machine still require evidence.

For each linked image, the [guard proof](rocq/packet_guard_execution.v#guard)
also starts directly at the guard with arbitrary valid data capabilities,
untagged scalars, sentries or sealed links in the four argument registers
and arbitrary scratch values, memory and tags.
It assumes register zero and the caller's return link and continuation.
Rocq checks every guard fetch, branch destination and scratch read against
the [argument checks](rocq/packet_guard_words.v#guard_decision). Within
[68 instructions](rocq/packet_guard_execution.v#budget) it reaches the
raw validator with the original arguments or returns status 1 to the
caller. Neither path accesses memory.

The [control-flow observation](rocq/packet_guard_execution.v#disclosure)
is the list of retired program counters up to the first exit from the
guard. On the same checked layout two such lists agree exactly when
both calls pass or both first fail at the same predicate. The
[last overlap check](rocq/packet_guard_execution.v#equal_lengths) can
fail after 66 instructions. The two reply instructions bring its total
to 68, the same as success. The paths still differ. Register contents
and hardware timing are separate observations.

The [short-circuit proof](rocq/packet_guard_execution.v#program_legal)
shows that the guard never needs the hidden fields of a scalar or a
sealed argument. On success [all four arguments](rocq/packet_guard_execution.v#raw_inputs)
are data capabilities. Uninitialized arguments and unsealed code arguments
fall outside this partial model.
The guard checks capabilities alone. The caller must still initialize
the descriptors and supply their contents.

The [sentry proof](rocq/packet_sentry.v#enter) starts four instructions
earlier. The linked code constructs the sentry in register 14 and supplies
the return link in register 1, regardless of their previous contents.
For every [prefix through the first outgoing PC](rocq/packet_sentry.v#progress)
the memory and tags are unchanged. Each prefix can finish at the same
exit within 74 instructions in total. The return stack and PC agree with
the [control-flow projection](rocq/packet_image_flow.v#dispatch).
Given both successful descriptor decodes from the caller's memory, the
[entry theorem](rocq/packet_sentry.v#before_metadata) establishes field
readability, backing bounds and result writability at the raw validator.
The [controls](tests/test_holdfast_packet_execution.py#_guard) distinguish
a truncated capability from a valid capability over missing metadata.
Only the former causes a guard refusal. The caller must enter at the
first sentry word.

Under the [switcher assumptions](#linked-packet-caller), the
[resumption proof](rocq/packet_sentry_switch.v#all_cuts) allows any
finite number of permitted callbacks at any instruction boundary from
sentry creation through the guard's exit. The same decision, return
stack, sentry and link survive each resumption. The 74 instructions
exclude callback and switcher work. [Descriptor decoding](rocq/packet_sentry_switch.v#restored_metadata)
survives when both 40-byte descriptors lie within the active stack,
above the save window. Moving a descriptor eight bytes into that
window [breaks its decoding](tests/test_holdfast_packet_registers.py#_blocks)
when the switcher clears the saved registers.

The [abort control](rocq/packet_residue.v#abort_control) keeps every normal
execution and adds an immediate exit before the first instruction. Rocq
proves that the same successful replay survives but progress fails. The
[linked regression](tests/test_holdfast_packet_execution.py#_kernel) applies
both checks to one image with identical inputs.
For these ten images, [every prefix](rocq/packet_residue.v#progress) of a
modeled run can finish along the same trace. There is no unbounded run.
With zero and the data root fixed, [arbitrary prior contents](rocq/packet_residue.v#arbitrary_state)
of the other registers, memory and spill tags preserve the trace and
every defined byte of the four objects at return. Extra dormant tags
can change the authority census. This partial model assumes privileged
code authority and exactly representable bounds. It excludes traps and
machine interrupts. Agreement on these transcripts does not establish
general correspondence to the canonical Sail semantics.

A [separate reader](toolchain/packet_execution.py#reader) runs on the
returned memory with the entry arena and result capabilities. It checks
the scalar success fields and passes only `c14` to a [consumer](rocq/packet_view.v#consume).
On nonempty success this capability covers exactly the copied payload.
The consumer can read each payload byte. A one-past load fails and
[every store through the view fails](rocq/packet_view.v#no_store).
On failure and empty success the reader supplies no capability.
For any program starting with only the view, zero and a scalar index,
[each modeled prefix](rocq/packet_consumer.v#handoff) preserves memory
and tags. It can load only untagged data within the payload extent,
even after copying or narrowing the grant. With no view it cannot load
any data.
The [privacy proof](rocq/packet_privacy.v#indistinguishable) allows
arbitrary changes to every memory tag and to bytes outside that extent.
For fixed consumer text and initial registers the same prefixes execute
in both directions. The next instruction agrees even on refusal.

The reader retains the success bit in a private register. The
[owner routine](toolchain/packet_execution.py#owner) checks that bit
before recovering any destination grant. On success, even with an empty
view, the owner must wait. On error it can write immediately. The
[return gate](rocq/packet_revocation.v#revoke) clears all 31 writable
registers after any consumer prefix. A restarted consumer can no
longer load or store. For all nine returns the
[write proof](rocq/packet_owner.v#release) reloads the original destination
cursor and length, checks the narrowed grant at each index and shows
that storing any byte produces the source write and clears exactly the
containing granule's tag.

The [shared-reader proof](rocq/packet_readers.v#last_close) uses one
isolated register bank per reader. Readers may run in any order and
close in [any permutation](rocq/packet_readers.v#finish). The dispatcher
keeps the owner blocked until all banks have been cleared. Repeating a
close fails.

The [executable dispatcher](rocq/packet_dispatch.v#step) selects a bank
from its private table. A reader can share, execute one instruction or
close. A refused request leaves the table unchanged. The
[correspondence proof](rocq/packet_dispatch.v#refinement) checks the
selected instruction, loan command or register wipe and preserves all
other banks. The table bounds both live readers and the total number
of identifiers issued per invocation. A [retired identifier](rocq/packet_dispatch.v#retired_forever)
cannot restore a bank after reuse. Even when the identifier supply
runs out, [any close order](rocq/packet_dispatch.v#completion) can
finish. The [owner](rocq/packet_dispatch.v#handoff) receives the last
wiped bank. With the same grants and payload, changing every other byte
and every tag preserves the [full sequence of replies](rocq/packet_dispatch.v#privacy),
including refusals and instruction effects.

The [caller](rocq/packet_session.v#invocation) reserves a fresh number
for each completed call. It refuses to replace a live table or wrap
the counter. After the last close, [every previously issued handle](rocq/packet_session.v#all_retired)
fails on all later requests. The [replay](toolchain/packet_execution.py#_session)
uses 41 actions across the ten images. It checks the truncated entry,
opens a sibling reader on each success, closes the original reader,
tries a second call while the sibling is live and then attempts to read
the first payload byte. An empty view still blocks the call and denies
the read. An error grants no reader.

In the 41-action replay each image starts with its own memory. Only the
caller's allocation state and handles cross calls. The
[handoff proof](rocq/packet_handoff.v#through_close) also runs the reader
and owner on the memory left by the interrupted validator. After the
last reader closes, the [restart proof](rocq/packet_restart.v#after_drain)
uses the bytes and tags left by the owner's write for a new call.
The dispatcher, reader and owner exercise the ABI separately from
the linked caller. Installation must ensure
protected entry, authenticated handles, private saved roots and table
storage, and a persistent counter for as long as handles can survive.

#### Linked packet caller

For all ten images, Rocq [executes the startup and caller words](rocq/packet_caller_words.v#drive)
from a tagged data root in `c1` and privileged code authority. It computes the
stack bounds, return link, every scalar store in the four objects and the
argument capabilities at the sentry. For each ordinary call, the
[entry proof](rocq/packet_caller_projection.v#before_first_read) checks that
all descriptor fields are readable, both spans are initialized and the
result fields are writable before any metadata read. The
[return proof](rocq/packet_caller_projection.v#join_history) uses the same
arguments and stores for the reviewed result, publication, and
[callback guarantees](rocq/packet_context_review.v#expected_call). It also binds the
[exact accesses and byte preservation at every prefix](rocq/packet_footprint.v#sound)
to the caller's initial memory.
On the truncated call the packet bound excludes its permission field.
The guard returns directly to the caller for any starting scratch values.

The [startup proof](rocq/packet_startup.v#before_metadata) stops at the
first validator PC. It derives the descriptor fields and span bytes from
the linked caller stores, even after permitted callbacks. The
[truncated path](rocq/packet_startup.v#refusal) returns status 1 without
entering the validator. The [combined replay](rocq/packet_roundtrip.v#through_validator)
continues the nine ordinary entries through the validator and relates
the result fields, packet bytes, destination and returned rights to the
source. These claims use the development images and the switcher and
authority assumptions below.

Each case's [`guard_data_authority`](toolchain/packet_machine.py#data_authority)
lists every live tagged data register and tagged data spill on arrival
at the guard. Rocq checks the [six register encodings](rocq/packet_caller_projection.v#retained_alias)
against the replay, including the packet permission on the truncated call.
The stack in `c2` and root in `c4` each span all four objects. Registers
`c10` through `c13` each overlap their own object. The only spill holds
a return link. Retaining any one of those six data capabilities in an
external context would violate the [separation premise](rocq/packet_publication.v#separated),
even if the capability were [saved or dormant](rocq/packet_context.v#clean_root).

The [switcher model](rocq/packet_caller_switch.v#suspend) reserves the
lowest 256 bytes of the 16 KiB stack for eight-byte register saves.
Given the external register banks and tagged cells, the
[authority check](rocq/packet_context_roots.v#decision) follows reachable
grants and rejects access to any of the stack. The
[scratch check](rocq/packet_scratch.v#coverage) reconstructs all helper
loads and stores, including spills, starting with just the four objects.
The remaining accesses lie in the top 560 bytes.

For a callback program the [admission check](rocq/packet_callback.v#census)
starts with 32 external registers, supplied dormant banks and initialized
tagged memory. Across every permitted prefix, [paired executions](rocq/packet_callback_privacy.v#indistinguishable)
agree on external observations and refusal even if the private stack
differs. The [order proof](rocq/packet_callback_order.v#linked)
compares interleaved callback sequences with the same callbacks after
return in the original order. The two schedules agree on the separate
traces, final bytes and tags, and return guarantee. The
[refusal case](rocq/packet_callback_order.v#refusal) keeps the original
continuation and status 1.

The [schedule checker](rocq/packet_schedule.v#decision) takes the public
starting memory, the linked instruction count and a list of callbacks.
Each callback specifies a relative instruction count, registers, dormant
banks, code and an expected retirement trace. Zero permits two callbacks
at one PC. The checker executes the callbacks in order on the public
memory. It rejects a cut beyond the phase, a failed authority check or
a mismatch in any callback instruction or effect.

For each phase, acceptance is equivalent to the existence of a
[switched execution](rocq/packet_schedule.v#visit) of that length.
Every such execution reproduces the original linked instructions and
effects. Its external bytes and tags match the checker's result.
The [two-phase check](rocq/packet_schedule.v#link) carries the first
phase's external writes into the second and checks the two instruction
budgets separately. The [handoff proof](rocq/packet_schedule.v#handoff) starts the
validator from the actual state after the interrupted caller and guard.
It checks initialization there and passes the interrupted return to the
reader and owner. The [truncated call](rocq/packet_schedule.v#refusal)
stops after the guard. Each switch adds [123 instructions](rocq/packet_schedule.v#charge)
plus the callback itself. This count excludes the atomic trap operations
and measures no cycles. A [control](tests/test_holdfast_packet_execution.py#_schedule)
checks a total of 373 retirements for one linked instruction and three callbacks,
including a read that depends on a previous callback's store.

After the public schedule check, the [instruction replay](rocq/packet_progress.v#issue)
uses just the callback code, register inputs and instruction counts.
It retains a continuation after each instruction, even midway through
saving, reloading or clearing registers. For the [nine returns](rocq/packet_progress.v#validator)
and [guard refusal](rocq/packet_progress.v#refusal), every prefix has
the predicted effects and can finish within the original instruction count.
The two-phase replay retains the machine state at the metadata boundary.

The [transport theorem](rocq/packet_transport.v#transfer) allows additional
target steps. It requires a state relation, progress at each related state,
agreement on returns and a matching projection for every possible step.
An unobserved step must consume at least one unit of the supplied reserve.
No step can replenish it. Under these premises every prefix can finish
within the instruction count plus the initial reserve. These units count
steps. Binding the relation and reserve to the installed switcher remains
part of [compiler refinement](../PLAN.md#q25ao).

For each of the nine validator histories, [interleaving](rocq/packet_interruption.v#interrupt)
with a permitted callback preserves context byte observations, the
caller result and loan rights. The six saved guard capabilities are
recoverable at every byte cut. Initial memory need only agree on the four
objects.

At an [instruction boundary](rocq/packet_interruption.v#every_cut)
the [switcher](rocq/packet_registers.v#round_trip) executes 61 save
and clear instructions and 30 reloads. After reloading, it
[clears all 32 slots](rocq/packet_scrub.v#scrub) with scalar stores,
including both unused granules. A tagged reload from any saved slot
[then fails](rocq/packet_scrub.v#stale). Every byte remains zero and
every tag remains clear through the resumed validator's return.
The proof admits any finite number of permitted callbacks and preserves
the remaining instruction effects, registers and active stack.
It assumes representable initial
registers and an atomic trap that banks the PC, control state and
`c31`, supplies the save window and selects the scalar or tagged
transfer for each register.
[Deployed entry](../docs/language/first-release.md#foreign-entry) requires
the actual root inventory, switcher instructions and machine semantics.

#### Linked packet control flow

For each of the ten images, the [reader](toolchain/packet_flow.py#project)
takes every word from executable memory and locates the caller, guard and
eleven component procedures from the symbol table. Only `_start`, `main`
and the guard can be global. The [guard proof](rocq/packet_guard_words.v#guard_decision)
compares the register operations with the four-argument entry predicate for
all projections within the 36-bit address bound and all initial scratch
registers. [Successful entry](rocq/packet_guard_words.v#metadata_before_entry)
also requires both descriptors to decode from the caller's stores.

Rocq reconstructs the sentry setup and 70 guard words and compares the
whole text with the linked words. The [control-flow proof](rocq/packet_image_flow.v#no_bypass)
starts at the harness entry and considers both directions of every
conditional outside the guard. Every reachable component frame belongs
to a call whose guard succeeded.

The [instruction proof](rocq/packet_control.v#instruction) derives the
successor from the decoded step, including an indirect return through a
saved link. A [text check](rocq/packet_control.v#check) compares every
address and word outside the sentry and guard with the projection.
Within those two regions the proof keeps the remaining memory-free
instructions to the checked exit. A [caller replay](rocq/packet_control.v#arguments)
checks the four arguments at every sentry invocation through halt.
It covers arbitrary prior stack contents, tags and scratch registers.

At every [linked instruction boundary](rocq/packet_control.v#certify)
outside the sentry and guard, the actual PC and entire return stack
match reachable frames. Entry to the component requires the guard to
have accepted that image's arguments. The [resumption proof](rocq/packet_resumed_control.v#carry)
also covers any prefix through return with completed callback switches
and valid initial registers. It derives the linked effects and continuation
stack from the interrupted run. The bound below charges linked frames
separately from the fixed switcher window.

The [physical stack check](rocq/packet_physical_stack.v#prefixes) follows
the stack cursor and live reservations through allocation and release.
At a callback boundary [recovery](rocq/packet_physical_stack.v#recover)
requires the saved link's tag, bytes and capability for each suspended
caller. The [verdict proof](rocq/packet_verdict.v#publication) checks
switch traffic and the final scalar store to the host after release,
including the refusal image. This store reports completion of the harness.
The validator's result is separate.

The [frame proof](rocq/packet_frame_bound.v#frame_bound) checks frame
setup, teardown, branch targets, call destinations and budgets. Simultaneous
reservations reach at most 560 bytes. The longest chain charges 320 bytes
for the caller, 16 for the wrapper, 80 for the validator, 128 for the
copy procedure and 16 for a leaf. Compare `observed_peak_frame_bytes` in
each case with `rocq.linked_control_flow.frame_bound_bytes`. The development
harness still reserves 16,384 bytes.

The [stack execution](rocq/packet_frame_integrity.v#execution) tracks the
stack cursor, link register and tagged saves. The [simulation](rocq/packet_frame_integrity.v#simulation)
derives the continuation discipline used by the control-flow proof. A
return jumps to the reloaded register. The [return theorem](rocq/packet_frame_integrity.v#restored)
identifies its value with the innermost caller's continuation and proves
that the stack pointer is back at that caller's frame. The
[reload proof](rocq/packet_frame_integrity.v#reload_available) shows that
both reloads can find their saved values. These proofs abstract harness
setup, traps and capability encoding and assume tag-preserving transfers.

Every [direct stack access](rocq/packet_frame_integrity.v#direct_range)
in a procedure body fits its data area and excludes the saved slots.
Indirect accesses must stay in the data area of a live frame. This allows a
callee to fill scratch spans in its caller. The [trace reader](toolchain/packet_flow.py#with_grants)
keeps each indirect transfer's instruction, suspended return addresses,
cursor depth, access depth and width after the [instruction replay](toolchain/packet_machine.py#cross_check).
The [kernel check](rocq/packet_frame_integrity.v#indirect_grants) verifies
the linked instruction and the data range for each recorded transfer.
Compare the counts in `rocq.linked_control_flow.indirect_accesses`.

The [path proof](rocq/packet_frame_paths.v#all_paths) checks a finite
table of register and spill facts for closure under every projected
successor, including both branch directions and repeated loop iterations.
It derives operand bounds for every nontrapping indirect transfer and
checks saved tags before reload. The [entry proof](rocq/packet_frame_entry.v#from_caller)
binds initial bounds to the linked caller. The [record check](rocq/packet_frame_paths.v#linked_transfers)
also matches indirect accesses with inferred bounds and suspended return
PCs, distinguishing calls at the same depth. The [admitted image](../PLAN.md#q25aq)
still requires machine correspondence, installed stack and executable
authority, and trap behavior.

### Packet Clight additions

Keep the [compiler-backed receipt](#freehold-packet-pilot-replay) and its
artifacts together. The separate replay verifies the receipt and compiles
the regenerated C with the reviewed compiler. It checks the C, preprocessed
input, [typed dump](toolchain/packet_clight_dump.py) and assembly against the
retained evidence. Each `sites[].clight` entry in the replay result records
the temporary, its producer, expression byte span and consumer for the
checksum read or one of the two ordered length comparisons. Its
`expression_spans` locate the surrounding checks in the same dump. The
checksum site also records the read call's pointer arguments and the
byte displacement in `holdfast_span_read`.

The [site checker](toolchain/packet_clight_sites.py) compiles the same
preprocessed bytes again with the Q39 typed record enabled. The two Clight
dumps must match byte for byte. Each recorded operation must have exactly one
symbolic site with the same signature, effects and operation. The instruction
following its label must use the recorded registers. Removing just those
labels must recover the original assembly digest. The `typed_record` result
includes the operation and instruction counts and the hashes of both records.
The source record includes the compiler path in its argument vector, so
moving the compiler can change both record hashes.

The [declaration reader](toolchain/packet_clight_dump.py#typed_temporaries)
checks the read helper, checksum function and validator. It pairs parameters
and registers with the typed function's ordered values and checks the
fresh results against the builtin operations in reverse declaration order.
`typed_temporaries` gives the identifier, printed type, scalar kind, function
and operation for each producer in the checked fragments. Rocq looks up the
16 expression operands by identifier and checks their printed names and types.

For kernel replay, pass the local receipt or an exported packet bundle and
the FreeHold Q39 `qual-v2-1` executable in its compiler source tree. Run
from the clean committed checkout that produced the receipt.

```sh
python3 tools/run.py holdfast-parser check-packet-clight \
    /path/to/holdfast-first-slice/qualification.json \
    --ccomp /path/to/qualified/compiler/ccomp > /path/to/evidence/packet-clight.json
```

The [replay](toolchain/packet_clight.py) checks the compiler digest and
the 50 source files required by Clight. It rebuilds those units with the
HoldFast Rocq switch in a private directory and imports the generated
source binding. Keep the JSON result alongside the receipt. It identifies
five theorems, the compiler and proof sources, each checked word equation
and the corresponding C and Clight spans.

| Theorem | Result under the recorded operand premises |
| --- | --- |
| `length_additions`, `checksum_addition` | The two length sums and the selected checksum index agree with the checked source words. |
| `length_guards` | Widening the length byte and comparing the limit, packet extent and destination extent in order gives the source length decision. Each later comparison is required only when the earlier tests pass. |
| `checksum_guards` | Under the successful length guard, the loop bound and payload test jointly select exactly the indices below the payload length. |
| `checksum_read` | Clight evaluates the three read arguments and the signed byte displacement. With the [represented span](rocq/packet_span_layout.v) in a 36-bit arena, the offset selects the source byte under a pointwise CompCert memory premise. |

The kernel must separately reject a changed packet offset, reversed limit
comparison, doubled read stride and substitution of the destination sum's
temporary identifier in the packet sum. The [dump controls](tests/test_holdfast_packet_clight_dump.py)
also check the cursor field, pointer arguments and read helper's return.
One Rocq invocation prints each unit's theorem statements and assumptions
in order. The audit checks each theorem separately. Independent standalone
roots can run up to three recursive kernel checks concurrently against
the finished proof tree.

Each theorem uses five external assumptions. They cover the compiler's
pointer-width parameter, classical logic, functional extensionality and
two real-number library decision principles. The recursive kernel check
allows exactly fifteen named assumptions across the imported context.
The source-only audit remains separate. These expression proofs assume
the compiler's declaration order, matching type annotations and span tag,
and the caller's byte projection. The [representation check](#packet-clight-representation)
inspects the unprinted types and tag. The [header replay](#packet-clight-header)
covers calls and branches under explicit operation laws. Instruction
comparison alone leaves machine effects open.
[Proof boundary](../docs/language/first-release.md#qualification-and-receipt-binding) ·
[External compiler terms](../THIRD-PARTY.md#freehold-clight-proof-replay)

### Packet Clight representation

Run the [supplemental replay](toolchain/packet_clight_representation.py) on
the same local receipt or portable packet bundle. Keep both JSON reports with
the [FreeHold handoff](#freehold-packet-pilot-replay). The consumer's existing
[expression check](#packet-clight-additions) has its own evidence format.

```sh
python3 tools/run.py holdfast-parser check-packet-representation \
    /path/to/holdfast-first-slice/qualification.json \
    --ccomp /path/to/qualified/compiler/ccomp > /path/to/evidence/packet-representation.json
```

This replay needs Q39's private `qual-v2-1` build tree, including its generated
OCaml sources and `.depend.extr`. The [builder](toolchain/packet_clight_observer.py)
uses the reviewed OCaml 4.14.4 switch in
`q39-opam-root/verifiedos-contained-compiler-9.3.0-ocaml-4.14.4` under the
[guest build root](#wsl-guest-layout). Set `HOLDFAST_Q39_SWITCH` to the
switch directory for another installation with the same file digests.
Use a path without whitespace or colons. The replay checks the compiler,
source and tool digests before building a temporary bytecode compiler.
Only the original [observer](toolchain/PacketObserver.ml) and a call to it
at the typed Clight print site are added. The private build stays local
under the [compiler evaluation terms](../THIRD-PARTY.md#freehold-clight-proof-replay).

The observer reads the internal program before printing. The
[comparison](toolchain/packet_clight_nodes.py) checks all 16 temporary
operands, the expression operators and types, the span definition and
numeric tag, and the read helper's signature and call. The preprocessed
input, printed Clight and assembly must match the original compiler run.
`internal_clight` records the observed nodes, build identities and four
refusals. Changing a sum's signedness, the displacement type, the span tag
or a comparison's result type fails with the printed dump held fixed.
Agreement still depends on the observer and the fidelity of the rebuild.

The replay repeats the five expression proofs and checks the
[memory unit](toolchain/PacketClightMemory.v) in the same CompCert context.
The `memory` record gives each theorem's statement digest and assumptions.
The [expression replay's assumption limits](#packet-clight-additions)
apply to all three theorems and the recursive check.

| Theorem | What Rocq checks |
| --- | --- |
| `packet_memory` | For represented, initialized spans in one bounded block, the modeled scrub and copy succeed as CompCert byte stores. The erased result, destination, packet and returned view satisfy the [source laws](rocq/packet_resources.v). Loads disjoint from the written extent are unchanged. |
| `checksum_memory` | Given successful framing and length checks, a selected payload index and a complete packet prefix, the Clight displacement selects the expected byte in memory after the eight-byte scrub. |
| `memory_controls` | Writing all 22 bytes of a fresh example allocation establishes the entry premises. Omitting the final payload byte fails initialization. |

Shifting the concrete stores by one byte must break the prefix proof.
The caller must still establish the block mapping, permissions and initial
contents. The [deployment proofs](../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
must connect builtin execution, branches and calls to those memory operations
and to the installed image.

### Packet Clight call

Run the supplemental call proof with the same receipt or portable bundle
and private build tree as the [representation replay](#packet-clight-representation).
Keep the original two reports for consumers using their existing checks.

```sh
python3 tools/run.py holdfast-parser check-packet-read \
    /path/to/holdfast-first-slice/qualification.json \
    --ccomp /path/to/qualified/compiler/ccomp > /path/to/evidence/packet-read.json
```

The [observer extension](toolchain/PacketReader.ml) records the complete
`holdfast_span_read` function, the checksum call and the first move of
its return value. The [reader](toolchain/packet_clight_reader.py) checks
the compartments, declarations, typed operations and exact statement
tree. The `holdfast-packet-clight-read` report includes these observations
under `internal_clight.reader`. Its `execution` record binds the proof,
[generated equality](toolchain/packet_clight_binding.py), statements,
assumptions and refusal control to the observed nodes.

| [Proof](toolchain/PacketClightRead.v) | What Rocq checks |
| --- | --- |
| `observed_read` | The observed function parameterized by compartment and the call statement equal their Clight definitions. Changing the call result from 121 to 120 breaks equality. |
| `checksum_operations` | The eight-byte clear preserves the cursor in a separate block. Seven typed operations compute the pointer without wrapping and load the selected byte. |
| `checksum_call` | From the internal call, Clight binds the arguments, executes the helper and returns the unsigned byte with no memory change or trace events. |
| `checksum_site` | From the caller's three argument temporaries and a resolved function symbol, the same-compartment Clight call places the byte in temporary 121 and resumes the caller. |
| `reader_controls` | A fresh 40-byte descriptor has no readable cursor value until the store. After initialization, the seven operations read 120 and 75 at the two payload positions in a separate 22-byte arena. |

The equality uses no assumptions. The operation proof and fixture use the five
[expression assumptions](#packet-clight-additions). The two call proofs
also reference CompCert's external function and inline assembly semantics
through its transition relation. The recursive audit permits the same
fifteen assumptions. Both call proofs require `implements_reads`, which
specifies silent, memory-preserving moves, pointer advances and loads for
these tokens. Q39 leaves their external semantics abstract. The proof
establishes an execution under this premise. It stops before the caller's
next move. The installed caller still owes the memory mapping, descriptor,
symbol resolution, 64-bit target and argument values.

### Packet Clight caller

Use the same pinned compiler and receipt or portable packet bundle as the
[call replay](#packet-clight-call). Keep the earlier reports for FreeHold's
existing readers. This command produces a separate `holdfast-packet-clight-caller`
report with the extended observer and two additional proof units.

```sh
python3 tools/run.py holdfast-parser check-packet-caller \
    /path/to/holdfast-first-slice/qualification.json \
    --ccomp /path/to/qualified/compiler/ccomp > /path/to/evidence/packet-caller.json
```

The [observer](toolchain/PacketCaller.ml) records the checksum declarations,
the payload test and the six statements through the byte cast. The
[caller check](toolchain/packet_clight_caller.py) matches the declarations
to the printed function and the Q39 manifest. It requires unique definitions
of both functions and a caller with no local variables. The reader and
caller observations come from the same rebuild.

| Report field | What the proof checks |
| --- | --- |
| [`linkage`](toolchain/PacketClightLink.v) | The last definition of symbol 50 resolves to the reader and no local shadows it. All six stores to a fresh 40-byte descriptor can succeed. Successful stores in a separate block establish the field values and preserve the arena bytes and permissions. |
| [`caller.operations`](toolchain/packet_clight_caller.py#observed_operations) | The seven reader operations and four caller moves match the proof's dispatch table. Every modeled operation takes and returns values of its declared types. The I32 move at the return site accepts only an unsigned byte. |
| [`caller`](toolchain/PacketClightCaller.v#checksum_caller) | After the eight-byte clear, an index below the payload length leads to the three argument moves, the call, the result move and the byte cast into temporary 80. Otherwise the branch skips the read and preserves all temporaries. Both executions preserve memory and have an empty trace. |

The replay rejects storing the length as the cursor or passing the payload
length in place of the loop index. The observed statement and operation
equalities have no assumptions. The execution uses the same seven external
assumptions and fifteen recursive context assumptions as the call replay.
The proof checks how Q39 dispatches the eleven tokens to its abstract
`external_functions_sem`. Their silent execution with the specified effects
remains a premise.

The proof checks function entry separately. At the payload test it assumes
the original pointers, a counter below four and the correct comparison
operands. It also requires successful framing and length checks, initialized
spans, complete packet bytes and successful descriptor stores. It stops
before the XOR. For the accumulator update and return, use the
[loop replay](#packet-clight-loop).

### Packet Clight loop

Use the [caller replay](#packet-clight-caller) inputs for the complete
`ComputePacketChecksum` proof.

```sh
python3 tools/run.py holdfast-parser check-packet-loop \
    /path/to/holdfast-first-slice/qualification.json \
    --ccomp /path/to/qualified/compiler/ccomp > /path/to/evidence/packet-loop.json
```

The [observer](toolchain/PacketLoop.ml) visits all 43 statements in preorder,
including the loop increment, both branch arms and the final return.
The [reader](toolchain/packet_clight_loop.py) reconstructs the Clight tree
and checks the eight remaining typed moves against the Q39 record.
Changing the seed from 90 to 91 breaks the checked equality.

The [execution theorem](toolchain/PacketClightLoop.v#checksum_loop) starts
at the internal call after the eight-byte scrub. It establishes the counter,
pointer and accumulator invariants from the four arguments. For each of
the four iterations it reads and XORs a byte only below the payload length.
The returned byte agrees with the extracted source checksum and, for a
span with the same contents, the elaborated helper. The run leaves memory
unchanged and produces an empty trace.

The `holdfast-packet-clight-loop` report includes the expression, memory,
read, linkage and caller results. Each theorem has an individual assumption
audit. One recursive `rocqchk` pass checks all six units together. See
`loop.checked_modules` and `loop.context_axioms` for that shared check.
The two new observed equalities are closed. Operation typing uses the
five expression assumptions and execution uses the seven call assumptions.
The result requires the caller's memory, descriptor and linkage premises,
the actual call with the represented arguments, and silent implementations
of all nineteen operations. It does not establish the validator's call site
or the [deployed result](../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim).

### Packet Clight decision

Use the [loop replay](#packet-clight-loop) inputs to check the validator
around the checksum call. One recursive kernel pass checks all seven units.
Earlier commands keep their standalone reports.

```sh
python3 tools/run.py holdfast-parser check-packet-decision \
    /path/to/holdfast-first-slice/qualification.json \
    --ccomp /path/to/qualified/compiler/ccomp > /path/to/evidence/packet-decision.json
```

The [observer](toolchain/PacketDecision.ml) records the length conversion
and the call through the checksum comparison. It checks that the six
intervening statements have no assignments to the five required registers.
The [reader](toolchain/packet_clight_decision.py) reconstructs the statements
and binds eight more moves to the Q39 operation record. The
`holdfast-packet-clight-decision` report lists nine changed observations
under `internal_clight.decision`. Reversing the comparison also breaks the
Rocq equality.

[Rocq](toolchain/PacketClightDecision.v#checksum_decision) checks widening
separately. Given the two pointers, length byte, widened length and expected
checksum after successful guards, it resolves symbol 81, prepares all four
arguments and runs the [loop](#packet-clight-loop). It casts the returned
byte into the validator's register and selects the rejection block exactly
when the extracted source exits with `ChecksumRejected`. On a match the
validator skips that block. Both paths preserve the scrubbed memory and
emit an empty trace up to the decision.

With represented source spans, [checksum rejection](toolchain/PacketClightDecision.v#checksum_rejection)
identifies the memory at entry to the rejection block with the erased
validator's final arena. The first eight destination bytes are zero.
The destination suffix, packet bytes and disjoint loads retain their values.
The modeled caller regains write access. Changing the cleared extent to
seven bytes breaks the proof. The report records `rejection_entry_memory_proved`
and `shortened_scrub_refused` under `decision`.

The two observed equalities are closed. Symbol lookup uses the pointer
width assumption. Operation typing uses five assumptions and execution
uses the seven [call assumptions](#packet-clight-call). The decision still
requires the external semantics of all 27 operations, the initial memory
and successful guard execution. The proof stops before executing either
exit block. See `decision.checked_modules`, `decision.context_axioms` and
the per-theorem assumption lists.

### Packet Clight header

Use the [decision replay](#packet-clight-decision) prerequisites. To check
the portable review, run this command from the same HoldFast revision.

```sh
python3 tools/run.py holdfast-parser check-packet-header "$review/handoff/packet" \
    --ccomp "$ccomp" > packet-conditional-header.json
```

The [observer](toolchain/PacketHeader.ml) selects the four consecutive
calls immediately before length widening. The [reader](toolchain/packet_clight_header.py)
checks their indices, argument types, result casts and twelve typed moves.
Changing the checksum index from 2 to 3 must also break the generated
Rocq equality. The command checks nineteen units together and keeps the
earlier decision report format available through `check-packet-decision`.

The [guard reader](toolchain/packet_clight_guards.py) records the framing
branch and six later statements in `internal_clight.guards`. The
[framing proof](toolchain/PacketClightGuards.v#framing_execution) reads
the destination length before testing for eight bytes. Only then does
it need the packet length. When there are at least four packet bytes,
the validator calls the [disjointness helper](toolchain/PacketDisjoint.ml).
The [helper proof](toolchain/PacketClightDisjoint.v#disjoint_execution)
loads both lengths and bases, orders the bases and checks whether the
earlier span fits before the later one. Both orders agree with the
source disjointness bit, including touching intervals. The proof only
needs the nonempty case reached by framing. The call preserves memory.

Short or overlapping spans reach the framing rejection without writes.
Otherwise the [fill observer](toolchain/PacketFill.ml) binds the call
immediately before the four header reads. The [clear](toolchain/PacketClightFill.v#scrub_execution)
resolves symbol 55 and executes eight iterations. Each iteration reads
the destination cursor and writes a zero to the next byte. Rocq proves
that this yields the same memory as the eight modeled stores. Changing
the count to seven or doubling the stride breaks the observed equality.

The [execution proof](toolchain/PacketClightHeader.v#header_execution)
starts in that cleared memory.
Given initialized spans, the six descriptor stores in a separate block
and the two pointers, the reader returns the packet bytes at offsets 0
through 3. The validator sets magic, raw length, expected checksum and
flags, then widens the length. The reads and conversion preserve memory
and emit an empty trace even for a malformed header.

The [composition](toolchain/PacketClightFill.v#framing_to_decision)
requires the backing, packet and destination pointers, the complete
packet prefix on successful framing and the destination length field.
The destination base must be readable when both lengths suffice and the
cursor when framing succeeds. Both descriptor offsets
must admit adding 16. The [guard proof](toolchain/PacketClightGuards.v#guard_execution)
checks magic and flags, the payload limit and both extents. It derives
the packet length from the descriptor stores. The validator selects the
source header or length rejection, or runs the checksum loop and takes
the rejection or success branch. The report records the guard audit under
`guards`, the helper and composition audits under `disjoint` and `fill`,
and the module list and recursive audit under `header`. Each unit's flags
describe its own coverage. The combined branch result is `fill.framing_to_decision_proved`.

The [rejection proof](toolchain/PacketClightReject.v#framing_to_rejection)
starts at the internal Clight call. It binds the validator's four
arguments in the observed parameter order. On any of the four errors,
it follows the call to symbol 57, which invalidates the view, and checks
the nine result fields through return. The error code and every byte of
both spans agree with the erased validator. The result fields occupy 52
bytes of the 56-byte object. Other loads outside those fields and the
destination scrub are preserved. The proof requires separate blocks
for the two descriptors, backing store and result, zero destination and
result offsets, readable descriptor fields and writable result fields.
The packet descriptor stores the source span's write bit at offset 32.
Either value is allowed. The validator still only reads the packet.
The report binds the observed blocks in `internal_clight.rejections` and
records the result in `rejections.framing_to_rejection_proved`.

On acceptance, the [writer observer](toolchain/packet_clight_write.py)
checks helper 52 and the four calls after the checksum decision. The
[writer proof](toolchain/PacketClightWrite.v#framing_to_payload) starts
at the internal call. Given the helper definitions, external operation
laws and represented input, it reaches the continuation before payload
setup with the pointers and payload count intact. Destination offsets
0 through 3 contain the header, 4 through 7 are zero and later bytes
retain their entry values. All packet bytes survive. The proof also
shows that the remaining modeled stores produce the erased post-state
and view access. This unit hands the live state to the payload proof.
See `internal_clight.writer` and `writer.framing_to_payload_proved`.
Changing the write index or the checksum register breaks the proof.

The [copy proof](toolchain/PacketClightCopy.v#framing_to_publication)
resolves the call to `CopyPacketToDst` and follows the two temporary
descriptor allocations, two slice calls and the prefix call. For each
payload index the [loop](toolchain/PacketClightCopy.v#prefix_execution)
reloads both cursors, reads the packet byte and writes the destination
byte. An empty payload skips all loop-body accesses. The helper releases
both descriptors on return. The allocation history changes memory identity,
so the proof compares the arena byte by byte with the modeled stores.
The helper call from the validator and the compiler operations appear in
`internal_clight.copy` and `copy`. Reading from the destination or passing
the destination slice twice must break the generated equality.

The [slice proof](toolchain/PacketClightPublish.v#slice_contract) discharges
the copy proof's slice premise. It also supplies the slice used in the
[successful return](toolchain/PacketClightPublish.v#framing_to_success).
The validator publishes the count, advances both view coordinates by four,
sets the payload extent and clears the write flag. The report records the
six field stores, final permission change and result checks under
`publication`. The three slice calls share symbol 56 and its operation laws.

The [five-exit theorem](toolchain/PacketClightCoverage.v#covered_validator)
takes one internal call and derives the return, nine result fields, both
spans' backing and the caller's access from the source classifier. It
preserves loads in existing blocks outside the result fields and the
destination work area. On framing failure even that work area is preserved.
The premises include the helper definitions, a 40-byte span layout,
six readable destination fields with write access set, distinct caller
blocks, a packet descriptor offset that can advance by 32 without wrapping,
and the external laws. The proof leaves the installed caller, compiler
correspondence and deployed capability authority to their producers.

The [coverage check](toolchain/packet_clight_coverage.py) joins each
observed builtin to the compiler's typed record and its proof obligation.
The report lists 314 tokens in `operation_coverage.rows`. These cover
34 guards, 31 disjointness operations, 14 clear operations, 39 operations
for the header, call, loop and decision, 87 rejection operations and
20 writer operations, plus 31 for the payload calls and loop and 58 for
slicing and publication.
The complete loop includes the caller's four moves, which count once.
`outside_fragment` lists the other compiler tokens.

Each row gives the Clight signature, primitive, required memory effect
and trace, and the premise used by the execution proof. Look up the
row's `type_theorem` in its `group` report for the checked statement digest
and assumptions. The [Rocq proof](toolchain/PacketClightCoverage.v#required_laws)
checks that the tokens are distinct and that satisfying every row is
equivalent to the ten operation premises. The
[rejection](toolchain/PacketClightCoverage.v#covered_rejection) and
[successful return](toolchain/PacketClightCoverage.v#covered_success)
results use these rows. Replacing the
one-byte scrub with a word store or taking a field address with a
pointer move must break the generated equality even when the scalar
kinds agree.

In `operation_coverage`, all 314 rows have `law_status` set to `assumed`
and a null `implementation_theorem`. The [operation model](#packet-external-operations)
and [private compiler instance](#packet-compiler-instance) supply separate
evidence for these laws. Thirty-one tokens must implement silent stores.
One byte-store token serves all four header writes. The other 283 tokens
must preserve memory and emit no events. The coverage audit
records its own theorem assumptions and binding digest. Match the producer
revision, source closure, compiler and packet receipt to the decision
report before using it.

#### Packet entry and complete functions

The same command checks the [entry construction](toolchain/PacketClightEntry.v#guarded_validator).
From a successful [preparation](rocq/packet_guarded_resources.v#prepare)
it allocates four fresh blocks in CompCert memory. It populates the
backing store, including coherent overlaps, and the two 40-byte span
descriptors. The packet keeps its recorded write bit. The 56-byte result
has room and write permission for all nine fields. Earlier blocks retain
their contents. See `entry` for the proof and controls that change a
shared byte or permission.

The [observer](toolchain/PacketProgram.ml) records all ten internal
functions and the span declaration. The [reader](toolchain/packet_clight_program.py)
checks the entire bodies, temporary declarations and inventory of builtin
tokens. The generated Rocq equality covers statements between the
previously checked fragments, including unreachable code. Inserting
a skip or redirecting the checksum call breaks the equality.
The [program proof](toolchain/PacketClightProgram.v#program_validator)
derives symbol resolution and the span layout from the program projection
and type declaration. A shadowing definition or a changed permission
member fails the check.

The `program` report includes the generated `observed_validator`.
For a 64-bit program with those definitions and span declaration, a
successful preparation and the external semantics link below, the proof
runs the internal validator to return on every exit. The observation
comes from an instrumented rebuild. The installed caller and correspondence
to the qualified compiler remain open.

#### Packet external operations

The [dispatcher](toolchain/PacketClightOperations.v#dispatch_properties)
satisfies CompCert's external call properties. The [evaluator](toolchain/PacketClightOperations.v#run)
looks up the token and exact signature, then checks operands and performs
the operation. Rocq proves [agreement](toolchain/PacketClightOperations.v#dispatch_execution)
on the result, memory and empty trace. The checks distinguish constructing
a pointer from moving one and a byte store from a word store.

The `operation_model` report covers [all 314 rows](toolchain/PacketClightOperations.v#modeled_operations)
under this dispatcher. To use them with the compiler's abstract external
semantics, [the link](toolchain/PacketClightOperations.v#installed_operations)
requires that those semantics admit each dispatched behavior at the
observed compartment. The model leaves that obligation open. The command
batches assumption queries by module, retains each theorem's digest and
assumptions, and runs one recursive kernel check over the combined roots.

#### Packet compiler instance

Use the same receipt and compiler as for the [header replay](#packet-clight-header).
When running this check separately for [FreeHold reuse](#freehold-packet-pilot-replay),
save the complete instance report as `packet-header.json` beside the review.

```sh
python3 tools/run.py holdfast-parser check-packet-instance "$review/handoff/packet" \
    --ccomp "$ccomp" > packet-header.json
```

This command rebuilds the proof dependencies in a
[private evaluation copy](../THIRD-PARTY.md#freehold-clight-proof-replay).
It instantiates Q39's abstract external functions with the typed
dispatcher and [proves their properties](toolchain/PacketClightInstance.v#call_properties).
The [lookup](toolchain/PacketClightRealization.v#exact_lookup) and
[execution](toolchain/PacketClightRealization.v#exact_execution) proofs
identify the accepted calls in both directions. The [operation proof](toolchain/PacketClightRealization.v#realized_operations)
discharges all 314 laws for this instance, and the
[validator proof](toolchain/PacketClightRealization.v#instance_validator)
uses them on all five paths. The command checks the header replay in
that context, so a second header run is unnecessary for this verdict.

The audit retains the 64-bit pointer premise, classical logic,
dependent functional extensionality and the two classical Dedekind real
decision principles. The instance requires its own compiler semantics.
Agreement with the installed caller, qualified compiler output and
machine effects still needs separate evidence.

### Copy-service trial replay

Run `python tools/run.py holdfast-parser qualify-copy-service` to check the
HoldFast implementation. The qualifier binds the parsed `HasLiveRequestId`
scan to the [ring membership theorem](rocq/copy_service_laws.v). For a valid
ring, the IDs read from occupied metadata slots agree with membership in the
logical queue. Native controls exercise a duplicate after wire-index wrap,
then restore stale metadata in a consumed slot and check ID reuse. The
`source_example.live_id_binding` report names the theorems, hashes the
generated proof and ring laws, and records whether Rocq replay ran.
The CompCert development replay checks a single compiler digest before and
after each caller and footprint compilation. The report retains the pending
Q39-ii and Q43-ii hosted verdicts, M7.1 installed baseline and envelopes, and
M7.1c and Q2c admission requirements.
[Source](../examples/copy_service.hf) · [Qualifier](toolchain/copy_service_trial.py)

To replay the frozen FreeHold baseline in Linux or WSL, supply the local
FreeHold Git directory and prepared C header and use a native C compiler on PATH.
[Frozen preparation recipe](https://github.com/symbiogenesis/FreeHold/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/copy-service/README.md#standalone-source-preparation)

```console
python3 tools/run.py holdfast-copy-trial --freehold-git-dir /path/to/FreeHold/.git --prepared-header /path/to/prepared/include/copy_service_config.h
```

The checker reads pinned source and verifies the header digest. It syntax-checks
target ABI declarations with the native compiler. A positive run and four
compiled controls check result, prefix, suffix and refusal outputs. JSON binds
inputs, compiler and native images. Q25bb still needs caller proof replay,
installed target execution, measured target costs and exact-image admission.
[Fixture](tests/fixtures/q25bb-copy-client.c) · [Public ABI](tests/fixtures/q25bb-copy-client.h) ·
[Q25bb](../PLAN.md#q25bb)

### Stage 0 client exports

For the [resident backend review](../PLAN.md#q25dd), export either
client with a path relative to the repository root.

```sh
python3 tools/run.py holdfast-parser emit-native-ir examples/first_slice.hf > /path/to/evidence/packet-ir.json
python3 tools/run.py holdfast-parser emit-native-ir examples/copy_service.hf > /path/to/evidence/copy-ir.json
python3 tools/run.py holdfast validate-ir --stage erased /path/to/evidence/packet-ir.json --source examples/first_slice.hf
```

The [exporter](toolchain/native_stage0_ir.py) emits
`holdfast-native-stage0-ir-v2` and checks proof erasure against a second
lowering. Both IRs include a `constants` table with each unsigned literal's
type, value and declaration span. Its uses carry the name, type and
literal in `const_nat`. Match arms contain their executable statements.
`branch_arm` and `pattern_test` identify the constructor in `ctor`.
Positional `bindings` record the integer slot of a successful unsigned
`TryFrom` conversion and use JSON `null` for a wildcard. Guarded arms,
unsupported payloads and nonliteral constants fail export.
Both schemas refuse [compound assignments](../docs/language/reference.md#statements-and-control-flow)
to indexed elements. Their `mem_write` instruction cannot express the read
of the previous value.

`check-native-ir` retains the reviewed schema 1 reports and abstract
evaluator proof. FreeHold's [schema 2 replay](../docs/assurance/completion-log.md#q25dd-define-and-admit-the-native-compiler-interpretations)
interprets both clients against retained observations. The
[client controls](tests/test_holdfast_native_stage0_ir.py) check both
exports, the six slot transitions and the conversion branches.
Run `holdfast-parser check-native-ir --packet` to check the
[packet validator](../docs/extensions/unified-source-contract.md#stage-0-packet-validator)
against the source classifier and byte effects. The replay uses abstract
tagged spans. The [schema 2 reader](../docs/extensions/unified-source-contract.md#stage-0-projection)
decodes the canonical erased JSON bytes and checks the Python projections
of all five packet and twenty service functions in Rocq. The host binds
these bytes to the reviewed module digest. The frame reports also identify
the annotated exports and check the removed proof sites in Rocq. They
check [recursion limits](../docs/extensions/unified-source-contract.md#stage-0-frame-bounds),
enforce the caller's loan restrictions and audit
[access authority and history replay](../docs/extensions/unified-source-contract.md#stage-0-authority-and-byte-histories)
through ordinary returns, errors and traps.
Run `holdfast-parser check-native-ir --payload` to replay the
[staged payload proofs](../docs/extensions/unified-source-contract.md#stage-0-staged-payloads).
They check the two copy fragments at a common offset and count, including
the short-buffer traps.

Run `holdfast-parser check-native-ir --service` for the
[service control flow](../docs/extensions/unified-source-contract.md#stage-0-service-control-flow).
It checks the live ID scan against queue membership and decodes the logical
queue from the ring registers and memory. The [history proof](rocq/native_service_history.v#successive_calls)
covers arbitrary finite sequences of generation initialization, submission
and retrieval on represented rings. The [nine-call example](rocq/native_service_history.v#wrapped_history)
wraps both counters and replaces caller bytes between calls.
The projection folds local slices into parent accesses. The payload command
keeps the slices and spills explicit.

For independent review, save each client's `projected_frames.v` under a
distinct name in an existing evidence directory.

```sh
python3 tools/run.py holdfast-parser check-native-ir --packet \
    --frames-output "$evidence/first_slice-frames.v" > "$evidence/native-packet.json"
python3 tools/run.py holdfast-parser check-native-ir --service \
    --frames-output "$evidence/copy_service-frames.v" > "$evidence/native-service.json"
```

Each command writes the exact [frame proof input](toolchain/native_stage0_frames.py#attach)
after successful replay. Check its SHA-256 against `frames.proof_sha256`.
Compare `frames.annotated_sha256` and `erased_ir_sha256` with the canonical
JSON digests of `pre_erasure_ir` and `erased_ir` in the corresponding
[pilot export](#freehold-packet-pilot-replay). Reconstructing the proof
from the erased program alone omits the erasure check. Keep the two proof
files and reports alongside the pilot, outside its six-file review index.

Run `holdfast-parser check-native-opt` for
[translation validation](../docs/extensions/unified-source-contract.md#stage-0-optimizer-replay).
It replays the packet and slot proofs on the optimizer outputs and checks
agreement for every initial state of each projected pair. For the selected
scalar rewrites the [trace proof](rocq/native_stage0_opt_trace.v#validate)
preserves ordered accesses, results and frame budgets at each evaluation
depth. The [control-flow proof](rocq/native_stage0_control.v#validate)
checks guarded results and access order when rewrites change the required
depth. The [composed passes](rocq/native_stage0_pipeline.v#verified)
also check short constant loops, scalar specialization and selected
helper inlining. The [invocation proof](rocq/native_stage0_pipeline.v#invoke)
requires sufficient evaluation depth for both programs. The
[publication proof](rocq/native_stage0_pipeline.v#publication) carries
active loan protections through the transformed calls.
The [register replay](rocq/native_stage0_certificate.v#coverage)
checks the original and compacted assignments on both exports. It
accounts for [caller saves and overflow](rocq/native_stage0_machine.v#peak)
in the modeled storage budget. For the [optimized word writer](rocq/native_stage0_word.v#guarded),
the [instruction proof](rocq/native_stage0_word_image.v#correspondence)
combines shifts, spills, relocated calls and byte stores in one trace.
The final ABI and installed stack budget require their own evidence.
The synthetic differential cases still trust the Python projection.
With `--no-rocq` the report supplies no proof verdict.
The [native compiler contract](../docs/extensions/unified-source-contract.md#native-verified-compiler-and-self-hosting)
governs execution and qualification.

### Retained native caller trial

```console
python tools/run.py holdfast-parser qualify-retained-native-caller
```

Run with the pinned Rocq environment, a C11 compiler, and GNU `objdump` in
Linux or WSL. The trial compiles the frozen copy-service caller once, locks
both provider layouts and cold-replays their standalone Gallina. It checks
the direct calls and behavior in both host-native images and rechecks the
source locks after execution. The report binds all caller inputs, provider
locks, Gallina, lowered C, the compiled provider C, objects, images and call
destinations. Controls refuse an incompatible ABI, a redirected call, a
receipt for the other image and reordered source under the original lock.
[Artifact acceptance](../docs/assurance/workflow-contract.md#reusing-a-compiled-caller)

## Pages build

The site builder combines [common CSS](../docs/common.css) with the
[Playground](../docs/style.css) or [article](../docs/topic.css) rules. Each
page requests one site stylesheet. The homepage also loads the verified Monaco
module and its stylesheet [at startup](../docs/tooling/playground.md#browser-behavior).

See the [Pages guide](../docs/tooling/playground.md#language-guides-and-discovery)
for article metadata, build commands and browser checks.

## Validation profiles

`validate` runs `gate` before `test` to reduce contention during timed editor
checks. The gate shares a document index across repository and Markdown
checks. Validation uses the [test worker limits](#running-focused-checks)
with one exception. If the CPU count is unknown, Linux validation requests
eight workers. Set a positive `--jobs N` to override the count.
Logs go under `out/validation/`. A failure or timeout stops the profile and
prints the log path and the end of the log.

Use `validate --candidate` when landing a change. The runner checks the clean
checkout and tracked bytes against the commit before and after the selected
profile. Keep this worktree still while it runs. Add each required producer or
independent-client check with a repeated `--qualify` argument containing a
quoted runner command. For example:

```text
python tools/run.py validate --candidate --qualify "holdfast-parser check-core-soundness --packet-validator"
```

Each additional command uses the runner's normal platform dispatch. Put paths
containing spaces in double quotes inside the command and use forward slashes.
The primary checkout retains the logs and a passing `candidate.json` naming
the commit, profile, platform, commands and elapsed times under
`out/validation/`. [GitFanout](fanout.md#fan-out-usage) runs this check on
the merged commit. A new integration commit needs its own validation.
For manual promotion, follow the [worktree rules](../AGENTS.md#tool-execution-and-validation).

`validate --full` checks the [native prerequisites](#native-tooling) first. It adds slow tests,
live editor interoperability, isolated generated tests, fresh checked-parser
support, syntax campaigns and kernel replay. Campaigns include parser
qualification and the pure comparison. Native guest tests run separately in
WSL on Windows and in the local suite on Linux. Executable and admission
evidence remain separate.
[Pure parser comparison](../docs/tooling/parser.md#pure-parser-comparison) ·
[First-slice qualification](../docs/language/first-release.md#first-slice-qualification)

`validate --static` runs `gate --portable` on Ubuntu and Windows CI runners.
It checks Python, Markdown, and repository rules including licensing, Unicode
and whitespace, source-comment links, playground bindings, editor asset
consistency, the Rocq kernel profile, and plan-summary arithmetic. The full
`gate` also validates the pure source and marked documentation examples and
checks embedded playground example formatting with the native checked parser,
using WSL on Windows.
The Linux CI job runs the portable gate alongside the offline workflow audit
with locked `zizmor` and the generated site check with
`test --only holdfast_playground_search`. All three must pass.
[CI workflow](../.github/workflows/static.yml) · [Git workflow](../AGENTS.md#git-workflow-and-worktrees)

<a id="wsl-guest-layout-and-tuning"></a>

## WSL guest layout

On Windows mounts such as `/mnt/c`, WSL puts Python environments and bytecode,
parser caches and compiled Rocq support on persistent native storage. Linux
and WSL use `$HOME/.cache/holdfast` for ordinary users and `/root/build` for
root. Set `VOS_BUILD_ROOT` to choose a different writable directory on a
persistent Linux filesystem. Keep the same account and build root for each
[worktree and its retirement](fanout.md#provisioning-worktrees).

Primary and linked cross-OS checkouts with matching tool manifests and locks
share environments under `venvs/`. The [bootstrap](toolchain/toolenv.py)
names each with the full SHA-256 of `pyproject.toml` followed by `uv.lock`,
each preceded by its eight-byte big-endian length. The runtime environment
adds a `-runtime` suffix. The [specialized environments](#dependency-and-version-policy)
use `-site` and `-inspection`. The bootstrap binds that digest and
the environment path into the readiness token. Sync uses a native staging
copy and goes online only when a locked wheel is missing. Host probes for the checked
parser inspect the guest runtime cache directly.
[Tool manifest](pyproject.toml) · [Lockfile](uv.lock) · [Checked parser](../docs/tooling/parser.md#executable-migration-preparation)

## Native tooling

Use the [browser tutorial](https://symbiogenesis.github.io/HoldFast/getting-started/)
to try HoldFast without a local toolchain. If you have a verified offline
bundle and its matching native tools and caches, follow the
[starter installation guide](../examples/lookup/README.md#install-the-starter).

For a checkout, use the exact Python and uv releases in the
[tool manifest](pyproject.toml) and keep Git on PATH. The
[interpreter instructions](#dependency-and-version-policy) cover installing
Python with uv. Choose one of these setups and work from the repository root.

- **Linux or a WSL terminal.** Run `python3 tools/run.py doctor` under your
  usual account. Install the native tools below under that account and keep
  using `python3 tools/run.py` there.
- **Windows PowerShell.** Run `python tools/run.py doctor`. This checks
  Windows and the default WSL distribution as root. Open `wsl -u root` from
  the checkout to set up the Linux copies of Python, uv, Git and the native
  tools. Check that `wsl -u root -e python3 --version` and
  `wsl -u root -e uv --version` report the pinned versions from PowerShell.
  Windows commands use `/root/.opam`. If you already installed the switches
  under another WSL account, run the commands in that account's WSL terminal.

`doctor` uses the Python standard library. It lists missing programs, checks
the uv version, looks for the two opam switches and checks access to the
[build directory](#wsl-guest-layout). It returns a nonzero status for missing
prerequisites. It performs no package sync, network fetch or compilation.

Install opam, a C11 compiler and headers, `make`, `pkg-config`, GMP development
headers and `readelf` in Linux or WSL. On Ubuntu, the packages are `opam`,
`build-essential`, `pkg-config`, `libgmp-dev` and `binutils`.
Initialize a fresh opam root with `opam init --bare`.
From the HoldFast checkout, create and import the switches using the default repository.

```sh
opam switch create holdfast-menhir-ocaml-5.5.2 --repos=default --empty --no-switch
opam switch import tools/opam/menhir.lock --switch=holdfast-menhir-ocaml-5.5.2
opam switch create holdfast-rocq-9.3.1-ocaml-5.5.2 --repos=default --empty --no-switch
opam switch import tools/opam/rocq.lock --switch=holdfast-rocq-9.3.1-ocaml-5.5.2
```

Run `doctor` again from your chosen terminal, then follow the
[local example](../README.md#commands) to build the parser and check a
program. The build checks the actual compiler versions and proof inputs.

The development and checked parsers build the pinned Menhir fork with the
Menhir switch's Dune and OCaml. The checked parser uses the Rocq switch for
proof replay and extraction. Separate prefixes keep the proof runtime
inventory scoped to the proof switch. Each switch pins its own OCaml compiler.
The [proof lock](opam/rocq.lock) uses `ocamlfind.1.9.9~preview` because
[1.9.8](https://opam.ocaml.org/packages/ocamlfind/ocamlfind.1.9.8/) requires
OCaml below 5.5. Rebuild [parser support](../docs/tooling/parser.md#rocq-support-prerequisite)
after changing the proof switch.
[Parser qualification](../docs/tooling/parser.md) · [Packet replay](../docs/language/first-release.md#first-slice-qualification)

On a cold build, Git in the native guest needs read access to the Menhir fork.
For an offline build, make the filtered source archive from a checkout of the
fork and supply it to `holdfast-parser support`. The archive is checked against
the pinned digest and cached for both parser routes.

```sh
menhir_rev=3f178a1fe1fb22edde7fc8333864d1dcf4997256
git -C /path/to/Menhir -c tar.umask=0000 -c core.autocrlf=false -c core.eol=lf archive --format=tar \
    --prefix="Menhir-$menhir_rev/" "$menhir_rev" -- . \
    ':(exclude)releases' ':(exclude)benchmarks' ':(exclude)test' ':(exclude)www' > menhir.tar
python3 tools/run.py holdfast-parser support --archive menhir.tar
```

Full validation also needs Node.js or Chromium in the guest for the
[Playground tests](tests/test_holdfast_playground_math.py), `readelf` from `binutils`, and the
FreeHold `sail_riscv_sim` executable with its scalar profile.
Provision the simulator with the FreeHold model build. HoldFast resolves it
under `VOS_BUILD_DIR` or the guest build directory for the current worktree.
Set `VOS_BUILD_DIR` to use an existing build from another checkout. If the profile
is kept in the model source, set `VOS_MODEL` to that source directory.
[FreeHold model build](https://github.com/symbiogenesis/FreeHold/blob/main/model/README.md#building-the-model-from-source)

## Dependency and version policy

The [runner](run.py) provisions [commands](toolchain/commands.py) from one
[lock](uv.lock). The compiler, language server and ArenaPlan commands use
only `filelock` and `jsonschema-rs`. The site and Playground add the
[`site` group](../THIRD-PARTY.md#documentation-highlighting) for Markdown
and syntax highlighting. The parser adds the
[`inspection` group](../THIRD-PARTY.md#model-and-compiler-inspection)
for model checking, native binaries and generated C.
Each environment syncs separately. Development checks keep both groups
and the pinned `ruff`, `ty` and `rumdl` checkers. Both
`worktree` and `fanout` use the pinned Python standard library and Git to load
[GitFanout](fanout.md#shared-gitfanout-manager) before any uv sync. Repair and
candidate validation provision the locked tools in their own processes.

The [CI bootstrap](../.github/actions/setup-toolchain/action.yml) and the
[isolated test generator](../docs/tooling/tooling-protocols.md#generated-development-tests)
require [reviewed wheel hashes](qualified-wheels.json) before installing
`uv`, `hypothesis` or `sortedcontainers`. The dependency audit checks
the filenames and SHA-256 digests against PyPI for Windows and Linux on
ARM64 and x86-64. The upgrade command updates the hashes with their pins.
The generator also verifies the installed license and native extension bytes.

The locked tools include [musil, pyelftools and the Tree-sitter C binding](../THIRD-PARTY.md#model-and-compiler-inspection).
They support progress queries, DWARF checks and inspection of generated C.
The proof harness can [retry from the same theorem](../docs/tooling/agent-proof-playbook.md#retrying-a-rocq-proof)
with the existing interactive bridge. For diagnostics, see
[timing a proof](../docs/tooling/agent-proof-playbook.md#timing-a-proof)
and [isolated Rocq experiments](../docs/tooling/rocq-experiments.md).

- Use the exact Python release pinned by `project.requires-python` in [tools/pyproject.toml](pyproject.toml). The checkers and wheel selectors derive the minor version from that pin.
- The [tool manifest](pyproject.toml) pins `ty`, `ruff` and `rumdl`, disables source builds and Python downloads, and sets a three-day release cooldown. The [lockfile](uv.lock) records the resolved packages and wheel hashes.
- **Reviewed checker schemas**: [tools/ty.toml](ty.toml), [tools/ruff.toml](ruff.toml), and [tools/rumdl.toml](rumdl.toml) are validated against [tools/ty-config.schema.json](ty-config.schema.json), [tools/ruff-config.schema.json](ruff-config.schema.json), and [tools/rumdl-config.schema.json](rumdl-config.schema.json) before any checker runs.

To provision that interpreter with uv, run `uv python install <major.minor.patch> --default`.
Put uv's Python executable directory ahead of older installs on Windows and
Linux. For Windows dispatch, `wsl -u root -e python3 --version` must also report
the pinned release. When installing for that WSL user, set `UV_PYTHON_BIN_DIR`
to `/usr/local/bin` so the dispatcher can find `python3`.

`check` uses [Oxlint](../THIRD-PARTY.md#javascript-linter) to enforce JavaScript
syntax and `no-undef` on tracked JavaScript files. The
[configuration](../.oxlintrc.json) assigns browser, Node.js, and Tree-sitter
globals to their respective files. The gate refuses inline lint disable
directives. The first run on Windows or Linux downloads the pinned release
archive and verifies its digest. Later runs can use the verified executable
cached under `out/oxlint/`.

The [dependency audit workflow](../.github/workflows/dependency-audit.yml) runs
the same dependency command used for local reviews. The audit needs network
access to upstream registries, release and advisory APIs. It requires the pinned
Python release and `uv` for the locked Python advisory check. The native audit
uses the installed Git credential helper to check the Menhir fork revision.

The inventory resolves each HoldFast package pin within its own workspace.
The [review client](../docs/tooling/elaboration-prototype.md#checking-a-freehold-export)
requires a separately supplied FreeHold export. The
[packet Cargo workspace](rust/packet/Cargo.toml) must contain only the local
client and validator, with a matching lock. Changes to that dependency graph
require review.

```text
python tools/run.py dependencies --report out/dependency-audit.json
python tools/run.py dependencies --apply --report out/dependency-upgrades.json
```

Run the upgrade from a clean dedicated worktree. The command works in a
disposable checkout and attempts the applicable upgrade paths. It runs
`validate` in a clean, detached checkout of the proposed changes so the
source files match the commit used by the proof checks. It then applies the
validated diff to the original worktree. If combined validation fails, it
retries the changed classes independently. A Python retry keeps a checker pin
when its candidate fails validation and resolves the remaining packages again.
The native upgrade can
retain a compiler in either opam switch while replaying both switches with the
candidate pins. Import the updated locks to use the qualified switches outside
the audit. Validation logs are under
`out/dependency-audit/`. Use `--only`
for targeted diagnosis and `--browser` to select Chromium or Edge for bundle
qualification when automatic detection is unsuitable. Run from Linux or WSL
to apply native toolchain upgrades.

The report records pins, upstream versions, selected upgrades, advisories,
unavailable checks, and why a candidate needs further qualification. The command
exits nonzero on a reported advisory or failed check. A version comparison describes the release
available upstream. OS-managed dependencies and tools selected by paths are
reported against the current environment or the producer that owns their pins.
Review the qualified upgrades with `git diff` before committing them.
For GitHub Actions, the [CI audit](toolchain/dependency_ci.py) hashes the
pinned Node entry points and reads their published sibling source maps when
declared. It joins static package paths to the production lock, preserving
nested versions and aliases. Each advisory keeps its original verdict even
if a bundle or map is missing. Review the action inputs and job permissions
to assess applicability. Static markers alone cannot confirm execution or
exclude a dependency. In [Pages](../.github/workflows/pages.yml), review the
write-enabled deployment separately from the read-only build and upload.

Review each changed pin and the active dependency closure before a release.
Record the reviewed versions, applicable advisories, the disposition of any
findings, and the validation performed with the release evidence.
[Release qualification](../PLAN.md#q25bc) · [Upstream records](../THIRD-PARTY.md)

| Inputs | Review |
| --- | --- |
| [Python lock](uv.lock) and [SARIF qualification inputs](../THIRD-PARTY.md#independent-sarif-importer) | Audit the locked packages and verify the OASIS schema's published bytes against the recorded digest. Inspect release notes for changed packages. |
| [CI actions](../.github/workflows/) and [Python and uv bootstrap](pyproject.toml) | Check advisories for selected action revisions, their upstream production npm locks, and interpreter and installer versions. |
| [Browser bundle and its build inputs](../THIRD-PARTY.md#browser-editor-assets) | Check advisories and bundled dependency notices for the exact npm versions. Rebuild and test the published assets in the recorded browser runtime. |
| [Menhir fork](../THIRD-PARTY.md#development-parser-generator), [Menhir lock](opam/menhir.lock), [Rocq lock](opam/rocq.lock), [Sail simulator](#native-tooling), and [other qualification tools](../THIRD-PARTY.md) | Check advisories for the locked packages, the frozen Ante Cargo lock, and separately provisioned binaries, wheels, and clients. Recheck recorded hashes, including the [copy-service replay inputs](#copy-service-trial-replay), and rerun the affected qualifications. |

<a id="checked-references-in-source-comments"></a>

## Checked references in source comments

Write `[label](target)` or `[label](target#fragment)` on one line. Resolve
the path from the directory containing the comment. For example, a comment
in `tools/toolchain/checks.py` can link here with
`[comment links](../README.md#checked-references-in-source-comments)`.

`python tools/run.py check` verifies the path against the Git index. For
Markdown targets it also checks the fragment against headings and explicit
`<a id="...">` bookmarks. For source targets, verify the declaration name
yourself. The [source link checker](toolchain/checks.py#source_ref_findings)
lists the file types it scans, including C headers. It reads Python comments
and docstrings, YAML comment lines and lines containing `//`, `/*` or `(*`
in other supported files. Keep the comment marker on the line with the link.
