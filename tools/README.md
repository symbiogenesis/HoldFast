# HoldFast Tools

Run `python tools/run.py` on Windows and `python3 tools/run.py` on Linux. The
runner dispatches guest-only commands to WSL on Windows. Run the runner with
`--help` to list commands, or append `--help` to a command to see its options.

## Commands

| Command | Lane | Purpose |
| --- | --- | --- |
| `python tools/run.py validate` | host / guest | Run the static gate and behavioral suite sequentially with bounded worker concurrency |
| `python tools/run.py validate --full` | host + guest | Run the complete local development qualification profile with native prerequisites required |
| `python tools/run.py validate --static` | host / guest | Run Python and Markdown checks |
| `python tools/run.py gate` | host / guest | Run `check`, `markdown`, and `typecheck` in one verdict |
| `python tools/run.py check` | host / guest | Check [licensing](../COPYRIGHT.md#file-markings), encoding and whitespace, source-comment links, pure source and Markdown examples, JavaScript and editor assets, and plan-summary arithmetic |
| `python tools/run.py check --fix` | host / guest | Refresh only the generated estimate table in [PLAN.md](../PLAN.md#current-summary), then run all `check` rules |
| `python tools/run.py markdown` | host / guest | Validate `tools/rumdl.toml` and run closed-world `rumdl` Markdown linting across the corpus |
| `python tools/run.py typecheck` | host / guest | Typecheck and lint `tools/` under pinned `ty` (`linux` + `win32`) and `ruff` |
| `python tools/run.py prepare python --path FILE` | host / guest | Order imports in the selected Python files under `tools/` with locked `ruff` |
| `python tools/run.py prepare markdown --path FILE` | host / guest | Format the selected `.md` files with locked `rumdl` |
| `python tools/run.py test` | host / guest | Run the `test_*.py` behavioral test suite |
| `python tools/run.py holdfast` | host | Pure HoldFast prototype checker, formatter, linter, Gallina emitter, and generated-test runner |
| `python tools/run.py holdfast-borrow-compare` | host / guest | Replay pinned Rust and optional Ante decisions and execute accepted observations for the [borrowing comparison](../docs/language/loan-analysis.md#conditional-borrowing-comparison) |
| `python tools/run.py holdfast sarif` | host | Export source-bound pure batch diagnostics and optional format previews as [SARIF 2.1.0](../docs/tooling/tooling-protocols.md#qualified-pure-batch-sarif), with an explicit external schema |
| `python tools/run.py holdfast-copy-trial` | Linux / WSL | Replay the [frozen Q25bb public observations](#copy-service-trial-replay) with a native C compiler |
| `python tools/run.py holdfast-lsp` | host / guest | Serve pure HoldFast editor features over stdio, with optional wire-transcript recording |
| `python tools/run.py holdfast-lsp --qualify-clients` | host / guest | Check [editor interoperability](../docs/tooling/lsp-prototype.md#acceptance-and-remaining-qualification) with pinned Neovim and Vim clients |
| `python tools/run.py holdfast-lsp --qualify-rename` | Ubuntu ARM64 / WSL | Check versioned rename application and stale refusal in pinned Neovim and Emacs Eglot with [retained editor and wire evidence](../docs/tooling/lsp-prototype.md#local-rename-previews) |
| `python tools/run.py holdfast-lsp --qualify-actions` | Ubuntu ARM64 / WSL | Check [versioned Boolean comparison action application and stale refusal](../docs/tooling/authoring-tools.md#checked-boolean-comparison-previews) in pinned Neovim and Emacs Eglot |
| `python tools/run.py holdfast-highlight` | host / guest | Check/regenerate syntax-only editor assets; qualify pinned Tree-sitter and TextMate consumers in the guest |
| `python tools/run.py holdfast-playground` | guest (`[wsl]`) | Unified HoldFast browser playground with dependent mathematics |
| `python tools/run.py holdfast-site --output out/site` | host / guest | Build the [GitHub Pages site](../docs/tooling/playground.md#language-guides-and-discovery) into a new directory |
| `python tools/run.py holdfast-parser` | guest (`[wsl]`) | Menhir parser build/qualification, syntax campaigns, dependent elaboration, first-slice harness, and Rocq kernel replay |
| `python tools/run.py holdfast-parser parse SOURCE [--surface]` | guest | Emit the development parser's [located JSON syntax](../docs/tooling/parser.md#acceptance-and-commands) using the pure grammar by default or the wider grammar with `--surface` |
| `python tools/run.py holdfast-parser fmt FILE --check` | guest | Check [canonical mathematical layout](../docs/tooling/authoring-tools.md#formatting-and-linting-mathematical-source). Omit `--check` to apply the checked formatting. |
| `python tools/run.py holdfast-parser fmt FILE --syntax-only` | guest | Apply canonical mathematical layout during semantic or proof repair. Add `--check` to leave the source untouched. |
| `python tools/run.py holdfast-parser fmt - --syntax-only` | guest | Read a UTF-8 editor buffer from standard input and return its canonical layout on standard output. |
| `python tools/run.py holdfast-parser lint FILE` | guest | Inspect mathematical source for declaration, binding, documentation, pattern, expression and contract warnings |
| `python tools/run.py holdfast-parser lock-package WORKSPACE NAME REVISION --output LOCK` | guest | Resolve and bind the explicit local dependency closure for the [mathematical batch target](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages) |
| `python tools/run.py holdfast-parser build-package WORKSPACE LOCK [--output BUNDLE]` | guest | Check the lock and module graph, elaborate in dependency order and optionally publish the bound Gallina bundle |
| `python tools/run.py holdfast-parser diff-contract BASELINE CANDIDATE [--human]` | guest | Compare [authored public declarations and effect clauses](../docs/language/first-release.md#public-api-evolution) for one module and optionally render a plain-text PR audit summary |
| `python tools/run.py holdfast-parser check-assurance WORKSPACE LOCK [--preset safe\|contracted\|complete] [--replay]` | guest | Evaluate a locked package under the [assurance policy](../docs/extensions/assurance-profiles.md#claim-status-and-what-each-status-licenses), enforcing mixed-linking and policy refusals |
| `python tools/run.py holdfast-parser compare-package-evidence B_WS B_LOCK C_WS C_LOCK [--human]` | guest | Compare locked package guarantees, transitive assumptions, and opaque client Rocq replay under the [upgrade contract](../docs/assurance/workflow-contract.md#reviewing-a-public-contract-change) |
| `python tools/run.py holdfast-parser derive-codec SOURCE TYPE_NAME --wire-format SPEC` | guest | Reify a union descriptor and hygienically derive and elaborate a bounded codec under the [metaprogramming contract](../docs/extensions/metaprogramming.md#typed-introspection-and-derivation) |
| `python tools/run.py holdfast-parser inspect-math SOURCE [--workspace WS --lock LOCK] [--snapshot FILE --gallina MODULE.v --query REQ]` | guest | Export or offline-verify mathematical [compiler inspection snapshots](../docs/tooling/tooling-protocols.md#mathematical-generated-origins) and query authored locations from exact Gallina bytes |
| `python tools/run.py holdfast-parser diagnose-session SOURCE` | guest | Run generation-tracked [contextual diagnostics](../docs/language/core-design.md#typed-holes-and-invalidation) for typed holes, budget exhaustion, loan conflicts, and Rocq replay |
| `python tools/run.py holdfast-parser check-modal` | guest | Check five-axis modal crossing and capture escape rules ([modal algebra](../docs/extensions/modal-staged-polymorphism.md#modal-and-adjoint-unification)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser specialize-staged` | guest | Check and monomorphically specialize a 2LTT mode/effect-row template ([staged polymorphism](../docs/extensions/modal-staged-polymorphism.md#two-level-staged-polymorphism)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-quotient` | guest | Check PER quotient respectfulness and Trocq transfer class sufficiency ([quotients and Trocq](../docs/extensions/quotients-relational-sessions.md#surface-quotients-adaptt-and-trocq-transfer)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-ifc` | guest | Check relational noninterference and constant-time leakage contracts ([relational IFC](../docs/extensions/quotients-relational-sessions.md#relational-and-information-flow-contracts)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-session` | guest | Check priority-ordered session duality, choreography EPP, and linear exit ([session choreographies](../docs/extensions/quotients-relational-sessions.md#dependent-session-types-and-choreographies)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-credits` | guest | Check linear resource credit conservation and amortized potential budgets ([linear credits](../docs/extensions/credits-reactive-layouts.md#unified-linear-resource-credits)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-itree` | guest | Check cofixpoint-free copattern guardedness and finite-horizon ITree traces ([guarded ITrees](../docs/extensions/credits-reactive-layouts.md#guarded-interaction-trees)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-layout` | guest | Check declarative bitfield disjointness and CHERI 128-bit granule alignment ([bit-level layouts](../docs/extensions/credits-reactive-layouts.md#declarative-bit-level-layouts)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser saturate-slotted` | guest | Run binder-aware slotted e-graph alpha/beta equality saturation ([slotted e-graphs](../docs/extensions/proof-automation-kernel-diversity.md#slotted-e-graphs-for-binders)); accepts optional `--spec FILE` |
| `python tools/run.py holdfast-parser check-minicic SOURCE` | guest | Independently verify a minimal-CIC Gallina file in the standalone second checker ([independent minimal-CIC kernel](../docs/extensions/proof-automation-kernel-diversity.md#independent-minimal-cic-second-checker)) |
| `python tools/run.py holdfast-parser check-core-soundness [--spec FILE]` | host / guest | Check synchronous core judgments, inline proof isolation, kinded authority, and all-exit loan restoration ([core obligations](../docs/language/core-design.md#proof-obligations-and-proposed-work-packages)) |
| `python tools/run.py holdfast-parser run-repair-trial [--spec FILE] [--replay-rocq]` | host / guest | Run the `PrepareAndInspect` positive oracle, intended negative neighbors, and 3-scenario repair trial ([composed fixture](../docs/language/core-design.md#composed-qualification-fixture)) |
| `python tools/run.py holdfast-parser check-handlers [--spec FILE]` | host / guest | Check lexical handler capture, one-shot disposal, incarnation bounds, and async cancellation laws ([handler contract](../docs/extensions/handlers-async.md#proof-and-admission-obligations)) |
| `python tools/run.py holdfast-parser check-cells [--spec FILE]` | host / guest | Check `LocalCell`, `BorrowCell`, `Snapshot`, `Share`, and `CountCell` interference laws ([mutation contract](../docs/extensions/interior-mutability.md#qualification-cases-and-rejection-neighbors)) |
| `python tools/run.py holdfast-parser check-pool [--spec FILE] [--rocq]` | host / guest | Check explicit bounded-pool allocation, quiescence gating, and checkpoint reclamation ([ownership libraries](../docs/language/first-release.md#ownership-libraries)) |
| `python tools/run.py holdfast-parser emit-dwarf --control CONTROL --output DIR` | host / guest | Emit and verify an exact-image DWARF v4 debug sidecar and bound manifest for a packet control ([DWARF contract](../docs/tooling/tooling-protocols.md#dwarf-native-debug-information)) |
| `python tools/run.py holdfast-parser verify-dwarf SIDECAR MANIFEST EXECUTABLE` | host / guest | Verify an exact-image DWARF v4 sidecar, build-id, `SHF_ALLOC == 0`, and optional `readelf` output against an ELF |
| `python tools/run.py holdfast-parser dap` | guest | Serve read-only Debug Adapter Protocol over `simulator_debug` and exact-image DWARF sidecars ([DAP contract](../docs/tooling/tooling-protocols.md#debug-adapter-protocol)) |
| `python tools/run.py holdfast-parser qualify-dap-clients --simulator SIMULATOR --profile PROFILE` | Ubuntu ARM64 / WSL | Check the [packet debugger](../docs/tooling/tooling-protocols.md#packet-debugger-editor-qualification) in pinned Neovim and Emacs DAP clients |
| `python tools/run.py holdfast-parser scip WORKSPACE LOCK --output DIRECTORY` | guest | Export the [offline mathematical package index](../docs/tooling/tooling-protocols.md#locked-mathematical-package-index) and its exact source and generated files |
| `python tools/run.py holdfast-parser scip-check WORKSPACE LOCK DIRECTORY [--require-complete]` | guest | Recheck all SCIP bundle bytes and optionally require full authored-reference coverage |
| `python tools/run.py holdfast-parser qualify-scip-reader READER` | guest | Exercise imported definitions, references, implementations and freshness in the pinned independent SCIP reader |
| `python tools/run.py holdfast-parser qualify-remarks READER` | guest | Read [specialization decisions](../docs/tooling/tooling-protocols.md#compiler-decisions-and-performance-traces) through the pinned LLVM bitstream converter and remark counter |
| `python tools/run.py holdfast-parser bsp WORKSPACE LOCK [LOCK ...]` | guest | Serve the [locked package graph](../docs/tooling/tooling-protocols.md#locked-mathematical-package-builds) over BSP 2.1.1 stdio |
| `python tools/run.py holdfast-parser qualify-bsp-client` | guest | Run the pinned Neovim build client against successful, failed, cancelled and stale builds |
| `python tools/run.py holdfast-parser debug-simulator --qualify` | guest | Check the [packet assembly simulator](../docs/tooling/tooling-protocols.md#packet-assembly-simulator) against expected stops, registers, capability observations and fault paths |
| `python tools/run.py holdfast-parser check-arithmetic SOURCE` | guest | Replay [partial word-operation equations](../docs/tooling/elaboration-prototype.md) and audit their kernel assumptions |
| `python tools/run.py holdfast-parser check-grades SOURCE DEFINITION` | guest | Report [graded computation and type demand](../docs/tooling/elaboration-prototype.md#pure-graded-source-replay) in unified `GradedCore` (`NatExact` by default, or select `--domain`, `--infer-grades`, box/sum/dependent-pair motives). |
| `python tools/run.py holdfast-parser emit-web SOURCE FUNCTION --output MODULE.mjs` | guest | Export one [Boolean function](../docs/tooling/pure-prototype.md#boolean-web-output) after exhaustive Node execution and kernel replay |
| `python tools/run.py holdfast-parser qualify-web` | guest | Check four independent Boolean web-client tables and two corrupted output modules |
| `python tools/run.py holdfast-parser source-map SOURCE --output NEW_DIRECTORY` | guest | Export mathematical Gallina and its [generated-source map](../docs/tooling/tooling-protocols.md#generated-source-maps) for source and proof lookup |
| `python tools/run.py holdfast-parser packet-example HEX` | guest | Execute the [packet walkthrough](../docs/tooling/packet-walkthrough.md) on up to eight input bytes using the lowered C and a local C11 compiler |

Repeat `--path` to prepare multiple files in one run. Add `--check` to report
formatting findings without writing.

The test runner reports executed and skipped cases separately. It skips slow
cases by default and skips cases whose lane or toolchain is unavailable. Use
`test --slow` to include slow cases in the current lane. On Windows, run the
test command inside WSL to exercise guest and kernel cases.

Run `python tools/run.py holdfast-borrow-compare --measure` to sample the Rust
analysis in fresh compiler processes for each pinned configuration. The report
records the first invocation and five subsequent samples after a discarded
warm-up. Each sample records monotonic elapsed nanoseconds and the compiler's
raw pass times in seconds and resident memory at pass boundaries in bytes. The
processes run sequentially with uncontrolled operating-system caches. Accepted
cases still link and execute their observation tests outside the sampled runs.

### Ante borrow comparison

The comparison uses Rust nightly `nightly-2026-11-20` via rustup. To add Ante on
Linux or WSL, make Cargo and a C compiler available on PATH and prepare an
upstream checkout outside the tracked HoldFast tree.

```sh
git clone https://github.com/jfecher/ante.git /path/to/ante
git -C /path/to/ante checkout --detach 3916c257dd01e23a05564f925ea15b1f70a7435e
git -C /path/to/ante submodule update --init --recursive
python3 tools/run.py holdfast-borrow-compare --nested-rows-only --ante-checkout /path/to/ante
python3 tools/run.py test --only holdfast_borrow_comparison --require-toolchain
```

The comparison report records the Rust and Ante build identities, direct and
coincident refusals, passing rewrite observations and fixture hashes. The
behavioral case runs the default HoldFast elaborator and Rocq on the same
[nested-row trial](../docs/language/loan-analysis.md#nested-row-invalidation).

The Ubuntu ARM64 replay builds Ante with the Rust toolchain's bundled LLD
wrapper directory `lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld` on PATH,
`RUSTFLAGS=-Clink-arg=-fuse-ld=lld`, `CARGO_PROFILE_DEV_CODEGEN_UNITS=1` and
`CARGO_PROFILE_DEV_DEBUG=0`.

### Copy-service trial replay

Run this opt-in development check from Linux or WSL with a native C compiler on
PATH. Supply the local VerifiedOS Git directory and the C header from the
[frozen source-preparation recipe](https://github.com/symbiogenesis/VerifiedOS/blob/498127d6be3d1a70581ba4a9cc025c2d923e66f7/copy-service/README.md#standalone-source-preparation).

```console
python3 tools/run.py holdfast-copy-trial --verifiedos-git-dir /path/to/VerifiedOS/.git --prepared-header /path/to/prepared/include/copy_service_config.h
```

The checker reads pinned source and checks the prepared header digest. The
[caller fixture](tests/fixtures/q25bb-copy-client.c) runs through the
[frozen public ABI](tests/fixtures/q25bb-copy-client.h). A positive replay and
four compiled controls check the observed result, prefix, suffix and refusal
outputs. The JSON binds the checked inputs, compiler and native images. The
syntax check uses the target ABI declarations with the native compiler.
[Q25bb](../PLAN.md#q25bb) still requires caller proof replay, installed target
execution, measured target costs and exact-image admission.

## Validation profiles

`validate` combines the usual `gate` and `test` handoff. It runs one command at a
time and defaults to eight test workers; `--jobs N` selects another positive
worker count. The gate shares one indexed document corpus between repository
and Markdown checks. Sequential execution keeps proof and editor checks from
competing for the editor workers' time budgets.
Each run writes per-step logs under `out/validation/`. A failed or timed-out step
stops the profile and prints its log path and a bounded tail for diagnosis.

`validate --full` requires the pinned Sail and Rocq switches before qualification.
It includes slow behavioral cases, live editor interoperability, isolated
generated tests, fresh checked-parser support qualification, syntax campaigns
and elaboration/kernel replay. Syntax campaigns already include parser
qualification and the
[pure parser comparison](../docs/tooling/parser.md#pure-parser-comparison). On
Windows, the full profile runs the guest behavioral suite in WSL as a separate
step. On Linux, the local suite supplies guest coverage. The guest test step
requires the native toolchain. The
[first-slice qualification](../docs/language/first-release.md#first-slice-qualification)
defines separate executable and admission evidence.

`validate --static` runs only `typecheck` and `markdown`. The broader `gate` also
checks authored HoldFast examples through the checked parser and therefore needs the
native runtime, including WSL on Windows. The
[static CI workflow](../.github/workflows/static.yml) uses the narrower profile
on Ubuntu and Windows stock runners. It provides automatic Python and Markdown
regression checks. Hosted execution follows the
[shared workflow](../AGENTS.md#git-workflow-and-worktrees).

## WSL guest layout and tuning

When the checkout sits on a Windows drive (`/mnt/c`, `9p`/`drvfs`), the guest runner places Python virtual environments, bytecode (`PYTHONPYCACHEPREFIX`), parser caches, and compiled Rocq support `.vo` caches on persistent native storage under `/root/build` (or `VOS_BUILD_ROOT`) to avoid cross-OS filesystem overhead:

- Linked worktrees with matching [tools/pyproject.toml](pyproject.toml) and [tools/uv.lock](uv.lock) digests share a single environment under `/root/build/venvs/`, while the primary checkout keeps `/root/build/venv-linux`.
- Host probes for the [checked parser](../docs/tooling/parser.md#executable-migration-preparation) inspect the guest cache directly under `/root` without reading `/mnt/c` or importing repository Python modules.
- Host `.wslconfig` (`autoMemoryReclaim=gradual`, `sparseVhd=true`, and elevated `memory`/`vmIdleTimeout`) together with `/etc/wsl.conf` (`appendWindowsPath=false`) and low guest `vm.swappiness`/`vm.vfs_cache_pressure` preserve page and dentry caches across invocations.

## Dependency and version policy

- Use the Python minor version specified by `project.requires-python` in [tools/pyproject.toml](pyproject.toml).
- **Exact checker pins**: `dependency-groups.dev` in [tools/pyproject.toml](pyproject.toml) pins exact versions of `ty`, `ruff`, and `rumdl`, resolved with `no-build = true`, `python-downloads = "never"`, and `exclude-newer = "3 days"` in [tools/uv.lock](uv.lock).
- **Reviewed checker schemas**: [tools/ty.toml](ty.toml), [tools/ruff.toml](ruff.toml), and [tools/rumdl.toml](rumdl.toml) are validated against [tools/ty-config.schema.json](ty-config.schema.json), [tools/ruff-config.schema.json](ruff-config.schema.json), and [tools/rumdl-config.schema.json](rumdl-config.schema.json) before any checker runs.

<a id="checked-references-in-source-comments"></a>

## Checked references in source comments

Inline Markdown links in source comments and Python docstrings (`[label](target)` and `[label](target#fragment)`) are checked by `python tools/run.py check` across tracked `.py`, `.hf`, `.ml`, `.mli`, `.mll`, `.mly`, `.v`, `.c`, `.scm`, `.mjs`, `.js`, `.css`, `.yml`, and `.yaml` files. Relative paths resolve from the containing source file's directory against the Git index, and `#fragment` anchors resolve against the target Markdown document's headings and `<a id="...">` bookmarks.
