# HoldFast

**HoldFast** puts low-level systems code and mathematical proofs in the same
file. At a call, `move` transfers ownership, `in` shares read access, and
`ref` lends exclusive access to initialized storage. With `out`, the callee
must initialize the storage before returning normally. A function declares
what its caller must establish with `requires` and what it guarantees on
return with `ensures`. A block that opens a named invariant must restore it
on exit.

The first systems release is in development. The FreeHold packet validator
has source-level proofs. The bounded file checker resolves the validator and
both helpers, checks their operand types and compares the parsed specification
with all five modeled exits. Rocq checks the four auxiliary definitions
and the statements of all 19 theorems. It proves that both annotated loops
make progress and checks the destination on all seven scenarios, including
the returned view on each success. Removing the theorems preserves the
computation and the 35 remaining contract statements. The file proof
connects the retained operations to the re-elaborated validator's result
and destination on every exit. Given initialized, represented spans in the
[arena model](tools/rocq/packet_resources.v), Rocq connects the destination
and returned view to their backing bytes and checks when the caller may
write again. The [Clight replay](tools/README.md#packet-clight-additions)
uses the FreeHold compiler's temporary identifiers to check length widening,
three additions, five comparisons and the selected checksum byte. The
[representation replay](tools/README.md#packet-clight-representation)
checks the expression types and span tag in a private compiler rebuild.
Given initialized spans in a CompCert block, Rocq proves that the modeled
stores preserve unrelated memory and the checksum reads the expected
packet byte after the destination scrub.
General frontend correspondence, builtin execution and the remaining
Clight operations are open.
Three properties still need proof on the deployed executable.
Descriptors must be valid before the first metadata read. The
result and destination bytes must match the contract on every exit. On
success, the returned view must grant read-only access to exactly the payload.
An independent copy-service package must then qualify its own executable.
The proposed hosted application profile shares the language rules and
requires a separate comparison of its runtime and foreign bindings against
a host-native baseline.
[Release delivery](PLAN.md#holdfast-first-release-delivery) ·
[Hosted application profile](docs/language/application-profile.md) ·
[Assurance policy](docs/extensions/assurance-profiles.md#scope-and-the-governing-rule)

Write your first function in the [HoldFast Playground](https://symbiogenesis.github.io/HoldFast/)
with the [browser tutorial](https://symbiogenesis.github.io/HoldFast/getting-started/).
Explore [borrow checking](https://symbiogenesis.github.io/HoldFast/borrow-checking/),
[graded types](https://symbiogenesis.github.io/HoldFast/graded-types/),
[dependent types](https://symbiogenesis.github.io/HoldFast/dependent-types/),
[effects](https://symbiogenesis.github.io/HoldFast/effect-system/), and
[formal verification](https://symbiogenesis.github.io/HoldFast/formal-verification/).
See the [source examples](examples/) and [language reference](docs/language/reference.md)
for syntax and tool coverage.

## Development tools

The [compiler service architecture](docs/tooling/tooling-protocols.md#compiler-service-architecture)
describes how tools reuse checked declarations across edits, share source locations
and keep editor results separate from proof and executable evidence.

- The [pure compiler](docs/tooling/pure-prototype.md) uses a Rocq-extracted
  parser, checks `Nat` and `bool` programs, and emits Gallina. The
  [language server](docs/tooling/lsp-prototype.md) provides editor diagnostics
  for that subset. Its optional modes show proof goals or
  [clause diagnostics](docs/tooling/tooling-protocols.md#standalone-clause-diagnostics)
  in standalone mathematical files and navigate to definitions in locked packages.
- The [Menhir parser](docs/tooling/parser.md) accepts a wider surface. The
  [mathematical elaborator](docs/tooling/elaboration-prototype.md) checks its
  supported constructs and emits Gallina for [Rocq](https://rocq-prover.org/) replay.
  The [model checker](tools/README.md#finite-state-model-checking) explores
  finite `machine` declarations and reports shortest invariant counterexamples.
- The [packet walkthrough](docs/tooling/packet-walkthrough.md) runs lowered C on
  valid and invalid packets and inspects the buffer and returned view. See the
  [first-slice contract](docs/language/first-release.md#first-slice-qualification)
  for the proofs and target checks required for deployment.

<a id="commands"></a>

## Quick start

For local development, install the Python minor version and uv release pinned
in the [tool manifest](tools/pyproject.toml). Run commands from the repository
root. On Linux or in WSL, use `python3` in place of `python`. On Windows, the
runner dispatches native parser and proof commands to WSL.

```text
python tools/run.py --help
```

After installing the [native toolchain](tools/README.md#native-tooling), build
[checked parser support](docs/tooling/parser.md#rocq-support-prerequisite),
check the constants example, and print its Gallina translation.

```text
python tools/run.py holdfast-parser support
python tools/run.py holdfast check examples/constants.hf
python tools/run.py holdfast emit examples/constants.hf
```

The example sets `Gain` to 4. The emitted `c_StaticResult` is 16, its square.
To try the local compiler interactively, run
`python tools/run.py holdfast-playground` and open the URL it prints. For the
Monaco editor, run `python tools/run.py holdfast-site --prepare-monaco` first.
[Browser editor setup](docs/tooling/playground.md#scope-and-launch)

See the [tool guide](tools/README.md) for commands and validation,
the [documentation index](docs/README.md) for language, tooling and assurance,
the [first-release contract](docs/language/first-release.md) for release
requirements, and [PLAN.md](PLAN.md) for progress.
