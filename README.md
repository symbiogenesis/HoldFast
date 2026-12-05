# HoldFast

**HoldFast** puts low-level systems code and mathematical proofs in the same
file. At calls, `move` transfers ownership, `in` lends read access, `ref` lends
write access, and `out` lends storage for initialization. A function states
what the caller must establish with `requires` and what it promises on return
with `ensures`. An update can open named invariants and must restore them on
block exit.

The first systems release is in development. Its first milestone is to prove
that the VerifiedOS packet validator returns the specified result on the
deployed executable, that its descriptors are valid before the first metadata
read and that its returned view grants only the permitted access. The release
also requires exact-executable evidence for an independent copy-service
package. The proposed hosted application profile uses the same language rules
and requires a separate comparison of its runtime and foreign bindings against
a host-native baseline. In either profile, the assurance policy specifies
which properties a build must establish and where the evidence applies.
[Release delivery](PLAN.md#holdfast-first-release-delivery) ·
[Hosted application profile](docs/language/application-profile.md) ·
[Assurance policy](docs/extensions/assurance-profiles.md#scope-and-the-governing-rule)

Try the [HoldFast Playground](https://symbiogenesis.github.io/HoldFast/) and its
guides to [borrow checking](https://symbiogenesis.github.io/HoldFast/borrow-checking/),
[graded types](https://symbiogenesis.github.io/HoldFast/graded-types/),
[dependent types](https://symbiogenesis.github.io/HoldFast/dependent-types/),
[effects](https://symbiogenesis.github.io/HoldFast/effect-system/), and
[formal verification](https://symbiogenesis.github.io/HoldFast/formal-verification/).
See the [source examples](examples/) and [language reference](docs/language/reference.md)
for syntax and tool coverage.

## Development tools

- The [pure compiler](docs/tooling/pure-prototype.md) uses a Rocq-extracted
  parser, checks `Nat` and `bool` programs, and emits Gallina. The
  [language server](docs/tooling/lsp-prototype.md) provides editor diagnostics
  for that subset, with optional mathematical proof hover and navigation in
  locked packages.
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

With the [native toolchain](tools/README.md#native-tooling) and
[checked parser support](docs/tooling/parser.md#rocq-support-prerequisite)
available, check the constants example and print its Gallina translation.
In the output, `c_StaticResult` is the square of the configured gain, 16.

```text
python tools/run.py holdfast check examples/constants.hf
python tools/run.py holdfast emit examples/constants.hf
```

To try the local compiler interactively, run
`python tools/run.py holdfast-playground` and open the URL it prints. For the
Monaco editor, prepare the bundle before starting the server.
[Browser editor setup](docs/tooling/playground.md#scope-and-launch)

See the [tool guide](tools/README.md) for commands and validation,
the [documentation index](docs/README.md) for language, tooling and assurance,
the [first-release contract](docs/language/first-release.md) for release
requirements, and [PLAN.md](PLAN.md) for progress.
