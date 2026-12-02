# HoldFast

**HoldFast** puts low-level systems code and mathematical proofs in the same
file. At calls, `move` transfers ownership, `in` lends read access, `ref` lends
write access, and `out` lends storage for initialization. Functions state pre-
and postconditions with `requires` and `ensures`. An update can open named
invariants and must restore them on block exit.

Systems and application code share language rules. Execution profiles govern
runtime behavior. Assurance policies require evidence for named properties at
identified representations. [Assurance policy](docs/extensions/assurance-profiles.md#scope-and-the-governing-rule)

The first systems release requires exact-executable evidence for the packet
validator and an independent systems package. The hosted profile qualifies its
runtime and foreign bindings against a host-native application baseline.
[Release delivery](PLAN.md#holdfast-first-release-delivery)

Try the [HoldFast Playground](https://symbiogenesis.github.io/HoldFast/) and its
guides to [borrow checking](https://symbiogenesis.github.io/HoldFast/borrow-checking/),
[graded types](https://symbiogenesis.github.io/HoldFast/graded-types/),
[dependent types](https://symbiogenesis.github.io/HoldFast/dependent-types/), and
[formal verification](https://symbiogenesis.github.io/HoldFast/formal-verification/).
See the [source examples](examples/) and [language reference](docs/language/reference.md)
for syntax and tool coverage.

## Development tools

- The [pure compiler](docs/tooling/pure-prototype.md) uses a Rocq-extracted
  parser, checks `Nat` and `bool` programs, and emits Gallina. The
  [language server](docs/tooling/lsp-prototype.md) covers the same subset.
- The [Menhir parser](docs/tooling/parser.md) accepts a wider surface. The
  [mathematical elaborator](docs/tooling/elaboration-prototype.md) checks its
  supported constructs and emits Gallina for [Rocq](https://rocq-prover.org/) replay.
  The [model checker](tools/README.md#finite-state-model-checking) explores
  finite `machine` declarations and reports shortest invariant counterexamples.
- The [packet walkthrough](docs/tooling/packet-walkthrough.md) runs lowered C on
  valid and invalid packets and inspects the buffer and returned view. See the
  [first-slice contract](docs/language/first-release.md#first-slice-qualification)
  for production evidence.

<a id="commands"></a>

## Quick start

Use the [required Python version](tools/pyproject.toml). On Linux, use
`python3`. On Windows, the runner sends guest-only commands to WSL.

```text
python tools/run.py holdfast --help
python tools/run.py holdfast-playground
python tools/run.py validate
```

To enable the full editor in the local playground, prepare the verified Monaco
bundle once before launching it. [Browser editor setup](docs/tooling/playground.md#scope-and-launch)

See the [tool guide](tools/README.md) for commands and validation,
the [documentation index](docs/README.md) for language, tooling and assurance,
the [first-release contract](docs/language/first-release.md) for the supported
endpoint, and [PLAN.md](PLAN.md) for progress.
