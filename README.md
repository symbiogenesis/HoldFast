# HoldFast

**HoldFast** is a programming language for writing low-level systems code and
mathematical proofs in the same file. At a call site, `move` transfers ownership,
`in` lends read access, `ref` lends writable access, and `out` lends storage for
initialization.
Functions state preconditions and postconditions with `requires` and
`ensures`. Named invariants can be opened for an update and must hold again
when the block exits.

Systems and application code share the same language rules. An execution profile
defines the permitted runtime behavior. An assurance policy defines which
properties require evidence, and each result identifies the representation it
covers. [Assurance policy](docs/extensions/assurance-profiles.md#scope-and-the-governing-rule)

The first systems release requires evidence for the exact executable built from
each of two clients, the packet validator and an independently authored systems
package. The hosted application profile requires qualification of its runtime and
foreign bindings and a comparison with a host-native application.
[Release delivery](PLAN.md#holdfast-first-release-delivery)

Try the [HoldFast Playground](https://symbiogenesis.github.io/HoldFast/) and its
guides to [borrow checking](https://symbiogenesis.github.io/HoldFast/borrow-checking/),
[graded types](https://symbiogenesis.github.io/HoldFast/graded-types/),
[dependent types](https://symbiogenesis.github.io/HoldFast/dependent-types/), and
[formal verification](https://symbiogenesis.github.io/HoldFast/formal-verification/).
Browse the [authored examples](examples/) for more HoldFast source. The
[language reference](docs/language/reference.md) describes the surface syntax and
marks the boundaries between the development tools and the language design.

## Development tools

- The [pure compiler](docs/tooling/pure-prototype.md) parses `Nat` and `bool`
  programs with a Rocq-extracted parser, typechecks them, and emits Gallina. The
  [language server](docs/tooling/lsp-prototype.md) provides editor feedback
  for that subset.
- The [Menhir parser](docs/tooling/parser.md) recognizes a wider surface. The
  [mathematical elaborator](docs/tooling/elaboration-prototype.md) checks
  supported constructs and emits Gallina for replay by
  [Rocq](https://rocq-prover.org/).
- The [packet validator walkthrough](docs/tooling/packet-walkthrough.md)
  runs the lowered C for valid and invalid packets and inspects the resulting
  buffer and returned view. The [first-slice contract](docs/language/first-release.md#first-slice-qualification)
  defines the evidence required for the production artifact.

<a id="commands"></a>

## Quick start

Run `python tools/run.py` on Windows or `python3 tools/run.py` on Linux
with the [required Python version](tools/pyproject.toml). The runner dispatches
guest-only commands to WSL on Windows.

```text
python tools/run.py holdfast --help
python tools/run.py holdfast-playground
python tools/run.py validate
```

See the [tool guide](tools/README.md) for commands and validation profiles.

The [documentation index](docs/README.md) links the language, tooling, and
assurance contracts. The [first-release contract](docs/language/first-release.md)
defines the supported endpoint, and [PLAN.md](PLAN.md) tracks progress toward it.
