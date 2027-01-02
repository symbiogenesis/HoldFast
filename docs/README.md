<!-- description: Browse HoldFast documentation by subject, from syntax, ownership and proofs to editor tools, compiler assurance and the release roadmap. -->

# HoldFast documentation

Start with the [HoldFast tutorial](getting-started/index.md) to write a
function in the browser, test an edge case, and fix a division guard.
With the native tools, [check a buffer copy](tooling/feature-tour.md),
find a bug in the order of events and repair a proof.

<a id="language-guides"></a>

<a id="language"></a>

## Syntax and semantics

| Document | Subject |
| --- | --- |
| [Language reference](language/reference.md) | Language syntax, semantics, and tool support |
| [Surface grammar](language/surface-grammar.md) | Concrete grammar, precedence, and layout |
| [Effect system](effect-system/index.md) | Read, write, and call bounds, inference, and confinement |
| [Hosted application profile](language/application-profile.md) | Proposed runtime and host bindings for applications, including cancellation and recovery |
| [Systems profile](language/systems-profile.md) | Qualification criteria for device ownership, target guarantees, executable costs, and secret processing |
| [Language landscape](language/language-landscape.md) | How other languages handle ownership, asynchronous work and incremental checks |

## Ownership and resource use

| Document | Subject |
| --- | --- |
| [Borrow checking](borrow-checking/index.md) | Ownership, loan modes, and lifetimes |
| [Graded types](graded-types/index.md) | Exact, bounded, and type-only use |
| [Core design and loans](language/core-design.md) | Core judgments, loan and mutation rules, refinement checking, and proof obligations |
| [Loan analysis](language/loan-analysis.md) | Loan-end inference over explicit flow facts and checked indexed-call comparisons |
| [Indexed windows](language/indexed-windows.md) | Check which bytes you can reuse while reading two parts of a buffer |
| [Outcome tags for loan restoration](language/loan-disclosure.md) | How much information a caller needs to restore loans after a call |

## Types and proofs

| Document | Subject |
| --- | --- |
| [Dependent types](dependent-types/index.md) | Vector lengths that rule out invalid indices |
| [Formal verification](formal-verification/index.md) | Contracts, proof obligations, and Rocq replay |
| [Mathematical elaborator](tooling/elaboration-prototype.md) | How HoldFast translates mathematical definitions and proofs for Rocq |
| [Finite-state model checking](tooling/model-checking.md) | Check every reachable transition and replay a shortest counterexample |
| [Agent proof playbook](tooling/agent-proof-playbook.md) | Interactive proof retries, profiling and clean-room verification commands |
| [Finite map replay](tooling/map-replay.md) | Compare proofs for the same shift roster with two ways of storing a map |
| [Isolated Rocq experiments](tooling/rocq-experiments.md) | Compare packet byte import, proof search and substitution through a binder |

<a id="toolchain-and-ide"></a>

## Playground and editor tools

| Document | Subject |
| --- | --- |
| [HoldFast Playground](index.html) | Interactive language tour and browser playground |
| [Playground contract](tooling/playground.md) | Playground architecture, local loopback transport, and the in-browser runtime on GitHub Pages |
| [Language server](tooling/lsp-prototype.md) | Edit pure code, inspect a proof or navigate a locked package |
| [Authoring tools](tooling/authoring-tools.md) | Formatting, lints, documentation, and checked edit previews |
| [Testing and verification](tooling/testing.md) | Unit examples, integration and property tests, expected diagnostics, proof replay and mutation analysis |
| [Offline library reference](tooling/authoring-tools.md#offline-library-reference) | Search package exports and proofs, then run the [lookup exercise](../examples/lookup/README.md) |
| [Bounded collections](tooling/bounded-collections.md) | Byte vector, ring FIFO, map and set with caller-supplied storage |
| [Ownership loops](tooling/ownership-loops.md) | Worker and publication retry checks, erasure and native comparisons |
| [Syntax highlighting](tooling/highlighting.md) | Syntax-only editor assets and independent consumers |
| [Tooling protocols](tooling/tooling-protocols.md) | How editors, debuggers and build tools exchange compiler information |
| [Compiler fact comparison](tooling/semantic-inspection.md) | Compare checked pure signatures and resolved dependencies across source revisions |

<a id="assurance"></a>

## Compiler and assurance

| Document | Subject |
| --- | --- |
| [Pure compiler](tooling/pure-prototype.md) | Pure checking and Gallina emission |
| [Parser](tooling/parser.md) | Native Menhir parser, Rocq-extracted pure parser, and generated syntax tests |
| [Verification strategy](assurance/verification-strategy.md) | Proof boundaries, language design constraints, and research |
| [Threat model](assurance/threat-model.md) | What the checks prove, what they assume and how to rerun them |
| [Compiler route contract](assurance/compiler-route-contract.md) | Evidence that the deployed program meets the source contract |
| [Packet validator walkthrough](tooling/packet-walkthrough.md) | Run short, corrupt, and valid packets through the validator and inspect its writes and returned view |

<a id="extensions"></a>

## Release and roadmap

| Document | Subject |
| --- | --- |
| [First-release contract](language/first-release.md) | Release scope, primitive operations, packages, ownership and required proofs |
| [Project plan](../PLAN.md) | Implementation and release qualification |
| [Extension designs](extensions/README.md) | First-release foundations, proposed language extensions and target profiles |
| [ArenaPlan lifetime export](assurance/arena-lifetimes.md) | Check device grants and export conservative lifetimes from a bounded HoldFast event contract |
| [Arena placement](assurance/arena-placement.md) | Check proposed offsets independently and generate a freestanding C11 consumer |
| [Device replay](assurance/device-replay.md) | Check how a driver submits and cancels a transfer while the CPU searches a buffer |
| [Workflow contract](assurance/workflow-contract.md) | Release adoption and workflow comparison criteria |
| [Completion log](assurance/completion-log.md) | Landing evidence, partial qualifications, and the completed estimates used in the plan |
