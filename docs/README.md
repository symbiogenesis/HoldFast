# HoldFast documentation

Learn the language with examples, look up its syntax and semantics, and run the
tools that check HoldFast programs and proofs.

## Language guides

- [Borrow checking](borrow-checking/index.md) covers ownership, shared and
  exclusive loans, and when borrowed access ends.
- [Graded types](graded-types/index.md) shows how to express exact and bounded
  usage, including parameters used only in types.
- [Dependent types](dependent-types/index.md) demonstrates vectors whose
  lengths rule out invalid indices during type checking.
- [Formal verification](formal-verification/index.md) walks through contracts,
  proof obligations, and kernel replay in Rocq.

## Language

| Document | Subject |
| --- | --- |
| [Language reference](language/reference.md) | Language syntax, semantics, and tool support |
| [First-release contract](language/first-release.md) | First-release boundary, primitive semantics, module/package rules, ownership libraries, and first-slice qualification |
| [Hosted application profile](language/application-profile.md) | Hosted application semantics, host bindings, cancellation, and durable recovery |
| [Systems profile](language/systems-profile.md) | Device ownership, low-level target guarantees, artifact costs, and secret processing |
| [Core design](language/core-design.md) | Core judgments, loan and mutation rules, refinement checking, and proof obligations |
| [Surface grammar](language/surface-grammar.md) | Concrete grammar, precedence, and layout |
| [Loan analysis](language/loan-analysis.md) | Loan-end inference over explicit flow facts and checked indexed-call comparisons |
| [Language landscape](language/language-landscape.md) | Related designs for handlers, async lifecycles, ownership modes, unions, and spans |

## Toolchain and IDE

| Document | Subject |
| --- | --- |
| [Pure compiler](tooling/pure-prototype.md) | Pure checking and Gallina emission |
| [Parser](tooling/parser.md) | Native Menhir parser, Rocq-extracted pure parser, and generated syntax tests |
| [Mathematical elaborator](tooling/elaboration-prototype.md) | Generic dependent mathematics, first-class proofs, and native Rocq kernel replay |
| [Packet validator walkthrough](tooling/packet-walkthrough.md) | Run short, corrupt, and valid packets through the validator and inspect its writes and returned view |
| [Authoring tools](tooling/authoring-tools.md) | Formatting, lints, documentation, and checked edit previews |
| [Language server](tooling/lsp-prototype.md) | Language Server Protocol lifecycle, diagnostics, navigation, inlay hints, formatting, and semantic tokens |
| [Syntax highlighting](tooling/highlighting.md) | Syntax-only editor assets and independent consumers |
| [Playground contract](tooling/playground.md) | Playground architecture, local loopback transport, and the in-browser runtime on GitHub Pages |
| [HoldFast Playground](index.html) | Interactive language tour and browser playground |
| [Tooling protocols](tooling/tooling-protocols.md) | Compiler inspection API, LSP, Tree-sitter/TextMate, SARIF, SCIP, BSP, remarks/traces, DWARF, and DAP |

## Assurance

| Document | Subject |
| --- | --- |
| [Verification strategy](assurance/verification-strategy.md) | Proof boundaries, language design constraints, and research |
| [Compiler route contract](assurance/compiler-route-contract.md) | Retained compiler route and source-to-artifact correspondence contract |
| [Workflow contract](assurance/workflow-contract.md) | Release adoption and workflow comparison criteria |
| [Completion log](assurance/completion-log.md) | Landing evidence and partial qualification records for `Q25` items |

The [project plan](../PLAN.md) tracks implementation and release qualification.

## Extensions

The [extension index](extensions/README.md) links the designs for work outside
the first-release boundary.
