# HoldFast Playground

HoldFast is a systems programming language with ownership, borrowing, and
mathematical proofs. Its function signatures specify how arguments transfer
ownership or lend access. Contracts state what a function requires and what
it guarantees. In the Playground, edit a module and evaluate expressions
against it. The available source and proof checks depend on the mode.

## Run a HoldFast example

Open [Functions & values](index.html?example=squares#playground). The default
example includes this `Square` function, shown here as a complete small module.

```hf
module Playground;

/// Squares a natural number in a static evaluation or an ordinary call.
public const Nat Square(Nat value) => value * value;
```

In **Console**, enter `Square(7)`, choose **Result type** `Nat`, and select
**Run**. The result is `49`. Select **Compile** to see the Gallina translation
of the current module.

<a id="what-each-mode-checks"></a>

## Checking source and replaying proofs

- **Browser** translates the pure `Nat` and `bool` subset to Gallina. For
  broader examples, **Run** evaluates a sample expression and **Compile**
  shows a preview. Open **Problems** to see which proof obligations are unchecked.
- **Local compiler** checks one module and emits Gallina for supported loans,
  natural usage grades, contracts and dependent types. [Local Playground setup](tooling/playground.md#scope-and-launch)
- **Rocq replay** checks the emitted proof terms. The repository qualification
  command also audits the assumptions of its examples. [Replay a Playground proof](formal-verification/index.md#kernel-replay)

## Learn the language

- [Getting started with HoldFast](getting-started/index.md) walks you through
  writing a function, finding a counterexample, and preventing division by zero.
- [Effect system](effect-system/index.md) covers read, write, and call bounds.
- [Borrow checking](borrow-checking/index.md) covers ownership transfers, loan
  modes, and lifetimes.
- [Graded types](graded-types/index.md) covers exact, bounded, and type-only use.
- [Dependent types](dependent-types/index.md) covers length-indexed vectors and
  checked lookup.
- [Formal verification](formal-verification/index.md) covers contracts, proof
  obligations, and Rocq replay.
- [Language reference](language/reference.md) specifies syntax and semantics.
- [Documentation index](README.md) lists language, tooling, and assurance documents.
