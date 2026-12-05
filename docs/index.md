# HoldFast Playground

HoldFast is a systems programming language with ownership, borrowing, and
mathematical proofs. Its function signatures specify how arguments transfer
ownership or lend access. Contracts state what a function requires and what
it guarantees. The Playground lets you edit HoldFast modules, evaluate
expressions, and inspect the Gallina translation used for proof checking.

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

- **Browser** checks pure `Nat` and `bool` modules and translates them to
  Gallina. Broader mathematical examples can evaluate expressions and show
  unchecked proof obligations in the preview.
- **Local compiler** checks supported loans, usage grades, contracts, and
  dependent mathematics. See the [local Playground setup](tooling/playground.md#scope-and-launch).
- **Rocq replay** is a separate command-line step. It checks the emitted proof
  terms and lets you audit their assumptions. See the [replay commands](tooling/elaboration-prototype.md#commands-and-acceptance).

## Learn the language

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
