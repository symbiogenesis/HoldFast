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

## Try a feature in the browser

Choose a link to load the source, expression and result type. Select **Run**,
then try the change in the last column.

| Example | Expression | Result | Experiment |
| --- | --- | --- | --- |
| [Indexed loops](index.html?example=iteration#playground) | `Find(Samples(), 7)` | `1` | Search for `9` in `[3, 7, 7]`. A miss returns the length, `3`. |
| [Typed errors](index.html?example=frames#playground) | `Fits(254, 1)` | `true` | Compare the errors for payloads of 255 and 256 bytes. |
| [Grid contracts](index.html?example=grid#playground) | `Offset(2, 3, 4, 8)` | `19` | Try column 8 to break the precondition. |
| [Modular arithmetic](index.html?example=modular#playground) | `Slot(6, 5, 8)` | `3` | Move 13 steps instead of 5. The destination stays the same. |
| [Guarded quantifiers](index.html?example=quantifiers#playground) | `PairCost(1, 3)` | `8` | Try items 3 and 4. Only items 0 through 3 have a price guarantee. |
| [Recursive sums](index.html?example=triangle#playground) | `SumTo(5)` | `15` | Change `(3 + 3)` to `(3 + 2)` in the `calc` block and compile to find the false step. |

For a [counterexample with the failing operands](getting-started/index.md#see-how-holdfast-prevents-division-by-zero),
load [Division and remainder](index.html?example=division#playground),
replace the guard in `Groups` with `count != 0` and select **Compile**.
**Problems** shows why `Groups(1, 0)` reaches a division by zero.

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

- The [native feature tour](tooling/feature-tour.md) shows how to check a
  span copy, find an event ordering bug, repair a proof, reuse a theorem
  across packages and inspect the bytes after a packet rejection.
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
