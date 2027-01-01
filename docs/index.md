# HoldFast Playground

HoldFast is a systems programming language for writing code and proofs in
the same file. You can say which data a function may change and prove what
it returns. Try a function in your browser, then change its inputs or edit
the code.

## Run a HoldFast example

Open [Functions & values](index.html?example=squares#playground). You can
also paste this short version into the editor.

```hf
module Playground;

/// Return the number multiplied by itself.
public const Nat Square(Nat value) => value * value;
```

In **Console**, enter `Square(7)` and select **Run**. The Console selects
`Nat` and the result is `49`. Select **Compile** to see the translation
into Gallina, the language of the Rocq proof assistant.
Use [New program](index.html?example=new#playground) to start a module
and **Save** to download it.

## Try a feature in the browser

Choose a link to load the source, expression and result type. Select **Run**,
then try the change in the last column.

| Example | Expression | Result | Experiment |
| --- | --- | --- | --- |
| [Indexed loops](index.html?example=iteration#playground) | `Find(Samples(), 7)` | `1` | Search for `9` in `[3, 7, 7]`. A miss returns the length, `3`. |
| [Typed errors](index.html?example=frames#playground) | `Fits(254, 1)` | `true` | Try the two `Size` suggestions. Does the payload fit before you add the header? |
| [Grid contracts](index.html?example=grid#playground) | `Offset(2, 3, 4, 8)` | `19` | Columns run from 0 to 7. Change the second argument to 8. |
| [Modular arithmetic](index.html?example=modular#playground) | `Slot(6, 5, 8)` | `3` | Move 13 steps instead of 5. The destination stays the same. |
| [Price limits](index.html?example=quantifiers#playground) | `PairCost(1, 3)` | `8` | Items 0 through 3 cost at most 5 each. Try `PairCost(3, 4)`. |
| [Recursive sums](index.html?example=triangle#playground) | `SumTo(5)` | `15` | Change `(3 + 3)` to `(3 + 2)` in the `calc` block and compile to find the false step. |

To [find a counterexample](getting-started/index.md#see-how-holdfast-prevents-division-by-zero),
load [Division & remainder](index.html?example=division#playground).
In `Groups`, change `size != 0` to `count != 0` and select **Compile**.
**Problems** shows why `Groups(1, 0)` would divide by zero.

<a id="what-each-mode-checks"></a>

## Checking source and replaying proofs

- **Browser** mode translates simple `Nat` and `bool` programs to Gallina.
  You can run sample expressions in more advanced examples. **Compile**
  shows a preview and **Problems** lists proofs the browser leaves unchecked.
- The [local compiler](tooling/playground.md#scope-and-launch) checks one
  module at a time. It can also check how a function borrows data, how often
  it uses an input and whether it meets its contract.
- To [check each proof with Rocq](formal-verification/index.md#kernel-replay),
  download the Gallina file from the local Playground.

## Learn the language

- The [native feature tour](tooling/feature-tour.md) shows how to check a
  span copy, find an event ordering bug, repair a proof, reuse a theorem
  across packages and inspect the bytes after a packet rejection.
- [Getting started with HoldFast](getting-started/index.md) walks you through
  writing a function, finding a counterexample, and preventing division by zero.
- [Effect system](effect-system/index.md) explains how to limit what a
  function can read, write or call.
- [Borrow checking](borrow-checking/index.md) shows when two functions can
  share data.
- The [graded types guide](graded-types/index.md) shows how to limit the number of
  times a function uses an input.
- The [dependent types guide](dependent-types/index.md) shows how a vector's length
  rules out invalid positions.
- [Formal verification](formal-verification/index.md) walks through a loop
  proof and shows what happens if you weaken the contract.
- [Language reference](language/reference.md) specifies syntax and semantics.
- [Documentation index](README.md) lists language, tooling, and assurance documents.
