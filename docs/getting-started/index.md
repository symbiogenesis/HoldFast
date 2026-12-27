<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: HoldFast Tutorial | Write and Check Your First Function -->
<!-- description: Learn HoldFast programming in your browser. Write a Boolean function, find a counterexample, and see how the compiler prevents division by zero. -->

# Getting started with HoldFast

Can you pack 17 items into full boxes of five with nothing left over?
In this tutorial you'll write a HoldFast function to answer that question,
find a bug with a single test, and see how the compiler checks arithmetic.
Everything runs in your browser.

[Open the division example](../index.html?example=division#playground) ·
[See the arithmetic rules](../language/reference.md#expressions-and-operators)

## Run your first HoldFast expression

Open **Division & remainder** in the Playground. The editor contains a
module called `Grouping`. In **Console**, enter `Groups(count: 17, size: 5)`,
set **Result type** to `Nat`, and select **Run**. You should see `3`.

`Nat` means a natural number, including zero. The labels `count` and `size`
name the arguments. You can leave them out when passing the values in order.

In **Browser** mode, move the `count` slider to 20 and select **Run**.
Now you can fill four boxes. Type `17` back into the `count` field, choose
`Leftover` in the function list and select **Run**. The Console keeps both
arguments, so you can see how many of the original 17 items remain.
You can also enter any of these calls directly.

| Expression | Result type | Result | Meaning |
| --- | --- | --- | --- |
| `Groups(17, 5)` | `Nat` | `3` | Three full boxes |
| `Leftover(17, 5)` | `Nat` | `2` | Two items left over |
| `Groups(17, 0)` | `Nat` | `0` | A box of size zero holds nothing |
| `Leftover(17, 0)` | `Nat` | `17` | All 17 items remain |

## Write a function that returns a Boolean

Suppose the packing rule requires a positive box size and no leftover items.
Start by checking the leftovers. Append this first attempt after `Main` in
the editor so the function can call `Leftover` from the same module.

```hf
public bool FitsExactly(Nat count, Nat size) => Leftover(count, size) == 0;
```

`bool` is the result type. The expression after `=>` compares the leftover
count with zero using `==`. Select **Compile**, then switch to **Console** and
change **Result type** to `bool`. Run `FitsExactly(15, 5)` to get `true` and
`FitsExactly(17, 5)` to get `false`.

## Find a counterexample and fix the function

Try `FitsExactly(0, 0)`. The result is `true`. When the box size is zero,
`Leftover` returns the original count, which is also zero in this test.
The function passed the type checks but missed the positive-size rule.

Replace your definition with this one. The `&&` operator requires both
conditions to hold. Since `size` is a natural number, `size != 0` means
it must be positive.

```hf
public bool FitsExactly(Nat count, Nat size) =>
    size != 0 && Leftover(count, size) == 0;
```

Run `FitsExactly(0, 0)` again. It now returns `false`. What about
`FitsExactly(0, 5)`? It returns `true` because the size is valid and there
are no items left over.

## See how HoldFast prevents division by zero

Find `Groups` near the top of the editor. The guard `if (size != 0)` makes
it safe to evaluate `count / size` inside that branch. The `else` branch
returns zero without dividing.

Change just that guard to `if (count != 0)` and select **Compile**.
**Problems** reports `Nat division requires proof of a nonzero divisor`.
In Browser mode it also shows the [counterexample](../tooling/playground.md#browser-behavior)
`Groups(1, 0)`. With one item and a box size of zero, `count != 0` is
true and `size != 0` is false. The function would try to divide 1 by 0.

Select **Try this input** in **Problems**. The Console fills in
`Groups(1, 0)` and sets **Result type** to `Nat`. Restore `size != 0` in
the editor and compile again. The **Gallina** tab shows the translated
module. Return to **Console** and select **Run**. The same input now
reaches the `else` branch and returns `0`.
[Division and remainder checks](../tooling/pure-prototype.md#natural-division-and-remainder)

## What did the compiler establish?

The browser checked that the division has a nonzero divisor. It accepted
both versions of `FitsExactly` because both return a Boolean. To check a
rule about which Boolean a function must return, you can state a
[postcondition with `ensures`](../language/reference.md#contracts).
The [formal verification guide](../formal-verification/index.md) shows how
to check supported contracts locally and replay proofs in Rocq.

For another arithmetic exercise, save your edits using **Tools** and open
[Natural subtraction](../index.html?example=subtraction#playground). With
result type `Nat`, compare `Remaining(12, 5)` and `Remaining(5, 8)`. The
results are `7` and `0` because `Nat.SaturatingSub` stops at zero.
To see how a type can rule out an invalid index, try
[dependent types and safe vector indexing](../dependent-types/index.md).
