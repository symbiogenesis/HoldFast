<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: HoldFast Tutorial | Write and Check Your First Function -->
<!-- description: Learn HoldFast programming in your browser. Write a Boolean function, find a counterexample, and see how the compiler prevents division by zero. -->

# Getting started with HoldFast

Can you pack 17 items into boxes of five with nothing left over?
Write a function to find out, catch a bug with one test and see how
HoldFast prevents division by zero. Everything runs in your browser.

## Run your first HoldFast expression

Open [Division & remainder](../index.html?example=division#playground) in
the Playground. The editor shows a module called `Grouping`. In **Console**,
select **Run** to try `Groups(count: 17, size: 5)`. The result is `3`.

The **Result type** is `Nat`, a whole number from zero up. You can leave out
the labels `count` and `size` if you pass the values in order.

Move the `count` slider to 20 and select **Run**. Now you can fill four
boxes. Set `count` back to 17, choose `Leftover` in the **Function** list
and select **Run**. The Console keeps both numbers. Two items remain.

You can also enter these calls directly. Try a box size of zero.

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

The expression after `=>` uses `==` to compare the leftover count with
zero. Its result is a Boolean (`true` or `false`).

Select **Compile**, return to **Console** and choose `FitsExactly` in
**Function**. The Console keeps the packing arguments and selects `bool`
for you. Set `count` to 15 and `size` to 5, then run the call to get
`true`. You can also type `FitsExactly(17, 5)` directly. It returns `false`.

Select **Keep draft in this tab** to preserve your edits across a reload.
Choose **Restore** when you return, or use **Save** to download
`playground.hf` before closing the tab.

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
It also shows a counterexample, `Groups(1, 0)`. The new guard lets one
item through even when the box size is zero. The function would divide 1 by 0.

Select **Try this input** in **Problems**. The Console fills in
`Groups(1, 0)` and sets **Result type** to `Nat`. Restore `size != 0` in
the editor and compile again. Return to **Console** and select **Run**.
The same input now reaches the `else` branch and returns `0`.

## What did the compiler establish?

The browser checked that `Groups` can divide safely. It accepted both
versions of `FitsExactly` because both return a Boolean and we never told
it which answer the packing rule requires. You can write that promise
with `ensures`. The [formal verification guide](../formal-verification/index.md)
shows how to check a promise with the local compiler and the Rocq proof assistant.

Select **Save** to download your corrected program. Then
open [Natural subtraction](../index.html?example=subtraction#playground). With
result type `Nat`, compare `Remaining(12, 5)` and `Remaining(5, 8)`. The
results are `7` and `0` because `Nat.SaturatingSub` stops at zero.
To see how a type can rule out an invalid index, try
[dependent types and safe vector indexing](../dependent-types/index.md).

## Start your own module

Select [New program](../index.html?example=new#playground). The starter
defines `Double`. Try `Double(3)`, then change both the name and the
calculation by replacing the source with this module.

```holdfast-check
module Demo;

/// Triples the input.
public Nat Triple(Nat value) => value * 3;

// expect Nat Triple(4) => 12
```

After the check, choose `Triple`, set `value` to 4 and select **Run**. You
should see `12`. To keep going locally, follow the
[setup guide](../../tools/README.md#native-tooling). Select **Save** and put
the new `playground.hf` in the repository root. From there,
[evaluate the same call](../tooling/pure-prototype.md#try-the-prototype).
Use `python3` on Linux or in WSL.

```console
python tools/run.py holdfast eval playground.hf "Triple(4)"
```
