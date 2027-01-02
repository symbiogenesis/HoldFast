<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Formal Verification for Software with Examples | HoldFast -->
<!-- description: Learn formal verification for software with HoldFast examples. Trace a loop contract, try a vector proof in the Playground, and replay proofs with Rocq. -->

# Formal verification for software

How can you tell whether a loop returns the right answer for every input
it accepts? Follow the proof in HoldFast, then weaken one line of the
contract to see how a broken implementation can pass.

[Try the vector proof example](../index.html?example=dependent#playground) ·
[Trace a loop contract](#contracts) ·
[Try a weaker contract](#the-specification-gap) ·
[Replay proofs with Rocq](#kernel-replay)

<a id="what-is-formal-verification"></a>

## What is formal verification?

A test tells you what happened on the inputs you tried. Formal verification
lets you ask whether a rule holds for every case that meets your assumptions.

- A **proof** uses logic to show why the rule holds. Below, a short proof
  shows that a loop returns the right count for every allowed input.
- A **model checker** explores the states a system can reach. Try
  [weakening a safety check](../tooling/feature-tour.md#find-a-broken-event-order).
  HoldFast finds the shortest sequence in which a reader can see a request
  before it is ready.

<a id="contracts"></a>

## How function contracts generate proof obligations

Each side of a call has something to prove. The caller must meet the
condition after `requires`. Whenever the function returns normally, its
result must satisfy `ensures`. Each claim to prove is a **proof obligation**.

```hf
module LoopContracts;

public usize CountUpTo(usize limit)
    requires limit <= 8usize
    ensures result == limit
{
    var i = 0usize;
    while (i < limit)
        invariant i <= limit
        decreases limit - i
    {
        i += 1usize;
    }
    return i;
}
```

| Program point | Proof obligation |
| --- | --- |
| At the call | The limit must be at most 8. A caller can pass `3usize` but cannot pass `9usize`. |
| Before the loop | The counter starts at zero, so `i <= limit`. This rule is the loop's **invariant**. |
| After each step | Only `i < limit` lets the loop run. Adding one keeps `i <= limit` and reduces the remaining count `limit - i` by one. |
| At the return | The loop stops when `i >= limit`. The invariant still says `i <= limit`. Both can hold only if `i == limit`. |

The [full example](../../examples/proofs/DependentTypes.hf) also shows how to prove
that two expressions have the same value.

## The specification gap

The [browser tutorial](../getting-started/index.md#find-a-counterexample-and-fix-the-function)
uses a single input to expose a bug. Here the function states a guarantee
about every allowed input. What happens if that guarantee is too weak?

The intended result for input `3` is `3`. Start the local Playground and open
the URL it prints. Replace the editor contents with the complete `LoopContracts`
module above and select **Compile**. In **Console**, enter `Nat(CountUpTo(3usize))`,
set **Result type** to `Nat`, and select **Run** to get `3`.
[Local Playground setup](../tooling/playground.md#scope-and-launch)

Keep the module declaration and replace `CountUpTo` with the version below.
Select **Compile** again. The new promise says the result can be anything
up to `limit`. Returning zero always meets that promise.

```hf
public usize CountUpTo(usize limit)
    requires limit <= 8usize
    ensures Nat(result) <= Nat(limit)
{
    return 0usize;
}
```

Run the same expression again. You get `0` even though you wanted `3`.
Keep `return 0usize;` and restore `ensures result == limit`. Select
**Compile** and look for the error at `ensures` in **Problems**.

The difference between what you wanted and what you asked the compiler
to check is the [specification gap](https://danilafe.com/blog/verifiable_language/#the-specification-gap).

<a id="lemma-example"></a>

## Try a formal proof of a vector property

`Vec<Nat, 1>` describes a one-element vector of natural numbers. This example
passes `[42]` through a length-preserving function, then proves that reading
its sole element gives `42`.
[How dependent types encode vector lengths](../dependent-types/index.md)

```hf
public definition Nat PreservedValue() => At(Preserved(), FZero<0>());

public lemma SameValue()
    ensures PreservedValue() == 42
    proof
    {
        assert PreservedValue() == 42;
    }
```

1. Open
   [Dependent functions & length proofs](../index.html?example=dependent#playground)
   in the browser. In **Console**, select **Run** with `PreservedValue()` and
   result type `Nat` to get `42`.
2. Select **View 1 unchecked proof** next to the result. In **Problems**,
   select `SameValue` to find the claim in the source. The browser computed
   the value for one call. The proof still needs checking.
3. In the [local Playground](../tooling/playground.md#scope-and-launch), load
   the same example and select **Compile** to see the translation into
   Gallina, the language of the Rocq proof assistant. Change only the assertion to
   `assert PreservedValue() == 41;` and compile again. **Problems** shows the
   assertion the compiler could not establish.

<a id="kernel-replay"></a>

## Replay the proof with Rocq

Restore `assert PreservedValue() == 42;` in the local Playground. Select
**Compile**, then **Download .v** in the **Gallina** tab. In the directory
containing `playground.v`, run the following command with the repository's
[Rocq environment active](../../tools/README.md#native-tooling). Rocq checks
that the proof establishes the stated claim.

```shell
rocq c playground.v
```

To check the repository examples, run the commands below from the checkout
root. Use `python3` on Linux or in WSL. The first prints Gallina for the
module containing `CountUpTo`. The second checks a set of proofs, audits
their assumptions and independently rechecks the compiled modules.

```shell
python tools/run.py holdfast-parser elaborate examples/proofs/DependentTypes.hf
python tools/run.py holdfast-parser elaborate-qualify
```

## From one calculation to a proof for every input

In the [recursive sum example](../index.html?example=triangle#playground),
run `SumTo(5)` to get `15`. Pairing the rows of two triangles makes five
rows of six. Change `(3 + 3)` to `(3 + 2)` in the `calc` block and select
**Compile**. The browser points to the first false equality, where the
right side now totals 29.

To prove `2 * SumTo(n) == n * (n + 1)` for every natural number `n`,
use induction. Prove the rule for zero rows, then show that if it holds
for any number of rows, it also holds after adding one more. Try
[repairing a missing step](../tooling/feature-tour.md#repair-a-proof)
and replay the result in Rocq.

<a id="compiled-artifacts"></a>

## What does a proof cover in compiled software?

Rocq checks the proof about the Gallina translation. To make the same
promise about a program running on a machine, we also need to show that
the translation matches the source and that each build step preserves
the promised behavior on that machine.

For example, run the generated C for a valid packet.

```shell
python tools/run.py holdfast-parser packet-example "56 02 6B 01 11 22"
```

```text
Ok copied=2 offset=4 length=2 read=1 write=0
payload 11 22
```

The returned view starts after the four-byte header. You can read the
two payload bytes, `11 22`, but cannot write through the view.
This run checks one packet. In the [packet walkthrough](../tooling/packet-walkthrough.md),
try a short header or a bad checksum to see what changes on failure.
