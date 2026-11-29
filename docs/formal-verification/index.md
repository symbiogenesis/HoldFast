<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: Formal Verification for Software with Examples | HoldFast -->
<!-- description: Learn formal verification for software with HoldFast examples. Trace a loop contract, try a vector proof in the Playground, and replay proofs with Rocq. -->

# Formal verification for software

Formal verification establishes that software or a model of it satisfies a precise
specification under stated assumptions. In HoldFast you can write a function
contract, see what must be proved, and replay the generated proof in Rocq.

[Try the vector proof example](../index.html?example=dependent#playground) ·
[Trace a loop contract](#contracts) ·
[Replay proofs with Rocq](#kernel-replay)

<a id="what-is-formal-verification"></a>

## What is formal verification?

A specification says which behaviors are allowed. A formal verification result
states a property, the program or model it applies to, and the assumptions it uses.
For example, a safety property can say that every read stays within a buffer. A
functional correctness property can say that a function returns the declared answer
for every input that meets its precondition.

Deductive verification uses logical reasoning about the program to establish those
properties. Model checking can explore reachable states of a model to check that a
property holds throughout the explored state space. Tests run selected inputs
against an implementation and provide execution evidence.
[TLA+ model checking and proof tools](https://lamport.azurewebsites.net/tla/tools.html)

<a id="contracts"></a>

## How function contracts generate proof obligations

A proof obligation is a claim the checker has to establish at a particular program
point. In this example, `requires` is the caller's precondition and `ensures` is
the function's postcondition. The loop invariant supplies a fact at each iteration
and the decreasing measure gives a bound on progress.
[HoldFast contract rules](../language/reference.md#contracts)

```hf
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
| At the call | A caller can establish the precondition for `CountUpTo(3usize)`. A call with `9usize` violates the stated bound. |
| At the loop | Initially `0 <= limit`. Each iteration starts with `i < limit`, so incrementing `i` preserves `i <= limit` and reduces the nonnegative distance `limit - i` by one. |
| At the return | The loop guard is false, so `i >= limit`. The invariant supplies `i <= limit`. Together they yield `result == limit`, giving `3` for the example call. |

The full module also shows equality proofs and indexed types.
[HoldFast source for `CountUpTo`](../../examples/dependent.hf)

<a id="lemma-example"></a>

## Try a formal proof of a vector property

`Vec<Nat, 1>` is the type of a one-element vector of natural numbers. The linked
example constructs `[42]`, passes it to a function whose input and return types
share a length index, and reads its only element. The type records the length and
the lemma states the value read from the result.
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
   in the hosted Playground. Select **Evaluate** for `PreservedValue()`. The
   console returns `42`.
2. Select **Compile**. The browser displays
   `Unchecked proof obligations for SameValue.` It can evaluate the expression and
   preview the module. Proof checking uses the native mathematical elaborator.
3. In the [local Playground](#kernel-replay), select the same example and compile
   to see generated Gallina. Change only the assertion to
   `assert PreservedValue() == 41;`. The native checker refuses the false
   assertion.

<a id="kernel-replay"></a>

## Replay the proof with Rocq

The elaborator translates supported HoldFast programs and their proofs into
Gallina, the language of the Rocq proof assistant. The Rocq kernel checks that the
generated proof term has the type corresponding to the theorem. The HoldFast
qualification run also checks the assumptions used by the generated proofs.
[Rocq reference manual](https://rocq-prover.org/doc/v9.0/refman/index.html)

To open the native editor, run the Playground command from the repository root and
open the printed loopback URL. Use `python3` on Linux.
[Native Playground setup](../tooling/playground.md#scope-and-launch)

```shell
python tools/run.py holdfast-playground
```

To inspect generated Gallina for the checked-in mathematical example, run
`elaborate`. To independently replay the repository's mathematical examples,
including the loop example above, run `elaborate-qualify`. It uses the locked Rocq
toolchain to compile the generated Gallina, audit assumptions, and recheck the
compiled modules.
[Elaboration and kernel replay commands](../tooling/elaboration-prototype.md#commands-and-acceptance)

```shell
python tools/run.py holdfast-parser elaborate examples/dependent.hf
python tools/run.py holdfast-parser elaborate-qualify
```

<a id="compiled-artifacts"></a>

## What does a proof cover in compiled software?

Kernel replay checks theorems about the elaborated Gallina terms. A theorem about
an executable needs a checked connection from the source contracts to the behavior
of that exact image, under the specified representations, entry conditions, and
platform assumptions. For example, the CompCert compiler theorem concerns its
defined source and assembly representations. HoldFast's proposed release adds
obligations for the language frontend, capability-aware lowering, and the linked
machine image.
[CompCert semantic preservation](https://compcert.org/man/manual001.html) ·
[HoldFast source-to-image obligations](../assurance/verification-strategy.md#compiler-and-evidence-obligations)

The packet validator walkthrough shows what those levels of evidence look like in
practice. The command below runs generated C for a valid packet. The reported view
begins at offset `4`, spans two bytes, and exposes `11 22` with read permission.
[Run the packet validator walkthrough](../tooling/packet-walkthrough.md)

```shell
python tools/run.py holdfast-parser packet-example "56 02 6B 01 11 22"
```

```text
Ok copied=2 offset=4 length=2 read=1 write=0
payload 11 22
```

The release contract records the evidence available for this example and the
remaining obligations for the target executable. The
[borrow checking guide](../borrow-checking/index.md) explains the permissions
behind the returned view.
[Packet validator qualification](../language/first-release.md#first-slice-qualification)
