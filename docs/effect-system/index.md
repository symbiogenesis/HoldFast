<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- seo-title: How the HoldFast Effect System Checks Reads, Writes and Calls -->
<!-- description: Learn how HoldFast checks read, write, and call bounds across functions and packages, with examples of inference, named effect sets, and confinement. -->

# Effect system in HoldFast

An effect bound tells you what a function may read, write or call.
HoldFast checks the function and the work it delegates to helpers.

[Try the native checker](#try-the-native-checker) ·
[Open the Playground](../index.html#playground)

## Read, write, and call bounds

Use `~>` after the parameter list to say which effects you allow.
A function can do less than its bound permits.

| Entry | Allows |
| --- | --- |
| `reads(input)` | Read the caller's data through `input`. |
| `writes(destination)` | Write or read `destination`. Add `!reads(destination)` to forbid reading it. |
| `calls(step)` | Call the function or callback `step`. Any reads and writes still need their own permissions. |
| `none` | No effects visible to the caller. The function can still call a pure helper. |

Writing a new value counts as a write even if you restore the old value
before returning. Adding to a value with `+=` also counts as a read.
To promise a particular final value, use `ensures`.

The [argument mode](../borrow-checking/index.md#loan-modes) grants access.
The effect bound can restrict that access. For instance, adding
`writes(input)` cannot make a read-only `in` argument writable.

## Follow effects through helpers

Both arguments to `CopyValue` use `ref`. How can callers tell which one
might change? Look at the line beginning with `~>`.

```hf
module EffectCopy;

private u32 Inspect(ref u32 value) => value;

private Unit Store(ref u32 target, u32 value)
{
    target = value;
    return;
}

public bool CopyValue(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
{
    let value = Inspect(ref input);
    Store(ref destination, value);
    return true;
}
```

Only `destination` may change. The checker sees that `Inspect` reads
`value` and `Store` writes `target`. At the calls in `CopyValue`, those
names stand for `input` and `destination`. The checker can work this out
from the private helpers even though neither declares a bound.

The same idea applies to callbacks. If a helper calls `visit`, directly
or through another helper, that counts as `calls(visit)`. Passing it to
a helper that ignores it adds no call.

## Name and confine effects

Name a set with `effect Name = ...;` and combine sets with `|`.
Inside a function, `effect (...) { ... }` limits the enclosed code.
Use `!` to forbid a read, write, call, or named set.

Suppose every call to `RawStep` must go through `ReviewedStep`.
Use `canceled by` to make that exception, then forbid `RawCalls` inside
the block.

```hf
module EffectConfinement;

public Nat RawStep(Nat code) ~> none => code;
public Nat ReviewedStep(Nat code) ~> calls(RawStep) => RawStep(code);

effect RawCalls = calls(RawStep) canceled by calls(ReviewedStep);

public Nat UseReviewedStep(Nat code) ~> calls(ReviewedStep)
{
    effect (!RawCalls)
    {
        return ReviewedStep(code);
    }
}
```

`RawStep` and `ReviewedStep` return the same value. Even so, the checker
rejects a direct call to `RawStep` inside the block. It also catches a
helper that calls `RawStep` without going through `ReviewedStep`. The
exception applies only to the call. Any reads or writes would still count.

## Testing with explicit providers

What if a database stores an event but the reply gets lost? In the proposed
[recovery test](../language/application-profile.md#testing-recovery-across-providers),
the caller must recover the event without storing it twice.

The test swaps the database for an in-memory store. The caller still
declares `calls(append, recover)`. If a helper reaches the live database
by mistake, the effect check catches it even when the result looks right.

## Try the native checker

Start the local Playground and open the URL it prints. The **Local compiler**
label confirms you are using the native checker. Paste the complete
`EffectCopy` module above and select **Compile**. Remove `reads(input),` from
`CopyValue`'s bound and compile again. The checker reports the uncovered read
of `input` through `Inspect`. [Local Playground setup](../tooling/playground.md#scope-and-launch)

Load the complete `EffectConfinement` module and compile it. In
`UseReviewedStep`, change the bound to `~> calls(ReviewedStep, RawStep)` and
replace `ReviewedStep(code)` inside the block with `RawStep(code)`. The
`!RawCalls` prohibition still rejects that direct call.

To try the same check from the repository root, save the first module as
`effect-copy.hf` and run the first command. The second command runs the
release qualification cases, including the copy service and a caller in a
separate locked package. Use `python3` on Linux or in WSL.

```shell
python tools/run.py holdfast-parser elaborate effect-copy.hf
python tools/run.py holdfast-parser check-release-effects
```

In a release package, every exported runtime function publishes a bound.
If you widen it, callers in other packages may need wider bounds too.
See [package effect contracts](../language/first-release.md#package-effect-contracts)
for the rules and [the copy service](../../examples/copy_service.hf)
for an example.

## Release boundary

The first release covers synchronous calls with a fixed set of allowed
effects. Its core excludes allocation. [Effect handlers and asynchronous
work](../extensions/handlers-async.md) are proposed extensions.
