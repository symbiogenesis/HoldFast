# HoldFast

HoldFast is a systems programming language that lets you write code and
mathematical proofs in the same file. You can specify which data a function
may change and prove what it returns.

The [first release](#release-status) is in development.
You can [try HoldFast in your browser](https://symbiogenesis.github.io/HoldFast/)
without installing anything.

## Quick start

You have 17 items and each box holds five. How many boxes can you fill?

1. Open the [division example in the Playground](https://symbiogenesis.github.io/HoldFast/?example=division#playground).
2. In **Console**, select **Run**. The example calls `Groups(17, 5)` and
   returns `3`. Its result type is `Nat`, a whole number including zero.
3. Choose `Leftover` in the Console's function list and select **Run** again.
   It keeps the same arguments, so `Leftover(17, 5)` returns `2`.

In `Groups`, the check `size != 0` prevents division by zero. Change it to
`count != 0` and select **Compile**. The compiler rejects the change because
`size` could still be zero. In **Problems**, select **Try this input** to
save `Groups(1, 0)` in the Console. Restore `size != 0`, compile again and
run that call. You get `0`.

The [browser tutorial](https://symbiogenesis.github.io/HoldFast/getting-started/)
shows how to write and test your own packing rule. Use **Save** to download
your source or **New program** to start a module of your own.

## Who can change the data?

This call comes from the [FreeHold packet validator](examples/first_slice.hf).

```hf
let outcome = PrepareAndValidatePacket(ref dst, in pkt);
```

The validator can read and write the destination buffer (`ref dst`). It can
only read the packet (`in pkt`). The [argument modes](docs/language/reference.md#loans-and-parameter-modes)
also let a caller provide storage for a new value (`out`) or transfer
ownership of an existing one (`move`).

## What does the function guarantee?

A function's [contract](docs/language/reference.md#contracts) states what
must be true when you call it (`requires`) and what it promises on return
(`ensures`). The validator needs a readable packet and a destination it can
read and write. The [packet walkthrough](docs/tooling/packet-walkthrough.md)
shows what happens to the destination.

- The validator leaves the destination unchanged if the packet is shorter
  than four bytes, the destination is shorter than eight bytes or the two
  buffers overlap.
- Once those checks pass, the validator clears the first eight bytes. They
  stay clear if the magic byte, flags, payload length or checksum is wrong.
- On success the validator copies the header and payload, fills the rest
  of those eight bytes with zeros and returns a read-only view of the payload.

To find the next packet, advance the input by `4 + CopiedBytes`. Close the
view before reusing the destination, even if the payload is empty.

<a id="commands"></a>

## Run locally

Install the exact Python version in the [tool manifest](tools/pyproject.toml).
From the repository root, check which tools and accounts the runner can use.
Use `python3` on Linux or inside WSL. On Windows, the runner uses WSL for
the native parser and proof tools.

```text
python tools/run.py doctor
```

Follow the [native setup guide](tools/README.md#native-tooling) for the
missing prerequisites, including the pinned uv release. Build the
[parser](docs/tooling/parser.md#rocq-support-prerequisite), then run the
same [packing functions](examples/basics/Expressions.hf) as in the browser.

```text
python tools/run.py holdfast-parser support
python tools/run.py holdfast check examples/basics/Expressions.hf
python tools/run.py holdfast eval examples/basics/Expressions.hf "Groups(17, 5)"
python tools/run.py holdfast eval examples/basics/Expressions.hf "Leftover(17, 5)"
```

Expect `3` and `2`. To repeat the repair exercise, save the Division example
as `playground.hf` in the repository root. In `Groups` alone, change
`size != 0` to `count != 0`. Run `python tools/run.py holdfast check playground.hf`
to locate the unsafe division. Restore the guard, then run
`python tools/run.py holdfast eval playground.hf "Groups(1, 0)"` to get `0`.

### Check a program or verify a proof

Use `check` for the [pure subset](docs/tooling/pure-prototype.md) and
`eval` for one closed expression. Translate the [constants example](examples/basics/Constants.hf)
to Gallina, the language of the [Rocq proof assistant](https://rocq-prover.org/).

```text
python tools/run.py holdfast check examples/basics/Constants.hf
python tools/run.py holdfast emit examples/basics/Constants.hf
```

Look for `c_StaticResult` in the output. The compiler squares `Gain` (4)
at compile time, so the result is 16.

The [arithmetic module](stdlib/math/arithmetic/Arithmetic.hf) proves that a cell at
`row * width + column` fits in a grid whenever both coordinates are in
bounds. It also proves that dividing the offset by the width recovers
the row and taking the remainder recovers the column. Use
[`verify`](docs/tooling/testing.md#verify-claims) to replay the proofs for
all valid inputs. For a machine-readable report, use
[`audit`](docs/tooling/authoring-tools.md#compiler-commands-and-publication).

```text
python tools/run.py holdfast verify stdlib/math/arithmetic/Arithmetic.hf
```

Pass any of these files to `holdfast verify` to check another proof.

| To prove | Source |
| --- | --- |
| Splitting a triangular sum at any point gives two smaller sums and a rectangle | [Induction on the sum of two arguments](stdlib/math/arithmetic/TriangularNumbers.hf) |
| Counting a partial row and all remaining full rows agrees with multiplication and addition | [Induction on two counters](examples/proofs/RowWalk.hf) |
| Two items cost at most twice the price limit, given a bound on every valid item | [Guarded universal claims](examples/proofs/Quantifiers.hf) |
| Reducing a rolling checksum at each step preserves the final remainder | [Modular arithmetic](stdlib/math/arithmetic/NumberTheory.hf) |

For an example of reusing a proof across packages, see how the
[packing client](docs/tooling/elaboration-prototype.md#divisibility-and-packing)
uses a quotient and remainder supplied by a theorem. The
[shift roster](docs/tooling/elaboration-prototype.md#finite-maps) updates
two ranges and proves every other hour keeps its assignment.

To use the [local Playground](docs/tooling/playground.md#scope-and-launch),
run `python tools/run.py holdfast-playground` and open the URL it prints.
For the Monaco editor, run `python tools/run.py holdfast-site --prepare-monaco`
before starting the Playground.

## Use the standard library

The [standard library](stdlib/README.md) includes ranges, checked arithmetic,
byte order, UTF-8 slices and bounded collections. Use
[equal ranges](stdlib/sequences/sorted-ranges/README.md) to find every occurrence of a sorted
byte or a [Fenwick tree](stdlib/collections/fenwick-tree/README.md) to maintain a histogram
and select its median in caller-supplied storage.

The [mathematical packages](stdlib/README.md#mathematical-models-and-proofs)
let you prove [FIFO order and work bounds](stdlib/math/queues/README.md),
[longest-prefix routing](stdlib/math/tries/README.md) and
[matrix transformations](stdlib/math/matrices/README.md).
Packages use explicit imports. For example, the [encoding client](examples/library-clients/encoding/Encoding.hf)
uses `Core.Values` to chain two checked additions and preserve the first error.

From the repository root, lock that client with its library dependencies
and check their proofs together.

```console
python tools/run.py holdfast-parser lock-package . encoding v1 --output encoding.lock
python tools/run.py holdfast-parser check-assurance . encoding.lock --preset safe --replay-rocq
```

## Test a package

Run the [example suite](holdfast.tests.toml) with the native tools.
The last command changes one operation at a time in memory to see
which mistakes the tests and proofs catch.

```console
python tools/run.py holdfast test
python tools/run.py holdfast verify
python tools/run.py holdfast test --mutation
```

The [sender](examples/testing/dispatch/Dispatch.hf) promises to stay silent offline.
The proof catches a change that sends while offline. A unit test catches
a different mistake, sending while online before the queue is ready.
A property checks all four combinations and a linked client checks
the order of delivery.

To try your own examples, put public Boolean functions named `Test…` or
`Property…` in a HoldFast source file and pass its path to
`python tools/run.py holdfast test`. The [testing guide](docs/tooling/testing.md)
shows how to replay a failure, check a compiler rejection and run a suite
in CI.

## Plan scratch memory

The [scheduling example](examples/memory/ArenaLifetimes.hf) covers a transfer that
can finish late after cancellation. [Export its lifetimes](docs/assurance/arena-lifetimes.md)
to [ArenaPlan](https://github.com/symbiogenesis/ArenaPlan), then
[check the offsets](docs/assurance/arena-placement.md) and generate a
freestanding C11 header. You can also check the supplied layout without
installing a planner. Rocq checks coverage of the declared scenarios and
the placement and access rules. The device still has to obey that schedule.

## Development tools

| Tool | What it does |
| --- | --- |
| [Pure compiler](docs/tooling/pure-prototype.md) | Checks and translates simple programs that use natural numbers (`Nat`) and Booleans (`bool`). |
| [Language server](docs/tooling/lsp-prototype.md) | Reports errors in your editor. It can also show proof goals, explain [failed checks](docs/tooling/tooling-protocols.md#standalone-clause-diagnostics) or [search a locked package](docs/tooling/lsp-prototype.md#navigating-the-locked-sources) by name, signature and contract. |
| [Menhir parser](docs/tooling/parser.md) | Reads more of the language than the pure compiler can check. |
| [Mathematical elaborator](docs/tooling/elaboration-prototype.md) | Translates supported definitions and proofs into Gallina for Rocq to check. |
| [Model checker](docs/tooling/model-checking.md#finding-states-and-deadlocks) | Finds a shortest path to a requested state, rule violation or deadlock in a finite model. An [observer](docs/tooling/model-checking.md#checking-every-edge) can run the implementation and compare its replies and state with the model. |
| [Offline library search](docs/tooling/authoring-tools.md#search-by-signature-and-contract) | Finds operations and proofs by type, argument mode, effect and contract in the installed reference. |
| [Lowering comparison](docs/tooling/semantic-inspection.md#compare-retained-lowerings) | Locates changes to generated C, calls, representations and erased proofs across two source revisions. |

To explore the library from a checkout with the native tools installed,
run `python tools/run.py holdfast-parser build-reference out/library`.
Open `out/library/reference/index.html` for [quick guides](docs/tooling/authoring-tools.md#quick-guides)
on ownership, contracts, proofs, errors and traps. Choose **Try a signature**.
Remove `requires:forall` to see why the [linear search](stdlib/sequences/byte-sequences/Search.hf)
can also take unsorted input. Add `--replay-rocq` when building the
reference to check the proofs. The same build creates a
[lookup project](examples/lookup/README.md#try-it-from-a-checkout).
Run `python tools/run.py holdfast test out/library` to try two searches
in C and check the caller's proofs. Remove one guarantee from the search
library to see why the caller needs it even when both searches still work.

### GitFanout

Use Git 2.53 or newer and the [pinned Python](tools/pyproject.toml).
Run `python tools/run.py worktree list --json` to prepare the verified
cache for offline workers. Use `python tools/run.py worktree` to provision
checkouts and `python tools/run.py fanout` to integrate them. Use `python3`
on Linux and in WSL. The [workflow guide](tools/fanout.md) covers the pin,
guest outputs, candidate validation and recovery.

## Release status

Rocq has checked that the [packet validator](examples/first_slice.hf) meets
[its source contract](docs/language/first-release.md#first-slice-qualification).
The [memory proof](tools/rocq/packet_resources.v) shows when the caller can
write to the destination again. After a failure the caller can write
immediately. After success the caller must close the last read-only view first.

The [Clight proof](tools/README.md#packet-compiler-instance) covers all five
returns in the compiler's model of C, given the specified memory layout,
function definitions and behavior of external calls. Separate
[development tests and proofs](tools/README.md#protected-packet-histories)
follow compiled instructions for nine calls and one rejected descriptor.

The [deployed executable](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
still needs proof that the installed caller, compiler and machine meet
those assumptions. For every allowed call, the proof must establish that both
buffer descriptions are valid before the program reads them, that the result
and destination bytes match the contract, and that success grants read-only
access to exactly the payload.

The [first release](docs/language/first-release.md#qualification) also
requires independent evidence for the [copy service](PLAN.md#independent-copy-service-trial).
The proposed [hosted application profile](docs/language/application-profile.md)
uses the same language rules. Its runtime and library bindings need a
separate comparison with a native application.

## Learn more

- [Source examples](examples/README.md) and [language reference](docs/language/reference.md)
- [Borrow checking](https://symbiogenesis.github.io/HoldFast/borrow-checking/),
  [graded types](https://symbiogenesis.github.io/HoldFast/graded-types/),
  [dependent types](https://symbiogenesis.github.io/HoldFast/dependent-types/),
  [effects](https://symbiogenesis.github.io/HoldFast/effect-system/) and
  [formal verification](https://symbiogenesis.github.io/HoldFast/formal-verification/)
- [Tool guide](tools/README.md) and [compiler architecture](docs/tooling/tooling-protocols.md#compiler-service-architecture)
- [Threat model](docs/assurance/threat-model.md) and [agent proof-authoring playbook](docs/tooling/agent-proof-playbook.md)
- [Proof requirements](docs/extensions/assurance-profiles.md#scope-and-the-governing-rule),
  [current progress](PLAN.md#current-execution) and [release plan](PLAN.md#holdfast-first-release-delivery)
- [Documentation index](docs/README.md)
