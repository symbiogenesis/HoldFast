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
2. In **Console**, enter `Groups(17, 5)`. Set **Result type** to `Nat`
   (a whole number, including zero) and select **Run**. The result is `3`.
3. Choose `Leftover` in the Console's function list and select **Run** again.
   It keeps the same arguments, so `Leftover(17, 5)` returns `2`.

In `Groups`, the check `size != 0` prevents division by zero. Change it to
`count != 0` and select **Compile**. The compiler rejects the change because
`size` could still be zero. In **Problems**, select **Try this input** to
save `Groups(1, 0)` in the Console. Restore `size != 0`, compile again and
run that call. You get `0`.

The [browser tutorial](https://symbiogenesis.github.io/HoldFast/getting-started/)
shows how to write and test your own packing rule.

## Who can change the data?

This call comes from the [FreeHold packet validator](examples/first_slice.hf).

```hf
let outcome = PrepareAndValidatePacket(ref dst, in pkt);
```

The validator can read and write the destination buffer (`ref dst`), but
it can only read the input packet (`in pkt`).

| [Argument mode](docs/language/reference.md#loans-and-parameter-modes) | Meaning |
| --- | --- |
| `in` | The function shares read access. |
| `ref` | The function has exclusive read and write access to an initialized value. |
| `out` | The function must initialize the storage before returning normally. |
| `move` | The caller transfers ownership of the value to the function. |

## What does the function guarantee?

A function's [contract](docs/language/reference.md#contracts) states what
must be true when you call it (`requires`) and what it promises on return
(`ensures`). For example, the validator requires a writable destination.
The [packet walkthrough](docs/tooling/packet-walkthrough.md) shows what
happens to that destination.

- If the header is too short, the validator leaves the destination unchanged.
- If the checksum fails, it clears the first eight bytes of the destination.
- If the packet is valid, it copies the header and payload into the destination
  and returns a read-only view of just the payload.
- If another packet follows, the caller can advance by `4 + CopiedBytes`
  and close the view before reusing the destination.

<a id="commands"></a>

## Run locally

Install the versions of Python and uv listed in the [tool manifest](tools/pyproject.toml).
Run commands from the repository root. Use `python3` on Linux or in WSL.
On Windows, the runner uses WSL for the native parser and proof tools.

```text
python tools/run.py --help
```

Install the [native toolchain](tools/README.md#native-tooling), then build the
[parser](docs/tooling/parser.md#rocq-support-prerequisite), check the
[constants example](examples/constants.hf) and translate it to Gallina,
the language of the [Rocq proof assistant](https://rocq-prover.org/).

```text
python tools/run.py holdfast-parser support
python tools/run.py holdfast check examples/constants.hf
python tools/run.py holdfast emit examples/constants.hf
```

Look for `c_StaticResult` in the output. The compiler squares `Gain` (4)
at compile time, so the result is 16.

The [arithmetic example](examples/arithmetic.hf) proves that a cell at
`row * width + column` fits in a grid whenever both coordinates are in
bounds. It also proves that dividing the offset by the width recovers
the row and taking the remainder recovers the column. Run the
[proof audit](docs/tooling/authoring-tools.md#compiler-commands-and-publication)
to check these claims for all valid inputs.

```text
python tools/run.py holdfast audit examples/arithmetic.hf
```

Try these proofs by replacing `examples/arithmetic.hf` in the audit command.

| To prove | Example |
| --- | --- |
| Splitting a triangular sum at any point gives two smaller sums and a rectangle | [Induction on the sum of two arguments](examples/induction.hf) |
| Counting a partial row and all remaining full rows agrees with multiplication and addition | [Induction on two counters](examples/row_walk.hf) |
| Two items cost at most twice the price limit, given a bound on every valid item | [Guarded universal claims](examples/quantifiers.hf) |
| Reducing a rolling checksum at each step preserves the final remainder | [Modular arithmetic](examples/number_theory.hf) |

For an example of reusing a proof across packages, see how the
[packing client](docs/tooling/elaboration-prototype.md#divisibility-and-packing)
uses a quotient and remainder supplied by a theorem. The
[shift roster](docs/tooling/elaboration-prototype.md#finite-maps) updates
two ranges and proves every other hour keeps its assignment.

To use the [local Playground](docs/tooling/playground.md#scope-and-launch),
run `python tools/run.py holdfast-playground` and open the URL it prints.
For the Monaco editor, run `python tools/run.py holdfast-site --prepare-monaco`
before starting the Playground.

## Plan scratch memory

The [scheduling example](examples/arena_lifetimes.hf) covers a transfer that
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
| [Model checker](docs/tooling/model-checking.md#finding-states-and-deadlocks) | Finds a shortest path to a requested state, a rule violation or an unexpected deadlock. |
| [Offline library search](docs/tooling/authoring-tools.md#search-by-signature-and-contract) | Finds operations and proofs by type, argument mode, effect and contract in the installed reference. |
| [Lowering comparison](docs/tooling/semantic-inspection.md#compare-retained-lowerings) | Locates changes to generated C, calls, representations and erased proofs across two source revisions. |

To explore the library from a checkout with the native tools installed,
run `python tools/run.py holdfast-parser build-reference out/library`.
Open `out/library/reference/index.html` for [quick guides](docs/tooling/authoring-tools.md#quick-guides)
on ownership, contracts, proofs, errors and traps. Choose **Try a signature**.
Remove `requires:forall` to see why the [linear search](examples/math-packages/sequences/v1/Search.hf)
can also take unsorted input. Add `--replay-rocq` when building the
reference to check the proofs.

### GitFanout

Use Git 2.53 or newer and the [pinned Python](tools/pyproject.toml).
Run `python tools/run.py worktree list --json` to prepare the verified
cache for offline workers. Use `python tools/run.py worktree` to provision
checkouts and `python tools/run.py fanout` to integrate them. Use `python3`
on Linux and in WSL. The [workflow guide](tools/fanout.md) covers the pin,
guest outputs, candidate validation and recovery.

## Release status

Rocq has checked proofs that the packet validator's source code meets
[its contract](docs/language/first-release.md#first-slice-qualification).
In the [memory model](tools/rocq/packet_resources.v), the caller can write
to the buffer again immediately after a failure. After success, the caller
must first close the returned view.

Checks also cover some [operations](tools/README.md#packet-clight-additions)
and [types](tools/README.md#packet-clight-representation) in the compiler's
internal form of C. The [framing proof](tools/README.md#packet-clight-header)
checks the two buffer lengths in order and reaches the disjointness test
only when both suffice. The helper compares the two intervals in address
order. On successful framing the clear loop writes eight zero bytes to
the destination. The validator then reads
the magic byte, payload length, expected checksum and flags. It checks
the header and both extents before calling the checksum helper.
A [checksum proof](tools/README.md#packet-clight-loop)
follows the function from entry through all four iterations. It reads only
the declared payload and returns the same checksum as the source helper.
The [validator proof](tools/README.md#packet-clight-decision) follows the
call and checks that the comparison selects the same branch as the source.
The [rejection proof](tools/README.md#packet-clight-header) follows all
four errors through the result stores and return. Framing failure leaves
the destination unchanged. The other errors clear its first eight bytes.
Every error preserves the input packet and returns an invalid view.
These proofs assume the stated memory layout, the link to the observed
compiler definitions and the semantics of the external operations.
On success the [writer proof](tools/toolchain/PacketClightWrite.v#framing_to_payload)
executes the four header writes. The [copy proof](tools/toolchain/PacketClightCopy.v#framing_to_publication)
follows the payload bytes from the packet to the destination. The
[return proof](tools/toolchain/PacketClightPublish.v#framing_to_success)
checks all nine result fields. It shows that the view starts after the
four-byte header, has exactly the copied length and loses write permission
before the function returns. The [combined theorem](tools/toolchain/PacketClightCoverage.v#covered_validator)
selects the result for all five exits under the memory, compiler and
external operation assumptions above.

The [entry proof](tools/README.md#packet-entry-and-complete-functions)
constructs the initial memory from a checked write history. The checker
compares ten complete functions from an instrumented compiler rebuild
with the functions used in the proof. An [executable model](tools/README.md#packet-external-operations)
satisfies the laws of all 314 typed operations. A
[compiler instance](tools/README.md#packet-compiler-instance) uses this
model to run all five paths with a concrete definition of external calls.
We still need to show that the installed caller supplies this history
and that the qualified compiler and machine supply these definitions
and operation behaviors.

Three properties still need proof for the [deployed executable](docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim).

- Each buffer's description, including its length, is valid before the program reads it.
- Every return value and every byte in the destination match the contract.
- On success, the returned view grants read-only access to exactly the payload.

The [first release](docs/language/first-release.md) also requires proof for
the [copy service](PLAN.md#independent-copy-service-trial) as a separate executable.
The proposed [hosted application profile](docs/language/application-profile.md)
uses the same language rules. Its runtime and connections to host libraries
need a separate comparison with a native application.

## Learn more

- [Source examples](examples/) and [language reference](docs/language/reference.md)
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
