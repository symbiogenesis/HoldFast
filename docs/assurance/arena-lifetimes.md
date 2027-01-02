<!-- description: Export buffer lifetimes from a HoldFast scheduling contract to ArenaPlan. Check device ownership on every trace and verify coverage with Rocq. -->

# From scheduling contracts to ArenaPlan

The [lifetime exporter](../../tools/toolchain/arena_lifetimes.py) takes a
[pure HoldFast module](../tooling/pure-prototype.md#source-fragment) whose
`Event` function specifies every permitted trace over a finite horizon.
It checks each trace against device ownership rules and exports one
conservative interval per buffer. An independent Rocq replay checks
coverage against the compiled Gallina definitions before JSON publication.

## Try the pipeline

Run from the HoldFast checkout in Linux or WSL with the
[native tools](../../tools/README.md#native-tooling), CMake 3.18 or later
and the development headers for the pinned Python interpreter. The optional
`--plan` argument takes a local [ArenaPlan](https://github.com/symbiogenesis/ArenaPlan)
clone and a new output file. The clone must contain the
[reviewed commit](https://github.com/symbiogenesis/ArenaPlan/tree/f8c5a7f979dcdf1d7261a6f75799c97b59a02252).
The exporter builds that commit's CPython extension in a temporary directory
without changing the checkout. Use a fresh output directory and stop on error.

```sh
mkdir -p out/arena
python3 tools/run.py arena-lifetimes examples/memory/ArenaLifetimes.hf --plan ../ArenaPlan out/arena/placement.json > out/arena/instance.json
python3 tools/run.py arena-placement out/arena/instance.json out/arena/placement.json
```

The exporter passes one `(size, alignment, start, end)` tuple per buffer
and the pool capacity to `arenaplan.place`. It pairs offsets with buffer IDs
in input order. HoldFast checks the proposal and replays the placement proofs
before writing it. A refusal by the planner leaves feasibility open.

The [example](../../examples/memory/ArenaLifetimes.hf) has two scenarios. In the
first the device releases `b0` at tick 3. In the second a cancellation at
tick 2 leaves the grant outstanding through tick 4. Both share a single
layout. The exported interval for `b0` is `[0, 5)`, so scratch `b2` can
reuse its four bytes at tick 5. Buffer `b1` needs separate space while
the transfer is active. Keep the planner's result for replay.

To [check the supplied layout](arena-placement.md#try-the-example) without
ArenaPlan, omit `--plan`.

```sh
mkdir -p out/arena
python3 tools/run.py arena-lifetimes examples/memory/ArenaLifetimes.hf > out/arena/instance.json
python3 tools/run.py arena-placement out/arena/instance.json examples/memory/arena-placement.json
```

## Source contract

All numeric declarations use `Nat`. Four public constants give positive
bounds. `Buffers` and `Scenarios` are at most 64 each, `Ticks` at most 256,
and `Capacity` at most 4096 bytes. The compiler's static evaluation budget
applies to the entire export. A large product of these limits or an
expensive function can exhaust it and stop the export.

- `Size(slot)` returns a positive byte count at most `Capacity`.
- `Alignment(slot)` returns a positive alignment at most 4096 bytes.
- `Event(slot, scenario, tick)` returns one of the following public
  constants. Each index starts at zero and excludes its corresponding bound.

| Constant | Value | Effect on this buffer |
| --- | --- | --- |
| `Idle` | 0 | Leave the current state unchanged |
| `Access` | 1 | Use the buffer on the CPU while no device owns it |
| `Submit` | 2 | Give a free buffer to the device |
| `Cancel` | 3 | Request cancellation once, retaining the outstanding grant |
| `Release` | 4 | Close a pending or cancelled grant after matched completion and quiescence, or proved abort and drain |

A scenario starts and ends with every grant free. A release occupies the
entire tick. Idle ticks under a grant count as live. Each buffer must be
used in some scenario. The half-open interval runs from the earliest
use in any scenario through the last occupied tick in any scenario.
For example, if a buffer is used only on ticks 0 and 4, the exported
interval still reserves it on ticks 1 through 3. This can rule out reuse
even when two buffers are used on mutually exclusive branches.

The [exported instance](arena-placement.md) uses one pool, `arena`. Buffer index `i` maps to `b` followed by its decimal
index. The instance carries the exact source digest and its assumptions.
This profile has no aliases, explicit conflict edges, reservations or
fixed locations.

## Proof boundary

The [Rocq model](../../tools/rocq/arena_lifetimes.v) proves that a successful
check preserves the row count, pool capacity, sizes and alignments. For
each buffer in every scenario it proves legal transitions, inclusion of
each occupied tick in its exported interval and no live grant at exit.
The conflict theorem then shows that whenever two buffers are occupied on
the same tick of the same scenario, their exported half-open intervals
overlap. It covers an idle tick with a pending or cancelled grant.
Each invocation instantiates that theorem with the pure compiler's emitted
functions and the exact numeric rows used for serialization. The exporter
requires an empty assumptions audit and successful `rocqchk` replay.

This is [extraction evidence](../extensions/assurance-profiles.md#static-memory-claims-stay-separate)
for the event contract. The caller still has to show the contract covers
every possible use in the enclosing program, including retained references,
exceptional exits and real device completions. In particular, `Release`
requires independently established quiescence. The pure compiler, the JSON
binding and preservation through target lowering remain separate obligations.
Placement and optimality require their own checks.

Run the [focused cases](../../tools/tests/test_holdfast_arena_lifetimes.py)
in Linux or WSL with `python3 tools/run.py test --only test_holdfast_arena_lifetimes --require-toolchain`.
They include malformed schedules and deliberately corrupted proof inputs.
