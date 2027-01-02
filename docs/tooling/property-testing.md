<!-- description: Write unit tests and property tests in HoldFast. Choose input bounds, shrink a failing case and replay the counterexample from the command line. -->

# Unit examples and property tests

The [dispatch example](../../examples/testing/dispatch/Dispatch.hf) sends a batch only
when a sender is online and the queue is ready. Its unit test checks the
online sender with an empty queue. Its property compares the result with
`online && ready` for all four inputs.

```console
python tools/run.py holdfast test examples/testing/dispatch/Dispatch.hf --unit
python tools/run.py holdfast test examples/testing/dispatch/Dispatch.hf --property
python tools/run.py holdfast test examples/testing/dispatch/Dispatch.hf --case PropertySend --replay '[true,false]'
```

These commands require the [native tools](../../tools/README.md#native-tooling).
[Source discovery](testing.md) selects public executable functions beginning
with `Test` or `Property`. Use `Test` for a function taking no arguments and
`Property` for a function taking at least one. Both must return `bool`.
A true result passes the check.

## Checking a specific result

To exercise a function directly, put a schema-2 manifest beside its source.
For example, this case checks the same call as the dispatch unit test.

```toml
schema = 2

[[case]]
name = "wait-for-ready"
kind = "unit"
source = "Dispatch.hf"
function = "Send"
args = [true, false]
expected = false
```

Arguments follow declaration order. Omitting `args` means an empty argument
list. Omitting `expected` means the Boolean `true`. Supply an explicit integer
for a function returning an integer. The report includes the actual and
expected values. A Boolean and the integer 0 or 1 have distinct types.

## Choosing a domain

A property case supplies the name of a Boolean function. The runner takes
each argument's domain from the checked signature. Supply inclusive bounds
by integer parameter name to restrict the search. For example, if a file
called `Packing.hf` exports `public bool PropertyPack(u32 count, u8 width)`,
this case checks every pair in a rectangle.

```toml
schema = 2

[[case]]
name = "pack"
kind = "property"
source = "Packing.hf"
function = "PropertyPack"
domains = { count = [0, 255], width = [1, 16] }
examples = 4096
seed = 7
```

The `examples` budget defaults to 256 and accepts 1 through 65,536.
The unsigned 64-bit `seed` defaults to 0. Use `--seed N` to override it.

- When the product of the domain sizes fits the budget, the runner checks
  each combination once in declaration order, varying the last argument
  fastest. The example above has 256 × 16 combinations.
- With a smaller budget, the runner tries boundary inputs first, including
  zero when legal, both extremes and individual argument changes. It fills
  remaining slots by sampling distinct combinations without replacement.
  The seed affects those draws. A small budget may cover only boundaries.
- To reproduce a single call, select one property and pass its
  `counterexample` array as JSON with `--replay`. The runner checks argument
  types and domain membership, skips generation and keeps the input fixed.
  A passing replay covers only that input.

## Reading a failure

The [runner](../../tools/toolchain/suite_properties.py) compiles a typed
driver and the lowered module at `-O0` and `-O2`. It compares every pair of
outputs. The report includes the strategy, number of inputs checked, number
of mismatches, and digests of the driver, C module, inputs and outputs.
For a property it also gives the domain sizes and effective seed.

An exhaustive failure reports a failing vector with the smallest sum of
absolute argument values, counting `true` as 1. Ties follow enumeration
order. On a sampled failure, the runner tries reducing all arguments
together and individual arguments toward zero within the domain. It stops
when no attempted reduction preserves the false result or another batch
would exceed 64 rounds or 16,384 probes. The report records the original
failure, the reduced `counterexample`, the probe count and any budget stop.
A smaller failing input may still exist. Each property should check one
requirement so that a false result identifies the requirement under test.

The runner repeats the reported failure in isolation at both optimizations.
A compilation error, crash, timeout, disagreement or failed reproduction
blocks a verdict about the tested behavior. Each compilation has 60 seconds.
Execution, reduction and confirmation share a further 60 seconds.
[Tests of replay and refusal](../../tools/tests/test_holdfast_suite_properties.py)

## Scope of the result

The entry point must be a public, non-generic executable function in a
standalone module that supports C11 lowering. Use up to 16 by-value scalar
arguments. Supported scalar types are `bool`, `byte`, `usize`, and signed
or unsigned 8-, 16-, 32- and 64-bit integers. A test entry cannot have
[`requires` clauses](../language/reference.md#contracts). To call an operation
with preconditions, write a HoldFast wrapper that establishes them before
the call. Bounds in a manifest guide generation only. Modules with
unresolved solver obligations fail the check.

These observations describe the compiled functions on the reported inputs.
Use [proof replay](testing.md) for universal claims, and an
[integration case](tooling-protocols.md#package-owned-acceptance-cases)
for caller storage, linked provider behavior or a sequence of interactions.
