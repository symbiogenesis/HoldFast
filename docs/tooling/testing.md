<!-- description: Run HoldFast unit and integration tests, shrink a failing property, replay proofs, check compiler diagnostics and use mutation testing to find missing requirements. -->

# Testing and verification

A sender must wait until it is online and the queue is ready. What would
tell you if someone accidentally removed the readiness check?

Try the [dispatch suite](../../holdfast.tests.toml) with the
[native tools](../../tools/README.md#native-tooling) installed. Run from
the repository root. Use `python3` on Linux or in WSL. Windows runs these
commands in WSL, so use paths the guest can read.

```console
python tools/run.py holdfast test
python tools/run.py holdfast verify
python tools/run.py holdfast test --mutation
```

The first command runs five checks. The second replays just the proof.
The third changes one operation at a time in memory and reports which
checks detect the change.

| Case | What it establishes |
| --- | --- |
| `unready` | The compiled sender waits when online with an unready queue. |
| `truth-table` | The compiled decision matches `online && ready` for all four Boolean pairs. |
| `transport` | A separately linked provider observes no delivery offline, none while waiting, then exactly one delivery. |
| `offline-law` | The checked postcondition of [Send](../../examples/testing/dispatch/Dispatch.hf) rules out sending offline. |
| `overlapping-loans` | The checker rejects the [overlapping slices](../../examples/testing/copy-service/Overlapping.hf) at the expected argument for the expected reason. |

Changing the offline result to `true` breaks the postcondition. Returning
`true` whenever online still satisfies it. The `unready` example detects
the second change. When a change survives, look at the differing inputs
and decide whether to add an example, strengthen the contract or allow
both behaviors. [Mutation testing](mutation-testing.md) explains how the
runner distinguishes a checked equality from an undetected change.

## Start with a source file

The shortest way to add a test is to write a public Boolean function.
Name it `Test` followed by a description, take no arguments and return
`true` for success. For an input-dependent check, name the function
`Property` followed by a description and give it scalar arguments.
Run the file directly.

```console
python tools/run.py holdfast test examples/testing/dispatch/Dispatch.hf --list
python tools/run.py holdfast test examples/testing/dispatch/Dispatch.hf --property
python tools/run.py holdfast test examples/testing/dispatch/Dispatch.hf --case PropertySend --replay '[true,false]'
```

The parser discovers top-level public executable functions with those
prefixes in declaration order. Listing reads the syntax. Execution
checks the signatures, elaborates the module and runs generated C11
drivers at `-O0` and `-O2`. Both builds must agree. A property failure
includes a reduced example and replay arguments.
[Unit and property cases](property-testing.md) cover typed expectations,
domains, generation budgets, seeds and reduction limits.

## Organize a suite

Use `holdfast.tests.toml` in the directory passed to `holdfast test`
or supply a manifest path. Without a path the runner uses the current
directory. For example, next to a copy of the dispatch source write
this manifest.

```toml
schema = 2

[[case]]
name = "wait"
kind = "unit"
source = "Dispatch.hf"
function = "Send"
args = [true, false]
expected = false

[[case]]
name = "all-inputs"
kind = "property"
source = "Dispatch.hf"
function = "PropertySend"

[[case]]
name = "online-required"
kind = "proof"
source = "Dispatch.hf"
required_claims = ["Dispatch.Send"]

[[case]]
name = "ignore-readiness"
kind = "mutation"
source = "Dispatch.hf"
function = "Send"
edits = [{ before = "ready", after = "true" }]
```

Replace `[true, false]` with `[false, false]` and select just the `wait`
case as the mutation observer by adding `tests = ["wait"]` to the last
table. The edit now survives. Rocq confirms that the original and changed
decisions differ at `[true, false]`. Restore the original example and run
again to see the runtime detection.

The manifest accepts 1 to 64 cases with unique names made of ASCII
letters, digits, hyphens and underscores. Use relative paths inside its
directory. Unknown fields and missing inputs fail loading. Each mutation
case can name executable cases for the same file. The runner also checks
required proof statements for that source before the campaign.

| Filter | Schema 2 kind | Guidance |
| --- | --- | --- |
| `--unit` | `unit` | [Check one call](property-testing.md#checking-a-specific-result) |
| `--property` | `property` | [Choose a domain](property-testing.md#choosing-a-domain) |
| `--integration` | `integration` | [Link providers and check observations](integration-testing.md) |
| `--reject` | `reject` | [Match a diagnostic by source, rule and clause](integration-testing.md) |
| `--proof` | `proof` | [Verify claims](#verify-claims) |
| `--mutation` | `mutation` | [Select operations and assess survivors](mutation-testing.md) |

Existing [schema-1 manifests](tooling-protocols.md#package-owned-acceptance-cases)
work unchanged. Their `native` and `replay` spellings also work in schema 2.
Run native suites only from trusted sources. The compiled program, its
harness and linked providers execute with the caller's permissions.

## Select tests and report results

The default run excludes mutations. Use `--all` to include them, choose
one or more kind filters, or repeat `--case NAME`. Naming a mutation
explicitly opts in. When combining names and filters, every requested
name and kind must match. Selected cases run in manifest order. Use
`--list` for a preview and `--fail-fast` to stop after the first failing
case. A manifest preview needs no compiler unless using `--affected`.

```console
python tools/run.py holdfast test --unit --property --seed 7
python tools/run.py holdfast test --case truth-table --replay '[true,false]'
python tools/run.py holdfast test --all --format json
python tools/run.py holdfast test --format junit
```

Text, JSON and JUnit XML go to standard output. Exit status 0 means
the requested operation completed successfully, 1 means a case failed
and 2 means the runner refused the request or could not complete the
suite. Listing supplies no passing verdict. JUnit requires execution.
The `holdfast-tests/1` JSON report includes the target digest, case
status, timing and evidence for each completed check. A skipped case
carries its reason and no fresh verdict.

For local iteration, save a complete passing default run in a trusted
output directory. Repeat the save command to refresh it. Changes to
property settings, expected results, diagnostic requirements, providers
and statements participate in [affected selection](tooling-protocols.md#selecting-affected-checks-proofs-and-tests).

```console
python tools/run.py holdfast test --save-baseline out/tests.json
python tools/run.py holdfast test --affected out/tests.json --list
python tools/run.py holdfast test --affected out/tests.json --format json
```

These options require a manifest. Use the same default selection for
both commands. A failed run cannot replace the passing baseline.
A preview may select zero cases. Rerun the complete suite for release
decisions.

## Verify claims

`holdfast verify` selects the proof cases in a manifest. Each cold replay
checks the emitted Gallina or locked closure with Rocq and `rocqchk` and
requires an empty assumption audit. Use `required_claims` to prevent a
guarantee from silently disappearing. To review a change in meaning,
[pin the statement digest](integration-testing.md) from a trusted run.

Pass a single source file for a cold [contract audit](authoring-tools.md#compiler-commands-and-publication).
The report lists the status of each declaration, including functions
without contracts.

```console
python tools/run.py holdfast verify examples/testing/dispatch/Dispatch.hf
python tools/run.py holdfast verify examples/copy_service.cases.toml --format json
```

A replay checks the stated claims. A native case observes particular
builds and inputs. Neither by itself establishes that an installed
executable meets all the [deployment assumptions](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim).
