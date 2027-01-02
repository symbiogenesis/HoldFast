# HoldFast examples

Start with [Expressions](basics/Expressions.hf). Given 17 items and boxes
that hold five each, `Groups` returns 3 full boxes and `Leftover` returns
2 items. Try [division in the Playground](https://symbiogenesis.github.io/HoldFast/?example=division#playground)
or run these commands from the repository root after [setup](../README.md#run-locally).
Use `python3` on Linux or in WSL.

```console
python tools/run.py holdfast eval examples/basics/Expressions.hf "Groups(17, 5)"
python tools/run.py holdfast eval examples/basics/Expressions.hf "Leftover(17, 5)"
```

## Pick a topic

| Topic | What to try |
| --- | --- |
| [Basics](basics/) | Call [pure functions](basics/PureFunctions.hf), evaluate [constants](basics/Constants.hf) or [match several cases together](basics/GroupedMatchers.hf). |
| [Contracts](contracts/) | [Name a requirement](contracts/NamedContracts.hf), [preserve a loop invariant](contracts/LoopContracts.hf) or [check integer bounds](contracts/IntegerRefinement.hf). |
| [Proofs](proofs/) | Try [dependent types](proofs/DependentTypes.hf), [quantifiers](proofs/Quantifiers.hf), [induction on two counters](proofs/RowWalk.hf) or [an inline proof repair](proofs/ProofRepair.hf). |
| [Memory](memory/) | Move [collection slots](memory/CollectionSlots.hf) or [queued jobs](memory/FifoJobs.hf), check [pool links](memory/PoolLinks.hf) or [plan arena storage](../docs/assurance/arena-placement.md#try-the-example). |
| [Model checking](model-checking/) | Explore [device cancellation](model-checking/ArenaLifecycle.hf), [event order](model-checking/CopyHistory.hf) or [retries after a crash](model-checking/RetryRefinement.hf). |
| [Systems](systems/) | Compare a [word counter](systems/WordCount.hf) with its [span-backed implementation](systems/WordCountSpans.hf), or [verify a tag](systems/TagVerify.hf). |
| [Testing](testing/) | Exercise the [sender](testing/dispatch/Dispatch.hf), check an [intentional loan error](testing/copy-service/Overlapping.hf) or [mutate a package](testing/mutation/dispatch/Policy.hf). |

Use the [feature tour](../docs/tooling/feature-tour.md) to interpret a proof
or a counterexample. The [test suite](../holdfast.tests.toml) includes an
expected rejection for overlapping loans.

```console
python tools/run.py holdfast verify examples/proofs/RowWalk.hf
python tools/run.py holdfast-parser model-check examples/model-checking/CopyHistory.hf CopyHistory
python tools/run.py holdfast test
```

## Packages and tools

- [Library clients](library-clients/) import [standard library](../stdlib/README.md)
  packages. Use the repository root as the workspace. The [encoding client](library-clients/encoding/Encoding.hf)
  shows how to handle a missing value.
- The [scale and weights example](packages/) has its own workspace. Use `examples/packages`
  as the workspace to [lock both packages](../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
- The [interface review](interfaces/review/Interfaces.hf) uses an external
  FreeHold package. Follow the [review instructions](../docs/tooling/elaboration-prototype.md#checking-a-freehold-export)
  to supply it.
- Follow the [lookup exercise](lookup/README.md) to change a search guarantee
  or [try proof suggestions](proof-suggestions/README.md) to find an imported lemma.

## FreeHold clients

The [packet validator](first_slice.hf) and [copy service](copy_service.hf)
keep their original paths because the [reviewed compiler exports](../tools/README.md#stage-0-client-exports)
include those paths. Follow the [packet walkthrough](../docs/tooling/packet-walkthrough.md)
or run the [copy service cases](copy_service.cases.toml).

```console
python tools/run.py holdfast-parser test-package examples/copy_service.cases.toml
```
