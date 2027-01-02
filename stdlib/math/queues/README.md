# Persistent FIFO queues

The [queues package](holdfast-package.toml) provides [Math.Queues](Queues.hf)
for the [mathematical target](../../../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
Use it to reason about queues of any element type and length. For a runtime
queue backed by a caller's byte span, see [bounded collections](../../../docs/tooling/bounded-collections.md).

Start with `New<T>()`. Both `Enqueue` and `EnqueueAll` return a new queue.
A call to `Dequeue` on the old version still sees its old contents.
The result distinguishes `Vacant` from `Taken(item, rest)`, so the element
type needs no sentinel. The [worklist](../../../examples/library-clients/worklist/Worklist.hf)
uses both outcomes when assigning a task and scheduling a retry.

## Order and costs

Like [Lean's queue](https://lean-lang.org/doc/api/Init/Data/Queue.html),
a queue has a front stack for removals and a rear stack for arrivals.
Both are [chains](../chains/Chains.hf). Enqueue pushes onto the rear.
When the front is empty, dequeue reverses the rear in a single fold,
then removes the first entry. Any pair of stacks is valid.

- `Math.Chains` supplies the length of each stack and the append laws
  `AppendAssociative` and `AppendEmpty` used in the order proofs.
- `EnqueueContents` and `EnqueueAllContents` prove that `Contents` grows at the end,
  preserving order and duplicates. `EnqueueAllLength` combines `EnqueueAllContents`
  with `Math.Chains.AppendLength` to count the resulting entries.
- `DequeueContents` proves that joining the removed item to the contents of
  the returned queue recovers the original sequence. For `Vacant` the
  recovered sequence is empty.
- `StepBalance` accounts for a single command. `WorkBalance` extends it to every
  finite history, and `LinearWork` bounds work from an empty queue.

Count one unit per `Offer` or `Poll` plus one for every rear link visited
during a reversal. A poll can take `1 + n` units on a queue of size `n`.
The potential is the number of rear entries. For a sequence of commands,
the work plus the final potential equals the initial potential plus two
units per offer and one per poll. Starting empty, that gives at most two
units per command on average. This model counts queue operations and
transfers. It excludes the cost of computing the model itself, inspecting
`Contents`, allocating storage and running native code.

Follow one sequence of returned queues when applying the bound.
In the worklist's `RepeatedTransfer` example, three offers cost three units.
Two polls of that same snapshot each cost four units because both reverse
the same three entries. That is eleven units for five operations.
When forking a history, use `WorkLimit` to include the snapshot's potential
in each branch's budget. See [Persistent Amortised Analysis, Operationally](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.185)
for the general problem of amortization under persistence.

## Replay the worklist

Run these commands from the repository root with the
[native tools](../../../tools/README.md#native-tooling). Use `python3` on
Linux and in WSL.

```console
python tools/run.py holdfast-parser lock-package . worklist v1 --output worklist.lock
python tools/run.py holdfast-parser check-assurance . worklist.lock --preset safe --replay-rocq
```
