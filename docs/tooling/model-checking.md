<!-- description: Use the HoldFast model checker to find a shortest path to a state or deadlock, replay event traces and check whether requests always get a response. -->

# Finite-state model checking

The checker explores a [finite machine](../language/reference.md#finite-state-model-checking)
from its initial state. The [default search](../../tools/README.md#finite-state-model-checking)
checks invariants and whether every transition can run. Choose a further
check by the question you want to answer.

| Question | Option |
| --- | --- |
| Can the machine reach a particular state or get stuck? | [`--reach` or `--deadlock-free`](#finding-states-and-deadlocks) |
| How wide are the search layers and how long does the search take? | [`--profile-frontier`](#profiling-reachability) |
| Does a recording agree with the model? | [`--trace`](#checking-every-event) |
| Can the overlapping calls run one at a time and give the same results? | [`--history`](#checking-overlapping-calls) |
| Does a program match the model on every reachable transition? | [`--observer`](#checking-every-edge) |
| Must a request eventually receive a response? | [`--leads-to`](#checking-progress) |
| Can a more detailed machine replace a simpler one? | [`model-refine`](#comparing-two-machines) |

## Finding states and deadlocks

Suppose a device still holds a grant when the arena refuses a reset.
Can a completion for that grant arrive after reissue? Check that both
events can happen in one history of [ArenaLifecycle](../../examples/model-checking/ArenaLifecycle.hf)
and that execution can continue until the late completion arrives.

```text
python tools/run.py holdfast-parser model-check examples/model-checking/ArenaLifecycle.hf ArenaLifecycle --reach resetRefused=true --reach staleCompletion=true --deadlock-free staleCompletion=false
```

The `reach` result gives the shortest path to the one state with both flags
set. Each row shows what changed on that step.

| Action | Changed fields |
| --- | --- |
| `RequestCancel` | `cancelled` becomes true |
| `AttemptResetWhileLive` | `resetRefused` becomes true |
| `ObserveTerminal` | `deviceGrant` becomes false |
| `Release` | `releasePassed` becomes true |
| `ResetAndReissue` | `reissued` and `deviceGrant` become true |
| `ObserveLateCompletion` | `staleCompletion` becomes true |

The `deadlock_free` result counts 12 states with `staleCompletion=false`.
Each has at least one enabled transition. The model allows execution to
end in the other three states. Even a self-loop or a return to a known
state counts as enabled. Use [progress checking](#checking-progress) to ask
whether a response must eventually occur.

To see why both queries matter, add `&& !cancelled` to the guard of
`ObserveTerminal` in a copy of the example. Every transition is still
reachable somewhere and all invariants hold. But a cancelled operation
can no longer finish. The requested state becomes unreachable and
`RequestCancel` followed by `AttemptResetWhileLive` leaves the device
grant live with no way forward.
[Arena regression](../../tools/tests/test_holdfast_model_check.py#_arena_queries)

Use either option alone or both together. Repeat each option to require
all its tests in the same state. Each field can appear once per option.
Use `FIELD=true` or `FIELD=false` for a Boolean and a decimal value from
0 through 255 for a byte. Queries require a complete safe search and
coverage of every declared transition. They support `--profile-frontier`
and `--max-states`. Run `--trace`, `--history`, `--observer` and
`--leads-to` separately.

Each result gives the `condition`, count of `matching_states` and a
`status`. A reachable target or a deadlock gives a shortest `recording`
from reset, breaking ties by transition declaration order. The checker
[replays the recording](#checking-every-event) before reporting it. Save
`reach.recording` or `deadlock_free.recording` as JSON for `--trace`.
The adjacent `changes` array lists only the fields that changed, with
`before` and `after` values for each action. Reset alone has no changes.

- `queries-checked` (exit 0) means each requested check succeeded.
  The individual statuses are `reachable` and `deadlock-free`.
- `unreachable-state` (exit 1) means no state satisfies the reachability
  tests. `unreachable-condition` (exit 1) means the deadlock check would
  be vacuous.
- `deadlock` (exit 1) names a terminal state in the required condition.
  When both checks fail, the deadlock check determines the overall status.
- [Budget exhaustion](../../tools/README.md#finite-state-model-checking)
  yields `incomplete` (exit 2) without a query verdict.

## Profiling reachability

```text
python tools/run.py holdfast-parser model-check examples/model-checking/ArenaLifecycle.hf ArenaLifecycle --profile-frontier
python tools/run.py holdfast-parser model-check examples/model-checking/CopyHistory.hf CopyHistory --profile-frontier
```

The [checker](../../tools/toolchain/model_check.py#check) stores states in
discovery order. Each breadth-first layer occupies a contiguous range of that
array. Parallel arrays of parent and action indices reconstruct a shortest
path. The indices are private to one search. Tests of `always` still precede
membership checks on every edge, including duplicates. For small domains,
a table stores one byte per possible state. The table must fit in 64 KiB
and its size in bytes must be at most four times the state limit.
Larger domains use a set of exact packed integers.

The flag adds `parse_ns` for acquiring and running the surface parser, and
a `frontier` object. Its `setup_ns` covers compilation and search setup.
`search_ns` includes safety checks and any counterexample reconstruction.
Both end before progress analysis or JSON output. The flag excludes trace
and observer modes. Compare these process-local timings on repeated runs
with the same inputs and cache conditions.

| Field | Meaning |
| --- | --- |
| `state_bits`, `membership` | Packed width and the selected `direct` or `set` membership table |
| `peak_width` | Largest fully discovered layer, starting with the initial state |
| `completed_layers`, `expanded_states` | Whole layers and individual states whose outgoing actions finished |
| `work_requested` | Evaluation budget charged, including the first request that exceeded the limit |

An incomplete search can discover part of the next layer. Its states count
toward the state limit immediately. Only finishing the current layer makes
the next width eligible for the peak.
[Search controls](../../tools/tests/test_holdfast_model_check.py#_frontiers)

### Comparing frontier widths

Run `python tools/run.py test --slow --only holdfast_model_check` to compare
[two searches](../../tools/tests/test_holdfast_model_check.py#_frontier_widths)
that each visit all 65,536 states in a 16-bit domain. Both use direct
membership and the same state limit. The test reports elapsed search time in
nanoseconds and checks the counts independently of timing.

| Machine | Layers | Peak width | Enabled edges | Work charged |
| --- | --- | --- | --- | --- |
| Increment either byte from 0 to 255 | 511 | 256 | 130,560 | 851,968 |
| Set any of 16 unset flags | 17 | 12,870 | 524,288 | 3,211,264 |

The counters reach each pair at the layer given by its sum. The flags
reach each subset at the layer given by its size. More states can be
expanded together in the middle layer of the flag search, where eight
flags are set. Each state also requires more guard checks, so the timings
include different amounts of work. A separate run stops one state short
of completing that layer and checks the exact cutoff in discovery order.

## Checking every event

The [copy history example](../../examples/model-checking/CopyHistory.hf) tracks two requests.
Each action records one event. Counters summarize earlier events so a finite
state can express properties of the whole prefix. Publication requires initialized
data, delivery follows request order, each request has at most one terminal
outcome, and reclamation waits for the reader. Check the last condition with
`always ReclaimAfterReaders: reclaimed == old(reclaimed) || old(readers) == 0u8`.
The checker tests this predicate before deduplicating the destination state.
The [mutation tests](../../tools/tests/test_holdfast_model_check.py) break
each guarantee independently and replay the failing trace.

The same file contains `CopyCalls`, a separate machine for observations at the
serialized [copy service](../../examples/copy_service.hf) call boundary.
The [C11 observer](../../tools/tests/fixtures/copy_history.c) submits up to two
one-byte requests. It can also try the most recent live ID again, submit with
the wrong generation, take from an empty ring or offer too little space for
a delivery. At each return it samples the ring counters, two staging bytes,
signal, output length, request ID, delivered byte and success flag. It also
compares the complete ring with a snapshot taken before the call and tracks
a sentinel byte beyond the delivered payload in both exact and larger buffers.
The [replay test](../../tools/tests/test_holdfast_model_check_copy.py) checks
the generated adapter at `-O0` and `-O2`. These observations cover call
boundaries only. They cannot establish the order of stores inside a call.

Use `--save-trace FILE` to record a witness and `--trace FILE` to replay
it on the same machine. For example, these commands find a late completion
and replay the events that led to it.

```console
python tools/run.py holdfast-parser model-check examples/model-checking/ArenaLifecycle.hf ArenaLifecycle --reach staleCompletion=true --save-trace late.json
python tools/run.py holdfast-parser model-check examples/model-checking/ArenaLifecycle.hf ArenaLifecycle --trace late.json
```

The command replays the recording before publishing it atomically.
For an invariant or `always` failure, replay must identify the same
property at the final index. Saving preserves the failing exit code.
A deadlock takes priority over a reachability witness. A checked history,
an observer state mismatch or a progress counterexample can also supply a
recording. Replaying a progress trace checks its finite prefix only.
The report's `saved_trace_sha256` binds the file. If no complete witness
is available the field is null and the destination stays untouched.

Supply one UTF-8 JSON object of at most 4 MiB, with exactly three fields.

| Field | Value |
| --- | --- |
| `machine` | Selected declaration name |
| `source_sha256` | Lowercase SHA-256 of the exact source bytes |
| `trace` | Nonempty array of objects with `action` and `state` |

Start with a null action and the complete initial state. Each later entry names
one enabled transition and records every field after simultaneous updates.
Encode a Boolean as a JSON Boolean and a byte as an integer.
Replay checks each guard, snapshot and property and
identifies the first failure by zero-based index. The result binds the trace
digest. Success covers just the supplied prefix. Establishing that an observer
reported every event of an implementation requires separate evidence.

## Checking overlapping calls

Use `model-check SOURCE MACHINE --history FILE` when a second call can start
before the first one finishes. The [checker](../../tools/toolchain/model_history.py)
looks for a sequential execution that explains the observed replies.
Use the [event checker](#checking-every-event) when the order and complete
snapshots are already known.

Supply a UTF-8 JSON object of at most 4 MiB. Set `machine` and `source_sha256`
as for a trace. The third field, `calls`, is an array of 1 to 64 calls. Its
zero-based indices identify calls even when the same operation repeats.
Each entry has exactly these fields.

| Field | Meaning |
| --- | --- |
| `client` | Nonblank program stream name of at most 128 characters. Calls on one stream have distinct start ticks and follow start order. |
| `start`, `end` | Nonnegative integer ticks below `2^63` on one clock. The start precedes the end. A null end leaves the call pending. |
| `action` | A machine transition encoding the operation and its input. |
| `result` | A nonempty object mapping observed output fields to their exact Boolean or byte values after the step. Null marks an indeterminate call and is required for a pending call. |

If a call ends at or before another starts, it must come first. Overlapping
calls on independent streams can occur in either order. An indeterminate
call can take effect once or be omitted. Record a definite refusal as an
explicit action with its observed result. For an uncertain commit, give
the latest possible commit time as the end, or leave it pending if a
timeout only ended the wait.

For example, these calls use the [append model](../../tools/tests/fixtures/append_history.hf).
The first record has a lost reply. A recovery during the append finds no
event, and the next recovery sees event 2.

```json
[
  {"client":"writer","start":0,"end":3,"action":"Append","result":null},
  {"client":"reader","start":1,"end":2,"action":"Recover","result":{"reply":0}},
  {"client":"reader","start":4,"end":5,"action":"Recover","result":{"reply":2}}
]
```

The only possible order is `[1, 0, 2]`. Changing the final reply to 3
leaves no legal order. Run the [SQLite test](../../tools/tests/test_holdfast_model_history.py#_sqlite)
to record the intervals, recover the key, retry the append and check the
durable record count independently.

- `history-checked` (exit 0) returns a possible `order`, the indices
  `omitted` and a full `recording` rechecked by `--trace`. Only the supplied
  fields constrain the replies. An all-indeterminate history may omit every
  call. A witness cannot identify which outcome actually happened.
- `mismatch` (exit 1) means every admissible order failed. The report shows
  one rejected step after a valid prefix. Guards, invariants and
  `always` clauses must hold along the chosen order. A broken reset property
  gives `counterexample` before any calls.
- `incomplete` (exit 2) covers excess calls, more than 100,000 search
  configurations, exhausted evaluation work or an oversized witness.
  The search remembers the packed state and remaining calls together.

Reports bind the model source and exact history bytes. Establishing that
the recording covers every call, captures all relevant outputs and uses a
valid clock requires separate evidence.

## Checking every edge

Use `model-check SOURCE MACHINE --observer EXE` with a trusted local executable.
The [checker](../../tools/toolchain/model_check.py) first requires a complete
safe search, including coverage of every declared transition. By default it
starts a fresh process for each enabled pair of state and action. Each run takes
a shortest path from reset to that state and one final step. Breadth-first
discovery and declaration order break ties. Even self-loops and different
actions leading to the same state get separate runs. A machine with no actions
gets a single reset check.

Add `--observer-depth 2` to test every adjacent pair of enabled actions from
each reachable state. For example, after `Submit` in
[CopyCalls](../../examples/model-checking/CopyHistory.hf), `Duplicate`, `WrongGeneration`
and `ShortTake` lead to the same model state. The shortest path to that state
uses `Duplicate`. The pair check also tests `Take` immediately after each of
the other refusals, revealing a failure that depends on which call failed.

`--observer-depth N` accepts 1 through 100,000. Each run follows the chosen
shortest path to a state and then an enabled sequence of N actions. The
[path generator](../../tools/toolchain/model_check.py#_paths) also includes
every path from reset that ends in a terminal state before N actions. It
checks shorter sequences as prefixes and keeps different actions distinct
even if every intermediate model state is identical. A run can revisit a
state within its sequence. Depth bounds the sequence after the shortest
path. The campaign limits below still apply.

The observer reads one action name per line on standard input. It writes one
UTF-8 JSON object per line on standard output using the
[recorded step format](#checking-every-event), starting with the reset state.
It must execute each requested action in order and report all observable
outputs and state fields immediately after each step. Model a refusal as an
enabled action with an explicit result and expected poststate. A disabled
guard excludes that input from the test. For example, a two-request model
cannot infer that the service must refuse a third request.

`edges-checked` (exit 0) reports `observer_depth`, distinct `checked_edges`
in complete runs, `runs` and matched calls (`events`) including repeated
prefixes. `checked_sequences` counts the completed runs that reached the
requested depth. It is zero if every path ended earlier.
The report binds the source and observer bytes and hashes
the ordered sequence of binary SHA-256 digests of the observed outputs.
A missing, extra or substituted step or a wrong snapshot produces `mismatch`
(exit 1) with the requested actions and first divergent index. For a wrong
snapshot, save the returned `recording` object to replay with `--trace`.
The checker confirms the same failure on this prefix before returning it.
Malformed output, a changed executable or an unsuccessful process fails the
command. Only use observers that can safely run with the caller's permissions.

The [search limits](../../tools/README.md#finite-state-model-checking) apply
before execution. In addition the checker limits a campaign to 10,000 runs,
100,000 snapshots including resets and 64 MiB of observations. Each run has
a 4 MiB trace budget and a five-second timeout within a 60-second campaign.
The checker stops the process when its output exceeds either remaining byte
budget or it misses a deadline. Exhaustion returns `incomplete` (exit 2).
The observer must be a regular executable file of at most 64 MiB. Coverage
concerns the sampled paths and the observer's projection. Hidden state, other
histories reaching the same model state, and stores between observations
require separate evidence.

Add `--replay-rocq` to `--observer` for a
[kernel check](../../tools/rocq/source_machine_observation_review.v#agreement)
of the resolved machine and every decoded run. Each run must start at
reset and follow enabled transitions to its recorded final state. The
union of observed edges must equal the reachable edges, including
self-loops and different actions with identical results. Rocq checks the
invariants and requires every declared action to be reachable. The host
checks byte decoding, the requested depth and the association between
the executable and its observations.

Kernel replay allows 2,048 snapshots including resets, 65,536 field
values across those snapshots, 8,192 for states times edges
(counting at least one edge) and 131,072 for observed events
times edges. A larger campaign returns `incomplete` with
`observer-replay-limit`. The [append trial](../language/application-profile.md#recovery-between-processes)
uses this check on the durable state of the coordinator and worker.

Run `python3 tools/run.py test --only holdfast_model_check_arena --require-toolchain`
in Linux or WSL to compare [ArenaLifecycle](../../examples/model-checking/ArenaLifecycle.hf)
with the [C11 arena trial](../language/systems-profile.md#fixed-capacity-arena-trial).
The [observer](../../tools/tests/fixtures/arena_lifecycle.c) starts with one
eight-byte grant and no ordinary allocations. It reads the live grant and
generation after each action and retains the first grant's cancellation and
release flags across reset. The [test](../../tools/tests/test_holdfast_model_check_arena.py)
compares observation digests at `-O0` and `-O2`. For the fault-free `-O2`
build, Rocq checks that every decoded run follows the resolved model from
reset and that the runs together cover exactly its 14 reachable edges.
The test also replays two failures. One faulty version allows reset while a grant
is live. The other returns the correct error for a late completion but
clears the new grant. The test covers the trial's call boundaries.
Device behavior requires separate evidence.

Run `python3 tools/run.py test --only holdfast_model_check_copy --require-toolchain`
in Linux or WSL to compile and exercise the copy observer. The 11 reachable
states have 45 enabled edges, requiring 156 calls across the reset runs.
Depth two covers 188 pairs in 812 calls. A test wrapper remembers a rejected
generation while one request is live and refuses the next delivery. It passes
the default check. At depth two the checker reports and replays a mismatch
on `Submit`, `WrongGeneration`, `Take` at both optimization levels.
The test also keeps the six-call history that submits twice, tries a duplicate,
offers a short buffer and takes both requests. Six injected faults change
staging on a rejected submit, overwrite the length or destination on refusal,
corrupt a delivered byte or its untouched suffix, or check only the oldest
live ID. An empty-ring take with a writable destination exposes a write that
the short-buffer case misses.

## Checking progress

Use `--leads-to TRIGGER GOAL` to ask whether the goal holds at or after
every reachable occurrence of the trigger. For example, can readers keep
the first published request in [CopyHistory](../../examples/model-checking/CopyHistory.hf)
waiting forever?

```text
python tools/run.py holdfast-parser model-check examples/model-checking/CopyHistory.hf CopyHistory --leads-to published=1 firstOutcomes=1
python tools/run.py holdfast-parser model-check examples/model-checking/CopyHistory.hf CopyHistory --leads-to published=1 firstOutcomes=1 --weak-fair Deliver
```

The first run returns a counterexample. Alternating `Borrow` and `Release`
can postpone both delivery and cancellation forever. The second run checks
the same 49 states and 86 enabled edges. While the first request is pending,
`Deliver` stays enabled. Weak fairness rules out postponing it forever.
Cancellation also supplies the first outcome.

Both tests use `FIELD=VALUE`. Use `true` or `false` for a Boolean field and
a decimal byte for a `u8` field. Repeat `--weak-fair ACTION` or
`--strong-fair ACTION` for distinct transitions. Weak fairness applies
when an action stays enabled. Strong fairness also covers an action enabled
intermittently but infinitely often. Both are scheduler assumptions. A
finite graph with these assumptions always admits a fair maximal continuation
from each state. A path can reach a terminal state or a closed strongly
connected component where a repeating walk takes every internal edge.

The [checker](../../tools/toolchain/model_check.py) first requires a complete
safe graph with every declared transition reachable. It passes the exact
states and labeled edges to [musil](https://pypi.org/project/musil/) for
progress analysis. The report records the query, assumptions, reachable
trigger count and checker version. This is a development diagnostic about
the finite model. It supplies no proof of an implementation's scheduling.

When musil reports success on a graph with at most eight states and 256
edges, HoldFast independently follows each trigger until a response. It
checks for terminal states with the goal still pending and enumerates every
nonempty subset of the pending states that could recur forever. A subset
must have a nonempty path inside it between every ordered pair, including
each state and itself. This allows a repeating walk to take every internal
edge, even when it must revisit a state to take two different actions.
An action enabled throughout the subset under weak fairness, or anywhere
in it under strong fairness, must have an internal edge. An exit to the
goal counts for enabling but cannot be taken while keeping the goal pending.

The report records `progress.independent_check` as `true` on agreement or
`false` on disagreement. A disagreement yields `incomplete` with reason
`progress-disagreement`. Larger graphs report `null` for this field on
success. [Differential tests](../../tools/tests/test_holdfast_model_check.py)
compare both verdicts across all 256 ways to enable and route two actions
from two pending states to either state or a terminal goal. The tests cover
all three nonempty sets of triggering states and all nine combinations of
weak, strong or absent fairness for those actions.

- `progress-checked` (exit 0) means every trigger receives a response under
  the reported assumptions.
- `unreachable-trigger` (exit 1) refuses a vacuous result.
- A progress `counterexample` (exit 1) gives a trace from reset and a
  zero-based `trigger_index` after which the goal stays false, including at
  the trigger. A null `cycle_start` marks a terminal state. Otherwise the
  final state equals the one at `cycle_start`. Repeat the actions after that
  index forever. HoldFast verifies the pending goal, closure and enabled
  and taken counts for each fair action, then [replays](#checking-every-event)
  every step before publishing the witness.
- `incomplete` (exit 2) gives no progress verdict. The
  [search and trace bounds](../../tools/README.md#finite-state-model-checking)
  apply. Progress checking retains at most 100,000 edges and accepts up to
  16 distinct fairness assumptions. It runs separately from `--observer`
  and `--trace`, which check finite recordings.

### Replay a progress verdict in Rocq

Add `--replay-rocq` to a `--leads-to` query. For example, check why weak
fairness for `Deliver` suffices for the first request.

```text
python tools/run.py holdfast-parser model-check examples/model-checking/CopyHistory.hf CopyHistory --leads-to published=1 firstOutcomes=1 --weak-fair Deliver --replay-rocq
```

The [translator](../../tools/toolchain/model_replay.py#emit) takes the typed
machine and its resolved field and action indices. The
[interpreter](../../tools/rocq/source_machine_model.v#interpret) recomputes
initial values, guards and simultaneous assignments. It checks definedness
of byte arithmetic in evaluated expressions, the invariants, the initial
and subsequent `always` clauses, coverage and the full ordered list of
enabled edges. A changed edge, missing transition to a goal or unreachable
trigger prevents a progress proof.

The [decision](../../tools/rocq/source_machine_decision.v#decision) checks
the reported answer independently. For a counterexample it also checks the
exact trigger, waiting path and terminal state or repeating walk. The
`rocq` object records the instance and proof unit digests, checked statements,
empty assumption list and `rocqchk` result. A failed proof stops the command.
A truncated graph, failed safety check or unreachable trigger gets no progress
proof. Replay accepts at most 8,192 units of work, calculated as the state
count times the edge count (at least one) times two to the power of the
number of strongly fair actions. Exceeding this bound reports `incomplete`
with reason `progress-replay-limit`.

The [search](../../tools/rocq/source_machine_search.v#circle_iff) considers
each set of strongly fair actions a violating walk might omit. It excludes
states enabling any of them, then checks the full component of each
possible return point. A tour may revisit states to take different actions.
The [proof](../../tools/rocq/source_machine_review.v#arbitrary) relates this
finite search to arbitrary fair executions. An event recurs if no suffix
excludes it. A witness can also give a [positive schedule](../../tools/rocq/source_machine_review.v#positive)
with an occurrence after each bound or a cutoff for enabling. Every reachable
state has a [fair maximal continuation](../../tools/rocq/source_machine_review.v#nonvacuous).
These results concern the resolved machine. Parsing, type checking and the
translation into Rocq remain outside the proof, as does the deployed scheduler.

## Comparing two machines

The [retry example](../../examples/model-checking/RetryRefinement.hf) has two views of a
request. A caller sees an effect followed by a reply. The implementation
counts writes and can retry and restart in either order before the reply.
Check that every visible execution still fits the caller's model.

```text
python tools/run.py holdfast-parser model-refine examples/model-checking/RetryRefinement.hf DurableRequest examples/model-checking/RetryRefinement.hf Request --field committed=stored --field answered=received --action Commit=Apply --action Deliver=Reply --action Observe=Poll --stutter Retry --stutter Restart --preserve-progress --weak-fair Deliver --strong-fair Commit --replay-rocq
```

Give the concrete file and machine first, then the abstract file and machine.
Map every abstract field to a concrete field of the same type with
`--field ABSTRACT=CONCRETE`. For every concrete transition, specify
`--action CONCRETE=ABSTRACT` or `--stutter CONCRETE`. A stutter may change
private state. It must leave every projected field unchanged. Multiple
transitions can implement the same abstract action.

The [checker](../../tools/toolchain/model_refinement.py#check) requires two
complete, safe searches with full transition coverage. It compares resets,
then checks every enabled concrete edge, including edges to known states.
A visible edge must have both the expected guard and the expected result.
The projection may omit choices offered by the abstract machine.

The optional `--preserve-progress` adds three requirements.

1. A concrete stop must project to an abstract stop.
2. Hidden actions cannot continue forever. Removing sinks from the graph of
   hidden actions gives a bound on consecutive hidden steps from each state.
   Here the maximum is two. A cycle produces a recording ending with one
   traversal of the cycle, with its length in `cycle_length`.
3. Name a visible concrete action for each abstract fairness assumption.
   It must be enabled whenever its image is enabled. Here `Deliver` supplies
   weak fairness for `Reply` and `Commit` supplies strong fairness for `Apply`.
   These are assumptions about the scheduler.

These sufficient conditions transfer a [progress result](#checking-progress)
on the abstract machine to the same predicates on projected states. Add
`--leads-to committed=true answered=true` to the comparison to check
that a committed request eventually receives an answer. Use abstract
field names. The checker requires the trigger to occur on a reachable
concrete state and checks the response on the smaller graph. With
`--replay-rocq` the same kernel run proves trigger reachability and derives
the concrete response from the abstract result and the transfer theorem.
To examine the abstract property on its own, run the following command.

```text
python tools/run.py holdfast-parser model-check examples/model-checking/RetryRefinement.hf Request --leads-to committed=true answered=true --weak-fair Reply --strong-fair Apply --replay-rocq
```

An abstract counterexample can use a choice unavailable in the concrete
machine. The report keeps it under `abstract_response`. A refused progress
condition can reflect a limitation of this test even when the concrete
machine satisfies a particular response property.

On success, `--replay-rocq` checks the [resolved machines](../../tools/rocq/source_machine_refinement.v#refinement),
both ordered graphs, the reset and step correspondence and preservation of
all finite traces after hiding. With progress enabled it also checks the
rank and [fair execution theorem](../../tools/rocq/source_machine_refinement_review.v#progress).
The report binds both source digests, names, maps and assumptions. Resolution,
translation into Rocq and the behavior of a deployed program remain outside
this proof.

| Verdict | Exit | Meaning |
| --- | --- | --- |
| `refinement-checked` | 0 | The requested checks passed for the two finite models. |
| `refused` | 1 | A search or comparison failed. A concrete step, stop, fairness or cycle violation includes a `recording` for `--trace` on the concrete machine. |
| `incomplete` | 2 | A search, recording or proof budget ran out. |

`--max-states` applies to each search. Each graph can retain at most
100,000 edges. Kernel replay allows a total of 8,192 units across both
graphs, counting states times edges with a minimum edge count of one.
With `--leads-to` multiply the abstract cost by two for each strongly
fair action.
Malformed inputs and rejected proofs fail the command.

## Extension contract

Use the same checked pure, total transition bodies for exhaustive exploration,
implementation replay, and seeded simulation. Bind the model to the locked
declarations and their finite input domains. Each parameterized transition
must enumerate every value in its domain. Report whether an action, or an
explicitly required action instance, has a reachable enabling state. Trace
replay must check each recorded input, guard, and next state. Shrinking must
replay the shortened trace and confirm the same failure. Qualifying target
behavior requires evidence linking the executed transition to those bodies.
[Arena replay](../language/systems-profile.md#fixed-capacity-arena-trial) ·
[Deployed claims](../assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)

A leads-to clause requires its consequent at or after each reachable occurrence
of its antecedent on a fair maximal execution. Accept fairness only as an
explicit assumption on a named transition or action family. Weak fairness
requires an action enabled continuously from some point to recur. Strong
fairness requires an action enabled infinitely often to recur. Terminal states
remain valid finite executions and need their own check for a pending
consequent. Detect both a never-triggered antecedent and a trigger from which
the fairness assumptions permit no execution. Replay a violating finite trace
or a prefix and cycle with the triggering state, absent consequent, and
fairness evidence. A progress verdict requires complete search within its
declared bounds.
[Distributed progress trial](../../PLAN.md#q25ib)

For refinement, type-check the state projection and action mapping against
the selected abstract model. Check that the concrete initial state maps to an
abstract initial state and each reachable concrete step projects to a permitted
abstract step or an explicitly allowed stutter. Transport liveness only with a
separate argument about infinite stuttering and preservation of fairness.
Bind both models, the projection, and the action mapping in the verdict.
[Protocol and trace trial](../../PLAN.md#q25ib)

Symmetry reduction may permute identities only in an explicitly finite nominal
domain. The checker must establish that allowed permutations preserve the
initial set and properties, and that guards, updates, and action labels commute
with renaming. Ordering, numeric encodings, fixed identities, and calls with
unchecked behavior can violate those conditions. If reduction also covers
progress, it must preserve the declared fairness and triggering predicates.
Reconstruct and replay a concrete witness from the original initial state.
[Resource model trial](../../PLAN.md#q25bs) ·
[Assurance claim status](../extensions/assurance-profiles.md#claim-status-and-what-each-status-licenses)
