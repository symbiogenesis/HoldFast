<!-- description: Explore the proposed HoldFast runtime for hosted applications, including ownership across foreign calls, callback lifetimes, cancellation, and recovery. -->

# Hosted application profile

This proposed profile targets applications built on an existing host runtime,
framework, and libraries. Applications can use bounded systems libraries
through their published interfaces. The host, scheduler, database driver, and
other foreign dependencies each contribute their own assumptions.
[First-release boundary](first-release.md#release-boundary)

## Shared language and hosted libraries

Choose an execution profile and an [assurance preset](../extensions/assurance-profiles.md#the-three-presets)
when composing packages. The profile supplies runtime services. A library
that depends on an allocator or event loop needs a profile that supplies it.
The preset determines which claims require evidence. Moving from Safe to
Contracted can add proof obligations without changing executable operations.
All presets require evidence for exported contracts.

Hosted and systems code share arithmetic, evaluation order, loan and move
rules, observable failure and authored contracts. Compare the two profiles
on admitted inputs with the same represented widths.

The first hosted implementation selects one host and its ABI. One candidate
uses WebAssembly GC for immutable records and unions and the Component Model
canonical ABI for calls across the host boundary. Qualification must establish
how nominal `distinct` wrappers and value passing map to that target. Map
`u8`–`u64`, `i8`–`i64` and `usize` directly to host primitive types.
Keep the [representation rules for `Nat`](first-release.md#primitive-semantics)
and avoid implicit conversion to arbitrary-precision types such as `BigInt`.
Expose idiomatic host signatures without mangled wrappers.
[Hosted runtime and binding qualification](../assurance/completion-log.md#q25eh-qualify-a-hosted-application-runtime-and-foreign-bindings) ·
[Application usability and recovery trial](../../PLAN.md#q25ei)

The hosted standard library supplies owned text, growable collections,
validated external data, scoped task and resource management, and host adapters.
Owned text preserves the [shared UTF-8 semantics](first-release.md#bytes-and-text).
An input decoder validates shape, presence, ranges and text encoding before it
publishes typed application data. Each failure identifies its location and
returns the declared error. If decoding borrows foreign storage, its contract
also establishes stability for the view's lifetime.

Each allocating operation declares its effect and what happens when allocation
fails, including whether the host terminates the process. A bounded caller can
use an adapter with caller-supplied storage and explicit capacity failure.
Add allocator-generic collection interfaces when a named client needs the same
collection operations with different allocation policies.

A scoped allocator may report when tracked allocations cross a memory-pressure
threshold. Document which allocations it counts, the units, and when it
observes a crossing. The [admitted memory budget](../extensions/assurance-profiles.md#what-complete-coverage-must-mean)
accounts for reservations and retained backing across the composition.

The profile specifies how shared object graphs are reclaimed, including cycles,
and accounts for allocations, retained handles, and collection. The test graph
contains a parent, child, and subscribed callback that refer back to each
other. Closing the subscription releases its registration and permits
reclamation. Files, sockets, subscriptions, and tasks have deterministic close
or join contracts independent of heap reclamation.

## Rain gauge application

The hosted runtime trial uses a rain gauge log. An instrument sends a sample
to `POST /rain` on a loopback HTTP server. Its body is one byte giving the
length of an observation key, that many UTF-8 bytes and exactly two bytes
giving rainfall in tenths of a millimetre, most significant byte first.
Keys are 1 through 16 bytes and compare byte for byte. Rainfall ranges from
0 through 999. The response band is 0 for dry, 1 for 1 through 99 and 2
for 100 through 999. The calibration callback for HTTP is the identity.

| Request | HTTP status | Body | Persistent effect |
| --- | --- | --- | --- |
| New reading | 201 | Decimal band | Insert key, rainfall and band atomically |
| Same key and reading | 200 | Original band | None, including after restart |
| Same key and different reading | 409 | `Conflict` | None |
| Missing, overlong or inconsistent fields | 400 | `Shape` | None |
| Invalid key encoding | 400 | `Key` | None |
| Invalid rainfall | 400 | `Rain` | None |

Check fields in table order starting with shape, before touching the store.
The [TypeScript reference](../../tools/tests/fixtures/rain_reference.mts)
uses the built-in HTTP and SQLite libraries of [the pinned Node.js release on Linux
ARM64](../../THIRD-PARTY.md#independent-nodejs-runtime). SQLite 3.54.1
retains keys for the lifetime of the database. The server processes writes
serially. Only the server owns the database connection and listening socket.
It closes both on shutdown. A request cancelled before submission cannot
change the database. After submission, retry the identical frame once with
the same key to reconcile a missing reply.

The selected binding uses Node-API 10 and C11 on little-endian LP64.
The shared operations validate the readings and compute the bands. Test
every 16-bit input against the bounded driver and hosted code. Probe both
ends and zero for each signed and unsigned scalar width and `usize`.
No mathematical value or arbitrary-precision runtime may cross this ABI.
Under [Safe](../extensions/assurance-profiles.md#the-three-presets) require
source replay, a checked range test on callback output, no undeclared premise,
and observable agreement at the selected native endpoints.

The one active subscription holds a strong reference to a same-executor
callback. It receives an immutable copy of the key and the validated rainfall.
It can run inline and unsubscribe. Reentrant submission must fail while the
callback is active. No pending result may publish after close. A later
registration receives a fresh handle. Test invalid results, thrown
exceptions, collection during a call, late delivery and a cycle through
the subscription. The hosted queue grows to four readings. Require exact
contents in order, atomic refusal on allocation failure or exhaustion and
release of every retained reference and buffer at close.

For the [application comparison](#application-acceptance), require all
observations above and zero duplicate effects. On identical fresh stores
use 30 paired runs of 256 requests with sequential keys, rotating through
0, 1, 99, 100 and 999. Alternate implementation order. Reject a median
request latency or peak resident memory above twice the reference. Report
setup, repair and upgrade time separately from execution.

### Binding, operation costs and evidence

The [shared functions](../../tools/tests/fixtures/rain.hf) take `u16` by
value. A nominal `Tenths` in the postcondition projects to the same value.
[Rocq](../../tools/rocq/rain_classification.v) proves the accepted interval
and the three exact bands over the emitted words. The
[publication model](../../tools/rocq/rain_binding.v) uses those same functions
to prove ordered append, queue bounds and preservation on refusal, including
stale handles and close during calibration. The
[bounded driver](../../tools/tests/fixtures/rain_abi.c) checks C function
pointer types and executes at both `-O0` and `-O2`. The
[Node add-on](../../tools/toolchain/rain_binding.c) repeats the scalar probes
at initialization and runs the same C lowering on real requests. All nine
scalar widths use native C arguments and results. Only exact, finite,
integral JavaScript numbers in the declared range enter the numeric adapter.
No host numeric conversion hook runs.

| Operation | Authority, checks and resource exit |
| --- | --- |
| `subscribe(callback)` | The trusted server owns the add-on. It opens one subscription per executor, with one strong Node reference and a fresh nonzero 32-bit generation. The handle detects expiry. It confers no isolation from other code with direct access to the add-on. Generation exhaustion refuses new subscriptions. |
| `submit(handle, bytes)` | Copy at most 19 bytes from an ordinary, local byte array. Validate shape, scan at most 16 key bytes for UTF-8 and check the rainfall. Invoke calibration at most once. The callback sees a string and a number. It retains no pointer into the array or queue. Reject an exception or out-of-range reply before classification. |
| `take(handle)` | Copy the oldest record into a new buffer of at most 20 bytes. Shift at most three 20-byte records. Empty and stale requests leave the queue intact. |
| `close(handle)` | Release all queue storage and the registration. A callback on the stack retains only its local values until return. Nested submission, removal and registration fail while it runs. Closing during the call cancels publication. Late calls, including after reuse, cannot invoke the handler. |

The native queue doubles from one to four slots. It acquires a new buffer
before releasing the old one. At the last growth, 40 old and 80 new bytes
coexist. The trial fills four maximum-length records, for 80 live payload
bytes including framing and bands. These numbers cover queue storage only.
The registration, stack, host buffers, V8, SQLite and allocator overhead
belong to the host. A full queue refuses before calibration. Failed growth
leaves the old queue intact but cannot undo callback effects. The
fault build injects failures at initial allocation and growth and drives
the generation to its limit. The application build omits those hooks.
Exhaustion during registration initialization fails startup. Host memory
exhaustion outside these checks may terminate the process.

The [server](../../tools/toolchain/rain_host.mts) stages at most 19 body
bytes per request. It submits on end-of-body. Disconnect during the body
discards the request. The identity callback returns immediately. A synchronous
SQLite statement can block the executor until the host returns. After
submission, losing the reply cannot cancel a write. A storage exception
returns `503 Indeterminate`. Reconcile by the same key and bytes. The
[trial](../../tools/tests/fixtures/rain_trial.mts) interrupts a partial body,
drops a committed reply, checks durable rows directly and retries in a fresh
process. It also checks a storage abort, a callback cycle reclaimed after
close, relocation during calibration and byte-distinct keys including a
leading byte order mark, embedded zero and Unicode normalization variants.

The [qualifier](../../tools/toolchain/hosted_rain.py) checks the pinned
Node binary and four headers. Use the extracted release tree with its
original layout. On Linux or in WSL, replace `NODE` with the absolute path
to its `bin/node`.

```text
python3 tools/run.py holdfast-parser check-hosted-rain --node NODE --output rain.json
python3 tools/run.py holdfast-parser check-hosted-rain --node NODE --check rain.json
```

The receipt binds the exact source, Gallina and C identities, assumption
owners, compiler, flags, native modules, host, reference and fault scripts.
Rechecking requires agreement before running the hosted trials. Under
[Safe](../extensions/assurance-profiles.md#the-three-presets), the proofs
cover the checked functions and queue model. The adapter and host tests
provide execution evidence. The trusted boundary includes source lowering,
the C compiler, loader, libc and add-on, the serial TypeScript host, Node's
reference and exception APIs, V8 collection, HTTP transport and SQLite's
statement atomicity and local persistence. The server assumes one writer,
ordinary host progress and no hostile code in its process. No unvalidated
callback result becomes a proof premise. This endpoint supplies neither a
machine-code preservation theorem nor a process-wide memory bound.

### Timing the paired HTTP runs

Run the [comparison](../../tools/toolchain/rain_measurement.py) separately
on an otherwise idle host. Each side starts a [fresh server
process](../../tools/tests/fixtures/rain_measure.mts) with an empty database.
The qualification and measurement use the [guest build
directory](../../tools/README.md#wsl-guest-layout) for SQLite files, refuse
volatile mounts and record the filesystem type. Restart means a new process
on the same working host. These tests do not simulate power loss.
The first pair starts with the reference. Reverse the order each pair.
Use sequential decimal keys from 0 through 255. A separate Python client
times each loopback POST through reading the full response, including the
first connection. It checks every status and band. After shutdown it reads
the database independently and verifies all 256 rows in order.

```text
python3 tools/run.py holdfast-parser check-hosted-rain --node NODE --measure paired.json
```

The report includes the qualification, host versions, individual nanosecond
durations, totals, medians and Linux `VmHWM` in KiB at server shutdown.
This high-water mark includes startup and excludes the client. Compare the
median of all 7,680 requests per side and the highest of its 30 memory peaks.
Reject either ratio above two. Nearest-rank p95 and maximum latencies are
diagnostic. Any missing sample, bad response or incorrect store invalidates
the run. These observations describe that machine and workload. Shared OS
caches, disk flushes and other processes can affect the ratios.
[Measurement policy](../assurance/workflow-contract.md#measurement-record-and-sampling)

### Application maintenance comparison

Use the [TypeScript reference](../../tools/tests/fixtures/rain_reference.mts)
and [hosted server](../../tools/toolchain/rain_host.mts) at `4f5eec4f` with
the same host, add-on and HTTP contract as the paired runs. Work on clean
installed copies. For both servers, route insertion through a local SQLite
library, extract a sequential asynchronous persistence helper and upgrade
the library from positional arguments to a checked reading with bounded
failure context. Keep Node.js and SQLite fixed. The two library versions
are HoldFast trial code. No external package manager is involved.

Require the following observations in the original control flow and after
each change.

- Abort an incomplete body. Disconnect after admission before the statement,
  inside a blocked SQLite write and after commit before acknowledgement.
  Prove the middle case holds the write lock by probing a second connection.
  Withhold the release until the client stops waiting. Never reuse a resource
  still accessible by the blocked call.
- Force rollback after insertion. Inspect all rows independently, restart
  the process and reconcile with at most one same-key retry per lost reply.
  Check conflict, continued service, subscription release and database close.
  Require identical checkpoint order, status, body and durable effects across
  the three versions. Check an old key under the new library.
- Reject a missing helper input and an obsolete import at their actual source
  sites. Check the hosted calibration boundary with an invalid callback.
  Require the upgraded context to preserve the primary failure on truncation,
  handle repeated and cyclic causes and disclose no key, reading or free text.

Run five alternating pairs. Record installation from local inputs, edited
lines, each failing edit and repair, time from completed edit to the
diagnostic or successful request, and the binding resources. Report raw
samples, median, nearest-rank p95 and maximum. Apply the
[diagnostic limit](../assurance/workflow-contract.md#accounting-and-decision-thresholds)
to the failing edits. Any wrong result invalidates the run. Keep the
original [latency and memory limits](#rain-gauge-application) on the
uninstrumented workload. Machine replay times do not measure human repair
time. Missing authoring history leaves the effort and adoption comparison
undecided.

#### Replaying the edits and recovery

Run the [comparison](../../tools/toolchain/rain_maintenance.py) on Linux
or in WSL with the [pinned Node distribution](../../THIRD-PARTY.md#independent-nodejs-runtime).
Keep the output separate from the binding receipt and paired HTTP samples.

```text
python3 tools/run.py holdfast-parser check-hosted-rain --node NODE --maintenance maintenance.json
```

The command checks the binding once. In each fresh installation it copies
the server, [instrumentation](../../tools/tests/fixtures/rain_watch.mts)
and [first library](../../tools/tests/fixtures/rain_store_v1.mts). Only
the hosted installation includes the compiled add-on. Both servers record
the failing statement and return `503 Indeterminate` on an insertion error.
The reference needs this exception handler for the injected storage failure.
Neither original server file changes.

The [driver](../../tools/tests/fixtures/rain_maintenance.mts) runs the server
in a dedicated Node worker. Each installation uses one SQLite file throughout
the edits, including failed edits. It tests the following stops in order.

| Stop | Last observed event before the client disconnects | Durable result after release |
| --- | --- | --- |
| Incomplete | The server received a body fragment. The client waits for the server to observe the abort. | No submission or row |
| Queued | The add-on published the native record and the server has yet to take it. The reference has validated its reading and is about to issue the insert. | One row |
| Writing | A SQLite trigger is executing. The client reaches a 25 ms socket timeout. After it closes, a second connection can read the old state and fails to start a write transaction. | One row |
| Committed | The statement has returned. A second connection sees the new row and can acquire the write lock. | One row |

At each post-submission stop a barrier keeps the server from replying until
the client's socket closes. The server owns its subscription, database and
pending record until the synchronous operation returns. The client may
abandon the wait. The worker may stall indefinitely if the host stops making
progress. Completion requires the scheduler to run both sides, the transport
to deliver admitted bytes, SQLite to return and the harness to release the
barrier. The trial watchdog invalidates a stalled run. The socket timeout
establishes no server deadline. [Progress premises](../assurance/verification-strategy.md#progress-at-a-component-boundary)

An additional trigger aborts after insertion. Python checks the ordered
rows directly before and after the server restarts in a new process. A
single retry recovers each committed band. A different reading for that
key fails. Each server must still accept a new reading. For the hosted
server the driver first returns an invalid calibration, locates the
submission in the callback stack, checks the empty native queue and
retries the same key with the correct callback result.

The helper edit leaves a free `key` in the new function. The driver checks
the failing line in the exception stack before repairing the parameter.
The [second library](../../tools/tests/fixtures/rain_store_v2.mts) removes
the positional entry point. The obsolete import must fail at module load.
After the import and call change, the library validates the key, rainfall
and band again and captures a [bounded context](#typed-error-context) on
SQLite failure. At most four nodes and six edges contain only category
tags and local identities. The underlying error stays local and survives a
zero-node budget. Node strips TypeScript annotations for this trial.
The runtime checks and the original [proof boundary](#binding-operation-costs-and-evidence)
apply to distinct parts of the application.

The JSON report binds the runner and fixtures, includes the exact diffs and
separates the initial proof and native builds from copying local files.
Installation assumes the toolchain is present. Feedback uses the Linux
monotonic clock from file close to the checked diagnostic or the first
successful response in a new process. The batch time includes that interval,
cleanup and any recovery exercises. Byte totals count the frames submitted
to the add-on and the buffers returned by `take`. Host-side and internal
copies have separate [storage costs](#binding-operation-costs-and-evidence).

## Static service providers

A caller takes service operations as explicit callable
parameters. At package composition, bind each service to one provider.
Operations that share state, such as append and recovery, use the same
instance. Record the resolved operations, provider revision, configuration
and transitive dependencies in the [package lock](first-release.md#modules-and-packages).
Bind test results to that lock and the exact input and fault script.
Changing providers requires a fresh check of the composition.

The selected operations must match the declared types and parameter modes,
accept every legal input and preserve the promised results, resource exits
and progress guarantees.
Check their [effect bounds](first-release.md#package-effect-contracts) at the
actual arguments, including calls through helpers, callbacks and cleanup.
Supply the required [authority](core-design.md#kinded-authority) separately.
Check [root grants](../extensions/assurance-profiles.md#root-approval-for-foreign-dependencies)
for each locked foreign operation and callback along each dependency path.
Reject missing or ambiguous bindings, uncovered effects and undeclared host
access before execution. A test provider cannot fall back to a live service.
These are ordinary calls with explicit [failure results](reference.md#errors-and-failure).
They require no [continuation capture](../extensions/handlers-async.md#handler-lookup-capture-and-return).
[Provider qualification](../assurance/completion-log.md#q25il-bind-services-statically-for-deterministic-tests)

## Foreign calls and callbacks

Each binding records the actual foreign ABI, representations, text conversion,
ownership on success and failure, effective authority, error translation and
callback contract. Imported declarations identify assumptions and their owners
under the [mixed-assurance rules](../extensions/assurance-profiles.md#composition-across-mixed-assurance).
A binding can copy data into owned storage, pin a moving object's backing for
the call, or transfer a retained handle with an explicit release operation.
The transfer records which side keeps the object live. A native address may
escape the call only with a contract that keeps it valid for the full retention
period. A foreign exception must be contained at the adapter and represented
according to its declared outcome before control returns to HoldFast.

A binding states whether callbacks can run inline, recur, arrive on another
executor, or arrive after cancellation or unsubscription. Before a reentrant
call, the caller restores invariants the callback may observe and accounts for
any exclusive access it retains. Use the [snapshot rules](../extensions/interior-mutability.md#snapshots-and-dependent-indices)
when a callback can change a value that a refinement mentions. Completion or
explicit quiescence releases retained backing. A runtime incapable of supplying
this guarantee needs a copy, an independently owned handle, or a narrower
interface. Exercise collection or relocation during a foreign call, an inline
callback and a late callback after close, and validate malformed foreign values.

### Refined foreign results

Discharge refined input obligations at the call site. Admit a foreign result
through a checked validator over a carrier safe to receive, through checked
foreign implementation evidence, or under a declaration-scoped assumption
allowed by the package policy. Bind an assumption to the exact foreign symbol,
ABI and implementation identity, the clause it supplies, and its provenance
and owner. Publish it through the [assumption closure](../extensions/assurance-profiles.md#composition-across-mixed-assurance)
wherever callers or optimizations consume it. A validation failure follows a
declared rejection path that preserves ownership. Exercise a malformed result,
an unapproved premise and a changed foreign implementation under a retained
receipt. [Cinch foreign code and targets](https://cinch.systems/learn/20-foreign-code-and-targets/)

### Blocking foreign calls

The hosted effect contract exposes opaque blocking calls transitively. A task
running on a cooperative executor needs a checked bound for synchronous work
between checkpoints. An offload adapter accounts for queue capacity, admission
failure, worker ownership, completion and quiescence. An interrupt adapter
accounts for delivery, acknowledgement, races and whether the interrupted
operation can still access retained backing. Reclaim or reuse the backing
only after establishing its quiescence contract. Qualify cancellation with
the call queued, executing and completing concurrently with cancellation.
[Checkpoint progress](../extensions/handlers-async.md#checkpoint-progress)

## Cancellation and transactions

Structured tasks follow the [cancellation and resource rules](../extensions/handlers-async.md#cancellation-commit-and-all-exits).
The hosted binding specifies its executor, cancellation checkpoints, backpressure,
scope exit, cleanup and any progress assumptions. A timeout ends a wait. The
scope retains the outstanding operation and its resources until their contractual
terminal state. Extracting work into a sequential async helper must account for
every checkpoint, including on the immediately ready path. Compare the original
and refactored traces with cancellation at entry, during a pending operation and
after commit. A new observable checkpoint requires a declared behavior change.

A transaction library identifies the authority that commits the change, the
durable record, the isolation promised by the provider, and the result a caller
can know after a lost reply. A request cancelled before submission can return
with no external effect. Acknowledged commit returns the committed result.
Lost acknowledgement produces an indeterminate result carrying the operation
identity and a recovery path. Retry is permitted only under a declared replay
contract, for example when the same durable key and request contents recover
the same logical outcome. The contract states the retention interval, detects
conflicting reuse of a key, and bounds retries. Once the interval expires,
an unresolved request needs explicit reconciliation. Closing a local task
cannot roll back a remote commit.

The [SQLite development fixture](../../tools/tests/fixtures/hosted_recovery.py)
applies this replay contract to an ordered append operation. It commits the
append and its replay key in one transaction and retains both for the fixture's
lifetime. An interrupted call before submission leaves the confirmed prefix
intact. If the reply is lost after commit, the caller receives the uncertain
operation's key and can recover its original result in a fresh process.
The [behavioral check](../../tools/tests/test_holdfast_hosted_recovery.py)
reads the durable effect records independently and checks that a replay or a
conflicting reuse of the key adds no record. An injected failure while
recording the key rolls back the append as well. The fixture exercises the
provider contract through Python's SQLite binding. Application and foreign
ABI qualification follow the acceptance contract below.

### Testing recovery across providers

The [upgrade trial](../../tools/tests/fixtures/append_upgrade.py) uses a
one-slot SQLite queue with one request, one retry and two generations of
workers. A migration adds a priority column and transfers the queue in one
transaction. An injected refusal after the schema change rolls back both.
If the acknowledgement is lost, repeating the migration identity retrieves
the committed generation. An old peer can negotiate the previous version
but its worker can no longer execute the request. A separate event expires
the replay receipt. The caller must then reconcile against the durable event
number and payload.

The [behavioral test](../../tools/tests/test_holdfast_append_upgrade.py)
uses a fresh connection for each operation. It independently reads the
queue, schema, worker generation, receipt, effect and reconciliation tables
after each step. It exercises every enabled edge of the
[upgrade model](../../tools/tests/fixtures/append_upgrade.hf), races a
worker against the migration and injects a duplicate effect. The
[refinement check](../tooling/model-checking.md#comparing-two-machines)
transfers the eventual reply from the [request model](../../examples/model-checking/RetryRefinement.hf)
under weak fairness for resolution and strong fairness for execution.
The model assumes the evidence for reconciliation is available.

A [second machine](../../tools/tests/fixtures/append_transport.hf) sends
up to two copies of one request. A bounded inbox can deliver either first.
It can also refuse a third copy and hold messages through one simulated
partition. The receiver sees the same durable key in either order. After
commit a copy may arrive before or after the reply. In the
[delivery test](../../tools/tests/test_holdfast_append_upgrade.py#_transport),
weak fairness for the original delivery and reconnection suffices for
eventual recovery. Removing either assumption allows a repeating timeout
or full inbox. A separate [process test](../../tools/tests/test_holdfast_append_upgrade.py#_restart)
recovers both the append and migration after the committing process exits
without sending either acknowledgement. All tests run on one host.

The [overlapping-call trial](../../tools/tests/test_holdfast_model_history.py#_sqlite)
uses separate SQLite connections. A recovery starts during a pending append
and sees no key. After a lost reply, a second recovery sees the original
event. The [history checker](../tooling/model-checking.md#checking-overlapping-calls)
places the commit between those observations and checks the retry against
an independent count of durable records. The [machine](../../tools/tests/fixtures/append_history.hf)
models one fixed key and payload after a confirmed first append.

The [same HoldFast caller](../../tools/tests/fixtures/append_caller.hf)
takes append and recovery callbacks. Its only package dependency declares the
[command type](../../tools/tests/fixtures/append_types.hf). Each
[static binding](../../tools/toolchain/static_services.py) selects both
callbacks for one store. The lock binds the resolved
[operations](../../tools/tests/fixtures/append_host.hf), adapter sources,
[frozen requests and fault script](../../tools/tests/fixtures/append_trial.py),
resource guarantees and attempt limit. Each call returns the store after one
attempt. The store retains replay identities throughout the trial.

The caller's [trial policy](../../tools/tests/fixtures/append_bindings.py#trial_policy)
grants the two callbacks to the host instance in the approved lock. Only
the SQLite trials may open the database. Dropping a reply needs one more
callback grant. The adapter manifest includes the source identities, SQLite
version, Python wrapper and extension digests for database trials. The binder
checks the declared operations against the selected provider and requires
the schedule's conditional evidence to include every grant before dispatch.
The operating system and any dynamically loaded SQLite library remain trusted.

The [package effect checker](first-release.md#package-effect-contracts)
rejects a memory binding that calls SQLite through a private helper even
when the helper's result is discarded. Rocq checks that the linked caller
produces exactly the four commands and request handles executed by the
[host adapters](../../tools/tests/fixtures/append_bindings.py).
The adapters and SQLite are trusted for their host behavior. The memory
adapter receives no database handle, file, network or clock service.

| Provider | First append after the confirmed prefix | Recovery and retry | Reuse with different bytes |
| --- | --- | --- | --- |
| Memory | `Committed(2)` | `Committed(2)` | `KeyConflict` |
| SQLite | `Committed(2)` | `Committed(2)` | `KeyConflict` |
| SQLite with the first reply dropped after commit | `Indeterminate("second")` | `Committed(2)` | `KeyConflict` |

The [trial](../../tools/tests/test_holdfast_hosted_recovery_bindings.py)
inspects records independently for exactly one new append. It repeats
recovery and retry in a fresh process for both SQLite runs. Memory results
cover caller behavior only. Run the locked trial in WSL or Linux with
`python3 tools/run.py test --only holdfast_hosted_recovery --require-toolchain`.
The [hosted application trial](../../PLAN.md#q25ei) covers recovery through
the selected application's foreign binding.

### Recovery between processes

The [append trial](../../tools/tests/test_holdfast_append_nodes.py)
runs the [projected roles](../extensions/quotients-relational-sessions.md#forwarding-sessions)
in separate local processes. A scheduler routes one bounded message at a
time over pipes. The coordinator accepts protocol versions 1 and 2.
It retains up to two distinct pending requests until their receipts
arrive. The worker records the event, payload, creation tick and retry
count in its own SQLite store. The two stores commit independently.

Each fresh attempt has a larger number from one scheduler. Each store
records its last accepted number in the transaction so that a delayed
message cannot spend a retry after restart. On upgrade, prior events keep
their origin and the old worker loses access. The test drops messages at
each of the four boundaries, stops the sender, and retries with the same
key. Another run delivers two keys out of order across an upgrade. It
checks the peak pending count and reports the elapsed time from the first
clock advance through recovery and drain, including process starts.

One append retry and read-only queries are available until two service
ticks after commit. The clock survives upgrade and rejects rollback.
After expiry the caller supplies the original event number, key and
contents for reconciliation. The worker keeps the durable effects for
the entire run. The [transaction proof](../../tools/rocq/append_ledger.v#recovery)
covers arbitrary finite sequences of serialized deliveries, clock
advances and migration attempts. The [recorded replay](../../tools/tests/test_holdfast_append_ledger.py)
checks each reply and database snapshot for three keys.

The [independent machine](../../tools/tests/fixtures/append_nodes.hf)
starts with one admitted key. Its [observer](../tooling/model-checking.md#checking-every-edge)
reads both stores after each operation. Eventual response requires weak
fairness for commit and resolution, including access to reconciliation
evidence. The scheduler controls time, delivery and process exits.
SQLite atomicity, real deployment clocks and scheduling on independent
hosts are outside the proof. Run the checks on Linux or WSL.

```text
python3 tools/run.py test --only holdfast_session_relay --require-toolchain
python3 tools/run.py test --only holdfast_append_nodes --require-toolchain
python3 tools/run.py test --only holdfast_append_ledger --require-toolchain
```

### Recovering a stopped scheduler

The [loopback trial](../../tools/tests/test_holdfast_append_scheduler.py)
puts the [scheduler](../../tools/tests/fixtures/append_scheduler.py) in
a fifth process alongside the client, coordinator and two worker generations.
Each activation makes at most two visits. Each hop uses a fresh
[TCP connection](../../tools/tests/fixtures/append_network.py) with a
4,096-byte JSON limit. The test can isolate both workers while leaving
their control paths available or close a connection after processing a
message. All processes run on one host.

The scheduler keeps a separate SQLite store. Before sending, it commits
the next attempt number, moves the oldest eligible request to the back
and changes a fresh append to a pending query. After a crash the query
can recover the original event without spending the worker's one retry.
Only an unknown result permits a fresh append. A request awaiting evidence
occupies one of the two slots but leaves the other free to run. Completed
results remain available throughout the trial. Exhausting the 63-bit
sequence stops fresh admissions and visits while preserving completed
results and remaining work.

The [scheduler laws](../../tools/rocq/append_scheduler.v#histories) use
the [worker transaction model](../../tools/rocq/append_ledger.v#deliver).
Assume one writer, serialized calls, a fixed payload for each key and
faithful delivery or loss. A visit may stop before worker execution,
after execution or after the scheduler records the result. Across any
finite sequence of these visits, evidence inputs, migrations and clock
updates, a finished job retains the matching event and the worker retry
set stays empty. From a valid state at most two reliable visits to one
key suffice, using the current worker and the correct event evidence
between visits if needed. This bound assumes available attempt numbers
and no intervening actions. The [recording](../../tools/tests/test_holdfast_append_schedule_proof.py#_record)
compares worker rows and both job states after each action.

Two [finite machines](../../tools/tests/fixtures/append_scheduler.hf)
check [observations on every reachable edge](../tooling/model-checking.md#checking-every-edge).
One pending job requires weak fairness of reconnecting and of visits
that deliver an answer when connected. In the paired trial, the first
event has expired while the second is still readable. Weak fairness of
service and strong fairness of supplying correct evidence suffice to
drain both. Repeated wrong evidence can keep disabling the correct input,
so weak fairness of supply alone allows starvation. The progress proofs
assume those schedules. The host supplies the fault injections, decodes
the SQLite records and associates them with the running processes.

```text
python3 tools/run.py test --only holdfast_append_schedule --require-toolchain
```

### Typed error context

The hosted error-context trial attaches structured, typed fields to a declared
failure as it propagates. Collect fields after failure from admitted values
or valid snapshots, with explicit lifetime, disclosure and allocation policy.
Keep the primary error and its resource result if context collection exhausts
its budget. A bounded causal graph preserves shared causes using stable
record-local identities. Serialization records a reference on a repeated node
and documents any depth, node or byte truncation. Keep diagnostic data separate
from the durable keys used to reconcile operations.

Compare the success path with the same program without context collection.
Check emitted code and measurement for any capture, allocation, formatting or
evaluation cost before claiming zero success-path cost. Exercise a failure
with shared or cyclic causes and an exhausted context budget.

## Application acceptance

Freeze one independently chosen hosted application, its host-native C# or
TypeScript implementation, framework and dependency versions, observable
behavior and acceptance thresholds before implementation. Use a real UI event
or HTTP endpoint, a foreign library, persistent storage, input validation, and
cancellation while work is outstanding. Exercise the same workflow across both
implementations, including installation, running, debugging across the binding,
refactoring a helper and upgrading a dependency. Record proof endpoints and
assumptions separately for application code and the foreign runtime.

| Exercise | Required observation |
| --- | --- |
| Incorrect external input and resource exhaustion | A malformed value never acquires its proposed refinement. Capacity refusal preserves the documented caller state. Host allocation failure follows the declared process or recovery policy. |
| Reentrancy and closure | Retained callbacks use live state. Unsubscribing prevents further authorized effects according to the binding, including callbacks already in flight. Every file and registration has one accountable close. |
| Commit, interruption and restart | Inject loss before submission, after durable commit but before reply, and after process restart. Reconcile by operation identity. Replaying the same key produces at most one durable side effect within the promised interval. |
| Daily use | Record setup and authoring time, first useful diagnostic and edit-to-run latency, annotations, repairs after the two changes, framework glue, idiomatic host-facing ABI signatures (verifying zero `BigInt` leakage from `Nat`), allocation or copying at the binding, peak memory and request latency. Include failed and abandoned attempts. |

For a workload with a scoped allocator, record peak live payload bytes, peak
backing consumed including padding and backing awaiting reclamation, and any
reserved capacity. The [fixed-capacity arena trial](systems-profile.md#fixed-capacity-arena-trial)
illustrates these measurements for a bump allocator.

Use the [adoption protocol](../assurance/workflow-contract.md#first-release-qualification-and-adoption)
to judge usability against the frozen task. A successful host-native run supplies
behavioral evidence. Each stronger proof claim identifies its subject, endpoint
and assumptions, including the implementation of any predicate used to admit a
foreign value.
