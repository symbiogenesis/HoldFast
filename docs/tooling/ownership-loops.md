<!-- description: Check the bounded worker and publication retry loops against transfer rules, Rocq models and instrumented C11 baselines. -->

# Bounded ownership loops

The [worker and publisher](../../tools/tests/fixtures/ownership-loops.hf)
both transfer ownership on a retry. Check whether each path returns the
right resource when its budget runs out. Install the [native tools](../../tools/README.md#native-tooling),
including a C compiler with `-fstack-usage` and the `nm` utility. Use
`python3` on Linux or in WSL.

```text
python tools/run.py holdfast-parser check-ownership-loops
```

The report includes the emitted C, source locations of transfers and restored
loans, input digests, proof inventory and native measurements. To check an edit,
pass a file containing both functions as the final argument. Use
`holdfast-parser fmt FILE --syntax-only` for [canonical layout](authoring-tools.md#formatting-and-linting-mathematical-source).
The [editor grammar](highlighting.md#executable-qualification) also checks
recovery and repair after an incomplete measure.

## Checked clients

The [surface parser](../language/surface-grammar.md#ownership-loops) recognizes
loop expressions, `break` with a value and `recur`. The separate
[checker](../../tools/toolchain/ownership_loops.py) accepts the following two
control flows over fixed, synchronous operation interfaces.

- [Work](../language/reference.md#ownership-loops) takes a job and a budget.
  Zero budget returns the job without calling `Done`. Otherwise the shared
  loan ends after the test. Completion returns the job. On the other path,
  `Advance` consumes it and supplies its successor, either directly to
  `recur` or via an immutable local.
- [Publish](../assurance/verification-strategy.md#bounded-publication-retries)
  takes a slot, a matching tracked permit and a positive budget.
  `TryPublish` borrows the slot exclusively, consumes the permit and finishes
  its write before either branch. Success returns a published permit.
  A retry either sends its restored permit to the header or returns it with
  the last error when the budget reaches one.

Both loops check the [header invariant and measure](../language/core-design.md#ownership-loops).
The remaining budget starts at the caller's bound. Its lower bound is zero for
the worker and one for publication. Each back edge rules out equality at the
lower bound before subtracting one. A move in the first argument takes effect
before the checker inspects the second. A conflicting use or a propagated
failure there identifies the earlier transfer. A captured borrow can also
identify its origin and later demand. [Transfer rules](../language/loan-analysis.md#ownership-loop-transfers)
and [refusal cases](../../tools/tests/test_holdfast_ownership_loops.py)

The checker accepts local renaming, named invariants and either order of
publication arms. It refuses other call interfaces, additional effects,
nested loops, cleanup scopes, open invariants and exits that need other
resource derivations. The mathematical elaborator and general synchronous
lowerer have separate input fragments.

## Evidence boundary

The [Rocq model](../../tools/rocq/ownership_loops.v) quantifies over total
job operations and sequential updates confined to the slot payload.
Induction reconstructs the owner or same-slot permit at each step from
the represented execution. It also bounds calls and preserves the enclosing
frame. The [replay](../../tools/toolchain/ownership_trial.py) audits these
theorems with `Print Assumptions` and `rocqchk`.

The native comparison exercises the checker and C emitter on concrete inputs.
The [independent baseline](../../tools/tests/fixtures/ownership-baseline.c)
calls the same instrumented operations in bounded loops. Both implementations
must reproduce the job passed to every test and advance, the slot payload
and frame before and after every publication attempt, and the final result.
The controls include changes that restore the expected values before exit.
Each client transfers its final resource directly to the caller. Neither
client schedules a destructor. Publication retains the tag and error while
erasing the permit.
Each back edge reuses the same stack frame.

At `-O0` and `-O2` with inlining disabled, the report pairs code size in bytes
with static frame size for each function and its baseline. These figures
exclude callees. They depend on the local compiler and host. The inductive
laws cover the transition model. Native replay tests the emitted code and
does not certify a deployed image or a concurrent publication protocol.
