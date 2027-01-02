# SPDX-License-Identifier: Apache-2.0
"""Check the [persistent queue](../../stdlib/math/queues/Queues.hf) and an importing worklist."""

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import assurance_presets, elaborate, packages, parser
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent


def _replay() -> None:
    with temporary_directory() as directory:
        lock = directory / "worklist.lock"
        packages.lock_package(ROOT, ROOT, "worklist", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            ROOT, ROOT, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
    ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True,
           f"queue proof replay failed: {report.violations}")
    ensure(not report.coverage["assumptions"], "queue proof introduced assumptions")
    checked = {(claim.module, claim.declaration) for claim in report.claims
               if claim.establishing_outcome == "kernel-proof"}
    expected = {
        ("Math.Chains", "AppendLength"), ("Math.Chains", "AppendAssociative"), ("Math.Chains", "AppendEmpty"),
        ("Math.Queues", "EnqueueContents"), ("Math.Queues", "EnqueueAllContents"), ("Math.Queues", "EnqueueAllLength"),
        ("Math.Queues", "DequeueContents"), ("Math.Queues", "StepBalance"), ("Math.Queues", "WorkBalance"),
        ("Math.Queues", "LinearWork"), ("Math.Queues", "WorkLimit"),
        ("Tasks.Worklist", "ClaimOrder"), ("Tasks.Worklist", "ResumeBudget"),
        ("Tasks.Worklist", "NoTasks"), ("Tasks.Worklist", "RetryOrder"),
        ("Tasks.Worklist", "RepeatedTransfer"),
    }
    ensure(expected <= checked, f"missing kernel proofs: {sorted(expected - checked)}")


def _refusals() -> None:
    chunks = (ROOT / "stdlib/math/chains/Chains.hf").read_bytes()
    queues = (ROOT / "stdlib/math/queues/Queues.hf").read_bytes()
    caller = (ROOT / "examples/library-clients/worklist/Worklist.hf").read_bytes()
    with parser.cached_build(ROOT) as compiled:
        for sources, old, new, reason in (
            ((chunks, queues), b"Chains.Length(items)", b"0", "justification"),
            ((chunks, queues), b"Chains.Link<T>(item, rear)", b"rear", "equal"),
            ((chunks, queues), b"TakeReady<T>(ReverseOnto<T>(rear, Chains.Empty<T>()))",
             b"TakeReady<T>(rear)", "equal"),
            ((chunks, queues), b"Taken<T>(x, Stacks<T>(xs, rear))", b"Taken<T>(x, Stacks<T>(xs, Chains.Empty<T>()))",
             "equal"),
            ((chunks, queues), b"Succ(ChainLength<T>(rear)), Chains.Link", b"1, Chains.Link", "equal"),
            ((chunks, queues), b"Offer(_) => 2, Poll => 1", b"Offer(_) => 1, Poll => 1", "equal"),
            ((chunks, queues, caller), b"ensures Queues.Dequeue<Nat>(Retry()) == Queues.Taken<Nat>(8,",
             b"ensures Queues.Dequeue<Nat>(Retry()) == Queues.Taken<Nat>(7,", "equal"),
            ((chunks, queues, caller), b"ForkWork() == 11", b"ForkWork() == 10", "equal"),
        ):
            ensure(sources[-1].count(old) == 1, f"ambiguous mutation: {old!r}")
            changed = (*sources[:-1], sources[-1].replace(old, new))
            parsed = [(source, parser.parse_source(compiled, source, surface=True)) for source in changed]
            with raises(HoldFastError, msg=f"accepted {old!r} -> {new!r}") as failure:
                elaborate.elaborate_package(parsed)
            error = failure.exception
            ensure(error.kind == "type" and error.line > 0 and reason in error.message,
                   f"unexpected failure for {old!r}: {error}")


def cases() -> list[Case]:
    return [
        Case("persistent FIFO order and amortized work along a linear history", _replay, lane="toolchain"),
        Case("reject dropped items, wrong reversals, lost charges and out-of-order claims",
             _refusals, lane="toolchain"),
    ]
