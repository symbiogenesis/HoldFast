# SPDX-License-Identifier: Apache-2.0
"""Check the [release and reclamation gate](../../docs/language/first-release.md#bounded-pool-accounting)."""

from dataclasses import replace

from tests.harness import Case, ensure, raises
from toolchain.bounded_pool import (
    BoundedPoolChecker,
    HandleSpec,
    PoolManifest,
    PoolOpSpec,
    PoolTraceSpec,
)

INDEPENDENT_CASES = True


def _traces() -> list[PoolTraceSpec]:
    handle = HandleSpec(1, 0, 0)
    start = (PoolOpSpec("mark", "checkpoint", 1), PoolOpSpec("alloc", "alloc", 1, data=(9, 3)))
    borrow = PoolOpSpec("borrow", "borrow_reader", 1, handle)
    release = PoolOpSpec("release", "release", 1, handle)
    close = PoolOpSpec("close", "end_reader", 1, handle)
    pin = PoolOpSpec("retain", "add_surviving_ref", 1, slot_idx=0, ref_gen=0, ref_epoch=1)
    drop = replace(pin, kind="drop_surviving_ref", label="drop")
    reclaim = PoolOpSpec("reclaim", "reclaim", 1, slot_idx=0)
    restore = PoolOpSpec("restore", "restore_checkpoint", 1, checkpoint=1)
    write = PoolOpSpec("write", "write", 1, handle, data=(17,))
    drained = (borrow, borrow, pin, pin, release, close, drop, close, drop, reclaim)
    cases = (
        ("DrainAndReuse", (*drained, PoolOpSpec("reuse", "alloc", 1, data=(15,))), None),
        ("OneOutstanding", (borrow, borrow, release, close, reclaim), "ErrNotQuiescent"),
        ("OneReference", (pin, pin, release, drop, reclaim), "ErrNotQuiescent"),
        ("CheckpointAlias", (pin, pin, drop, restore), "ErrRestoreHazard"),
        ("ForgedEpoch", (replace(pin, ref_epoch=0), restore), "ErrInvalidEpoch"),
        ("WrongGeneration", (replace(pin, ref_gen=1),), "ErrStaleGeneration"),
        ("NoBacking", (replace(pin, slot_idx=1),), "ErrInvalidSlot"),
        ("StaleClose", (*drained, close), "ErrStaleGeneration"),
        ("ExtraClose", (borrow, release, close, close), "ErrNoActiveReader"),
        ("LateBorrow", (borrow, release, borrow), "ErrInvalidSlot"),
        ("LateReference", (release, pin), "ErrInvalidSlot"),
        ("UnmatchedDrop", (pin, drop, drop), "ErrMissingReference"),
        ("ReaderWrite", (borrow, write), "ErrNotQuiescent"),
        ("PinnedWrite", (pin, write), "ErrNotQuiescent"),
        ("QuiescentWrite", (pin, borrow, close, drop, write), None),
    )
    return [
        PoolTraceSpec(name, (PoolManifest(1, "pool", 2, slot_bytes=4),), (*start, *ops),
                      reason is None, reason, memory_budget_bytes=184)
        for name, ops, reason in cases
    ]


def _check() -> None:
    checker = BoundedPoolChecker()
    failures = []
    for spec in _traces():
        result = checker.verify_trace(spec)
        if not result.matches(spec):
            failures.append((spec.name, result.refusal_reason))
        elif spec.expected_accepted:
            slots = result.final_pools[0]["slots"]
            reused = spec.name == "DrainAndReuse"
            expected = {"state": "live", "gen": int(reused), "bytes": [15 if reused else 17], "readers": 0, "epoch": 1}
            ensure(isinstance(slots, list) and slots[0] == expected and result.final_pools[0]["refs"] == [],
                   "unbalanced loans, wrong allocation generation or contents")
        elif spec.name in ("ReaderWrite", "PinnedWrite"):
            slots = result.final_pools[0]["slots"]
            ensure(isinstance(slots, list) and slots[0]["bytes"] == [9, 3], "conflicting write changed backing")
    ensure(not failures, f"wrong cleanup outcomes: {failures}")


def _replay() -> None:
    checker = BoundedPoolChecker()
    verdicts = [checker.verify_trace(spec) for spec in _traces()]
    ensure(all(v.emitted_gallina for v in verdicts), "missing cleanup replay")
    checker._verify_gallina_batch([(v.module_name, v.emitted_gallina, v.audited_targets) for v in verdicts])
    success = verdicts[0]
    changed = success.emitted_gallina.replace("(BoundedPool.OpEndReader 1 (BoundedPool.mkHandle 1 0 0));", "", 1)
    ensure(changed != success.emitted_gallina, "no close to remove")
    with raises(RuntimeError) as fault:
        checker.verify_gallina_in_rocq(success.module_name, changed, success.audited_targets)
    ensure("eq_refl" in str(fault.exception), f"wrong refusal for missing reader close: {fault.exception}")


def cases() -> list[Case]:
    return [
        Case("pool release drains exactly the outstanding readers and references", _check),
        Case("pool cleanup outcomes and missing close replay in Rocq", _replay, lane="toolchain"),
    ]
