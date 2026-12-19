# SPDX-License-Identifier: Apache-2.0
"""Check the [release and reclamation gate](../../docs/language/first-release.md#bounded-pool-accounting)."""

from dataclasses import replace

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import rocq_cache, solver_ledger
from toolchain.bounded_pool import (
    BoundedPoolChecker,
    HandleSpec,
    PoolManifest,
    PoolOpSpec,
    PoolTraceSpec,
    PoolUsage,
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


def _restore_traces() -> tuple[PoolTraceSpec, ...]:
    older = HandleSpec(1, 0, 0)
    retired = HandleSpec(1, 1, 0)
    scratch = HandleSpec(1, 2, 0)
    last = HandleSpec(1, 3, 0)
    other = HandleSpec(2, 0, 0)
    start = (
        PoolOpSpec("old", "alloc", 1, data=(1, 2)),
        PoolOpSpec("old_reader", "borrow_reader", 1, older),
        PoolOpSpec("old_ref", "add_surviving_ref", 1, slot_idx=0, ref_gen=0, ref_epoch=0),
        PoolOpSpec("retirable", "alloc", 1, data=(3,)),
        PoolOpSpec("retired_reader", "borrow_reader", 1, retired),
        PoolOpSpec("retire", "release", 1, retired),
        PoolOpSpec("mark", "checkpoint", 1),
        PoolOpSpec("scratch", "alloc", 1, data=(4,)),
        PoolOpSpec("last", "alloc", 1, data=(5, 6)),
        PoolOpSpec("other", "alloc", 2, data=(7, 8)),
        PoolOpSpec("copy", "copy_to_owned", 2, other),
    )
    restore = PoolOpSpec("restore", "restore_checkpoint", 1, checkpoint=1)
    base = PoolTraceSpec(
        "MixedEpochRestore", (PoolManifest(1, "scratch", 4, slot_bytes=4),
                              PoolManifest(2, "other", 1, slot_bytes=8)),
        (*start, restore), owned_capacity_bytes=2, memory_budget_bytes=450,
        expected_owned_bytes=(7, 8),
    )
    blocked = replace(
        base, name="LateRestoreReader", steps=(*start, PoolOpSpec("last_reader", "borrow_reader", 1, last), restore),
        expected_accepted=False, expected_refusal="ErrRestoreHazard",
    )
    stale = replace(
        base, name="StaleCheckpointWrite",
        steps=(*base.steps, PoolOpSpec("reuse", "alloc", 1, data=(9,)),
               PoolOpSpec("stale_write", "write", 1, scratch, data=(10,))),
        expected_accepted=False, expected_refusal="ErrStaleGeneration",
    )
    return base, blocked, stale


def _check_restore_frame() -> None:
    checker = BoundedPoolChecker()
    success, blocked, stale = _restore_traces()
    before = checker.verify_trace(replace(success, steps=success.steps[:-1]))
    after = checker.verify_trace(success)
    first = before.final_pools[0]
    slots = first["slots"]
    if not isinstance(slots, list):
        raise TypeError("missing pre-restore slot states")
    free = {"state": "free", "gen": 1, "bytes": [], "readers": 0, "epoch": 0}
    ensure(after.matches(success) and after.owned_bytes == before.owned_bytes
           and after.final_pools == ({**first, "slots": [*slots[:2], free, free]}, before.final_pools[1]),
           "restore changed the frame or failed to advance scratch generations")
    ensure(after.memory is not None and after.memory.peak_bytes == PoolUsage(9, 7, 24, 4)
           and after.memory.final_bytes == PoolUsage(6, 4, 16, 4), "restore charged the wrong backing")
    for spec in (blocked, stale):
        before_refusal = checker.verify_trace(replace(spec, steps=spec.steps[:-1]))
        refusal = checker.verify_trace(spec)
        ensure(before_refusal.accepted and refusal.matches(spec) and refusal.final_pools == before_refusal.final_pools
               and refusal.memory == before_refusal.memory and refusal.owned_bytes == before_refusal.owned_bytes,
               f"{spec.name}: refusal changed backing, accounting or retained copy")


def _replay_restore_frame() -> None:
    checker = BoundedPoolChecker()
    verdicts = [checker.verify_trace(spec) for spec in _restore_traces()]
    ensure(all(v.emitted_gallina and "trace_memory" in v.audited_targets for v in verdicts),
           "missing restore replay or memory proof")
    checker._verify_gallina_batch([(v.module_name, v.emitted_gallina, v.audited_targets) for v in verdicts])
    blocked = verdicts[1]
    changed = blocked.emitted_gallina.replace("(BoundedPool.OpBorrowReader 1 (BoundedPool.mkHandle 1 3 0));", "", 1)
    ensure(changed != blocked.emitted_gallina, "no late reader to remove")
    with raises(RuntimeError) as fault:
        checker.verify_gallina_in_rocq(blocked.module_name, changed, blocked.audited_targets)
    ensure("eq_refl" in str(fault.exception), f"wrong refusal for missing restore hazard: {fault.exception}")


def _nested_and_cross_pool_traces() -> tuple[PoolTraceSpec, ...]:
    ep0_h = HandleSpec(1, 0, 0)
    ep1_h = HandleSpec(1, 1, 0)
    ep2_last_h = HandleSpec(1, 3, 0)
    other_h = HandleSpec(2, 0, 0)
    manifests = (PoolManifest(1, "nested", 4, slot_bytes=4), PoolManifest(2, "other", 1, slot_bytes=8))
    setup = (
        PoolOpSpec("alloc_ep0", "alloc", 1, data=(1, 2)),
        PoolOpSpec("ep0_reader", "borrow_reader", 1, ep0_h),
        PoolOpSpec("ep0_ref", "add_surviving_ref", 1, slot_idx=0, ref_gen=0, ref_epoch=0),
        PoolOpSpec("cp1", "checkpoint", 1),
        PoolOpSpec("alloc_ep1", "alloc", 1, data=(3,)),
        PoolOpSpec("ep1_reader", "borrow_reader", 1, ep1_h),
        PoolOpSpec("cp2", "checkpoint", 1),
        PoolOpSpec("alloc_ep2_a", "alloc", 1, data=(4,)),
        PoolOpSpec("alloc_ep2_b", "alloc", 1, data=(5, 6)),
        PoolOpSpec("alloc_other", "alloc", 2, data=(7, 8)),
        PoolOpSpec("copy_other", "copy_to_owned", 2, other_h),
    )
    restore_inner = PoolOpSpec("restore_inner", "restore_checkpoint", 1, checkpoint=2)
    close_ep1 = PoolOpSpec("close_ep1_reader", "end_reader", 1, ep1_h)
    restore_outer = PoolOpSpec("restore_outer", "restore_checkpoint", 1, checkpoint=1)
    nested = PoolTraceSpec(
        "NestedCheckpointRestore",
        manifests,
        (
            *setup,
            restore_inner,
            close_ep1,
            restore_outer,
            PoolOpSpec("reuse_a", "alloc", 1, data=(9,)),
            PoolOpSpec("reuse_b", "alloc", 1, data=(10, 11)),
        ),
        owned_capacity_bytes=2,
        memory_budget_bytes=450,
        expected_owned_bytes=(7, 8),
    )
    inner_blocked = replace(
        nested,
        name="NestedInnerReaderBlocksInnerRestore",
        steps=(*setup, PoolOpSpec("ep2_reader", "borrow_reader", 1, ep2_last_h), restore_inner),
        expected_accepted=False,
        expected_refusal="ErrRestoreHazard",
    )
    outer_blocked = replace(
        nested,
        name="NestedOuterRefBlocksOuterRestore",
        steps=(
            *setup[:6],
            PoolOpSpec("ep1_ref", "add_surviving_ref", 1, slot_idx=1, ref_gen=0, ref_epoch=1),
            *setup[6:],
            restore_inner,
            close_ep1,
            restore_outer,
        ),
        expected_accepted=False,
        expected_refusal="ErrRestoreHazard",
    )
    cross_pool = PoolTraceSpec(
        "CrossPoolMutationRefused",
        manifests,
        (
            PoolOpSpec("alloc_p1", "alloc", 1, data=(1, 2)),
            PoolOpSpec("alloc_p2", "alloc", 2, data=(7, 8)),
            PoolOpSpec("copy_p2", "copy_to_owned", 2, other_h),
            PoolOpSpec("cross_write", "write", 1, other_h, data=(9,)),
        ),
        expected_accepted=False,
        expected_refusal="ErrCrossPool",
        owned_capacity_bytes=2,
        memory_budget_bytes=450,
        expected_owned_bytes=(7, 8),
    )
    gen_mono = PoolTraceSpec(
        "MultiEpochGenerationMonotonic",
        (PoolManifest(1, "genpool", 1, slot_bytes=4),),
        (
            PoolOpSpec("alloc_g0", "alloc", 1, data=(1, 2)),
            PoolOpSpec("release_g0", "release", 1, HandleSpec(1, 0, 0)),
            PoolOpSpec("reclaim_g0", "reclaim", 1, slot_idx=0),
            PoolOpSpec("cp1", "checkpoint", 1),
            PoolOpSpec("alloc_g1", "alloc", 1, data=(3, 4)),
            PoolOpSpec("restore_cp1", "restore_checkpoint", 1, checkpoint=1),
            PoolOpSpec("alloc_g2", "alloc", 1, data=(5, 6)),
            PoolOpSpec("stale_write_g1", "write", 1, HandleSpec(1, 0, 1), data=(9, 9)),
        ),
        expected_accepted=False,
        expected_refusal="ErrStaleGeneration",
        memory_budget_bytes=108,
    )
    return nested, inner_blocked, outer_blocked, cross_pool, gen_mono


_NESTED_POOL_PROOFS = (
    "cross_pool_handle_operations_refused",
    "step_world_preserves_other_pools",
    "slot_generation_monotonic",
    "nested_checkpoint_restore_preserves_inner_older",
)


def _check_nested_and_cross_pool() -> None:
    checker = BoundedPoolChecker()
    nested, inner_blocked, outer_blocked, cross_pool, gen_mono = _nested_and_cross_pool_traces()

    pre_inner = checker.verify_trace(replace(nested, steps=nested.steps[:11]))
    post_inner = checker.verify_trace(replace(nested, steps=nested.steps[:12]))
    post_outer = checker.verify_trace(replace(nested, steps=nested.steps[:14]))
    final = checker.verify_trace(nested)

    pre_slots = pre_inner.final_pools[0]["slots"]
    if not isinstance(pre_slots, list):
        raise TypeError("missing pre-inner-restore slots")
    free_g1 = {"state": "free", "gen": 1, "bytes": [], "readers": 0, "epoch": 0}
    ensure(
        post_inner.accepted
        and post_inner.owned_bytes == (7, 8)
        and post_inner.final_pools == (
            {**pre_inner.final_pools[0], "slots": [*pre_slots[:2], free_g1, free_g1]},
            pre_inner.final_pools[1],
        ),
        "inner restore did not recycle only epoch-2 slots while preserving older slots and pool 2",
    )
    ensure(
        post_outer.accepted
        and post_outer.owned_bytes == (7, 8)
        and post_outer.final_pools == (
            {**pre_inner.final_pools[0], "slots": [pre_slots[0], free_g1, free_g1, free_g1]},
            pre_inner.final_pools[1],
        ),
        "outer restore did not recycle epoch-1 slot to gen 1 while preserving epoch-0 slot and pool 2",
    )
    ensure(
        final.matches(nested)
        and final.final_pools[0]["slots"] == [
            pre_slots[0],
            {"state": "live", "gen": 1, "bytes": [9], "readers": 0, "epoch": 2},
            {"state": "live", "gen": 1, "bytes": [10, 11], "readers": 0, "epoch": 2},
            free_g1,
        ]
        and final.final_pools[1] == pre_inner.final_pools[1],
        "post-outer allocations did not reuse slots at gen 1 while preserving epoch-0 slot and pool 2",
    )
    ensure(
        final.memory is not None
        and final.memory.peak_bytes == PoolUsage(10, 8, 24, 0)
        and final.memory.final_bytes == PoolUsage(9, 7, 20, 0),
        "nested checkpoint accounting mismatch",
    )

    for spec in (inner_blocked, outer_blocked, cross_pool, gen_mono):
        before = checker.verify_trace(replace(spec, steps=spec.steps[:-1]))
        refused = checker.verify_trace(spec)
        ensure(
            before.accepted
            and refused.matches(spec)
            and refused.final_pools == before.final_pools
            and refused.memory == before.memory
            and refused.owned_bytes == before.owned_bytes,
            f"{spec.name}: refusal did not preserve prior state, accounting, or owned copy",
        )

    other_h = HandleSpec(2, 0, 0)
    before_cross = checker.verify_trace(replace(cross_pool, steps=cross_pool.steps[:-1]))
    for op in (
        PoolOpSpec("cross_borrow", "borrow_reader", 1, other_h),
        PoolOpSpec("cross_release", "release", 1, other_h),
    ):
        alt = replace(cross_pool, steps=(*cross_pool.steps[:-1], op))
        verdict = checker.verify_trace(alt)
        ensure(
            verdict.matches(alt)
            and verdict.final_pools == before_cross.final_pools
            and verdict.memory == before_cross.memory
            and verdict.owned_bytes == before_cross.owned_bytes,
            f"{op.label}: cross-pool operation was not atomically refused",
        )

    # Confirm generation progression 0 -> 1 -> 2 across reclaim and checkpoint restore.
    def slot0_gen(verdict_steps: tuple[PoolOpSpec, ...]) -> int:
        slots = checker.verify_trace(replace(gen_mono, steps=verdict_steps)).final_pools[0]["slots"]
        if not isinstance(slots, list) or not isinstance(slots[0], dict):
            raise TypeError("missing slot 0 state")
        gen = slots[0]["gen"]
        if not isinstance(gen, int):
            raise TypeError("slot 0 gen must be an int")
        return gen

    gens = (slot0_gen(gen_mono.steps[:1]), slot0_gen(gen_mono.steps[:5]), slot0_gen(gen_mono.steps[:7]))
    ensure(gens == (0, 1, 2), f"expected monotonic generations (0, 1, 2), got {gens}")


def _replay_nested_and_cross_pool() -> None:
    checker = BoundedPoolChecker()
    verdicts = [checker.verify_trace(spec) for spec in _nested_and_cross_pool_traces()]
    ensure(
        all(v.emitted_gallina and "trace_memory" in v.audited_targets for v in verdicts),
        "missing nested/cross-pool replay or memory proof",
    )
    checker._verify_gallina_batch([(v.module_name, v.emitted_gallina, v.audited_targets) for v in verdicts])

    rocq_source = (TOOLS / "rocq" / "bounded_pool.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "bounded_pool.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("bounded_pool.v", rocq_source.encode("utf-8"))],
        audit_imports=("bounded_pool",),
        theorem_refs=[f"BoundedPool.{name}" for name in _NESTED_POOL_PROOFS],
        module_name="BoundedPool",
        audit_filename="AuditNestedPool.v",
        prefix="holdfast-nested-pool-proofs-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")

    nested_verdict = verdicts[0]
    changed = nested_verdict.emitted_gallina.replace(
        "(BoundedPool.OpEndReader 1 (BoundedPool.mkHandle 1 1 0));", "", 1
    )
    ensure(changed != nested_verdict.emitted_gallina, "no inner reader close to remove")
    with raises(RuntimeError) as fault:
        checker.verify_gallina_in_rocq(nested_verdict.module_name, changed, nested_verdict.audited_targets)
    ensure("eq_refl" in str(fault.exception), f"wrong refusal for missing inner reader close: {fault.exception}")


def cases() -> list[Case]:
    return [
        Case("pool release drains exactly the outstanding readers and references", _check),
        Case("pool cleanup outcomes and missing close replay in Rocq", _replay, lane="toolchain"),
        Case("mixed-epoch restore preserves older backing and refuses atomically", _check_restore_frame),
        Case("mixed-epoch pool restore, stale generation and late reader replay in Rocq", _replay_restore_frame,
             lane="toolchain"),
        Case("nested checkpoints, cross-pool mutation refusals and monotonic generations",
             _check_nested_and_cross_pool),
        Case("nested checkpoints, cross-pool theorems and missing inner close replay in Rocq",
             _replay_nested_and_cross_pool, lane="toolchain"),
    ]
