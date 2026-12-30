# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq BoundedPool proofs and explicit bounded-pool/checkpoint verifier (Q25bx)."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
from dataclasses import replace
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    elaborate,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError
from toolchain.bounded_pool import (
    BoundedPoolChecker,
    HandleSpec,
    PoolManifest,
    PoolOpSpec,
    PoolTraceSpec,
    PoolUsage,
    main,
    spec_to_dict,
    verify_links,
)
from toolchain.cli import holdfast_parser

INDEPENDENT_CASES = True

_POOL_PROOFS = (
    "alloc_returns_fresh_or_exhausted",
    "no_double_alloc_same_slot",
    "quiescence_required_for_reclaim",
    "non_quiescent_reclaim_refused",
    "stale_generation_handle_rejected",
    "cross_pool_handle_rejected",
    "checkpoint_reclaim_refused_with_surviving_ref",
    "checkpoint_reclaim_refused_with_live_reader",
    "checkpoint_reclaim_preserves_frame",
    "owned_copy_survives_reclaim_and_overwrite",
    "registration_has_live_origin",
    "drop_one_exact",
    "write_requires_quiescence",
    "drain_quarantined",
    "drained_reuse",
    "pool_capacity_invariant",
    "eval_trace_capacity_invariant",
    "measured_final_state",
    "measured_prefix_bound",
    "measured_usage_bound",
)


def _rocq_bounded_pool_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "bounded_pool.v").read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(rocq_source), "bounded_pool.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("bounded_pool.v", rocq_source.encode("utf-8"))],
        audit_imports=("bounded_pool",),
        theorem_refs=[f"BoundedPool.{name}" for name in _POOL_PROOFS],
        module_name="BoundedPool",
        audit_filename="AuditBoundedPool.v",
        prefix="holdfast-pool-proofs-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _typed_links() -> None:
    proofs = verify_links()
    ensure({"PoolLinks.published_initialization", "PoolLinks.replacement_readback",
            "PoolLinks.graph_reuse", "PoolLinks.guarded_publication",
            "PoolLifetime.no_resurrection", "PoolLifetime.reset_exact", "PoolLifetime.restore_expires",
            "PoolBinding.reset_step", "PoolBinding.recycle_step", "PoolBinding.allocation_step",
            "PoolBinding.redirect_step", "PoolBinding.follow_step", "PoolBinding.borrow_step",
            "PoolBinding.close_step", "PoolBinding.stale_close"} <= set(proofs),
           "missing typed initialization, write or graph evidence")


def _link_client() -> None:
    source = (TOOLS.parent / "examples/pool_links.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        checked = elaborate.elaborate(source, parsed)
        unit = sync_lowering.lower_module(source, parsed, checked=checked)
        for old, new in (
            (b" && slot.Generation == key.Generation;", b";"),
            (b"Link<Node> child)", b"Link<byte> child)"),
            (b" || slot.Generation == 255u8)", b")"),
            (b"        Child = child\n", b"        Child = root\n"),
            (b" || slot.Readers == 255u8)", b")"),
            (b" || second.Pinned)", b")"),
            (b"Pool = second.Pool.WrappingAdd(1u8)", b"Pool = second.Pool"),
        ):
            changed = source.replace(old, new)
            ensure(changed != source, f"missing link control: {old}")
            with raises(HoldFastError) as fault:
                elaborate.elaborate(changed, parser.parse_source(compiled, changed, surface=True))
            ensure(fault.exception.kind == "type", str(fault.exception))
    ensure(not solver_ledger.ledger(checked.gallina), "solver trust in pool links")
    exports = solver_ledger.math_exports(checked.gallina)
    ensure(all(any(name.endswith("_" + op) for name in exports)
               for op in ("Initialize", "Resolves", "SetChild", "Follow", "Recycle", "Borrow", "Close", "Reset")),
           "missing link operations")
    driver = (TOOLS / "tests/fixtures/pool_links.c").read_text(encoding="utf-8")
    sync_lowering.verify_lowered_c(unit, driver, ccomp_driver_c=driver)
    for site, replacement in (("key->Generation", "slot->Generation"),
                               ("slot->Pinned", "0"), ("target->Item", "slot->Item"),
                               ("second->Pinned", "0"), ("first->Readers", "second->Readers"),
                               ("second->Readers", "first->Readers"),
                               (".Readers = holdfast_wrappingsub_u8(", ".Readers = holdfast_wrappingadd_u8(")):
        ensure(site in unit.c_source, f"missing lowered link guard: {site}")
        with raises(RuntimeError) as rejected:
            sync_lowering.verify_lowered_c(replace(unit, c_source=unit.c_source.replace(site, replacement)), driver)
        ensure("C11 execution exited" in str(rejected.exception), str(rejected.exception))


def _emitted_pool_trace_rocq_replay() -> None:
    checker = BoundedPoolChecker()
    verdicts = {v.name: v for v in checker.qualify_builtin(verify_rocq=True)}
    for spec in checker.builtin_qualification_specs():
        verdict = verdicts[spec.name]
        ensure(verdict.rocq_verified and "trace_memory" in verdict.audited_targets
               and verdict.accepted == spec.expected_accepted and verdict.refusal_reason == spec.expected_refusal,
               f"unaudited pool outcome or accounting: {spec.name}")
    hazard_verdict = verdicts["ZeroCSharpRestoreHazard"]
    owned_verdict = verdicts["OwnedCopySurvivesOverwrite"]
    ensure(hazard_verdict.rocq_verified and owned_verdict.rocq_verified, "both traces must pass kernel replay")

    ensure(
        not hazard_verdict.accepted and hazard_verdict.refusal_reason == "ErrRestoreHazard",
        "Zero C# restore hazard trace must be refused with ErrRestoreHazard",
    )
    ensure(
        owned_verdict.accepted and owned_verdict.owned_bytes == (42, 77, 99),
        "owned-copy overwrite trace must accept and preserve retained bytes",
    )
    ensure(
        hazard_verdict.emitted_gallina != owned_verdict.emitted_gallina,
        "distinct pool traces must compile into distinct Gallina replay proofs",
    )
    ensure("Admitted" not in hazard_verdict.emitted_gallina, "stub Admitted forbidden")
    ensure("Admitted" not in owned_verdict.emitted_gallina, "stub Admitted forbidden")

    ensure(not solver_ledger.ledger(hazard_verdict.emitted_gallina), "hazard replay must have zero axioms")
    ensure(not solver_ledger.ledger(owned_verdict.emitted_gallina), "owned replay must have zero axioms")

    delayed = verdicts["QuarantineAndReuse"]
    high = "BoundedPool.mkUsage 4 4 8 4"
    ensure(delayed.emitted_gallina.count(high) == 1, "missing peak before reclamation")
    altered = delayed.emitted_gallina.replace(high, "BoundedPool.mkUsage 4 4 4 0")
    with raises(RuntimeError) as failure:
        checker.verify_gallina_in_rocq(delayed.module_name, altered, delayed.audited_targets)
    ensure("Unable to unify" in str(failure.exception), f"wrong accounting control: {failure.exception}")


def _capacity_exhaustion_unchanged_inputs() -> None:
    checker = BoundedPoolChecker()
    payload1 = (10, 20, 30)
    payload2 = (99, 88)
    spec = PoolTraceSpec(
        name="ExhaustionCheck",
        manifests=(PoolManifest(pool_id=1, name="fixed", capacity=1),),
        steps=(
            PoolOpSpec("alloc_0", "alloc", pool_id=1, data=payload1),
            PoolOpSpec("alloc_overflow", "alloc", pool_id=1, data=payload2),
        ),
        expected_accepted=False,
        expected_refusal="ErrCapacityExhausted",
    )
    verdict = checker.verify_trace(spec)
    ensure(
        not verdict.accepted and verdict.refusal_reason == "ErrCapacityExhausted",
        f"expected capacity exhaustion refusal, got {verdict}",
    )
    ensure(verdict.unchanged_inputs, "exhaustion must leave inputs unchanged")
    ensure(spec.steps[0].data == payload1 and spec.steps[1].data == payload2, "input tuples mutated")
    slots = verdict.final_pools[0]["slots"]
    if not isinstance(slots, list) or len(slots) != 1 or not isinstance(slots[0], dict):
        raise AssertionError("pool capacity invariant broken")
    slot0 = slots[0]
    ensure(slot0["state"] == "live" and slot0["bytes"] == [10, 20, 30], "live slot corrupted on exhaustion")


def _double_free_and_stale_generation_refusals() -> None:
    checker = BoundedPoolChecker()

    double_free_quarantined = PoolTraceSpec(
        name="DoubleFreeQuarantined",
        manifests=(PoolManifest(pool_id=1, name="p", capacity=1),),
        steps=(
            PoolOpSpec("alloc0", "alloc", pool_id=1, data=(1,)),
            PoolOpSpec("rel1", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("rel2", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
        ),
        expected_accepted=False,
        expected_refusal="ErrDoubleFree",
    )
    df_verdict = checker.verify_trace(double_free_quarantined)
    ensure(
        not df_verdict.accepted and df_verdict.refusal_reason == "ErrDoubleFree",
        f"double-free must be refused, got {df_verdict}",
    )

    stale_read = PoolTraceSpec(
        name="StaleGenRead",
        manifests=(PoolManifest(pool_id=1, name="p", capacity=1),),
        steps=(
            PoolOpSpec("alloc_gen0", "alloc", pool_id=1, data=(1, 2)),
            PoolOpSpec("rel_gen0", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("rec_gen1", "reclaim", pool_id=1, slot_idx=0),
            PoolOpSpec("alloc_gen1", "alloc", pool_id=1, data=(3, 4)),
            PoolOpSpec("stale_read", "read", pool_id=1, handle=HandleSpec(1, 0, 0)),
        ),
        expected_accepted=False,
        expected_refusal="ErrStaleGeneration",
    )
    sr_verdict = checker.verify_trace(stale_read)
    ensure(
        not sr_verdict.accepted and sr_verdict.refusal_reason == "ErrStaleGeneration",
        f"stale generation read must be refused, got {sr_verdict}",
    )

    stale_write = PoolTraceSpec(
        name="StaleGenWrite",
        manifests=(PoolManifest(pool_id=1, name="p", capacity=1),),
        steps=(
            PoolOpSpec("alloc_gen0", "alloc", pool_id=1, data=(1, 2)),
            PoolOpSpec("rel_gen0", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("rec_gen1", "reclaim", pool_id=1, slot_idx=0),
            PoolOpSpec("alloc_gen1", "alloc", pool_id=1, data=(3, 4)),
            PoolOpSpec("stale_write", "write", pool_id=1, handle=HandleSpec(1, 0, 0), data=(9,)),
        ),
        expected_accepted=False,
        expected_refusal="ErrStaleGeneration",
    )
    sw_verdict = checker.verify_trace(stale_write)
    ensure(
        not sw_verdict.accepted and sw_verdict.refusal_reason == "ErrStaleGeneration",
        f"stale generation write must be refused, got {sw_verdict}",
    )


def _quiescence_gate_refusals_and_release() -> None:
    checker = BoundedPoolChecker()

    active_reader = PoolTraceSpec(
        name="NonQuiescentReader",
        manifests=(PoolManifest(pool_id=1, name="p", capacity=1),),
        steps=(
            PoolOpSpec("alloc0", "alloc", pool_id=1, data=(7,)),
            PoolOpSpec("borrow", "borrow_reader", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("release", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("reclaim_too_early", "reclaim", pool_id=1, slot_idx=0),
        ),
        expected_accepted=False,
        expected_refusal="ErrNotQuiescent",
    )
    ensure(
        checker.verify_trace(active_reader).refusal_reason == "ErrNotQuiescent",
        "reclaim with active readers must be refused",
    )

    surviving_ref = PoolTraceSpec(
        name="NonQuiescentSurvivingRef",
        manifests=(PoolManifest(pool_id=1, name="p", capacity=1),),
        steps=(
            PoolOpSpec("alloc0", "alloc", pool_id=1, data=(7,)),
            PoolOpSpec("pin_ref", "add_surviving_ref", pool_id=1, slot_idx=0, ref_gen=0, ref_epoch=0),
            PoolOpSpec("release", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("reclaim_with_ref", "reclaim", pool_id=1, slot_idx=0),
        ),
        expected_accepted=False,
        expected_refusal="ErrNotQuiescent",
    )
    ensure(
        checker.verify_trace(surviving_ref).refusal_reason == "ErrNotQuiescent",
        "reclaim with surviving reference must be refused",
    )

    quiescent_reclaim = PoolTraceSpec(
        name="QuiescentReclaim",
        manifests=(PoolManifest(pool_id=1, name="p", capacity=1),),
        steps=(
            PoolOpSpec("alloc0", "alloc", pool_id=1, data=(7,)),
            PoolOpSpec("borrow", "borrow_reader", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("end_loan", "end_reader", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("release", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("reclaim_ok", "reclaim", pool_id=1, slot_idx=0),
        ),
        expected_accepted=True,
    )
    q_verdict = checker.verify_trace(quiescent_reclaim)
    ensure(q_verdict.accepted, f"quiescent reclaim must succeed: {q_verdict}")
    slots = q_verdict.final_pools[0]["slots"]
    if not isinstance(slots, list) or not isinstance(slots[0], dict):
        raise TypeError("missing slot0 snapshot")
    slot0 = slots[0]
    ensure(
        slot0["state"] == "free" and slot0["gen"] == 1,
        "quiescent reclaim must increment generation on free-list return",
    )


def _restore_hazard_and_cross_pool_and_manifest_refusals() -> None:
    checker = BoundedPoolChecker()
    specs = {spec.name: spec for spec in checker.builtin_qualification_specs()}

    hazard = checker.verify_trace(specs["ZeroCSharpRestoreHazard"])
    ensure(
        not hazard.accepted and hazard.refusal_reason == "ErrRestoreHazard",
        "Zero C# restore hazard must refuse checkpoint reclaim",
    )

    cross = checker.verify_trace(specs["CrossPoolBorrowRefused"])
    ensure(
        not cross.accepted and cross.refusal_reason == "ErrCrossPool",
        "cross-pool handle borrow must refuse with ErrCrossPool",
    )

    for bad_manifest in (
        PoolManifest(pool_id=1, name="bad_implicit", capacity=2, implicit_alloc=True),
        PoolManifest(pool_id=1, name="bad_retry", capacity=2, allow_retry=True),
        PoolManifest(pool_id=1, name="bad_cross", capacity=2, allow_cross_pool_borrow=True),
    ):
        bad_spec = PoolTraceSpec(name="BadManifest", manifests=(bad_manifest,), steps=())
        verdict = checker.verify_trace(bad_spec)
        ensure(
            not verdict.accepted and verdict.refusal_reason == "ErrManifestViolation",
            f"manifest violation {bad_manifest.name} must be refused",
        )


def _owned_copy_overwrite_acceptance() -> None:
    checker = BoundedPoolChecker()
    specs = {spec.name: spec for spec in checker.builtin_qualification_specs()}
    verdict = checker.verify_trace(specs["OwnedCopySurvivesOverwrite"])
    ensure(verdict.accepted, f"owned-copy overwrite trace must pass: {verdict.errors}")
    ensure(verdict.owned_bytes == (42, 77, 99), f"unexpected owned bytes: {verdict.owned_bytes}")
    slots = verdict.final_pools[0]["slots"]
    if not isinstance(slots, list) or not isinstance(slots[0], dict):
        raise TypeError("missing slot0 snapshot")
    slot0 = slots[0]
    ensure(slot0["bytes"] == [255, 255, 255], "scratch was not overwritten")
    ensure(slot0["gen"] == 1, "scratch slot generation must increment on checkpoint reclaim")


def _spec_json_roundtrip() -> None:
    checker = BoundedPoolChecker()
    specs = {spec.name: spec for spec in checker.builtin_qualification_specs()}
    original = specs["OwnedCopySurvivesOverwrite"]

    with tempfile.TemporaryDirectory(prefix="holdfast-pool-spec-") as tmp:
        spec_path = Path(tmp) / "owned_copy.json"
        spec_path.write_text(json.dumps(spec_to_dict(original), indent=2), encoding="utf-8")
        loaded = checker.load_spec(spec_path)
        ensure(loaded == original, "JSON roundtrip must preserve PoolTraceSpec exactly")
        verdict = checker.run_spec(spec_path)
        ensure(verdict.accepted and verdict.owned_bytes == (42, 77, 99), "run_spec mismatch")

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main(["--spec", str(spec_path)])
        ensure(rc == 0, f"CLI --spec exited with {rc}")
        cli_out = json.loads(buf.getvalue())
        ensure(
            cli_out["accepted"] is True and cli_out["owned_bytes"] == [42, 77, 99],
            f"unexpected CLI output: {cli_out}",
        )
        ensure(cli_out["memory"]["reservation_bytes"] == 187
               and cli_out["memory"]["peak_bytes"]["live_payload"] == 6, "CLI lost owned backing")
        spec_path.write_text(json.dumps(spec_to_dict(specs["CapacityExhaustion"])), encoding="utf-8")
        with contextlib.redirect_stdout(standalone := io.StringIO()):
            status = main(["--spec", str(spec_path)])
        with contextlib.redirect_stdout(runner := io.StringIO()):
            runner_status = holdfast_parser.main(["check-pool", "--spec", str(spec_path)])
        result = json.loads(standalone.getvalue())
        ensure(status == runner_status == 0 and result == json.loads(runner.getvalue()),
               "expected exhaustion must qualify through both entry points")
        ensure(result["accepted"] is True and result["observed_accepted"] is False
               and result["expected_accepted"] is False and result["refusal_reason"] == "ErrCapacityExhausted",
               "trace acceptance and matching the specification must stay distinct")

        bad = replace(original, memory_budget_bytes=186, expected_accepted=False,
                      expected_refusal="ErrRestoreHazard", expected_owned_bytes=None)
        spec_path.write_text(json.dumps(spec_to_dict(bad)), encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()):
            rc = main(["--spec", str(spec_path)])
        ensure(rc == 1, "budget refusal cannot witness a restore hazard")


def _memory_accounting() -> None:
    checker = BoundedPoolChecker()
    # Fixed expectations from the slot histories, including the refused operation's unchanged state.
    scratch = PoolUsage(3, 3, 4, 0)
    copied = PoolUsage(6, 3, 4, 0)
    tiny = PoolUsage(2, 2, 4, 0)
    expected = {
        "ZeroCSharpRestoreHazard": (8, 176, 184, scratch, scratch),
        "OwnedCopySurvivesOverwrite": (8, 176, 187, copied, copied),
        "CapacityExhaustion": (4, 104, 108, tiny, tiny),
        "CrossPoolBorrowRefused": (12, 208, 220, tiny, tiny),
        "QuarantineAndReuse": (8, 176, 184, PoolUsage(4, 4, 8, 4), PoolUsage(1, 1, 4, 0)),
    }
    verdicts = checker.qualify_builtin()
    ensure(set(expected) == {v.name for v in verdicts}, "missing pool memory fixture")
    for verdict in verdicts:
        memory = verdict.memory
        if memory is None:
            raise AssertionError(f"unmeasured pool: {verdict.name}")
        ensure((memory.pool_backing_bytes, memory.metadata_bytes, memory.reservation_bytes,
                memory.peak_bytes, memory.final_bytes) == expected[verdict.name], f"{verdict.name}: {memory}")

    first = PoolManifest(pool_id=3, name="a", capacity=1, slot_bytes=4)
    second = PoolManifest(pool_id=5, name="b", capacity=1, slot_bytes=8)
    spec = PoolTraceSpec(
        name="SeparatePeaks", manifests=(first, second), memory_budget_bytes=220,
        steps=(
            PoolOpSpec("empty", "alloc", pool_id=3),
            PoolOpSpec("fill", "write", pool_id=3, handle=HandleSpec(3, 0, 0), data=(1, 2, 3, 4)),
            PoolOpSpec("end", "release", pool_id=3, handle=HandleSpec(3, 0, 0)),
            PoolOpSpec("reuse", "reclaim", pool_id=3, slot_idx=0),
            PoolOpSpec("second", "alloc", pool_id=5, data=(8, 9)),
            PoolOpSpec("exhausted", "alloc", pool_id=5, data=(0,) * 8),
            PoolOpSpec("unreachable", "alloc", pool_id=3, data=(1,) * 4),
        ),
    )
    refused = checker.verify_trace(spec)
    ensure(refused.refusal_reason == "ErrCapacityExhausted" and refused.memory is not None
           and refused.memory.peak_bytes == PoolUsage(4, 4, 8, 4)
           and refused.memory.final_bytes == PoolUsage(2, 2, 8, 0), "charged disjoint or refused lifetimes")
    empty = checker.verify_trace(replace(spec, steps=spec.steps[:1]))
    ensure(empty.memory is not None and empty.memory.final_bytes == PoolUsage(0, 0, 4, 0),
           "empty allocation still occupies its slot")


def _invalid_memory_manifest() -> None:
    checker = BoundedPoolChecker()
    specs = {spec.name: spec for spec in checker.builtin_qualification_specs()}
    owned = specs["OwnedCopySurvivesOverwrite"]
    reference = owned.steps[3]
    large_write = PoolOpSpec("grow", "write", pool_id=1, handle=HandleSpec(1, 0, 0), data=(9,) * 5)
    for bad, reason in (
        (replace(owned, memory_budget_bytes=186), "exceeds the 186 byte budget"),
        (replace(owned, owned_capacity_bytes=2), "exceeds owned_capacity_bytes"),
        (replace(owned, manifests=(replace(owned.manifests[0], slot_bytes=2),)), "exceeds slot_bytes"),
        (replace(owned, manifests=(replace(owned.manifests[0], slot_bytes=0),)), "positive slot_bytes"),
        (replace(owned, steps=(*owned.steps[:4], reference, reference)), "reference table"),
        (replace(owned, steps=(*owned.steps[:2], large_write)), "exceeds slot_bytes"),
        (replace(owned, steps=(*owned.steps[:-1], replace(owned.steps[-1], data=(1,) * 5))), "exceeds slot_bytes"),
    ):
        verdict = checker.verify_trace(bad)
        ensure(not verdict.accepted and verdict.refusal_reason == "ErrManifestViolation"
               and reason in verdict.errors[0] and verdict.memory is None and not verdict.emitted_gallina,
               f"unexpected memory verdict: {verdict}")


def cases() -> list[Case]:
    return [
        Case("Rocq BoundedPool proofs under minimal CIC and rocqchk", _rocq_bounded_pool_proofs, lane="toolchain"),
        Case("typed weak links, cyclic initialization, refusals and reuse", _typed_links, lane="toolchain"),
        Case("HoldFast node graph, source contracts and C11 reuse through generation 255", _link_client, lane="toolchain"),
        Case("compiled restore-hazard and owned-copy trace replay in Rocq and rocqchk", _emitted_pool_trace_rocq_replay, lane="toolchain"),
        Case("capacity exhaustion leaves inputs and live slots unchanged", _capacity_exhaustion_unchanged_inputs),
        Case("double-free and stale-generation read/write refusals", _double_free_and_stale_generation_refusals),
        Case("non-quiescent reclaim refusals and generation-incremented release", _quiescence_gate_refusals_and_release),
        Case("Zero C# restore-hazard, cross-pool borrow, and R-08-046/R-08-047 manifest refusals", _restore_hazard_and_cross_pool_and_manifest_refusals),
        Case("owned-copy survives scratch reclaim and sentinel overwrite", _owned_copy_overwrite_acceptance),
        Case("--spec JSON roundtrip and CLI execution", _spec_json_roundtrip),
        Case("pool peaks, quarantine, owned copies and disjoint lifetimes", _memory_accounting),
        Case("pool memory budget and manifest size refusals", _invalid_memory_manifest),
    ]
