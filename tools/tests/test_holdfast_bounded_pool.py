# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq BoundedPool proofs and explicit bounded-pool/checkpoint verifier (Q25bx)."""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.bounded_pool import (
    BoundedPoolChecker,
    HandleSpec,
    PoolManifest,
    PoolOpSpec,
    PoolTraceSpec,
    main,
    spec_to_dict,
)

INDEPENDENT_CASES = True

_POOL_PROOFS = (
    "alloc_returns_fresh_or_exhausted",
    "no_double_alloc_same_slot",
    "quiescence_required_for_reclaim",
    "non_quiescent_reclaim_refused",
    "stale_generation_handle_rejected",
    "cross_pool_handle_rejected",
    "checkpoint_reclaim_refused_with_surviving_ref",
    "owned_copy_survives_reclaim_and_overwrite",
    "pool_capacity_invariant",
    "eval_trace_capacity_invariant",
)


def _rocq_bounded_pool_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "bounded_pool.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "bounded_pool.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-pool-proofs-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("bounded_pool.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditBoundedPool.v"
        audit_lines = ["Require Import bounded_pool."]
        audit_lines.extend(
            f"Print Assumptions BoundedPool.{name}." for name in _POOL_PROOFS
        )
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, len(_POOL_PROOFS), "BoundedPool", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["bounded_pool"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _emitted_pool_trace_rocq_replay() -> None:
    checker = BoundedPoolChecker()
    specs = {spec.name: spec for spec in checker.builtin_qualification_specs()}
    hazard_spec = specs["ZeroCSharpRestoreHazard"]
    owned_spec = specs["OwnedCopySurvivesOverwrite"]

    hazard_verdict = checker.verify_trace(hazard_spec)
    owned_verdict = checker.verify_trace(owned_spec)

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

    solver_ledger.check_kernel_profile(hazard_verdict.emitted_gallina)
    solver_ledger.check_kernel_profile(owned_verdict.emitted_gallina)
    ensure(not solver_ledger.ledger(hazard_verdict.emitted_gallina), "hazard replay must have zero axioms")
    ensure(not solver_ledger.ledger(owned_verdict.emitted_gallina), "owned replay must have zero axioms")

    base_rocq = (TOOLS / "rocq" / "bounded_pool.v").read_bytes()
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-pool-replay-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [
                ("bounded_pool.v", base_rocq),
                ("trace_hazard.v", hazard_verdict.emitted_gallina.encode("utf-8")),
                ("trace_owned.v", owned_verdict.emitted_gallina.encode("utf-8")),
            ],
            compiler=compiler,
        )
        audit_file = directory / "AuditTraces.v"
        audit_lines = ["Require Import trace_hazard trace_owned."]
        audit_lines.extend(
            f"Print Assumptions {hazard_verdict.module_name}.{target}."
            for target in hazard_verdict.audited_targets
        )
        audit_lines.extend(
            f"Print Assumptions {owned_verdict.module_name}.{target}."
            for target in owned_verdict.audited_targets
        )
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        total_targets = len(hazard_verdict.audited_targets) + len(owned_verdict.audited_targets)
        solver_ledger.audit(report.stdout, total_targets, "BoundedPoolTrace", ())
        reported_axioms = rocq_cache.check_kernel(
            directory, ["bounded_pool", "trace_hazard", "trace_owned"]
        )
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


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
            PoolOpSpec("release", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
            PoolOpSpec("pin_ref", "add_surviving_ref", pool_id=1, slot_idx=0, ref_gen=0, ref_epoch=0),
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


def cases() -> list[Case]:
    return [
        Case("Rocq BoundedPool proofs under minimal CIC and rocqchk", _rocq_bounded_pool_proofs, lane="toolchain"),
        Case("compiled restore-hazard and owned-copy trace replay in Rocq and rocqchk", _emitted_pool_trace_rocq_replay, lane="toolchain"),
        Case("capacity exhaustion leaves inputs and live slots unchanged", _capacity_exhaustion_unchanged_inputs),
        Case("double-free and stale-generation read/write refusals", _double_free_and_stale_generation_refusals),
        Case("non-quiescent reclaim refusals and generation-incremented release", _quiescence_gate_refusals_and_release),
        Case("Zero C# restore-hazard, cross-pool borrow, and R-08-046/R-08-047 manifest refusals", _restore_hazard_and_cross_pool_and_manifest_refusals),
        Case("owned-copy survives scratch reclaim and sentinel overwrite", _owned_copy_overwrite_acceptance),
        Case("--spec JSON roundtrip and CLI execution", _spec_json_roundtrip),
    ]
