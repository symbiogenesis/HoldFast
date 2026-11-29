# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq HandlerAsyncLaws proofs and handler/async verifier (Q25bf)."""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import handler_laws, proofenv, rocq_cache, solver_ledger
from toolchain.handler_laws import (
    BoundSpec,
    ContEventSpec,
    HandlerAsyncChecker,
    HandlerAsyncSpec,
    HandlerFrameSpec,
    LexicalOpSpec,
    ResourceSpec,
    ScopeEventSpec,
    SlotEventSpec,
    compute_bounds,
)

INDEPENDENT_CASES = True

_HANDLER_ASYNC_PROOFS = (
    "ha_lexical_non_interception",
    "ha_capture_preserves_separation",
    "ha_oneshot_consumes_once",
    "ha_zero_shot_dispose_clears_duties",
    "ha_dup_rejects_unique_token",
    "ha_incarnation_exhaustion_preserves_inputs",
    "ha_stale_incarnation_cannot_observe",
    "ha_commit_cancel_arbitration",
    "ha_cleanup_forbids_spawn",
    "ha_spawn_after_latch_zero_effects",
    "ha_completed_err_preserves_siblings",
    "ha_direct_await_ready_checkpoint_priority",
    "ha_terminal_bound_sound",
)


def _rocq_handler_async_laws_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "handler_async_laws.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "handler_async_laws.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-handler-laws-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("handler_async_laws.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditHandlerAsyncLaws.v"
        audit_lines = ["Require Import handler_async_laws."]
        audit_lines.extend(
            f"Print Assumptions HandlerAsyncLaws.{name}." for name in _HANDLER_ASYNC_PROOFS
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
        solver_ledger.audit(report.stdout, len(_HANDLER_ASYNC_PROOFS), "HandlerAsyncLaws", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["handler_async_laws"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _emitted_handler_async_rocq_replay() -> None:
    checker = HandlerAsyncChecker()
    verdicts = checker.run_qualification_suite()
    ensure(len(verdicts) == 3, f"expected 3 qualification specs, got {len(verdicts)}")
    for verdict in verdicts:
        ensure(verdict.accepted, f"qualification spec {verdict.name} failed: {verdict.errors}")
        solver_ledger.check_kernel_profile(verdict.emitted_gallina)
        ensure(not solver_ledger.ledger(verdict.emitted_gallina), f"{verdict.name} emitted axioms")

    ensure(
        len({v.emitted_gallina for v in verdicts}) == len(verdicts),
        "distinct traces/bounds must compile to distinct Gallina modules",
    )

    base_rocq = (TOOLS / "rocq" / "handler_async_laws.v").read_bytes()
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-handler-emit-") as tmp:
        directory = Path(tmp)
        units: list[tuple[str, bytes]] = [("handler_async_laws.v", base_rocq)]
        unit_names = ["handler_async_laws"]
        for idx, verdict in enumerate(verdicts, start=1):
            unit_stem = f"handler_spec_{idx}"
            units.append((f"{unit_stem}.v", verdict.emitted_gallina.encode("utf-8")))
            unit_names.append(unit_stem)
        rocq_cache.materialize_units(directory, units, compiler=compiler)

        audit_targets = (
            ("handler_spec_1", "HandlerAsyncSpec_ZeroShotDispose", ("spec_computed_matches", "spec_bound_sound", "spec_cont_disposed")),
            ("handler_spec_2", "HandlerAsyncSpec_OneShotLoanAndDelayWitness", ("spec_computed_matches", "spec_bound_sound", "spec_cont_linear")),
            ("handler_spec_3", "HandlerAsyncSpec_IncarnationAndCancelArbitration", ("spec_computed_matches", "spec_bound_sound", "spec_incarnation_retired", "spec_spawn_after_latch")),
        )
        for idx, (unit_stem, mod_name, thms) in enumerate(audit_targets, start=1):
            audit_file = directory / f"AuditSpec{idx}.v"
            lines = [f"Require Import {unit_stem}."]
            lines.extend(f"Print Assumptions {mod_name}.{thm}." for thm in thms)
            audit_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
            report = subprocess.run(
                [*compiler, audit_file.name],
                cwd=directory,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=True,
                timeout=180,
            )
            solver_ledger.audit(report.stdout, len(thms), mod_name, ())

        reported_axioms = rocq_cache.check_kernel(directory, unit_names)
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _positive_handler_and_async_derivations() -> None:
    checker = HandlerAsyncChecker()

    # 1. Built-in qualification suite
    verdicts = checker.run_qualification_suite()
    ensure(all(v.accepted for v in verdicts), "built-in qualification suite must pass")

    # Verify delay 5 + committed 10 + tail 1 = 16 witness
    delay_verdict = verdicts[1]
    ensure(delay_verdict.computed_bounds.b_decide == 5, "B_decide must equal 5")
    ensure(delay_verdict.computed_bounds.b_commit_suffix == 11, "B_commit_suffix must equal 11")
    ensure(delay_verdict.computed_bounds.b_cancel_request == 16, "B_cancel_request must equal 16")
    ensure(delay_verdict.computed_bounds.b_terminal_min == 16, "B_terminal_min must equal 16")

    # Verify incarnation exhaustion + commit/cancel arbitration + spawn-after-latch
    arb_verdict = verdicts[2]
    ensure(arb_verdict.incarnation_exhausted_count == 1, "expected 1 IncarnationExhausted event")
    ensure(
        arb_verdict.cancel_replies == (
            ("c_pre", "cancel_cancelled"),
            ("c_committed", "too_late"),
            ("c_committed", "not_live"),
        ),
        f"unexpected cancel replies: {arb_verdict.cancel_replies}",
    )
    ensure(
        arb_verdict.unstarted_cancelled_tasks == ("c_after_latch",),
        f"unexpected unstarted cancelled tasks: {arb_verdict.unstarted_cancelled_tasks}",
    )

    # 2. Pure Dup admissibility over shared capabilities
    dup_ok = checker.run_spec(
        HandlerAsyncSpec(
            name="DupSharedCap",
            cont_events=(
                ContEventSpec(
                    kind="capture",
                    cont_id="k_pure",
                    resources=(ResourceSpec("shared_cap", 7),),
                ),
                ContEventSpec(
                    kind="dup",
                    cont_id="k_pure",
                    resources=(ResourceSpec("shared_cap", 8),),
                ),
            ),
            bounds=BoundSpec(b_terminal_declared=1),
        )
    )
    ensure(dup_ok.accepted, f"shared capability Dup should succeed: {dup_ok.errors}")

    # 3. Direct await dormant (ready + pending) and Completed(Err) vs Failed scope policy
    scope_ok = checker.run_spec(
        HandlerAsyncSpec(
            name="DirectAwaitAndErrPolicy",
            lexical_ops=(
                LexicalOpSpec(kind="spawn_capture", label="clean_spawn", captured_caps=()),
            ),
            scope_events=(
                ScopeEventSpec("direct_await", task_id="helper_ready", ready=True, body_events=2),
                ScopeEventSpec("spawn", task_id="sib_a", body_events=1),
                ScopeEventSpec("spawn", task_id="sib_b", body_events=1),
                ScopeEventSpec("complete", task_id="sib_a", outcome="completed_err"),
                ScopeEventSpec("complete", task_id="sib_b", outcome="ok"),
            ),
            bounds=BoundSpec(b_children_terminal=(2, 2), b_terminal_declared=4),
        )
    )
    ensure(scope_ok.accepted and not scope_ok.sibling_latch_triggered, "Completed(Err) must not latch siblings")

    # 4. Failed child latches remaining sibling cancellation
    fail_latches = checker.run_spec(
        HandlerAsyncSpec(
            name="FailedLatchesSiblings",
            scope_events=(
                ScopeEventSpec("spawn", task_id="child_1", body_events=1),
                ScopeEventSpec("spawn", task_id="child_2", body_events=1),
                ScopeEventSpec("complete", task_id="child_1", outcome="failed"),
                ScopeEventSpec("direct_await", task_id="cleanup_helper", ready=True, body_events=0, cleanup_events=1),
                ScopeEventSpec("enter_cleanup", task_id="scope"),
            ),
            bounds=BoundSpec(b_children_terminal=(2, 2), b_cleanup=1, b_terminal_declared=5),
        )
    )
    ensure(fail_latches.accepted and fail_latches.sibling_latch_triggered, "Failed must latch siblings")


def _adversarial_negative_neighbors() -> None:
    checker = HandlerAsyncChecker()

    negatives: tuple[tuple[str, HandlerAsyncSpec, str], ...] = (
        (
            "double_resume",
            HandlerAsyncSpec(
                name="NegDoubleResume",
                cont_events=(
                    ContEventSpec("capture", "k1"),
                    ContEventSpec("resume", "k1"),
                    ContEventSpec("resume", "k1"),
                ),
            ),
            "double resume",
        ),
        (
            "clone_add_once",
            HandlerAsyncSpec(
                name="NegCloneAddOnce",
                cont_events=(
                    ContEventSpec("capture", "k_tok", resources=(ResourceSpec("unique_token", 99),)),
                    ContEventSpec("dup", "k_tok"),
                ),
            ),
            "Dup violation",
        ),
        (
            "dispose_missing_erasure",
            HandlerAsyncSpec(
                name="NegDisposeNoErase",
                cont_events=(
                    ContEventSpec(
                        "capture",
                        "k_pkt",
                        resources=(ResourceSpec("owned_packet", 11, must_erase=True),),
                    ),
                    ContEventSpec("dispose", "k_pkt", erased_packet_ids=()),
                ),
            ),
            "erasure obligation",
        ),
        (
            "dispose_missing_verdict_elim",
            HandlerAsyncSpec(
                name="NegDisposeNoVerdict",
                cont_events=(
                    ContEventSpec(
                        "capture",
                        "k_verd",
                        resources=(ResourceSpec("mandatory_verdict", 22),),
                    ),
                    ContEventSpec("dispose", "k_verd", eliminated_verdict_ids=()),
                ),
            ),
            "mandatory-verdict",
        ),
        (
            "escape_lexical_cap",
            HandlerAsyncSpec(
                name="NegEscapeCap",
                handler_stack=(HandlerFrameSpec(cap_id=5, slot_id=0, incarnation=0),),
                lexical_ops=(
                    LexicalOpSpec("perform", "escaped", target_cap=5, in_scope_caps=(1, 2)),
                ),
            ),
            "escaped lexical scope",
        ),
        (
            "poly_interception",
            HandlerAsyncSpec(
                name="NegPolyIntercept",
                handler_stack=(HandlerFrameSpec(cap_id=5, slot_id=0, incarnation=0, effect_param=5),),
                lexical_ops=(
                    LexicalOpSpec(
                        "perform",
                        "intercepted",
                        target_cap=5,
                        in_scope_caps=(5,),
                        via_effect_param=True,
                    ),
                ),
            ),
            "intercept parameter capability",
        ),
        (
            "spawn_outer_cap",
            HandlerAsyncSpec(
                name="NegSpawnOuterCap",
                lexical_ops=(
                    LexicalOpSpec("spawn_capture", "bad_spawn", captured_caps=(3,)),
                ),
            ),
            "outer handler capabilities",
        ),
        (
            "skip_ready_await_checkpoint",
            HandlerAsyncSpec(
                name="NegSkipReadyCheckpoint",
                scope_events=(
                    ScopeEventSpec("spawn", "c1"),
                    ScopeEventSpec("cancel_request", "c1"),
                    ScopeEventSpec("direct_await", "helper", ready=True, skipped_checkpoint=True),
                ),
            ),
            "ready-await checkpoint violation",
        ),
        (
            "spawn_in_cleanup",
            HandlerAsyncSpec(
                name="NegSpawnInCleanup",
                scope_events=(
                    ScopeEventSpec("enter_cleanup", "scope"),
                    ScopeEventSpec("spawn", "illegal_child"),
                ),
            ),
            "cleanup-only graph violation",
        ),
        (
            "promote_completed_err_to_failed",
            HandlerAsyncSpec(
                name="NegPromoteErr",
                scope_events=(
                    ScopeEventSpec("spawn", "c_err"),
                    ScopeEventSpec("complete", "c_err", outcome="completed_err", promote_err_to_failed=True),
                ),
            ),
            "promoted to Failed",
        ),
        (
            "stale_incarnation_reuse",
            HandlerAsyncSpec(
                name="NegStaleIncarnation",
                slot_id=0,
                slot_max_incarnation=3,
                slot_events=(
                    SlotEventSpec("alloc", dormant_id=1),
                    SlotEventSpec("release"),
                    SlotEventSpec("alloc", dormant_id=2),
                    SlotEventSpec("reuse_stale", incarnation=0),
                ),
            ),
            "stale-incarnation reuse rejected",
        ),
        (
            "under_provisioned_b_terminal",
            HandlerAsyncSpec(
                name="NegUnderBound",
                bounds=BoundSpec(
                    b_deliver=3,
                    b_checkpoint=2,
                    b_cleanup=1,
                    b_normal_remaining=10,
                    b_normal_from_start=11,
                    b_terminal_declared=11,
                ),
            ),
            "below required minimum (16)",
        ),
        (
            "spawn_after_latch_with_body_events",
            HandlerAsyncSpec(
                name="NegSpawnAfterLatchBody",
                scope_events=(
                    ScopeEventSpec("spawn", "c1"),
                    ScopeEventSpec("cancel_request", "c1"),
                    ScopeEventSpec("spawn", "c2", body_events=1, outcome="ok"),
                ),
            ),
            "spawn-after-latch violation",
        ),
    )

    for label, spec, expected_substr in negatives:
        verdict = checker.run_spec(spec)
        ensure(not verdict.accepted, f"negative case {label} unexpectedly passed")
        joined = " | ".join(verdict.errors)
        ensure(
            expected_substr in joined,
            f"negative case {label} failed with unexpected errors: {verdict.errors}",
        )

    # Also verify exact computation equation helper directly
    computed = compute_bounds(
        BoundSpec(b_deliver=3, b_checkpoint=2, b_cleanup=1, b_normal_remaining=10, b_normal_from_start=11)
    )
    ensure(computed.b_terminal_min == 16, f"expected 16, got {computed.b_terminal_min}")


def _spec_json_roundtrip() -> None:
    checker = HandlerAsyncChecker()
    with tempfile.TemporaryDirectory(prefix="holdfast-handler-json-") as tmp:
        directory = Path(tmp)
        pos_path = directory / "pos_spec.json"
        neg_path = directory / "neg_spec.json"

        pos_payload = {
            "name": "JsonDelayWitness",
            "handler_stack": [{"cap_id": 1, "slot_id": 0, "incarnation": 0}],
            "lexical_ops": [
                {"kind": "perform", "label": "p1", "target_cap": 1, "in_scope_caps": [1]},
                {"kind": "spawn_capture", "label": "s1", "captured_caps": []},
            ],
            "cont_events": [
                {
                    "kind": "capture",
                    "cont_id": "k_json",
                    "resources": [{"kind": "owned_packet", "res_id": 7, "must_erase": True}],
                },
                {"kind": "dispose", "cont_id": "k_json", "erased_packet_ids": [7]},
            ],
            "slot_id": 0,
            "slot_max_incarnation": 3,
            "slot_events": [
                {"kind": "alloc", "dormant_id": 1},
                {"kind": "release"},
            ],
            "scope_events": [
                {"kind": "spawn", "task_id": "worker"},
                {"kind": "commit", "task_id": "worker"},
                {"kind": "cancel_request", "task_id": "worker"},
                {"kind": "complete", "task_id": "worker", "outcome": "ok"},
            ],
            "bounds": {
                "b_deliver": 3,
                "b_checkpoint": 2,
                "b_cleanup": 1,
                "b_normal_remaining": 10,
                "b_normal_from_start": 11,
                "b_terminal_declared": 16,
            },
        }
        neg_payload = {
            "name": "JsonNegCleanupSpawn",
            "scope_events": [
                {"kind": "enter_cleanup", "task_id": "scope"},
                {"kind": "spawn", "task_id": "bad"},
            ],
            "bounds": {"b_terminal_declared": 1},
        }
        pos_path.write_text(json.dumps(pos_payload), encoding="utf-8")
        neg_path.write_text(json.dumps(neg_payload), encoding="utf-8")

        loaded_pos = checker.load_spec(pos_path)
        verdict_pos = checker.run_spec(loaded_pos)
        ensure(verdict_pos.accepted, f"JSON positive spec failed: {verdict_pos.errors}")
        ensure(verdict_pos.cancel_replies == (("worker", "too_late"),), "expected too_late reply")
        ensure(verdict_pos.computed_bounds.b_terminal_min == 16, "expected bound 16")

        stdout_pos = io.StringIO()
        with contextlib.redirect_stdout(stdout_pos):
            rc_pos = handler_laws.main(["--spec", str(pos_path)])
        ensure(rc_pos == 0, f"CLI --spec positive exited {rc_pos}")
        parsed_pos_out = json.loads(stdout_pos.getvalue())
        ensure(parsed_pos_out["accepted"] is True, "CLI stdout should report accepted=True")

        stdout_neg = io.StringIO()
        with contextlib.redirect_stdout(stdout_neg):
            rc_neg = handler_laws.main(["--spec", str(neg_path)])
        ensure(rc_neg == 1, f"CLI --spec negative should exit 1, got {rc_neg}")
        parsed_neg_out = json.loads(stdout_neg.getvalue())
        ensure(parsed_neg_out["accepted"] is False, "CLI stdout should report accepted=False")


def cases() -> list[Case]:
    return [
        Case(
            "Rocq HandlerAsyncLaws proofs under minimal CIC and rocqchk",
            _rocq_handler_async_laws_proofs,
            lane="toolchain",
        ),
        Case(
            "emitted handler/async trace and bound replay in Rocq and rocqchk",
            _emitted_handler_async_rocq_replay,
            lane="toolchain",
        ),
        Case(
            "positive handler capture, resumption, suspension, and cancellation derivations",
            _positive_handler_and_async_derivations,
        ),
        Case(
            "adversarial negative neighbors for handler and async laws",
            _adversarial_negative_neighbors,
        ),
        Case(
            "handler_laws --spec JSON roundtrip",
            _spec_json_roundtrip,
        ),
    ]
