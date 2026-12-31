# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq HandlerAsyncLaws proofs and handler/async verifier (Q25bf)."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import handler_laws, rocq_cache, solver_ledger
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
    "ha_capture_segment_reconstructs_stack",
    "ha_nested_capture_preserves_outer_frame",
    "ha_capture_preserves_separation",
    "ha_oneshot_consumes_once",
    "ha_zero_shot_dispose_clears_duties",
    "ha_dup_rejects_unique_token",
    "ha_no_dup_outside_lifetime",
    "ha_consumption_persists",
    "ha_incarnation_exhaustion_preserves_inputs",
    "ha_stale_incarnation_cannot_observe",
    "ha_commit_cancel_arbitration",
    "ha_phase_reply",
    "ha_not_live_preserves_scope",
    "ha_commit_then_cancel_completes_normally",
    "ha_precommit_cancel_never_commits_ok",
    "ha_cleanup_forbids_spawn",
    "ha_spawn_after_latch_zero_effects",
    "ha_completed_err_preserves_siblings",
    "ha_scope_fail_preserves_committed_and_latches_precommit",
    "ha_direct_await_ready_checkpoint_priority",
    "ha_terminal_bound_sound",
    "ha_masked_distance_monotonic",
)


def _rocq_handler_async_laws_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "handler_async_laws.v").read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(rocq_source), "handler_async_laws.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("handler_async_laws.v", rocq_source.encode("utf-8"))],
        audit_imports=("handler_async_laws",),
        theorem_refs=[f"HandlerAsyncLaws.{name}" for name in _HANDLER_ASYNC_PROOFS],
        module_name="HandlerAsyncLaws",
        audit_filename="AuditHandlerAsyncLaws.v",
        prefix="holdfast-handler-laws-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _emitted_handler_async_rocq_replay() -> None:
    checker = HandlerAsyncChecker()
    verdicts = checker.run_qualification_suite()
    ensure(len(verdicts) == 3, f"expected 3 qualification specs, got {len(verdicts)}")
    verdicts += (checker.run_spec(_interleaved_continuations()), checker.run_spec(_stale_requests()))
    for verdict in verdicts:
        ensure(verdict.accepted, f"qualification spec {verdict.name} failed: {verdict.errors}")
        ensure(not solver_ledger.ledger(verdict.emitted_gallina), f"{verdict.name} emitted axioms")

    ensure(
        len({v.emitted_gallina for v in verdicts}) == len(verdicts),
        "distinct traces/bounds must compile to distinct Gallina modules",
    )

    unit_names = [f"handler_spec_{idx}" for idx in range(1, len(verdicts) + 1)]
    audit_targets = (
        ("HandlerAsyncSpec_ZeroShotDispose", ("spec_computed_matches", "spec_bound_sound", "spec_cont_disposed")),
        ("HandlerAsyncSpec_OneShotLoanAndDelayWitness", ("spec_computed_matches", "spec_bound_sound", "spec_cont_linear")),
        ("HandlerAsyncSpec_IncarnationAndCancelArbitration", ("spec_computed_matches", "spec_bound_sound", "spec_incarnation_retired", "spec_spawn_after_latch")),
        ("HandlerAsyncSpec_Interleaved", ("spec_resources_separated", "spec_cont_linear", "spec_cont_disposed_1")),
        ("HandlerAsyncSpec_StaleRequests", ("spec_spawn_after_latch",)),
    )
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("handler_async_laws.v", (TOOLS / "rocq" / "handler_async_laws.v").read_bytes()),
            *[(f"{stem}.v", verdict.emitted_gallina.encode("utf-8"))
              for stem, verdict in zip(unit_names, verdicts, strict=True)],
        ],
        audit_imports=unit_names,
        theorem_refs=[f"{stem}.{module}.{name}"
                      for stem, (module, names) in zip(unit_names, audit_targets, strict=True)
                      for name in (*names, "spec_control_trace", "spec_cancellation_trace")],
        module_name="HandlerAsyncSpec",
        audit_filename="AuditSpecs.v",
        prefix="holdfast-handler-emit-",
    )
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
                ScopeEventSpec("direct_await", task_id="helper_pending", body_events=2),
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
            "direct-await checkpoint violation",
        ),
        (
            "skip_ready_await_checkpoint_without_cancellation",
            HandlerAsyncSpec(
                name="NegSkipReadyCheckpointWithoutCancellation",
                scope_events=(ScopeEventSpec("direct_await", "helper", ready=True, skipped_checkpoint=True),),
            ),
            "direct-await checkpoint violation",
        ),
        (
            "skip_pending_await_checkpoint_without_cancellation",
            HandlerAsyncSpec(
                name="NegSkipPendingCheckpointWithoutCancellation",
                scope_events=(ScopeEventSpec("direct_await", "helper", skipped_checkpoint=True),),
            ),
            "direct-await checkpoint violation",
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


def _interleaved_continuations() -> HandlerAsyncSpec:
    return HandlerAsyncSpec("Interleaved", cont_events=(
        ContEventSpec("capture", "shared", (ResourceSpec("shared_cap", 10),), arg_loans_active=True),
        ContEventSpec("capture", "a", (ResourceSpec("unique_token", 1),), inv_slot=4),
        ContEventSpec("end_arg_loans", "shared"),
        ContEventSpec("capture", "b", (ResourceSpec("unique_token", 2),), inv_slot=5, arg_loans_active=True),
        ContEventSpec("dup", "shared"),
        ContEventSpec("end_arg_loans", "b"),
        ContEventSpec("resume", "b", (ResourceSpec("unique_token", 3),)),
        ContEventSpec("dispose", "a"),
    ))


def _continuation_replay_and_separation() -> None:
    checker = HandlerAsyncChecker()
    borrowed = ContEventSpec("capture", "k", arg_loans_active=True)
    end = ContEventSpec("end_arg_loans", "k")
    dup = ContEventSpec("dup", "k")
    for actions, reason in (
        ((dup,), "live continuation"),
        ((borrowed, dup), "ending argument loans"),
        ((borrowed, end, end), "no live argument loan"),
        ((borrowed, end, ContEventSpec("resume", "k"), dup), "live continuation"),
        ((borrowed, end, ContEventSpec("dispose", "k"), dup), "live continuation"),
    ):
        failed = checker.run_spec(HandlerAsyncSpec("InvalidDup", cont_events=actions))
        ensure(not failed.accepted and not failed.emitted_gallina and reason in " ".join(failed.errors),
               f"wrong lifetime verdict {failed.errors}")
    verdict = checker.run_spec(_interleaved_continuations())
    ensure(verdict.accepted, f"interleaved actions rejected: {verdict.errors}")
    for fragment in (
        "Definition spec_cont : HandlerAsyncLaws.ContState :=\n"
        "  HandlerAsyncLaws.end_arg_loans (HandlerAsyncLaws.capture_cont "
        "[(HandlerAsyncLaws.RKUniqueToken 2)] (HandlerAsyncLaws.mkHandle 5 0) true)",
        "Definition spec_reply : list HandlerAsyncLaws.ResItem :=\n  [(HandlerAsyncLaws.RKUniqueToken 3)]",
        "HandlerAsyncLaws.resume_cont spec_cont spec_reply = Some",
        "Definition spec_cont_1 : HandlerAsyncLaws.ContState :=\n"
        "  HandlerAsyncLaws.capture_cont [(HandlerAsyncLaws.RKUniqueToken 1)] (HandlerAsyncLaws.mkHandle 4 0) false",
        "HandlerAsyncLaws.dispose_cont spec_cont_1 = Some",
        "HandlerAsyncLaws.has_active_loans disp = false",
        "forall reply, HandlerAsyncLaws.resume_cont k' reply = None",
    ):
        ensure(fragment in verdict.emitted_gallina, f"missing matching action: {fragment}")

    pinned = ContEventSpec("capture", "k", (ResourceSpec("pinned_loan", 7),))
    for closed in ((), (8,)):
        dispose = ContEventSpec("dispose", "k", closed_loan_ids=closed)
        missing = checker.run_spec(HandlerAsyncSpec("OpenLoan", cont_events=(pinned, dispose)))
        ensure(not missing.accepted and not missing.emitted_gallina and "loan-closure" in " ".join(missing.errors),
               f"disposal did not require the captured loan: {missing.errors}")

    token = ResourceSpec("unique_token", 7)
    shared = ResourceSpec("shared_cap", 8)
    capture = ContEventSpec("capture", "k", (token, shared))
    spare = ContEventSpec("capture", "other", (ResourceSpec("unique_token", 9),))
    for resources in ((token,), (ResourceSpec("pinned_loan", 9),), (ResourceSpec("unique_token", 10),) * 2):
        events = (capture, spare, ContEventSpec("resume", "k", resources))
        refused = checker.run_spec(HandlerAsyncSpec("AliasedReply", cont_events=events))
        ensure(
            not refused.accepted and not refused.emitted_gallina
            and any("separation violation" in error for error in refused.errors),
            f"accepted overlapping exclusive resources: {resources}",
        )
    events_shared = (capture, ContEventSpec("resume", "k", (shared, shared)))
    accepted = checker.run_spec(HandlerAsyncSpec("SharedReply", cont_events=events_shared))
    ensure(accepted.accepted, f"repeated shared capabilities should remain valid: {accepted.errors}")


def _stale_requests() -> HandlerAsyncSpec:
    return HandlerAsyncSpec("StaleRequests", scope_events=(
        ScopeEventSpec("cancel_request", "first"),
        ScopeEventSpec("spawn", "first", body_events=1),
        ScopeEventSpec("complete", "first", outcome="completed_err"),
        ScopeEventSpec("cancel_request", "first"),
        ScopeEventSpec("direct_await", "helper", ready=True, body_events=1),
        ScopeEventSpec("spawn", "second", body_events=1),
        ScopeEventSpec("commit", "second"),
        ScopeEventSpec("cancel_request", "second"),
        ScopeEventSpec("complete", "second", outcome="ok"),
        ScopeEventSpec("cancel_request", "second"),
        ScopeEventSpec("cancel_request", "missing"),
        ScopeEventSpec("spawn", "third", outcome="cancelled"),
    ))


def _stale_cancellation() -> None:
    checker = HandlerAsyncChecker()
    verdict = checker.run_spec(_stale_requests())
    ensure(verdict.accepted and verdict.cancel_replies == (
        ("first", "not_live"), ("first", "not_live"), ("second", "too_late"),
        ("second", "not_live"), ("missing", "not_live"),
    ) and verdict.unstarted_cancelled_tasks == ("third",), f"stale request changed the scope: {verdict}")
    for terminal in ("ok", "failed"):
        events = (
            ScopeEventSpec("spawn", "a"),
            ScopeEventSpec("complete", "a", outcome=terminal),
            ScopeEventSpec("cancel_request", "a"),
            ScopeEventSpec("spawn", "b", body_events=1),
        )
        result = checker.run_spec(HandlerAsyncSpec("AfterCompletion", scope_events=events))
        ensure(result.cancel_replies == (("a", "not_live"),) and result.accepted == (terminal == "ok")
               and result.sibling_latch_triggered == (terminal == "failed"),
               f"stale cancellation lost the previous latch state: {result.errors}")


def _terminal_outcomes() -> None:
    checker = HandlerAsyncChecker()
    spawn = ScopeEventSpec("spawn", "t")
    cancel = ScopeEventSpec("cancel_request", "t")
    done = ScopeEventSpec("complete", "t", outcome="ok")
    failed = ScopeEventSpec("complete", "t", outcome="failed")
    cancelled = ScopeEventSpec("complete", "t", outcome="cancelled")
    accepted = checker.run_spec(HandlerAsyncSpec("Cancelled", scope_events=(spawn, cancel, cancelled, cancel)))
    ensure(
        accepted.accepted and accepted.cancel_replies == (("t", "cancel_cancelled"), ("t", "not_live")),
        f"pre-commit cancellation should produce a unique terminal record: {accepted.errors}",
    )
    for events, diagnostic in (
        ((spawn, cancel, done), "pre-commit cancellation"),
        ((spawn, cancel, failed), "pre-commit cancellation"),
        ((spawn, cancel, ScopeEventSpec("complete", "t", outcome="completed_err")), "pre-commit cancellation"),
        ((spawn, cancel, ScopeEventSpec("spawn", "child", outcome="failed")), "spawn-after-latch"),
        ((spawn, done, failed), "already terminal"),
        ((spawn, cancel, cancelled, cancelled), "already terminal"),
    ):
        verdict = checker.run_spec(HandlerAsyncSpec("InvalidCompletion", scope_events=events))
        ensure(
            not verdict.accepted and not verdict.emitted_gallina and not verdict.sibling_latch_triggered
            and any(diagnostic in error for error in verdict.errors),
            f"unexpected terminal transition for {events}: {verdict.errors}",
        )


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


def _handler_c11_oracle_replay() -> None:
    report = handler_laws.verify_handler_c11_oracle()
    ensure(report.get("freestanding_c11_checked") is True, "freestanding C11 check must pass")
    opts = report.get("optimizations")
    if not isinstance(opts, dict) or set(opts.keys()) != {"-O0", "-O2"}:
        raise AssertionError(f"unexpected optimizations: {opts!r}")
    for opt in ("-O0", "-O2"):
        entry = opts[opt]
        ensure(isinstance(entry, dict) and entry.get("returncode") == 0, f"{opt} did not return 0: {entry!r}")
    faults = report.get("fault_controls")
    if not isinstance(faults, list) or len(faults) != 6:
        raise AssertionError(f"expected 6 fault controls, got {faults!r}")
    expected_macros = {
        "HF_HA_FAULT_DOUBLE_RESUME",
        "HF_HA_FAULT_STALE_INC_OBSERVE",
        "HF_HA_FAULT_COMMITTED_CANCELLED",
        "HF_HA_FAULT_PRECOMMIT_OK",
        "HF_HA_FAULT_SPAWN_IN_CLEANUP",
        "HF_HA_FAULT_BAD_TERMINAL_BOUND",
    }
    seen_macros: set[object] = set()
    seen_codes: set[object] = set()
    for entry in faults:
        if not isinstance(entry, dict):
            raise TypeError(f"fault entry must be dict: {entry!r}")
        ensure(entry.get("caught") is True and entry.get("exit_code") != 0, f"fault must be caught: {entry!r}")
        seen_macros.add(entry.get("macro"))
        seen_codes.add(entry.get("exit_code"))
    ensure(seen_macros == expected_macros, f"fault macro mismatch: {seen_macros!r}")
    ensure(len(seen_codes) == 6, f"fault exit codes must be distinct: {seen_codes!r}")
    compcert = report.get("compcert_sail")
    if not isinstance(compcert, dict):
        raise TypeError(f"unexpected compcert_sail report: {compcert!r}")
    if compcert.get("available") is True:
        ensure(compcert.get("exit_code") == 0, f"CompCert compile failed: {compcert!r}")
        line_count = compcert.get("assembly_line_count")
        ensure(isinstance(line_count, int) and line_count > 0, f"expected non-empty CompCert asm: {compcert!r}")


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
            "freestanding C11 handler/async oracle, fault controls, and optional CompCert",
            _handler_c11_oracle_replay,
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
        Case("cancellation and terminal outcomes cannot be overwritten", _terminal_outcomes),
        Case("a stale cancellation preserves the scope latch", _stale_cancellation),
        Case("continuation replay pairs captures with separated replies", _continuation_replay_and_separation),
        Case(
            "handler_laws --spec JSON roundtrip",
            _spec_json_roundtrip,
        ),
    ]
