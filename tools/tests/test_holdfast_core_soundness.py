# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq SyncCore proofs and synchronous core soundness checker (Q25as)."""

from __future__ import annotations

import json
import tempfile
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, solver_ledger
from toolchain.core_soundness import (
    CoreProgram,
    CoreSoundnessChecker,
    CoreStep,
    load_spec,
    packet_validator_core_negatives,
    packet_validator_core_programs,
    qualify_packet_core,
    run_spec,
)

INDEPENDENT_CASES = True

_SYNC_CORE_PROOFS = (
    "phase_separation_proof_erasure",
    "proof_only_prefix_erasure",
    "inline_proof_isolation",
    "real_init_accepted",
    "proof_only_init_refused",
    "kinded_authority_separation",
    "effect_composition_sound",
    "loan_restoration_all_exits",
    "return_without_restoration_duty",
    "transferred_loan_caller_close",
    "transferred_loan_caller_write",
    "transferred_view_caller_read",
    "transferred_view_caller_sequence",
    "exclusive_loan_blocks_owner_read",
    "write_frame_and_invalidation",
    "value_substitution_preserves_phase_and_typing",
    "cmd_judg_sound",
    "cmd_ret_subst_preserves_typing",
)


def _rocq_sync_core_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "sync_core.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "sync_core.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("sync_core.v", rocq_source.encode("utf-8"))],
        audit_imports=("sync_core",),
        theorem_refs=[f"SyncCore.{name}" for name in _SYNC_CORE_PROOFS],
        module_name="SyncCore",
        audit_filename="AuditSyncCoreTheorems.v",
        prefix="holdfast-sync-core-proofs-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _rocq_returned_loan_sibling_continuation() -> None:
    # A second non-local shared loan has its own restoration duty and must
    # remain effective after the newly returned view is closed.
    fixture = r"""From Stdlib Require Import Lists.List.
Require Import sync_core.
Import ListNotations SyncCore.
Definition sig := mkSigma [].
Definition st : Store := [(1, 99); (2, 86)].
Definition initial := mkDelta [(1, Init); (2, Init)]
  [(1, OwnerSuspended); (2, OwnerShared)]
  [mkLoan 1 1 true true true 10; mkLoan 2 1 true false true 20] [10; 20].
Definition returned := mkDelta (d_init initial) (d_owners initial)
  [mkLoan 1 1 true false true 10; mkLoan 2 1 true false true 20] [10; 20].
Definition closed := mkDelta (d_init initial) (d_owners initial)
  [mkLoan 2 1 true false true 20] [20].
Definition restored := mkDelta (d_init initial) [(1, OwnerOwned); (2, OwnerShared)] [] [].
Theorem transfer_preserves_sibling : transfer_shared_loan 1 initial = Some (1, returned).
Proof. reflexivity. Qed.
Theorem close_preserves_sibling :
  eval_cmd sig st returned (CCloseLoan 1) = Some (VUnit, ExitNormal, st, closed, eff_empty).
Proof. reflexivity. Qed.
Theorem read_selected_view :
  match eval_cmd sig st initial (CReturnLoan 1) with
  | Some (view, ExitReturnedLoan, contents, loans, _) =>
      eval_cmd sig contents loans (CReadView view) = Some (VNat 99, ExitNormal, st, returned, eff_read 1) /\
      eval_cmd sig contents closed (CReadView view) = None
  | _ => False
  end.
Proof. split; reflexivity. Qed.
Theorem only_sibling_reads_after_close :
  eval_cmd sig st closed (CReadView (VReturnedView 2 1)) = Some (VNat 99, ExitNormal, st, closed, eff_read 1) /\
  eval_cmd sig st closed (CReadView (VReturnedView 1 1)) = None /\
  eval_cmd sig st closed (CReadView (VReturnedView 2 2)) = None /\
  eval_cmd sig st closed (CReadView (VNat 2)) = None.
Proof. repeat split; reflexivity. Qed.
Theorem local_and_dutyless_handles_refused :
  eval_cmd sig st initial (CReadView (VReturnedView 1 1)) = None /\
  eval_cmd sig st (mkDelta (d_init returned) (d_owners returned) (d_loans returned) [20])
    (CReadView (VReturnedView 1 1)) = None.
Proof. split; reflexivity. Qed.
Theorem sibling_still_blocks_write : forall n,
  eval_cmd sig st returned (CSeq (CCloseLoan 1) (CWrite 1 (VNat n))) = None /\
  eval_cmd sig st returned (CSeq (CReadView (VReturnedView 1 1)) (CSeq (CCloseLoan 1) (CWrite 1 (VNat n)))) = None.
Proof. intro n. split; reflexivity. Qed.
Theorem last_close_restores_write : forall n,
  eval_cmd sig st returned (CSeq (CCloseLoan 1) (CSeq (CCloseLoan 2) (CWrite 1 (VNat n)))) =
    Some (VUnit, ExitNormal, [(1, n); (2, 86)], restored, eff_write 1).
Proof. reflexivity. Qed.
"""
    sync_core = (TOOLS / "rocq" / "sync_core.v").read_bytes()
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("sync_core.v", sync_core), ("sibling.v", fixture.encode("utf-8"))],
        audit_imports=("sibling",),
        theorem_refs=[
            "sibling.transfer_preserves_sibling", "sibling.close_preserves_sibling",
            "sibling.sibling_still_blocks_write", "sibling.last_close_restores_write",
            "sibling.read_selected_view", "sibling.only_sibling_reads_after_close", "sibling.local_and_dutyless_handles_refused",
        ],
        module_name="AuditSiblingContinuation",
        audit_filename="AuditSiblingContinuation.v",
        prefix="holdfast-sync-core-sibling-",
    )
    ensure(not reported_axioms, f"sibling continuation replay introduced axioms: {reported_axioms}")


def _emitted_programs_rocq_replay() -> None:
    checker = CoreSoundnessChecker()
    real_init = CoreProgram(
        name="RealOutInit",
        initial_store={1: 0},
        initial_init={1: "Uninit"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_writes=(1,),
        required_init_locs=(1,),
        expected_exit="ExitNormal",
        steps=(
            CoreStep(label="init_store", kind="write", loc=1, value=42),
            CoreStep(label="proof_note", kind="inline_proof", proof_id=3, post_ok=True),
        ),
    )
    all_exit_restore = CoreProgram(
        name="ErrExitLoanRestore",
        initial_store={2: 11},
        initial_init={2: "Init"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_reads=(2,),
        required_init_locs=(2,),
        expected_exit="ExitResultErr",
        steps=(
            CoreStep(
                label="acquire_local",
                kind="acquire_loan",
                loan_id=1,
                parent=2,
                shared=False,
                local=True,
                duty_id=77,
            ),
            CoreStep(label="err_return", kind="exit", exit_kind="ExitResultErr", exit_code=5),
        ),
    )
    returned_view = CoreProgram(
        name="ReturnedSharedView",
        initial_store={3: 88, 4: 11, 5: 77},
        initial_init={3: "Init", 4: "Init", 5: "Init"},
        initial_owners={3: "OwnerOwned", 4: "OwnerOwned", 5: "OwnerSuspended"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        required_init_locs=(3,),
        expected_exit="ExitReturnedLoan",
        steps=(
            CoreStep(
                label="local_scratch",
                kind="acquire_loan",
                loan_id=2,
                parent=4,
                shared=False,
                local=True,
                duty_id=88,
            ),
            CoreStep(
                label="shared_view",
                kind="acquire_loan",
                loan_id=3,
                parent=3,
                shared=True,
                local=False,
                duty_id=89,
            ),
            CoreStep(
                label="ret_view",
                kind="exit",
                exit_kind="ExitReturnedLoan",
                returned_loan_id=3,
            ),
        ),
    )

    v1 = checker.verify_program(real_init)
    v2 = checker.verify_program(all_exit_restore)
    v3 = checker.verify_program(returned_view)
    ensure(v1.accepted and v1.final_init[1] == "Init", f"real_init failed: {v1.errors}")
    ensure(
        v2.accepted and not v2.active_loans and not v2.remaining_duties and v2.final_owners[2] == "OwnerOwned",
        f"all_exit_restore failed: {v2.errors}",
    )
    ensure(
        v3.accepted and v3.active_loans == (3,) and v3.remaining_duties == (89,)
        and v3.final_owners == {3: "OwnerSuspended", 4: "OwnerOwned", 5: "OwnerSuspended"},
        f"returned_view failed: {v3.errors}",
    )
    ensure(v1.emitted_gallina != v2.emitted_gallina, "distinct programs must compile distinctly")
    ensure(v2.emitted_gallina != v3.emitted_gallina, "distinct exits must compile distinctly")

    readable = checker.verify_program(_owner_read_program())
    ensure(readable.accepted, f"permitted owner reads failed: {readable.errors}")
    verified_units = checker.verify_in_rocq([v1, v2, v3, readable])
    ensure(len(verified_units) == 5, f"expected sync_core + 4 compiled units, got {verified_units}")


def _owner_read_program() -> CoreProgram:
    exclusive = CoreStep(label="copy_slice", kind="acquire_loan", loan_id=1, parent=1, duty_id=11)
    shared = replace(exclusive, label="payload_view", loan_id=2, shared=True, duty_id=12)
    close = CoreStep(label="close_copy", kind="close_loan", loan_id=1)
    read = CoreStep(label="read_dst", kind="read", loc=1)
    return CoreProgram(
        name="PacketOwnerReads", initial_store={1: 9, 2: 8}, initial_init={1: "Init", 2: "Init"},
        initial_owners={1: "OwnerOwned", 2: "OwnerShared"}, held_auths=("AuthMemoryLoan",), declared_reads=(1, 2),
        steps=(exclusive, replace(read, label="read_pkt", loc=2), close, read,
               shared, read, replace(close, label="close_view", loan_id=2)),
    )


def _owner_read_permissions() -> None:
    checker = CoreSoundnessChecker()
    program = _owner_read_program()
    verdict = checker.verify_program(program)
    ensure(verdict.accepted and verdict.final_store == program.initial_store,
           f"permitted owner reads changed packet contents or failed: {verdict}")
    exclusive, packet_read, close, read, *rest = program.steps
    early = replace(program, steps=(exclusive, packet_read, read, close, *rest))
    for neighbor in (
        early,
        replace(program, steps=(read,), initial_owners={1: "OwnerSuspended"}),
        replace(program, steps=(read,), initial_owners={}),
    ):
        refused = checker.verify_program(neighbor)
        ensure(refused.errors == ("read_dst: owner cannot read location 1",),
               f"unavailable owner read missed the intended refusal: {refused}")


def _returned_view_controls() -> None:
    checker = CoreSoundnessChecker()
    program = packet_validator_core_programs()["success_returned_view"]
    view, ret = program.steps[-2:]
    sibling = replace(view, label="temporary_shared", loan_id=8, local=True, duty_id=80)
    shared = replace(program, steps=(view, sibling, ret), required_init_locs=(1, 2))
    accepted = checker.verify_program(shared)
    ensure(
        accepted.accepted and accepted.remaining_duties == (view.duty_id,)
        and accepted.active_loans == (view.loan_id,) and accepted.final_owners[1] == "OwnerSuspended",
        f"shared sibling cleanup lost the returned view or its duty: {accepted}",
    )
    checker.verify_in_rocq([accepted])

    close = CoreStep(label="end_shared", kind="close_loan", loan_id=view.loan_id)
    write = CoreStep(label="early_parent_use", kind="write", loc=1, value=7)
    for steps, reason in (
        ((replace(ret, skip_cleanup=True),), "requires an active shared escaping loan"),
        ((view, replace(sibling, duty_id=view.duty_id), ret), "duplicate active restoration duty"),
        ((view, replace(sibling, shared=False), ret), "unavailable parent owner"),
        ((view, write, ret), "without exclusive access"),
        ((view, close, ret), "requires an active shared escaping loan"),
        ((view, close, replace(sibling, loan_id=view.loan_id), ret), "requires an active shared escaping loan"),
    ):
        verdict = checker.verify_program(replace(shared, steps=steps))
        ensure(not verdict.accepted and any(reason in error for error in verdict.errors),
               f"returned-loan neighbor missed {reason}: {verdict}")


def _inline_proof_only_init_refusal() -> None:
    checker = CoreSoundnessChecker()
    real_a = CoreProgram(
        name="RealInitA",
        initial_store={1: 0},
        initial_init={1: "Uninit"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_writes=(1,),
        required_init_locs=(1,),
        steps=(
            CoreStep(label="real_write", kind="write", loc=1, value=17),
            CoreStep(label="proof_a", kind="inline_proof", proof_id=1, post_ok=True),
        ),
    )
    real_b = CoreProgram(
        name="RealInitB",
        initial_store={1: 0},
        initial_init={1: "Uninit"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_writes=(1,),
        required_init_locs=(1,),
        steps=(
            CoreStep(label="real_write", kind="write", loc=1, value=17),
            CoreStep(label="proof_b", kind="inline_proof", proof_id=999, post_ok=True),
        ),
    )
    eq_ok, eq_msg = checker.check_proof_erasure_equivalence(real_a, real_b)
    ensure(eq_ok, f"swapping equivalent proof blocks should preserve runtime state: {eq_msg}")

    write, proof = real_a.steps
    branch = CoreStep(label="choose_initializer", kind="branch", then_steps=(write, proof), else_steps=(write,))
    original = replace(real_a, declared_reads=(1,), steps=(branch,))
    proof_neighbor = replace(original, steps=(replace(branch, then_steps=(write,)),))
    eq_ok, eq_msg = checker.check_proof_erasure_equivalence(original, proof_neighbor)
    ensure(eq_ok, f"nested inline proof should erase: {eq_msg}")

    read = CoreStep(label="read_initialized_value", kind="read", loc=1)
    read_result = replace(real_a, declared_reads=(1,), steps=(write, read))
    eq_ok, eq_msg = checker.check_proof_erasure_equivalence(read_result, replace(read_result, steps=(write, read, proof)))
    ensure(not eq_ok and "runtime outcome" in eq_msg, f"a terminal proof changed the returned Nat to Unit: {eq_msg}")

    original_verdict = checker.verify_program(original)
    for changed_branch in (replace(branch, then_steps=(write, proof, read)), replace(branch, cond=False)):
        neighbor = replace(original, steps=(changed_branch,))
        neighbor_verdict = checker.verify_program(neighbor)
        ensure(
            neighbor_verdict.accepted and neighbor_verdict.final_store == original_verdict.final_store,
            f"runtime neighbor must typecheck with identical final storage: {neighbor_verdict}",
        )
        eq_ok, eq_msg = checker.check_proof_erasure_equivalence(original, neighbor)
        ensure(not eq_ok and eq_msg == "erased runtime programs differ", f"runtime change passed erasure: {eq_msg}")

    proof_only = CoreProgram(
        name="ProofOnlyInit",
        initial_store={1: 0},
        initial_init={1: "Uninit"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_writes=(),
        required_init_locs=(1,),
        steps=(
            CoreStep(
                label="erased_init",
                kind="inline_proof",
                proof_id=2,
                post_ok=True,
                claims_init_loc=1,
            ),
        ),
    )
    verdict = checker.verify_program(proof_only)
    ensure(
        not verdict.accepted and any("Uninit" in err for err in verdict.errors),
        f"proof-only initializer must be refused: {verdict}",
    )


def _hardware_cap_as_security_refusal() -> None:
    checker = CoreSoundnessChecker()
    cap_for_sec = CoreProgram(
        name="CapForSecurity",
        initial_store={1: 5},
        initial_init={1: "Init"},
        held_auths=("AuthCapability", "AuthEffect"),
        declared_calls=(10,),
        steps=(
            CoreStep(
                label="declassify_call",
                kind="call",
                op_id=10,
                required_auth="AuthSecurity",
            ),
        ),
    )
    v_sec = checker.verify_program(cap_for_sec)
    ensure(
        not v_sec.accepted and any("AuthSecurity" in err for err in v_sec.errors),
        f"AuthCapability must not discharge AuthSecurity: {v_sec}",
    )

    cap_for_loan = CoreProgram(
        name="CapForMemoryLoan",
        initial_store={1: 5},
        initial_init={1: "Init"},
        held_auths=("AuthCapability", "AuthEffect"),
        declared_writes=(1,),
        steps=(CoreStep(label="write_without_loan", kind="write", loc=1, value=9),),
    )
    v_loan = checker.verify_program(cap_for_loan)
    ensure(
        not v_loan.accepted and any("AuthMemoryLoan" in err for err in v_loan.errors),
        f"AuthCapability must not discharge AuthMemoryLoan: {v_loan}",
    )


def _leaked_loan_on_result_err_refusal() -> None:
    checker = CoreSoundnessChecker()
    leaked = CoreProgram(
        name="LeakedLoanOnErr",
        initial_store={2: 10},
        initial_init={2: "Init"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        expected_exit="ExitResultErr",
        steps=(
            CoreStep(
                label="local_borrow",
                kind="acquire_loan",
                loan_id=5,
                parent=2,
                shared=False,
                local=True,
                duty_id=50,
            ),
            CoreStep(
                label="err_without_cleanup",
                kind="exit",
                exit_kind="ExitResultErr",
                exit_code=1,
                skip_cleanup=True,
            ),
        ),
    )
    verdict = checker.verify_program(leaked)
    ensure(
        not verdict.accepted and any("leaked" in err for err in verdict.errors),
        f"leaked local loan on ExitResultErr must be refused: {verdict}",
    )


def _undeclared_write_effect_refusal() -> None:
    checker = CoreSoundnessChecker()
    undeclared = CoreProgram(
        name="UndeclaredWrite",
        initial_store={1: 0},
        initial_init={1: "Uninit"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_reads=(1,),
        declared_writes=(),
        steps=(CoreStep(label="secret_write", kind="write", loc=1, value=33),),
    )
    verdict = checker.verify_program(undeclared)
    ensure(
        not verdict.accepted and any("undeclared write effect" in err for err in verdict.errors),
        f"undeclared write effect must be refused: {verdict}",
    )


def _stale_content_fact_after_write_refusal() -> None:
    checker = CoreSoundnessChecker()
    valid_snapshot = CoreProgram(
        name="SnapshotAfterWrite",
        initial_store={1: 10, 2: 20},
        initial_init={1: "Init", 2: "Init"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_reads=(1, 2),
        declared_writes=(1,),
        steps=(
            CoreStep(label="snap_entry", kind="snapshot", snap_id=1, loc=1),
            CoreStep(label="write_new", kind="write", loc=1, value=99),
            CoreStep(label="disjoint_ok", kind="assert_current_fact", loc=2, expected_value=20),
            CoreStep(label="new_val_ok", kind="assert_current_fact", loc=1, expected_value=99),
            CoreStep(label="snap_still_ok", kind="assert_snapshot_fact", snap_id=1, loc=1, expected_value=10),
        ),
    )
    v_ok = checker.verify_program(valid_snapshot)
    ensure(v_ok.accepted, f"disjoint fact and historical snapshot should stay valid: {v_ok.errors}")

    stale_fact = CoreProgram(
        name="StaleFactAfterWrite",
        initial_store={1: 10},
        initial_init={1: "Init"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_reads=(1,),
        declared_writes=(1,),
        steps=(
            CoreStep(label="snap_entry", kind="snapshot", snap_id=1, loc=1),
            CoreStep(label="write_new", kind="write", loc=1, value=99),
            CoreStep(label="stale_use", kind="assert_current_fact", loc=1, expected_value=10),
        ),
    )
    v_bad = checker.verify_program(stale_fact)
    ensure(
        not v_bad.accepted and any("stale" in err for err in v_bad.errors),
        f"stale current-content fact after write must be refused: {v_bad}",
    )


def _phase_and_content_controls() -> None:
    checker = CoreSoundnessChecker()
    program = replace(
        _owner_read_program(), held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_calls=(7,), declared_writes=(1,),
    )
    exclusive, _, close, read, *_ = program.steps
    write = CoreStep("initialize", "write", loc=1, value=42)
    call = CoreStep("update", "call", op_id=7, op_writes=(1,))
    snapshot = CoreStep("before", "snapshot", loc=1, snap_id=4, phase="PhaseProof")
    historical = CoreStep("entry", "assert_snapshot_fact", loc=1, snap_id=4, expected_value=9)
    current = CoreStep("now", "assert_current_fact", loc=1, expected_value=9)
    good = replace(program, steps=(
        snapshot, exclusive, historical, close, call, historical, replace(current, loc=2, expected_value=8),
        write, replace(current, expected_value=42),
    ))
    accepted = checker.verify_program(good)
    ensure(accepted.accepted and not accepted.actual_reads and accepted.actual_writes == (1, 1),
           f"erased facts changed runtime effects or lost the entry snapshot: {accepted.errors}")
    for neighbor, diagnostic in (
        (replace(program, steps=(replace(call, phase="PhaseProof"),)), "runtime call"),
        (replace(program, steps=(replace(write, phase="PhaseSpec"),),
                 initial_init={1: "Uninit"}, required_init_locs=(1,)), "runtime write"),
        (replace(program, steps=(exclusive, replace(close, phase="PhaseProof"))), "runtime close_loan"),
        (replace(program, steps=(read,), initial_store={}), "no stored value"),
        (replace(program, steps=(snapshot,), held_auths=()), "AuthMemoryLoan"),
        (replace(program, steps=(snapshot,), declared_reads=()), "undeclared read"),
        (replace(program, steps=(snapshot,), initial_init={1: "Uninit"}), "Uninit"),
        (replace(program, steps=(exclusive, snapshot, close)), "owner cannot read"),
        (replace(program, steps=(snapshot, replace(historical, loc=2, expected_value=8))), "invalid historical"),
        (replace(program, steps=(call, current)), "stale"),
        (replace(program, steps=(call, snapshot)), "unknown current content"),
        (replace(program, steps=(call, replace(call, op_writes=()))), "inconsistent signature"),
    ):
        refused = checker.verify_program(neighbor)
        ensure(not refused.accepted and not refused.emitted_gallina
               and any(diagnostic in error for error in refused.errors), f"{diagnostic}: {refused.errors}")


def _malformed_specs() -> None:
    payloads: tuple[dict[str, object], ...] = (
        {"programs": [42]}, {"programs": []}, {"programs": {}}, {"steps": [1]}, {"steps": [{}]},
        {"steps": [{"kind": "typo"}, {"kind": "write", "loc": 1}]},
        {"steps": [{"kind": "branch", "else_steps": [False]}]},
        {"steps": [{"kind": "branch", "cond": "false"}]},
        {"steps": [{"kind": "read", "loc": -1}]},
        {"initial_owners": {"1": "missing"}}, {"initial_init": {"1": "typo"}},
    )
    for payload in payloads:
        result = run_spec(payload)
        ensure(result["accepted"] is False and bool(result.get("errors")), f"invalid input accepted: {payload}")


def _spec_json_roundtrip() -> None:
    default_out = run_spec()
    ensure(default_out["accepted"] is True, f"default run_spec must pass: {default_out}")

    spec_payload = {
        "name": "JsonSpecBreakRestore",
        "initial_store": {"4": 15},
        "initial_init": {"4": "Init"},
        "held_auths": ["AuthMemoryLoan", "AuthEffect"],
        "declared_reads": [4],
        "declared_writes": [],
        "required_init_locs": [4],
        "expected_exit": "ExitBreak",
        "steps": [
            {
                "label": "loop_borrow",
                "kind": "acquire_loan",
                "loan_id": 12,
                "parent": 4,
                "shared": False,
                "local": True,
                "duty_id": 200,
            },
            {
                "label": "loop_break",
                "kind": "exit",
                "exit_kind": "ExitBreak",
            },
        ],
    }
    with tempfile.TemporaryDirectory(prefix="holdfast-core-spec-") as tmp:
        spec_path = Path(tmp) / "core_spec.json"
        spec_path.write_text(json.dumps(spec_payload), encoding="utf-8")
        loaded = load_spec(spec_path)
        result = run_spec(loaded)
        ensure(result["accepted"] is True, f"JSON spec roundtrip failed: {result}")
        ensure(result["exit_kind"] == "ExitBreak", f"unexpected exit_kind: {result}")
        ensure(result["active_loans"] == [], f"expected no active loans: {result}")
        ensure(result["remaining_duties"] == [], f"expected no remaining duties: {result}")
        ensure("SyncCoreProg_JsonSpecBreakRestore" in str(result["emitted_gallina"]), "missing Gallina module")


def _packet_validator_sync_core_checks_without_rocq() -> None:
    with patch.object(CoreSoundnessChecker, "verify_program", autospec=True,
                      side_effect=CoreSoundnessChecker.verify_program) as verify:
        report = qualify_packet_core(replay_rocq=False)
    checked = [call.args[1].name for call in verify.call_args_list]
    ensure(len(checked) == len(set(checked)), f"packet cases checked more than once: {checked}")
    ensure(
        report["accepted"] is True and report["proof_erasure_verified"] is True,
        f"packet core observations or proof erasure check failed: {report}",
    )
    ensure(
        report["packet_outcomes"] == {
            "framing_short": "FramingShort",
            "bad_magic_or_flags": "BadMagicOrFlags",
            "length_out_of_bounds": "LengthOutOfBounds",
            "protocol_error": "ChecksumRejected",
            "success_returned_view": "ValidatedPacket",
            "success_with_inline_proof": "ValidatedPacket",
        }
        and report["negative_controls"] == {
            "write_shared_pkt": "without exclusive access",
            "dropped_error_loan_restore": "leaked local loan",
            "proof_only_result_init": "Uninit",
        },
        f"packet core model did not exercise the expected cases and refusals: {report}",
    )
    ensure(report["rocq_verified"] is False and report["rocq_units"] == [], f"unexpected Rocq replay: {report}")

    # The shared packet write is refused by authority, independently of its
    # explicitly permitted footprint. The owned neighbor reaches the write.
    shared = packet_validator_core_negatives()["write_shared_pkt"]
    owned = replace(shared, initial_owners={1: "OwnerOwned", 2: "OwnerOwned", 3: "OwnerOwned"})
    verdict = CoreSoundnessChecker().verify_program(owned)
    ensure(verdict.accepted and verdict.final_store[2] == 0, f"owned control did not exercise the write: {verdict}")


def _packet_validator_sync_core_exits() -> None:
    report = qualify_packet_core()
    ensure(
        report["rocq_verified"] is True
        and report["rocq_units"] == [
            "sync_core", *(f"sync_core_prog_{i}" for i in range(1, 7)),
            "packet_span_layout", "packet_authored_core", "packet_caller", "packet_core_erasure",
        ],
        f"expected six exit models, the authored caller proof and erasure comparison, got {report}",
    )


def _authored_packet_caller_controls() -> None:
    fixture = r"""From Stdlib Require Import Lists.List.
Require Import sync_core packet_authored_core packet_caller.
Import ListNotations SyncCore PacketAuthoredCore PacketCaller.
Definition empty := disjoint_packet_case 8 4 [86; 0; 90; 1].
Definition partial := disjoint_packet_case 9 6 [86; 2; 107; 1; 120; 75].
Definition bad := disjoint_packet_case 9 6 [86; 2; 106; 1; 120; 75].
Definition run inp := eval_steps inp init_exec_state canonical_runtime_steps.
Definition before := Nat.add 200.
Definition sig := mkSigma [].
Definition write := CWrite 1 (VNat 42).
Definition next inp :=
  let '(_, _, d) := resources (classifier_exit inp) in
  eval_cmd sig [(1, 0)] d write.
Theorem empty_still_borrows :
  es_exited (run empty) = Some (ExitAccepted 0) /\
  read_returned_view (run empty) empty before 0 = None /\
  next empty = None /\
  next bad = Some (VUnit, ExitNormal, [(1, 42)], restored, eff_write 1).
Proof. vm_compute. repeat split. Qed.
Theorem partial_read_and_close :
  let state := run partial in
  let st := [(1, destination_byte_after_execution state partial before 5); (2, 75); (3, 1)] in
  let '(handle, _, d) := resources (classifier_exit partial) in
  let read := CReadView handle in
  read_returned_view state partial before 1 = Some 75 /\
  read_returned_view state partial before 2 = None /\
  eval_cmd sig st d read = Some (VNat 75, ExitNormal, st, d, eff_read 1) /\
  eval_cmd sig st d (CSeq read write) = None /\
  eval_cmd sig st d (CSeq read (CSeq (CCloseLoan 2) write)) =
    Some (VUnit, ExitNormal, [(1, 42); (2, 75); (3, 1)], restored, mkEffects [1] [1] []).
Proof. vm_compute. repeat split. Qed.
Theorem wrong_handle_refused :
  ~ read_payload (run partial) partial before (VReturnedView 2 2) returned 2 1.
Proof.
  intros [_ Hread]. destruct (Hread sig [] 42) as [H _]. vm_compute in H. discriminate.
Qed.
"""
    filenames = ("sync_core.v", "packet_span_layout.v", "packet_authored_core.v", "packet_caller.v")
    units = [(name, (TOOLS / "rocq" / name).read_bytes()) for name in filenames]
    units.append(("caller_controls.v", fixture.encode("utf-8")))
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        units,
        audit_imports=("caller_controls",),
        theorem_refs=[
            "caller_controls.empty_still_borrows", "caller_controls.partial_read_and_close",
            "caller_controls.wrong_handle_refused",
        ],
        module_name="AuditPacketCallerControls",
        audit_filename="AuditPacketCallerControls.v",
        prefix="holdfast-packet-caller-",
    )
    ensure(not reported_axioms, f"packet caller controls introduced axioms: {reported_axioms}")


def _packet_core_erasure_effect_refusal() -> None:
    checker = CoreSoundnessChecker()
    programs = packet_validator_core_programs()
    original = programs["success_returned_view"]
    annotated = programs["success_with_inline_proof"]
    repeated_read = CoreStep(label="extra_packet_read", kind="read", loc=2)
    changed = replace(annotated, steps=(repeated_read, *annotated.steps))
    clean, neighbor = (checker.verify_program(program) for program in (original, changed))
    ensure(clean.accepted and neighbor.accepted and clean.final_store == neighbor.final_store
           and clean.actual_reads != neighbor.actual_reads, "control must change the read footprint only")
    outcomes = {program.name: "ValidatedPacket" for program in (original, changed)}
    checker.verify_in_rocq([clean, neighbor], packet_outcomes=outcomes)
    try:
        checker.verify_in_rocq([clean, neighbor], packet_erasure_pair=(clean.name, neighbor.name))
    except RuntimeError as exc:
        ensure("Unable to unify" in str(exc), f"changed read failed outside the erasure proof: {exc}")
    else:
        raise AssertionError("kernel erasure check accepted an extra packet read")


def _packet_validator_sync_core_observation_refusals() -> None:
    programs = packet_validator_core_programs()
    checker = CoreSoundnessChecker()
    bad_length = programs["length_out_of_bounds"]
    returned_view = programs["success_returned_view"]
    for program, outcome, label, changed_step in (
        (bad_length, "LengthOutOfBounds", "exit_err", replace(bad_length.steps[-1], exit_code=2)),
        (bad_length, "LengthOutOfBounds", "scrub_dst", replace(bad_length.steps[0], value=99)),
        (returned_view, "ValidatedPacket", "acquire_returned_view", replace(returned_view.steps[-2], parent=3)),
        (returned_view, "ValidatedPacket", "acquire_returned_view", replace(returned_view.steps[-2], duty_id=21)),
    ):
        steps = tuple(changed_step if step.label == label else step for step in program.steps)
        neighbor = checker.verify_program(replace(program, steps=steps))
        ensure(neighbor.accepted, f"packet neighbor must pass core typing: {neighbor.errors}")
        checker.verify_in_rocq([neighbor])
        try:
            checker.verify_in_rocq([neighbor], packet_outcomes={neighbor.name: outcome})
        except RuntimeError as exc:
            ensure("Unable to unify" in str(exc), f"{label} failed outside the exit proof: {exc}")
        else:
            raise AssertionError(f"Rocq accepted changed {label} for {outcome}")

    # Even with unchanged bytes, effects and result, the packet's grant must
    # be read-only. A valid owner-access derivation alone is not enough.
    neighbor = checker.verify_program(replace(returned_view, initial_owners={1: "OwnerOwned", 2: "OwnerOwned", 3: "OwnerOwned"}))
    accepted = checker.verify_program(returned_view)
    ensure(neighbor.accepted and neighbor.final_store == accepted.final_store,
           f"permissive packet grant should still typecheck with identical storage: {neighbor.errors}")
    checker.verify_in_rocq([neighbor])
    try:
        checker.verify_in_rocq([neighbor], packet_outcomes={neighbor.name: "ValidatedPacket"})
    except RuntimeError as exc:
        ensure("Unable to unify" in str(exc), f"packet grant failed outside the exit proof: {exc}")
    else:
        raise AssertionError("Rocq accepted writable packet authority for ValidatedPacket")


def cases() -> list[Case]:
    return [
        Case("Rocq SyncCore proofs under minimal CIC and rocqchk", _rocq_sync_core_proofs, lane="toolchain"),
        Case("returned-loan last sibling close restores write", _rocq_returned_loan_sibling_continuation, lane="toolchain"),
        Case("compiled SyncCore Gallina replay in Rocq and rocqchk", _emitted_programs_rocq_replay, lane="toolchain"),
        Case("packet-validator-sync-core-exits-and-negatives", _packet_validator_sync_core_exits, lane="toolchain"),
        Case("authored packet caller read, bounds and close controls", _authored_packet_caller_controls, lane="toolchain"),
        Case("returned shared duty transfer and refusal neighbors", _returned_view_controls, lane="toolchain"),
        Case("packet model exit observation refusals", _packet_validator_sync_core_observation_refusals, lane="toolchain"),
        Case("packet core erasure refuses an extra runtime read", _packet_core_erasure_effect_refusal, lane="toolchain"),
        Case("packet validator model observations and refusal checks", _packet_validator_sync_core_checks_without_rocq),
        Case("direct packet owner reads respect active loans", _owner_read_permissions),
        Case("inline proof-only initializer refusal and proof erasure", _inline_proof_only_init_refusal),
        Case("hardware capability as security or memory-loan refusal", _hardware_cap_as_security_refusal),
        Case("leaked loan on Result error exit refusal", _leaked_loan_on_result_err_refusal),
        Case("undeclared write effect refusal", _undeclared_write_effect_refusal),
        Case("stale content fact after write refusal", _stale_content_fact_after_write_refusal),
        Case("runtime phases, snapshots and transitive writes", _phase_and_content_controls),
        Case("malformed core specs cannot omit steps", _malformed_specs),
        Case("JSON --spec load_spec and run_spec roundtrip", _spec_json_roundtrip),
    ]
