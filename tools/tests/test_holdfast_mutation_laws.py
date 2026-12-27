# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq MutationCellLaws proofs and cell/interference law checker (Q25bh)."""

from __future__ import annotations

import json
import tempfile
from itertools import permutations, product
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, solver_ledger
from toolchain.mutation_laws import (
    MutationCellChecker,
    MutationScenario,
    MutationStep,
    ResourceNode,
    verify_mutation_c11_oracle,
)
from toolchain.mutation_laws import (
    main as mutation_cli_main,
)

INDEPENDENT_CASES = True

_MUTATION_PROOFS = (
    "mut_cell_open_close_preserves_inv",
    "mut_cell_write_open_rejects_unlifted_violation",
    "mut_cell_close_rejects_wrong_debt_or_broken_lifted",
    "mut_cell_reopen_refused",
    "mut_cell_replace_moves_once",
    "mut_cell_take_put_roundtrip",
    "mut_borrow_readers_exclude_writer",
    "mut_borrow_writer_excludes_all",
    "mut_borrow_capacity_no_wrap",
    "mut_borrow_release_restores_idle",
    "mut_borrow_forged_and_double_release_rejected",
    "mut_borrow_field_frame",
    "mut_borrow_field_write_keeps_guard",
    "mut_snapshot_observe",
    "mut_snapshot_interference",
    "mut_snapshot_exact_frame",
    "mut_snapshot_no_revival",
    "mut_snapshot_transport",
    "mut_snapshot_copy",
    "mut_snapshot_stable_but_current_invalidated",
    "mut_storage_frame",
    "mut_publication_observation",
    "mut_publication_replay",
    "mut_reclaim_quiescent",
    "mut_hold_stability",
    "mut_ticket_retirement",
    "mut_publication_copy",
    "mut_storage_history",
    "mut_publication_grant",
    "mut_ticket_mask_test",
    "mut_ticket_mask_bound",
    "mut_ticket_mask_release",
    "mut_ticket_mask_reclaim",
    "mut_publication_reuse",
    "mut_share_rejects_shared_capability",
    "mut_dup_rejects_cell_with_owner",
    "mut_suspend_retained",
    "mut_transfer_requires_quiescent_unrestricted_storage",
    "mut_count_cell_conserves_bound",
    "mut_count_cell_two_add_commutes",
    "mut_count_cell_cancel_releases_budget",
    "mut_count_cell_retire_blocked_by_pending",
    "mut_generation_retirement_rejects_stale",
    "mut_exit_forbids_open_debt_or_guard",
    "mut_exit_await_forbids_unretired_token",
    "mut_exit_return_allows_unretired_token_when_closed",
)


def _rocq_mutation_cell_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "mutation_cell_laws.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "mutation_cell_laws.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("mutation_cell_laws.v", rocq_source.encode("utf-8"))],
        audit_imports=("mutation_cell_laws",),
        theorem_refs=[f"MutationCellLaws.{name}" for name in _MUTATION_PROOFS],
        module_name="MutationCellLaws",
        audit_filename="AuditMutationLaws.v",
        prefix="holdfast-mutlaws-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _publication_scenario() -> MutationScenario:
    return MutationScenario("Publication", (
        MutationStep("init_packet", {"payload": [1, 2, 3], "backing": [1, 2, 3, 4], "writer_live": True}),
        MutationStep("publish_spsc"),
        MutationStep("spsc_acquire_reader", {"reader": "first"}),
        MutationStep("spsc_acquire_dma", {"holder": "first"}),
        MutationStep("spsc_acquire_reader", {"reader": "second"}),
        MutationStep("take_snapshot", {"reader": "first", "snapshot": "v1"}),
        MutationStep("spsc_release_reader", {"reader": "first"}),
        MutationStep("copy_nonatomic_payload", {"reader": "second", "snapshot": "v1", "destination": [5, 6, 7, 8]}),
        MutationStep("spsc_release_reader", {"reader": "second"}),
        MutationStep("spsc_release_dma", {"holder": "first"}),
        MutationStep("spsc_reclaim_write"),
        MutationStep("replace_packet", {"payload": [9]}),
        MutationStep("publish_spsc"),
        MutationStep("spsc_acquire_reader", {"reader": "third"}),
        MutationStep("read_snapshot", {"snapshot": "v1", "index": 2}),
        MutationStep("record_snapshot_comparison", {"reader": "third", "snapshot": "v1", "index": 2}),
        MutationStep("copy_nonatomic_payload", {"reader": "third", "destination": [5, 6, 7, 8]}),
        MutationStep("spsc_release_reader", {"reader": "third"}),
        MutationStep("spsc_reclaim_write"),
    ))


def _compiled_protocols_rocq_replay() -> None:
    checker = MutationCellChecker()
    clauses = [
        {"cid": 0, "name": "ValPos", "kind": "val_min", "bound": 1},
        {"cid": 1, "name": "AuxFixed", "kind": "aux_eq", "bound": 7},
    ]

    s_cell = MutationScenario(
        name="CellSelectiveAndReplace",
        steps=(
            MutationStep("init_local_cell", {"cell": "c1", "cell_id": 1, "val": 10, "aux": 7, "clauses": clauses}),
            MutationStep("cell_open", {"cell": "c1", "scope": 1, "lifted": [0]}),
            MutationStep("cell_write_open", {"cell": "c1", "val": 33, "aux": 7}),
            MutationStep("cell_close", {"cell": "c1"}),
            MutationStep("cell_replace", {"cell": "c1", "val": 50, "aux": 7, "move_token": "old1"}),
            MutationStep("cell_return_displaced", {"move_token": "old1", "copies": 1}),
            MutationStep("check_exit", {"kind": "return"}),
        ),
    )
    s_borrow = MutationScenario(
        name="BorrowReadersConflictIdle",
        steps=(
            MutationStep("init_borrow_cell", {"cell": "b1", "cell_id": 2, "max_readers": 2, "val": 5, "aux": 7, "clauses": clauses}),
            MutationStep("try_read", {"cell": "b1", "guard": "r1"}),
            MutationStep("try_read", {"cell": "b1", "guard": "r2"}),
            MutationStep("try_write", {"cell": "b1", "expect": "conflict", "verdict": "vc"}),
            MutationStep("consume_verdict", {"verdict": "vc"}),
            MutationStep("try_read", {"cell": "b1", "expect": "capacity", "verdict": "vcap"}),
            MutationStep("consume_verdict", {"verdict": "vcap"}),
            MutationStep("release_read", {"cell": "b1", "guard": "r1"}),
            MutationStep("observe_read", {"cell": "b1", "guard": "r2", "val": 5}),
            MutationStep("release_read", {"cell": "b1", "guard": "r2"}),
            MutationStep("try_write", {"cell": "b1", "guard": "writer"}),
            MutationStep("release_write", {"cell": "b1", "guard": "writer", "val": 6, "aux": 7}),
            MutationStep("try_read", {"cell": "b1", "guard": "r3"}),
            MutationStep("observe_read", {"cell": "b1", "guard": "r3", "val": 6}),
            MutationStep("release_read", {"cell": "b1", "guard": "r3"}),
            MutationStep("check_exit", {"kind": "return"}),
        ),
    )
    s_snap_count = MutationScenario(
        name="SnapshotAndCountGen",
        steps=(
            MutationStep("init_packet", {"packet": "p1", "cell_id": 3, "event_id": 1, "payload": [10, 20, 30]}),
            MutationStep("init_packet", {"packet": "other", "cell_id": 7, "payload": [], "backing": [0]}),
            MutationStep("take_snapshot", {"packet": "p1", "snapshot": "s1"}),
            MutationStep("replace_packet", {"packet": "other", "payload": [11]}),
            MutationStep("read_current", {"packet": "p1", "snapshot": "s1", "index": 2}),
            MutationStep("replace_packet", {"packet": "p1", "payload": [99]}),
            MutationStep("record_snapshot_comparison", {"snapshot": "s1", "packet": "p1", "index": 2}),
            MutationStep("replace_packet", {"packet": "other", "payload": []}),
            MutationStep("replace_packet", {"packet": "p1", "payload": [10, 20, 30]}),
            MutationStep("read_snapshot", {"snapshot": "s1", "index": 2}),
            MutationStep("take_snapshot", {"packet": "p1", "snapshot": "s2"}),
            MutationStep("replace_packet", {"packet": "other", "payload": [11]}),
            MutationStep("read_current", {"packet": "p1", "snapshot": "s2", "index": 2}),
            MutationStep("copy_nonatomic_payload", {"packet": "p1", "snapshot": "s2", "destination": [1, 2, 3, 4, 5]}),
            MutationStep("copy_nonatomic_payload", {"packet": "p1", "destination": [0, 0, 0]}),
            MutationStep("replace_packet", {"packet": "p1", "payload": []}),
            MutationStep("copy_nonatomic_payload", {"packet": "p1", "destination": []}),
            MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 4, "generation": 1}),
            MutationStep("issue_handle", {"cell": "cc1", "handle": "h1", "index": 0}),
            MutationStep("issue_handle", {"cell": "cc1", "handle": "h2", "index": 1}),
            MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": 3}),
            MutationStep("issue_allowance", {"cell": "cc1", "req": 2, "amount": 2}),
            MutationStep("commit_add", {"cell": "cc1", "handle": "h1", "req": 1}),
            MutationStep("commit_add", {"cell": "cc1", "handle": "h2", "req": 2}),
            MutationStep("retire_generation", {"cell": "cc1"}),
            MutationStep("check_share", {"resource": {"kind": "closure", "children": [{"kind": "scalar", "value": 5}]}}),
            MutationStep("check_exit", {"kind": "await"}),
        ),
    )

    closure = {"kind": "closure", "children": [{"kind": "scalar", "value": 8}]}
    captured = {"kind": "continuation", "children": [{"kind": "frame", "children": [closure]}]}
    suspended = {"kind": "local_cell", "cell_id": 1, "children": [closure]}
    resources = MutationScenario("RetainedResources", (
        MutationStep("check_dup", {"resource": closure}),
        MutationStep("check_share", {"resource": closure}),
        MutationStep("check_transfer", {"resource": captured}),
        MutationStep("check_suspend", {"resource": suspended}),
        MutationStep("check_dispose", {"resource": captured}),
        MutationStep("check_capture", {"resource": captured}),
        MutationStep("check_capture", {"resource": suspended}),
        MutationStep("check_capture", {"resource": {"kind": "closure", "children": [{"kind": "guard"}]}}),
    ))
    verdicts = [checker.verify(s) for s in (s_cell, s_borrow, s_snap_count, resources, _publication_scenario())]
    for v in verdicts:
        ensure(v.accepted and bool(v.emitted_gallina), f"{v.name} must compile to Gallina: {v.diagnostics}")
        solver_ledger.check_kernel_profile(v.emitted_gallina)
        ensure(not solver_ledger.ledger(v.emitted_gallina), f"{v.name} must declare zero axioms")

    gallinas = [v.emitted_gallina for v in verdicts]
    for operation in ("try_read", "try_write", "release_read", "release_write"):
        ensure(f"MutationCellLaws.borrow_{operation} " in gallinas[1], f"missing {operation} replay")
    for claim in ("snapshot_fresh_0", "current_read_0", "snapshot_stale_1", "snapshot_stale_2",
                  "snapshot_byte_2", "snapshot_fresh_3", "current_read_3", "skipn 4 (firstn 5 packet_edits)",
                  "snapshot_copy_4", "snapshot_frame_4", "snapshot_frame_5", "snapshot_frame_6"):
        ensure(claim in gallinas[2], f"missing interleaved snapshot evidence: {claim}")
    ensure(verdicts[2].summary["packet_copies"] == [[10, 20, 30, 4, 5], [10, 20, 30], []],
           "snapshot copy must preserve the initialized suffix, exact fits and empty buffers")
    for predicate in ("dup", "share", "transfer", "suspend", "dispose"):
        ensure(f"MutationCellLaws.val_{predicate} " in gallinas[3], f"missing {predicate} replay")
    for claim in ("forall values : nat -> nat", "RScalar (values 8)",
                  "(true, true, true, true, false)", "(false, true, true, false, false)",
                  "(false, false, false, false, false)"):
        ensure(claim in gallinas[3], f"missing capture classification: {claim}")
    for claim in ("publication_run_1", "publication_frame_1", "publication_edits_1", "AcquirePayload 3",
                  "InspectPayload (Some 4) 1 [1; 2; 3]", "InspectPayload (Some 6) 2 [9]",
                  "mkPacketStorage 2 1 [9; 2; 3; 4]", "ReleasePayload 3", "ReclaimPayload",
                  "publication_masks_1", "MutationCellLaws.slot_retired end_1) = 89%N"):
        ensure(claim in gallinas[4], f"missing publication replay: {claim}")
    ensure(len(set(gallinas)) == len(verdicts), "distinct protocols must compile to distinct Gallina modules")

    base_rocq = (TOOLS / "rocq" / "mutation_cell_laws.v").read_bytes()
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("mutation_cell_laws.v", base_rocq),
            ("mut_proto_cell.v", verdicts[0].emitted_gallina.encode("utf-8")),
            ("mut_proto_borrow.v", verdicts[1].emitted_gallina.encode("utf-8")),
            ("mut_proto_snap_count.v", verdicts[2].emitted_gallina.encode("utf-8")),
            ("mut_proto_resources.v", verdicts[3].emitted_gallina.encode("utf-8")),
            ("mut_proto_publication.v", verdicts[4].emitted_gallina.encode("utf-8")),
        ],
        audit_imports=("mut_proto_cell", "mut_proto_borrow", "mut_proto_snap_count", "mut_proto_resources", "mut_proto_publication"),
        theorem_refs=(
            "MutationProtocol_CellSelectiveAndReplace.protocol_sound",
            "MutationProtocol_BorrowReadersConflictIdle.protocol_sound",
            "MutationProtocol_SnapshotAndCountGen.protocol_sound",
            "MutationProtocol_RetainedResources.protocol_sound",
            "MutationProtocol_Publication.protocol_sound",
        ),
        module_name="MutationProtocol_Compiled",
        audit_filename="AuditProtocols.v",
        prefix="holdfast-mutlaws-replay-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _publication_replay_refusals() -> None:
    positive = MutationCellChecker().verify(_publication_scenario())
    base = (TOOLS / "rocq" / "mutation_cell_laws.v").read_bytes()
    for original, changed in (
        ("MutationCellLaws.ReleasePayload 3; ", ""),
        ("InspectPayload (Some 4)", "InspectPayload (Some 3)"),
        ("InspectPayload (Some 6) 2 [9]", "InspectPayload (Some 6) 1 [9]"),
        ("mkPacketStorage 2 1 [9; 2; 3; 4]", "mkPacketStorage 2 1 [9; 0; 3; 4]"),
    ):
        ensure(original in positive.emitted_gallina, f"missing replay mutation input: {original}")
        altered = positive.emitted_gallina.replace(original, changed, 1)
        try:
            rocq_cache.verify_gallina_units(
                [("mutation_cell_laws.v", base), ("mut_invalid.v", altered.encode())],
                audit_imports=("mut_invalid",),
                theorem_refs=("MutationProtocol_Publication.protocol_sound",),
                module_name="MutationProtocol_Publication",
                prefix="holdfast-mutlaws-refusal-",
            )
        except RuntimeError as error:
            ensure("compilation of mut_invalid.v failed" in str(error) and "Unable to unify" in str(error),
                   f"unexpected replay failure for {changed}: {error}")
        else:
            raise AssertionError(f"kernel accepted altered publication: {original!r} to {changed!r}")


def _qualification_suite_and_controls() -> None:
    checker = MutationCellChecker()
    report = checker.run_qualification_suite()
    ensure(
        report.all_passed,
        "qualification suite mismatch: "
        + ", ".join(
            f"{e.case_id}(expected={e.expected_accepted}/{e.expected_error_code}, got={e.verdict.accepted}/{[d.code for d in e.verdict.diagnostics]})"
            for e in report.entries
            if not e.matched_expectation
        ),
    )
    ensure(len(report.entries) >= 24, "expected full positive and negative neighbor coverage")


def _adversarial_negative_controls() -> None:
    checker = MutationCellChecker()
    clauses = [{"cid": 0, "name": "ValPos", "kind": "val_min", "bound": 1}, {"cid": 1, "name": "Aux7", "kind": "aux_eq", "bound": 7}]

    # 1. Double replace return
    v_double_rep = checker.verify(
        MutationScenario(
            name="NegDoubleReplace",
            steps=(
                MutationStep("init_local_cell", {"cell": "c1", "val": 5, "aux": 7, "clauses": clauses}),
                MutationStep("cell_replace", {"cell": "c1", "val": 9, "aux": 7, "move_token": "m1"}),
                MutationStep("cell_return_displaced", {"move_token": "m1", "copies": 1}),
                MutationStep("cell_return_displaced", {"move_token": "m1", "copies": 1}),
            ),
        )
    )
    ensure(
        not v_double_rep.accepted and any(d.code == "cell-double-move-split" for d in v_double_rep.diagnostics),
        "double displaced return must fail linear split",
    )

    # 2. Reader capacity exhaustion (no wraparound)
    v_cap = checker.verify(
        MutationScenario(
            name="NegCapExhausted",
            steps=(
                MutationStep("init_borrow_cell", {"cell": "b1", "max_readers": 1, "val": 5, "aux": 7, "clauses": clauses}),
                MutationStep("try_read", {"cell": "b1", "guard": "r1"}),
                MutationStep("try_read", {"cell": "b1", "guard": "r2", "expect": "ok"}),
            ),
        )
    )
    ensure(
        not v_cap.accepted and any(d.code == "borrow-reader-capacity-exhausted" for d in v_cap.diagnostics),
        "exceeding max_readers must fail without wraparound",
    )

    # 3. Forged and double guard release
    v_forged = checker.verify(
        MutationScenario(
            name="NegForgedGuard",
            steps=(
                MutationStep("init_borrow_cell", {"cell": "b1", "max_readers": 2, "val": 5, "aux": 7, "clauses": clauses}),
                MutationStep("try_read", {"cell": "b1", "guard": "r1"}),
                MutationStep("release_read", {"cell": "b1", "guard": "forged_guard"}),
            ),
        )
    )
    ensure(
        not v_forged.accepted
        and any(d.code == "borrow-forged-or-duplicate-guard-release" for d in v_forged.diagnostics),
        "forged guard release must fail",
    )
    v_dup_rel = checker.verify(
        MutationScenario(
            name="NegDoubleGuardRelease",
            steps=(
                MutationStep("init_borrow_cell", {"cell": "b1", "max_readers": 2, "val": 5, "aux": 7, "clauses": clauses}),
                MutationStep("try_read", {"cell": "b1", "guard": "r1"}),
                MutationStep("release_read", {"cell": "b1", "guard": "r1"}),
                MutationStep("release_read", {"cell": "b1", "guard": "r1"}),
            ),
        )
    )
    ensure(
        not v_dup_rel.accepted
        and any(d.code == "borrow-forged-or-duplicate-guard-release" for d in v_dup_rel.diagnostics),
        "duplicate guard release must fail",
    )

    # 4. Cancel/await with open write guard
    v_await_guard = checker.verify(
        MutationScenario(
            name="NegAwaitOpenWriteGuard",
            steps=(
                MutationStep("init_borrow_cell", {"cell": "b1", "max_readers": 2, "val": 5, "aux": 7, "clauses": clauses}),
                MutationStep("try_write", {"cell": "b1", "guard": "w1"}),
                MutationStep("check_exit", {"kind": "cancel"}),
            ),
        )
    )
    ensure(
        not v_await_guard.accepted and any(d.code == "exit-open-borrow-guard" for d in v_await_guard.diagnostics),
        "cancel with open write guard must fail",
    )

    # 5. Reopen local cell & unlifted conjunct violation
    v_reopen = checker.verify(
        MutationScenario(
            name="NegReopenCell",
            steps=(
                MutationStep("init_local_cell", {"cell": "c1", "val": 5, "aux": 7, "clauses": clauses}),
                MutationStep("cell_open", {"cell": "c1", "scope": 1, "lifted": [0]}),
                MutationStep("cell_open", {"cell": "c1", "scope": 2, "lifted": [1]}),
            ),
        )
    )
    ensure(not v_reopen.accepted and any(d.code == "cell-reopen-refused" for d in v_reopen.diagnostics), "reopen refused")

    v_unlifted = checker.verify(
        MutationScenario(
            name="NegUnliftedWrite",
            steps=(
                MutationStep("init_local_cell", {"cell": "c1", "val": 5, "aux": 7, "clauses": clauses}),
                MutationStep("cell_open", {"cell": "c1", "scope": 1, "lifted": [0]}),
                MutationStep("cell_write_open", {"cell": "c1", "val": 10, "aux": 99}),
            ),
        )
    )
    ensure(
        not v_unlifted.accepted and any(d.code == "cell-unlifted-invariant-violated" for d in v_unlifted.diagnostics),
        "unlifted conjunct violation must fail at write",
    )

    # 6. U64_MAX overflow on CountCell allowance issue
    v_overflow = checker.verify(
        MutationScenario(
            name="NegCountOverflow",
            steps=(
                MutationStep("init_count_cell", {"cell": "cc1", "generation": 1}),
                MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": (1 << 64) - 2}),
                MutationStep("issue_allowance", {"cell": "cc1", "req": 2, "amount": 5}),
            ),
        )
    )
    ensure(
        not v_overflow.accepted and any(d.code == "count-u64-overflow" for d in v_overflow.diagnostics),
        "U64_MAX overflow must fail at allowance issue",
    )


def _snapshot_history() -> None:
    checker = MutationCellChecker()
    first = MutationStep("init_packet", {"packet": "a", "cell_id": 5, "payload": [7]})
    second = MutationStep("init_packet", {"packet": "b", "cell_id": 8, "payload": [7]})
    snap = MutationStep("take_snapshot", {"packet": "a", "snapshot": "old"})
    current = MutationStep("read_current", {"packet": "a", "snapshot": "old", "index": 0})
    history = MutationStep("read_snapshot", {"snapshot": "old", "index": 0})
    prefix = (first, second, snap)
    # Membership in the input word is independent of the event counter.
    # Every word restores the observed byte or preserves it throughout.
    for length in range(6):
        for word in product(("a", "b"), repeat=length):
            edits = tuple(MutationStep("replace_packet", {"packet": name, "payload": [7]}) for name in word)
            scenario = MutationScenario("Interference", (*prefix, *edits, history, current), compile_gallina=False)
            verdict = checker.verify(scenario)
            ensure(
                verdict.accepted == ("a" not in word)
                and (verdict.accepted or (verdict.diagnostics[0].code == "snapshot-current-stale"
                                          and verdict.diagnostics[0].step_index == len(prefix) + length + 1)),
                f"incorrect historical or current verdict for {word!r}: {verdict!r}",
            )
    replace = MutationStep("replace_packet", {"packet": "a", "payload": [9]})
    restore = MutationStep("replace_packet", {"packet": "a", "payload": [7]})
    publish = MutationStep("publish_spsc", {"packet": "a"})
    reader = MutationStep("spsc_acquire_reader", {"packet": "a", "reader": "first"})
    authorized = MutationStep("read_current", {**current.args, "reader": "first"})
    released = MutationStep("spsc_release_reader", reader.args)
    observed = checker.verify(MutationScenario("Published", (*prefix, publish, reader, authorized, released, history)))
    ensure(observed.accepted, f"valid published read or immutable history refused: {observed.diagnostics}")
    for code, tail in (
        ("snapshot-reader-required", (publish, current)),
        ("snapshot-reader-required", (publish, reader, released, authorized)),
        ("publish-duplicate-reader", (publish, reader, reader)),
        ("snapshot-invalid-payload", (MutationStep("replace_packet", {"packet": "a", "payload": [True]}),)),
        ("snapshot-invalid-index", (MutationStep("read_snapshot", {"snapshot": "old", "index": False}),)),
        ("snapshot-invalid-destination", (MutationStep("copy_nonatomic_payload", {"packet": "a", "destination": [256]}),)),
        ("snapshot-copy-capacity", (MutationStep("copy_nonatomic_payload", {"packet": "a", "destination": []}),)),
        ("snapshot-current-stale", (restore, MutationStep("copy_nonatomic_payload", {"packet": "a", "snapshot": "old", "destination": [1]}))),
        ("snapshot-current-stale", (replace, current)),
        ("snapshot-current-stale", (replace, restore, current)),
        ("snapshot-wrong-packet", (MutationStep("read_current", {**current.args, "packet": "b"}),)),
        ("snapshot-wrong-packet", (MutationStep("read_current", {**current.args, "snapshot": "missing"}),)),
        ("snapshot-wrong-packet", (MutationStep("record_snapshot_comparison", {**current.args, "packet": "b"}),)),
        ("snapshot-duplicate", (replace, snap)),
        ("snapshot-duplicate-packet", (replace, first)),
        ("snapshot-duplicate-packet", (MutationStep("init_packet", {"packet": "third", "cell_id": 5}),)),
        ("snapshot-replace-published", (publish, replace)),
        ("snapshot-replace-published", (publish, reader, replace)),
        ("snapshot-current-under-writer", (publish, MutationStep("spsc_reclaim_write", {"packet": "a"}),
                                           MutationStep("take_snapshot", {"packet": "a", "snapshot": "new"}))),
    ):
        verdict = checker.verify(MutationScenario("Stale", (*prefix, *tail)))
        ensure(not verdict.accepted and verdict.diagnostics[0].code == code and not verdict.emitted_gallina,
               f"expected {code} for {tail!r}: {verdict!r}")


def _publication_history() -> None:
    checker = MutationCellChecker()
    scenario = _publication_scenario()
    verdict = checker.verify(scenario)
    ensure(verdict.accepted, f"publication replay failed: {verdict.diagnostics!r}")
    ensure(verdict.summary["packet_copies"] == [[1, 2, 3, 8], [9, 6, 7, 8]],
           "copy must exclude old and unused backing bytes and preserve the destination suffix")
    ensure(verdict.summary["packet_slots"] == {
        "pkt0": {"backing": [9, 2, 3, 4], "length": 1, "event": 2, "published": False,
                 "writer_live": True, "active": [], "retired": [0, 3, 4, 6]},
    }, "quiescent reuse changed the allocation, leaked a holder or lost a retirement")

    init, publish, first, dma, second = scenario.steps[:5]
    release = MutationStep("spsc_release_reader", first.args)
    release_second = MutationStep("spsc_release_reader", second.args)
    finish_dma = MutationStep("spsc_release_dma", dma.args)
    reclaim = MutationStep("spsc_reclaim_write")
    prefix = (init, publish, first, dma, second)
    for order in permutations((release, release_second, finish_dma, reclaim)):
        index = order.index(reclaim)
        verdict = checker.verify(MutationScenario("Quiescence", (*prefix, *order)))
        ensure(verdict.accepted == (index == 3) and (verdict.accepted or (
            verdict.diagnostics[0].code == "publish-early-reclaim-active-holders"
            and verdict.diagnostics[0].step_index == len(prefix) + index)),
            f"incorrect quiescence decision for {order}: {verdict!r}")

    fill = MutationStep("replace_packet", {"payload": [5, 6, 7, 8]})
    empty = MutationStep("replace_packet", {"payload": []})
    private = MutationStep("init_packet", {"payload": [], "backing": [1, 2, 3, 4]})
    copy = MutationStep("copy_nonatomic_payload", {"destination": [1, 2, 3, 4]})
    verdict = checker.verify(MutationScenario("FullAndEmpty", (private, fill, copy, empty, copy)))
    ensure(verdict.accepted and verdict.summary["packet_copies"] == [[5, 6, 7, 8], [1, 2, 3, 4]],
           f"empty or exact-fit replay failed: {verdict}")
    for code, steps in (
        ("snapshot-invalid-backing", (MutationStep("init_packet", {"payload": [1], "backing": []}),)),
        ("snapshot-invalid-backing", (MutationStep("init_packet", {"payload": [1], "backing": [2]}),)),
        ("snapshot-invalid-backing", (MutationStep("init_packet", {"payload": [1], "backing": [1, 256]}),)),
        ("snapshot-backing-capacity", (init, MutationStep("replace_packet", {"payload": [1, 2, 3, 4, 5]}))),
        ("publish-invalid-mode", (MutationStep("init_packet", {"published": "off"}),)),
        ("publish-not-published", (init, reclaim)),
        ("publish-not-published", (init, publish, reclaim, reclaim)),
        ("publish-not-published", (init, dma)),
        ("publish-already-published", (init, publish, publish)),
        ("publish-duplicate-dma", (init, publish, dma, dma)),
        ("publish-unknown-dma", (init, publish, first, finish_dma)),
        ("publish-unknown-reader", (init, publish, dma, release)),
        ("publish-unknown-reader", (init, publish, first, release, release)),
        ("publish-duplicate-reader", (init, publish, first, release, reclaim, fill, publish, first)),
        ("publish-duplicate-dma", (init, publish, dma, finish_dma, reclaim, fill, publish, dma)),
        ("publish-invalid-holder", (init, publish, MutationStep("spsc_acquire_reader", {"reader": None}))),
        ("publish-invalid-holder", (init, publish, dma, MutationStep("read_current", dma.args))),
        ("snapshot-reader-required", (init, publish, dma, MutationStep("read_current", first.args))),
        ("snapshot-reader-required", (init, publish, first, dma, release, MutationStep("read_current", first.args))),
        ("snapshot-replace-published", (init, publish, first, release, fill)),
    ):
        verdict = checker.verify(MutationScenario("InvalidPublication", steps))
        ensure(not verdict.accepted and not verdict.emitted_gallina and verdict.diagnostics[0].code == code
               and verdict.diagnostics[0].step_index == len(steps) - 1, f"expected {code} for {steps!r}: {verdict!r}")


def _sealed_guard_controls() -> None:
    checker = MutationCellChecker()
    init = MutationStep("init_borrow_cell", {"max_readers": 2, "val": 5})
    first = MutationStep("try_read", {"guard": "r"})
    second = MutationStep("try_read", {"guard": "s"})
    conflict = MutationStep("try_write", {"expect": "conflict", "verdict": "v"})
    consume = MutationStep("consume_verdict", {"verdict": "v"})
    release = MutationStep("release_read", {"guard": "r"})
    frame = MutationStep("check_guarded_capture", {"guard": "r", "resource": ResourceNode("closure")})
    controls = (
        ("borrow-capture-guard", (release, frame)),
        ("borrow-capture-guard", (frame, frame)),
        ("borrow-capture-guard", (second, frame)),
        ("borrow-capture-guard", (second, MutationStep("check_guarded_capture", {**frame.args, "guard": "s"}))),
        ("share-invalid-resource", (MutationStep("check_guarded_capture", {"guard": "r", "resource": ResourceNode("scalar")}),)),
        ("borrow-duplicate-guard", (first, release, MutationStep("check_exit"))),
        ("borrow-duplicate-cell", (init,)),
        ("borrow-duplicate-cell", (MutationStep("init_borrow_cell", {"cell": "other", "cell_id": 1}),)),
        ("borrow-duplicate-verdict", (conflict, conflict, consume, release)),
        ("borrow-invalid-verdict", (conflict, consume, consume, release)),
        ("borrow-wrong-verdict", (MutationStep("try_write", {"expect": "capacity"}),)),
        ("borrow-wrong-verdict", (second, MutationStep("try_read", {"expect": "conflict"}))),
        ("borrow-invalid-observation", (release, MutationStep("observe_read", {"guard": "r", "val": 5}))),
        ("borrow-observation-mismatch", (MutationStep("observe_read", {"guard": "r", "val": 6}),)),
        ("exit-unconsumed-verdict", (conflict, release)),
        ("exit-open-borrow-guard", ()),
    )
    for expected, tail in controls:
        verdict = checker.verify(MutationScenario("GuardIdentity", (init, first, *tail)))
        ensure(
            not verdict.accepted and verdict.diagnostics[0].code == expected and not verdict.emitted_gallina,
            f"{tail} expected {expected}, got {verdict!r}",
        )


def _typed_field_controls() -> None:
    checker = MutationCellChecker()
    init = MutationStep("init_borrow_cell", {"fields": [1, True, 0]})
    writer = MutationStep("try_write", {"guard": "w"})
    reader = MutationStep("try_read", {"guard": "r"})
    release = MutationStep("release_write", {"guard": "w"})
    write = MutationStep("write_field", {"guard": "w", "index": 1, "value": False})
    observe = MutationStep("observe_field", {"guard": "r", "index": 1, "value": False})
    success = checker.verify(MutationScenario("TypedFields", (
        init, writer, write, release, reader, observe, MutationStep("release_read", {"guard": "r"}),
    )))
    ensure(success.accepted and all(f"MutationCellLaws.borrow_{op} " in success.emitted_gallina
                                   for op in ("write_field", "observe_field", "close_writer")),
           "missing replay of guarded fields and release")
    for expected, tail in (
        ("borrow-invalid-field-guard", (writer, release, write)),
        ("borrow-invalid-field-guard", (reader, MutationStep("write_field", {**write.args, "guard": "r"}))),
        ("borrow-invalid-field-guard", (writer, MutationStep("observe_field", {**observe.args, "guard": "w"}))),
        ("borrow-invalid-field-write", (writer, MutationStep("release_write", {"guard": "w", "val": 1}))),
        ("borrow-invalid-field", (reader, MutationStep("observe_field", {**observe.args, "value": 1}))),
        ("borrow-invalid-field", (writer, MutationStep("write_field", {**write.args, "value": 0}))),
        ("borrow-invalid-field", (writer, MutationStep("write_field", {**write.args, "index": -1, "value": 5}))),
        ("borrow-invalid-field", (writer, MutationStep("write_field", {**write.args, "index": 3, "value": 5}))),
        ("borrow-invalid-field", (writer, MutationStep("write_field", {**write.args, "index": True}))),
        ("borrow-invalid-field", (writer, MutationStep("write_field", {**write.args, "index": 0, "value": 256}))),
    ):
        failed = checker.verify(MutationScenario("TypedFields", (init, *tail)))
        ensure(not failed.accepted and failed.diagnostics[0].code == expected and not failed.emitted_gallina,
               f"{tail} expected {expected}, got {failed!r}")
    for malformed in ([], [256], [0] * 33, [0, "false"]):
        failed = checker.verify(MutationScenario("BadFields", (MutationStep("init_borrow_cell", {"fields": malformed}),)))
        ensure(not failed.accepted and failed.diagnostics[0].code == "borrow-invalid-fields", f"accepted {malformed!r}")


def _resource_shapes() -> None:
    checker = MutationCellChecker()
    scalar = {"kind": "scalar", "value": 3}
    guard = {"kind": "guard", "cell_id": 1, "guard_id": 2}

    def check(op: str, resource: object, code: str | None) -> None:
        verdict = checker.run_spec({"name": "Retained", "steps": [{"op": op, "resource": resource}]})
        if code is None:
            ensure(verdict.accepted and bool(verdict.emitted_gallina), f"{op} rejected {resource!r}")
        else:
            ensure(not verdict.accepted and verdict.diagnostics[0].code == code and not verdict.emitted_gallina,
                   f"{op} {resource!r}: expected {code}, got {verdict!r}")

    for kind in ("local_cell", "borrow_cell", "capability", "guard", "open_debt", "exclusive_loan"):
        retained: dict[str, object] = {"kind": kind}
        if kind in ("local_cell", "borrow_cell"):
            retained["children"] = [scalar]
        closure = {"kind": "closure", "children": [scalar, retained]}
        frame = {"kind": "frame", "children": [scalar, closure]}
        continuation = {"kind": "continuation", "children": [frame]}
        check("check_transfer", continuation, "share-transfer-rejected")
        check("check_share", continuation, "share-rejects-capability-or-frame")
        check("check_suspend", continuation,
              "share-suspend-rejected" if kind in ("guard", "open_debt", "exclusive_loan") else None)
        check("check_dispose", continuation, "share-dispose-forbids-open-obligation" if kind in ("guard", "open_debt") else None)
    for malformed in (
        None, {}, {"kind": "unrecognized"}, {"kind": "scalar", "value": -1},
        {"kind": "frame", "children": guard}, {"kind": "scalar", "children": [guard]},
        {"kind": "continuation", "children": [scalar, guard]}, {"kind": "local_cell"},
        {"kind": "borrow_cell", "children": [scalar, scalar]},
        {"kind": "guard", "is_write": "false"}, {"kind": "continuation", "captures": [guard]},
        ResourceNode(kind="scalar", children=(ResourceNode(kind="guard"),)),
    ):
        wrapped = {"kind": "closure", "children": [scalar, malformed]}
        for op in ("check_share", "check_dup", "check_suspend", "check_dispose", "check_transfer", "check_capture"):
            check(op, wrapped, "share-invalid-resource")
    deeply_nested = ResourceNode(kind="scalar", value=5)
    for _ in range(64):
        deeply_nested = ResourceNode(kind="continuation", children=(deeply_nested,))
    check("check_transfer", deeply_nested, None)
    check("check_transfer", ResourceNode(kind="closure", children=(deeply_nested,)), "share-invalid-resource")


def _spec_json_roundtrip() -> None:
    checker = MutationCellChecker()
    with tempfile.TemporaryDirectory(prefix="holdfast-mutspec-") as tmp:
        d = Path(tmp)
        pos_spec = d / "pos.json"
        pos_spec.write_text(
            json.dumps({
                "name": "JsonPositiveBorrow",
                "steps": [
                    {"op": "init_borrow_cell", "cell": "b1", "max_readers": 2, "val": 10, "aux": 7},
                    {"op": "try_read", "cell": "b1", "guard": "r1"},
                    {"op": "try_read", "cell": "b1", "guard": "r2"},
                    {"op": "try_write", "cell": "b1", "expect": "conflict", "verdict": "v_c"},
                    {"op": "consume_verdict", "verdict": "v_c"},
                    {"op": "release_read", "cell": "b1", "guard": "r1"},
                    {"op": "release_read", "cell": "b1", "guard": "r2"},
                    {"op": "check_exit", "kind": "return"},
                ],
            }),
            encoding="utf-8",
        )
        verdict = checker.run_spec(pos_spec)
        ensure(verdict.accepted and "MutationProtocol_JsonPositiveBorrow" in verdict.emitted_gallina, "positive JSON spec failed")
        ensure(mutation_cli_main(["--spec", str(pos_spec)]) == 0, "CLI --spec positive must exit 0")

        neg_spec = d / "neg.json"
        neg_spec.write_text(
            json.dumps({
                "name": "JsonNegativeShare",
                "steps": [
                    {
                        "op": "check_share",
                        "resource": {
                            "kind": "closure",
                            "children": [{"kind": "capability", "value": 3, "mutable": True}],
                        },
                    }
                ],
            }),
            encoding="utf-8",
        )
        neg_verdict = checker.run_spec(neg_spec)
        ensure(not neg_verdict.accepted and neg_verdict.diagnostics[0].code == "share-rejects-capability-or-frame", "negative JSON spec must reject")
        ensure(mutation_cli_main(["--spec", str(neg_spec)]) == 1, "CLI --spec negative must exit 1")


def _c11_oracle_and_fault_controls() -> None:
    report = verify_mutation_c11_oracle()
    ensure(report.get("freestanding_c11_checked") is True, "freestanding C11 check must pass")
    opts = report.get("optimizations")
    if not isinstance(opts, dict) or set(opts) != {"-O0", "-O2"}:
        raise AssertionError(f"expected -O0/-O2 results, got {opts!r}")
    for opt, res in opts.items():
        ensure(isinstance(res, dict) and res.get("returncode") == 0, f"C11 oracle failed at {opt}: {res!r}")
    ensure(
        opts["-O0"]["stdout"] == opts["-O2"]["stdout"],
        "C11 oracle stdout must match between -O0 and -O2",
    )
    faults = report.get("fault_controls")
    expected_macros = {
        "HF_MUT_FAULT_UNLIFTED_WRITE",
        "HF_MUT_FAULT_WRONG_DEBT_CLOSE",
        "HF_MUT_FAULT_READER_WRAP",
        "HF_MUT_FAULT_FORGED_GUARD",
        "HF_MUT_FAULT_RETIRE_PENDING",
        "HF_MUT_FAULT_AWAIT_WITH_TOKEN",
        "HF_MUT_FAULT_RECLAIM_DMA",
        "HF_MUT_FAULT_READ_DMA",
        "HF_MUT_FAULT_REVIVE_TICKET",
        "HF_MUT_FAULT_STALE_SNAPSHOT",
        "HF_MUT_FAULT_COPY_TAIL",
    }
    if not isinstance(faults, list) or len(faults) != len(expected_macros):
        raise AssertionError(f"expected {len(expected_macros)} fault controls, got {faults!r}")
    seen_macros: set[str] = set()
    seen_codes: set[int] = set()
    for fault in faults:
        ensure(isinstance(fault, dict) and fault.get("caught") is True, f"fault not caught: {fault!r}")
        macro = fault.get("macro")
        code = fault.get("exit_code")
        ensure(isinstance(macro, str) and isinstance(code, int) and code != 0, f"bad fault entry: {fault!r}")
        seen_macros.add(macro)
        seen_codes.add(code)
    ensure(seen_macros == expected_macros, f"fault macro mismatch: {seen_macros!r}")
    ensure(len(seen_codes) == len(expected_macros), f"expected distinct fault exit codes, got {seen_codes!r}")
    compcert = report.get("compcert_sail")
    if not isinstance(compcert, dict):
        raise TypeError(f"missing compcert_sail report: {report!r}")
    if compcert.get("available") is True:
        ensure(compcert.get("exit_code") == 0, f"CompCert 3.17 compile failed: {compcert!r}")


def cases() -> list[Case]:
    return [
        Case("Rocq MutationCellLaws proofs under minimal CIC and rocqchk", _rocq_mutation_cell_proofs, lane="toolchain"),
        Case("compiled cell/borrow/snapshot/counter protocols replay in Rocq and rocqchk", _compiled_protocols_rocq_replay, lane="toolchain"),
        Case("kernel refuses missing quiescence, DMA reads, stale events and changed backing", _publication_replay_refusals, lane="toolchain"),
        Case("freestanding C11 mutation oracle, 11 fault controls, and optional CompCert", _c11_oracle_and_fault_controls, lane="toolchain"),
        Case("qualification suite positive and negative neighbors", _qualification_suite_and_controls),
        Case("adversarial negative controls across all five mutation law packages", _adversarial_negative_controls),
        Case("snapshot stability and exact freshness under interleaved replacements", _snapshot_history),
        Case("fixed packet backing, reader and device exclusion, quiescent reclaim and stale tickets", _publication_history),
        Case("sealed guard identities, exact verdicts and checked reader observations", _sealed_guard_controls),
        Case("typed record field bounds, guard identity and close checks", _typed_field_controls),
        Case("resource eligibility traverses complete task frames and continuations", _resource_shapes),
        Case("--spec JSON load/run/CLI roundtrip", _spec_json_roundtrip),
    ]
