# SPDX-License-Identifier: Apache-2.0
"""Regression controls for the [atomic counter](../rocq/counter_word.v#exact_add)."""

from __future__ import annotations

import shutil
from typing import cast

from tests.harness import Case, ensure
from toolchain import counter_probe
from toolchain.mutation_laws import MutationCellChecker, MutationScenario, MutationStep


def _exact_lowering() -> None:
    checker = MutationCellChecker()
    for args, expected in (
        ({"instruction": "AMOADD.d"}, True),
        ({"instruction": "AMOADD.d", "aq": False, "rl": False}, True),
        ({}, False),
        ({"instruction": "AMOADD.w"}, False),
        ({"instruction": "AMOADD.d", "aq": True}, False),
        ({"instruction": "AMOADD.d", "rl": True}, False),
        ({"instruction": "AMOADD.d", "aq": "false"}, False),
    ):
        scenario = MutationScenario("Lowering", (MutationStep("lower_atomic", args),))
        result = checker.verify(scenario)
        ensure(result.accepted == expected, f"wrong doubleword lowering verdict for {args}")
        if not expected:
            ensure(result.diagnostics[0].code == "atomic-unsupported-lowering", "wrong counter refusal")


def _reservation_history() -> None:
    checker = MutationCellChecker()
    initial = MutationStep("init_count_cell")
    retire = MutationStep("retire_generation")
    issue = MutationStep("issue_allowance", {"req": 1, "amount": 5})
    cancel = MutationStep("cancel_precommit", {"req": 1, "expect_cancelled": True})
    occupied = tuple(
        step for request in range(2, 10)
        for step in (MutationStep("issue_allowance", {"req": request}), MutationStep("cancel_precommit", {"req": request}))
    )
    for steps, failure in (
        ((initial, issue, cancel, issue), "count-duplicate-request"),
        ((initial, issue, cancel, cancel), "count-request-not-live"),
        ((initial, issue, cancel, initial), "count-duplicate-cell"),
        ((initial, issue, cancel, retire, issue), None),
        ((initial, *occupied, issue), "count-request-capacity"),
        ((initial, *occupied, retire, issue), None),
        ((MutationStep("init_count_cell", {"generation": 0xFFFFFFFF}), retire), "count-generation-exhausted"),
        ((MutationStep("init_count_cell", {"committed": 2**64}),), "count-invalid-representation"),
        ((initial, MutationStep("issue_allowance", {"req": -1})), "count-invalid-request"),
    ):
        result = checker.verify(MutationScenario("Retirement", steps))
        if failure is None:
            ensure(result.accepted, f"fresh generation could not reuse a slot: {result.diagnostics}")
        else:
            ensure(not result.accepted and result.diagnostics[0].code == failure, f"missing refusal {failure}")


def _counter_replay() -> None:
    report = counter_probe.qualify(replay_rocq=True)
    ensure(report["rocq_verified"] is True, "missing counter audit")
    refs = cast("list[str]", report["theorems"])
    ensure({"CounterWord.commit_refines", "CounterWord.access_required"} <= set(refs), "missing memory laws")
    ensure({"CounterHistory.from_zero", "CounterHistory.joined_reset", "CounterHistory.refused_histories"} <= set(refs),
           "missing receipt and reset audit")
    ensure({"PublicationOrder.through_reader", "PublicationOrder.reuse_exact", "PublicationOrder.ordering_matters"} <= set(refs),
           "missing ordered publication and completion audit")
    ensure({
        "CounterPublication.service", "CounterPublication.while_pending",
        "CounterPublication.combined_client", "CounterPublication.refused_compositions",
    } <= set(refs), "missing packet charge, delayed collection or refusal audit")
    ensure({
        "CounterFootprint.alias_exclusion", "CounterFootprint.peer_execution", "CounterFootprint.isolated_store",
        "CounterFootprint.alias_controls", "CounterReceipt.exact_record", "CounterReceipt.record_frame",
        "CounterReceipt.record_bytes", "CounterReceipt.record_controls",
    } <= set(refs), "missing physical grant and receipt layout checks")
    ensure({
        "CounterPending.only_owner", "CounterPending.reserved", "CounterPending.pending_history", "CounterPending.protected",
        "CounterCollection.take_exactly", "CounterCollection.taken", "CounterCollection.reset_after_take",
        "CounterCollection.packet_to_collection", "CounterCollection.joined_service", "CounterCollection.collection_controls",
    } <= set(refs), "missing pending record, interleaving or collection audit")
    ensure({
        "CounterInstructions.decoded", "CounterInstructions.addresses_fit", "CounterInstructions.bound_to_charge",
    } <= set(refs), "missing instruction replay from accepted charge to saved receipt")
    ensure({
        "CounterCheckpoint.every_boundary", "CounterCheckpoint.cancellation_race", "CounterCheckpoint.live_last",
        "CounterCheckpoint.all_arrivals", "CounterCheckpoint.marker_controls",
    } <= set(refs), "missing cancellation replay at receipt instruction boundaries")
    ensure({
        "CounterInterference.peer_agreement", "CounterInterference.simulate", "CounterInterference.dispatched",
        "CounterInterference.prefix", "CounterInterference.visible", "CounterInterference.concurrent_return",
        "CounterInterference.all_cuts", "CounterInterference.all_refusals", "CounterInterference.held_device",
    } <= set(refs), "missing physical interleaving or collection audit")
    ensure({
        "CounterObservation.start_pair", "CounterObservation.paired_steps", "CounterObservation.paired_run",
        "CounterObservation.paired_collection", "CounterObservation.public_trace", "CounterObservation.adaptive",
        "CounterObservation.private_reads", "CounterObservation.public_controls", "CounterObservation.different_public_input",
    } <= set(refs), "missing paired packet, schedule or public observation audit")
    ensure({
        "CounterInventory.exact_coverage", "CounterInventory.physical_access", "CounterInventory.mapped_write",
        "CounterInventory.mapped_atomic", "CounterInventory.scatter", "CounterInventory.translated_refusals",
        "CounterInventory.projected", "CounterInventory.scattered_bytes",
    } <= set(refs), "missing translated grant or scattered write audit")
    ensure({
        "CounterDma.submitted", "CounterDma.paired", "CounterDma.withheld", "CounterDma.confirmed",
        "CounterDma.history", "CounterDma.from_instructions", "CounterDma.cancellation_and_reuse",
    } <= set(refs), "missing joint device and counter collection audit")
    if shutil.which("clang") is not None:
        probe = cast("dict[str, object]", report["rv64_object"])
        ensure({
            "counter_object.object_words", "counter_object.charge_body", "counter_object.charge_controls",
        } <= set(refs), "missing object binding")
        ensure(probe["word"] == int.from_bytes(bytes.fromhex("2f35b500"), "little"), "wrong commit opcode")
        ensure(probe["controls"] == {
            "acquire": 0x04B5352F, "release": 0x02B5352F, "swap": 0x08B5352F, "word_width": 0x00B5252F,
        }, "missing compiled counter controls")
        charge = cast("dict[str, object]", probe["charge"])
        words = cast("list[int]", charge["words"])
        ensure(words[0] == probe["word"] and words[-1] == 0x8067 and len(words) == 11, "wrong charge body")
        controls = cast("dict[str, list[int]]", charge["controls"])
        ensure(set(controls) == {
            "wrong_old", "wrong_generation", "lost_key", "early_live", "second_commit", "missing_event",
        } and all(changed != words for changed in controls.values()), "missing compiled receipt controls")
        ensure(controls["early_live"][-3:-1] == words[-3:-1][::-1], "live marker did not move before the cell")
        ensure(sum(word & 0x7F == 0x2F for word in controls["second_commit"]) == 2, "second AMO missing")


def cases() -> list[Case]:
    return [
        Case("counter only accepts the exact doubleword operation", _exact_lowering),
        Case("counter cancellation releases budget while retaining the request slot", _reservation_history),
        Case("counter representation, frame and RV64 object replay", _counter_replay, lane="toolchain"),
    ]
