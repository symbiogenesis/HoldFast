# SPDX-License-Identifier: Apache-2.0
"""Compare the [machine derivation](../rocq/packet_execution.v) with every simulator effect."""

import struct
from itertools import batched
from pathlib import Path

from toolchain import asm, dialect, packet_entry, packet_flow, solver_ledger

GENERATED = "ExecutedPacket.v"
STORED = "StoredPacket.v"
_LAWS = (
    "PacketSteps.sound", "PacketSteps.compose", "PacketExecution.evaluated",
    "PacketExecution.object_byte", "PacketExecution.evidence", "PacketExecution.to_memory",
    "PacketExecution.no_metadata",
    "PacketObservation.instruction", "PacketObservation.recover", "PacketObservation.boundary",
    "PacketObservation.first_difference", "PacketObservation.frequency", "PacketObservation.site",
    "PacketObservation.certify", "PacketCapabilityBits.roundtrip", "PacketCapabilityBits.unique",
    "PacketCapabilityBits.exact_encoding", "PacketCapabilityBits.reload", "PacketCapabilityBits.boundary_cases",
    "PacketStorage.decodes", "PacketStorage.save", "PacketStorage.other_granule", "PacketStorage.instruction",
    "PacketStorageReplay.instruction", "PacketStorageReplay.agreement", "PacketStorageReplay.prefix",
    "PacketStorageReplay.completed", "PacketStorageReplay.certify",
    "PacketStorageCall.lift", "PacketStorageCall.contents", "PacketStorageCall.marks",
    "PacketStorageCall.exact_word", "PacketStorageCall.words", "PacketStorageCall.startup",
    "PacketStorageCall.enter", "PacketStorageCall.before_metadata", "PacketStorageCall.refusal",
    "PacketStorageCall.register", "PacketStorageReader.prefix", "PacketStorageReader.wipe",
    "PacketStorageReader.confinement", "PacketStorageReader.start_reader", "PacketStorageReader.grant_word",
    "PacketStorageReader.seeking", "PacketStorageReader.agreement", "PacketStorageReader.payload",
    "PacketStorageReader.readback", "PacketStorageReader.issue", "PacketStorageOwner.restored",
    "PacketStorageOwner.selected", "PacketStorageOwner.commit", "PacketStorageOwner.deny",
    "PacketStorageOwner.release", "PacketStorageOwner.ownership", "PacketStorageOwner.handoff",
    "PacketStorageOwner.through", "PacketStorageCleanup.interruptions",
    "PacketStorageCleanup.incomplete", "PacketStorageCleanup.completed", "PacketStorageCleanup.continuation",
    "PacketStorageDispatch.initial", "PacketStorageDispatch.advance", "PacketStorageDispatch.agreement",
    "PacketStorageDispatch.histories", "PacketStorageDispatch.privacy",
    "PacketStorageSharing.confined", "PacketStorageSharing.realized", "PacketStorageSharing.retired",
    "PacketStorageSharing.completion", "PacketStorageSharing.rights", "PacketStorageSharing.recover",
    "PacketStorageSharing.ownership",
    "PacketStorageSharing.through", "PacketStorageSwitch.exact_words", "PacketStorageSwitch.instruction",
    "PacketStorageSwitch.reachable", "PacketStorageSwitch.restored", "PacketStorageSwitch.interrupted",
    "PacketStorageSwitch.resume", "PacketStorageSwitch.on_return",
    "PacketGuardExecution.instruction", "PacketGuardExecution.sequence", "PacketGuardExecution.reject",
    "PacketGuardExecution.program_legal", "PacketGuardExecution.bounded", "PacketGuardExecution.guard",
    "PacketGuardExecution.trace", "PacketGuardExecution.raw_inputs",
    "PacketGuardExecution.schedule", "PacketGuardExecution.finished", "PacketGuardExecution.budget",
    "PacketGuardExecution.recover_site", "PacketGuardExecution.disclosure",
    "PacketGuardExecution.equal_lengths", "PacketGuardExecution.first_fault",
    "PacketSentry.enter", "PacketSentry.safe", "PacketSentry.prefix", "PacketSentry.dispatch",
    "PacketSentry.stack", "PacketSentry.progress", "PacketSentry.first_exit", "PacketSentry.before_metadata",
    "PacketSentrySwitch.through_switches", "PacketSentrySwitch.stable", "PacketSentrySwitch.descriptor",
    "PacketSentrySwitch.restored_metadata", "PacketSentrySwitch.all_cuts",
    "PacketStartup.boot", "PacketStartup.stack_writes", "PacketStartup.first", "PacketStartup.cross",
    "PacketStartup.description", "PacketStartup.complete", "PacketStartup.initialized",
    "PacketStartup.switches", "PacketStartup.at_entry", "PacketStartup.at_raw",
    "PacketStartup.before_metadata", "PacketStartup.refusal",
    "PacketStartup.scalar", "PacketStartup.opened", "PacketRoundtrip.read", "PacketRoundtrip.backed",
    "PacketRoundtrip.reuse", "PacketRoundtrip.access", "PacketRoundtrip.result_fields",
    "PacketRoundtrip.extend", "PacketRoundtrip.body_local", "PacketRoundtrip.validator",
    "PacketRoundtrip.arguments", "PacketRoundtrip.through", "PacketRoundtrip.through_validator",
    "PacketABI.instruction", "PacketABI.replay", "PacketDispatch.owner_rights",
    "PacketHandoff.owner", "PacketHandoff.payload", "PacketHandoff.lookup", "PacketHandoff.reads",
    "PacketHandoff.release", "PacketHandoff.dispatch", "PacketHandoff.returned_view", "PacketHandoff.through_close",
    "PacketRestart.reuse", "PacketRestart.after_drain",
    "PacketResidue.instruction", "PacketResidue.replay", "PacketResidue.continuation",
    "PacketResidue.progress", "PacketResidue.abort_control", "PacketResidue.arbitrary_state",
    "PacketView.no_store", "PacketView.grants", "PacketView.consume",
    "PacketConsumer.derived", "PacketConsumer.instruction", "PacketConsumer.confinement", "PacketConsumer.handoff",
    "PacketPrivacy.instruction", "PacketPrivacy.replay", "PacketPrivacy.indistinguishable", "PacketPrivacy.handoff",
    "PacketScratch.loaded_bytes", "PacketScratch.stored_bytes", "PacketScratch.instruction",
    "PacketScratch.all_transfers", "PacketScratch.unchanged", "PacketScratch.coverage", "PacketInterruption.interrupt",
    "PacketRevocation.erased", "PacketRevocation.revoke", "PacketRevocation.cannot_store",
    "PacketRevocation.terminate", "PacketOwner.write_byte", "PacketOwner.deny", "PacketOwner.select_byte",
    "PacketOwner.source", "PacketOwner.exact_write", "PacketOwner.restored", "PacketOwner.checked_reader",
    "PacketOwner.release", "ExecutedPacket.gate_instruction",
    "PacketReaders.endpoints", "PacketReaders.invariant", "PacketReaders.share", "PacketReaders.stale",
    "PacketReaders.close_any", "PacketReaders.last_close", "PacketReaders.finish",
    "PacketDispatch.initial", "PacketDispatch.refinement", "PacketDispatch.histories",
    "PacketDispatch.wrong_invocation", "PacketDispatch.retired_forever", "PacketDispatch.completion",
    "PacketDispatch.indistinguishable", "PacketDispatch.privacy", "PacketDispatch.handoff",
    "PacketSession.unavailable", "PacketSession.stale", "PacketSession.transition",
    "PacketSession.monotone", "PacketSession.no_revival", "PacketSession.route",
    "PacketSession.drain", "PacketSession.invocation", "PacketSession.issued_bound",
    "PacketSession.all_retired", "PacketSession.publish_bound", "PacketSession.chain_bound",
    "PacketSession.chain_stale", "PacketSession.retired_across_returns", "ExecutedPacket.successive_calls",
    "PacketRegisters.round_trip", "PacketRegisters.controls",
    "PacketScrub.scrub", "PacketScrub.stale",
    "PacketCallback.separate", "PacketCallback.derived", "PacketCallback.contained",
    "PacketCallback.census", "PacketCallback.initial", "PacketCallback.instruction", "PacketCallback.isolation",
    "PacketCallbackPrivacy.admission", "PacketCallbackPrivacy.instruction", "PacketCallbackPrivacy.replay",
    "PacketCallbackPrivacy.indistinguishable", "PacketCallbackPrivacy.save_private",
    "PacketCallback.sound", "PacketCallbackContext.retained", "PacketCallbackContext.refinement",
    "PacketCallbackOrder.external", "PacketCallbackOrder.commute", "PacketCallbackOrder.transport",
    "PacketCallbackOrder.serialize", "PacketCallbackOrder.sequences", "PacketCallbackOrder.linked",
    "PacketCallbackOrder.refusal",
    "PacketSchedule.charge", "PacketSchedule.insert", "PacketSchedule.remove", "PacketSchedule.count",
    "PacketSchedule.progress", "PacketSchedule.recover", "PacketSchedule.scheduled",
    "PacketSchedule.handoff", "PacketSchedule.refusal", "PacketSchedule.serial", "PacketSchedule.decision",
    "PacketSchedule.compose", "PacketSchedule.link",
    "PacketProgress.switched", "PacketProgress.replay", "PacketProgress.progress",
    "PacketProgress.across", "PacketProgress.validator", "PacketProgress.refusal",
    "PacketTransport.advance", "PacketTransport.finish", "PacketTransport.preserve",
    "PacketTransport.transfer", "PacketTransport.bounded", "PacketTransport.delayed",
    "PacketTransport.divergent", "PacketTransport.aborted",
    "PacketControl.instruction", "PacketControl.fetched", "PacketControl.sentry",
    "PacketControl.preservation", "PacketControl.prefixes", "PacketControl.arguments",
    "PacketControl.certify", "PacketResumedControl.recover", "PacketResumedControl.carry",
    "PacketPhysicalStack.certify", "PacketPhysicalStack.cursor", "PacketPhysicalStack.reload",
    "PacketPhysicalStack.recover", "PacketPhysicalStack.restore", "PacketPhysicalStack.prefixes",
    "PacketVerdict.save_window", "PacketVerdict.load_window", "PacketVerdict.scrub_window",
    "PacketVerdict.switch", "PacketVerdict.schedule", "PacketVerdict.retire", "PacketVerdict.publication",
    "PacketInterruption.suspend_prefix", "PacketInterruption.every_cut",
)


def reader() -> tuple[int, ...]:
    """Assemble the separate [read-only caller](../rocq/packet_view.v#caller).

    Branch to the end with no grant on a refusal or an empty payload.
    A disagreement in the success fields takes an unsupported path.
    """
    source = """
.text
_start:
    lw x5, 0(c11)
    addi x15, x5, 0
    beqz x5, done
    addi x6, x0, 1
    bne x5, x6, invalid
    lw x5, 4(c11)
    bnez x5, invalid
    ld x5, 16(c11)
    ld x6, 24(c11)
    bne x5, x6, invalid
    ld x7, 8(c11)
    ld x6, 32(c11)
    bne x6, x7, invalid
    lw x8, 40(c11)
    addi x9, x0, 1
    bne x8, x9, invalid
    lw x8, 44(c11)
    bne x8, x9, invalid
    lw x8, 48(c11)
    bnez x8, invalid
    beqz x7, done
    cincoffset c14, c10, x5
    csetbounds c14, c14, x7
    addi x6, x0, 2
    candperm c14, c14, x6
    j done
invalid:
    j invalid
done:
"""
    sections, _, _ = asm.Assembler(source).assemble(record_sites=False)
    return tuple(int(word) for word, in struct.iter_unpack("<I", sections[0].data))


def owner() -> tuple[int, ...]:
    """Reload the destination and select a byte after the [loan closes](../rocq/packet_owner.v#lifecycle)."""
    source = """
.text
_start:
    bnez x15, done
    ld x5, 0(c12)
    ld x6, 16(c12)
    cincoffset c14, c10, x5
    csetbounds c14, c14, x6
    cincoffset c14, c14, x9
done:
"""
    sections, _, _ = asm.Assembler(source).assemble(record_sites=False)
    return tuple(int(word) for word, in struct.iter_unpack("<I", sections[0].data))


def _effect(row: str) -> str:
    match row.split():
        case ["X" | "S" as kind, reg, tag, bits]:
            op = "Register" if kind == "X" else "Special"
            return f"{op} {int(reg)} {int(tag)} {int(bits, 16):#x}"
        case ["R" | "W" as kind, address, width, tag, bits]:
            op = "Load" if kind == "R" else "Store"
            return f"{op} {int(address, 16):#x} {int(width)} {int(tag)} {int(bits, 16):#x}"
        case _:
            raise ValueError("unsupported packet retirement effect")


def _sample(instruction: str, effects: list[str]) -> str:
    kind, pc, word = instruction.split()
    if kind != "I":
        raise ValueError("expected retired packet instruction")
    changes = "; ".join(map(_effect, effects))
    return f"retired {int(pc, 16):#x} {int(word, 16):#x} [{changes}]"


def _session() -> list[str]:
    """One [caller](../rocq/packet_session.v#advance) visits all nine independently initialized images."""
    actions = ["Invoke LinkedPacket.image_truncated 0"]
    expected = ["None"]
    load = dialect.encode("lbu", [7, 0, 14], 0)
    for serial, case in enumerate(packet_entry.SCENARIOS, 1):
        call = f"Invoke LinkedPacket.image_{case.name.replace('-', '_')} 0"
        root = f"(handle {serial} 0)"
        sibling = f"(handle {serial} 1)"
        actions.extend((call, f"Ask (handle {serial - 1} 0) Close"))
        if case.error:
            expected.extend(("Some Rejected", "None"))
            actions.append(f"Ask {root} Close")
            expected.append("None")
            continue
        expected.extend((f"Some (Borrowed {root})", "None"))
        actions.extend((f"Ask {root} (Share 0)", f"Ask {root} Close", call,
                        f"Ask {sibling} (Resume [{load}])", f"Ask {sibling} Close"))
        expected.extend((f"Some (Answer (Issued {sibling}))", "Some (Answer Closed)", "None"))
        if case.copied:
            first = bytes.fromhex(case.packet)[4]
            expected.append(f"Some (Answer (Executed (retired F.base {load} "
                            f"[Load (C.frame+68) 1 0 {first}; Register 7 0 {first}])))")
        else:
            expected.append("None")
        expected.append("Some (Answer Closed)")
    actions.append("Invoke LinkedPacket.image_full 0")
    expected.append("None")
    limit = len(packet_entry.SCENARIOS)
    return [
        "Import PacketDispatch PacketSession.",
        f"Definition calls_run := run_session reader (budget {limit} 2 2) PacketSession.initial",
        "  [" + ";\n   ".join(actions) + "].",
        "Theorem successive_calls : fst calls_run =",
        "  [" + ";\n   ".join(expected) + "] /\\",
        f"  serial (snd calls_run) = {limit}%nat /\\ idle (snd calls_run) = true.",
        "Proof. vm_compute. repeat split. Qed.",
    ]


def _sentry(key: str, image: str) -> list[str]:
    """Specialize [both exits](../rocq/packet_sentry.v#exit) to the linked text."""
    return [
        f"Lemma checked_sentry_{key} : PacketSentry.check {image} = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        f"Theorem sentry_{key} : PacketSentry.guarantee {image}.",
        f"Proof. exact (PacketSentry.progress _ checked_sentry_{key}). Qed.",
        f"Definition guard_{key} s args caller := PacketGuardExecution.guard {image} s args caller",
        f"  (proj1 (PacketSentry.layout _ checked_sentry_{key})).",
        f"Definition disclosure_{key} s a c rows t s' a' c' rows' t' :=",
        f"  PacketGuardExecution.disclosure {image} s a c rows t s' a' c' rows' t'",
        f"    (proj1 (PacketSentry.layout _ checked_sentry_{key})).",
        f"Definition metadata_{key} s args rows last dst pkt :=",
        f"  PacketSentry.before_metadata {image} s args rows last dst pkt checked_sentry_{key}.",
        f"Theorem callbacks_{key} : PacketSentrySwitch.interruptible {image}.",
        f"Proof. exact (PacketSentrySwitch.all_cuts _ checked_sentry_{key}). Qed.",
        f"Definition resumed_metadata_{key} s args last dst pkt :=",
        f"  PacketSentrySwitch.restored_metadata {image} s args last dst pkt checked_sentry_{key}.",
    ]


def _bootstrap(key: str, image: str, args: str) -> list[str]:
    """Check [setup and register arguments](../rocq/packet_startup.v#witness) before the guard."""
    return [
        f"Lemma startup_{key} : PacketStartup.witness {image} = Some {args}.",
        "Proof. vm_compute. reflexivity. Qed.",
    ]


def _control(key: str, image: str, args: str, frames: str, verified: str, *, entered: bool) -> list[str]:
    """Bind every [decoded prefix](../rocq/packet_control.v#certify) to the same entry and frame table."""
    return [
        f"Theorem control_{key} : PacketControl.confined {args} {image} {frames} {packet_flow.FRAME_LIMIT}.",
        "Proof.",
        f"  apply (PacketControl.certify _ _ _ _ 2000); [exact (proj1 {verified})|",
        f"    |exact checked_sentry_{key}|exact (proj1 (proj2 {verified}))|]; vm_compute; reflexivity.",
        "Qed.",
        f"Theorem resumed_control_{key} : PacketResumedControl.confined {args} {image}",
        f"  {frames} {packet_flow.FRAME_LIMIT} {str(entered).lower()}.",
        f"Proof. apply (PacketResumedControl.carry _ _ _ _ _ control_{key}). vm_compute. reflexivity. Qed.",
    ]


def _physical(key: str, image: str, frames: str, count: str) -> list[str]:
    """Audit the [live return chain](../rocq/packet_physical_stack.v#prefixes) through teardown."""
    return [
        f"Theorem physical_{key} : PacketPhysicalStack.safe {image} {frames} {packet_flow.FRAME_LIMIT} ({count}).",
        "Proof. apply PacketPhysicalStack.prefixes. vm_compute. reflexivity. Qed.",
        f"Theorem verdict_{key} : PacketVerdict.complete {image} ({count}).",
        f"Proof. exact (PacketVerdict.publication _ _ _ _ physical_{key}). Qed.",
    ]


def render(records: dict[str, list[str]], visits: dict[str, list[int]]) -> tuple[bytes, list[str]]:
    cases = [case.name for case in packet_entry.SCENARIOS] + ["truncated"]
    if set(records) != set(cases) or visits.keys() != records.keys():
        raise ValueError("incomplete packet retirement inventory")
    refs = list(_LAWS)
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_steps packet_execution packet_residue packet_view packet_scratch packet_observation.",
        "Require Import packet_storage packet_storage_replay.",
        "Require Import packet_interruption packet_consumer packet_privacy packet_owner packet_readers.",
        "Require Import packet_dispatch packet_session packet_guard_execution packet_sentry.",
        "Require Import packet_sentry_switch packet_startup packet_roundtrip packet_abi packet_handoff.",
        "Require Import packet_callback_order packet_schedule packet_progress packet_transport.",
        "Require Import packet_control packet_resumed_control packet_physical_stack packet_verdict.",
        "Require PacketAuthoredBinding.",
        "Require LinkedPacket ReviewedPacket CallerPacket.",
        "Import ListNotations PacketSteps PacketExecution PacketAuthoredBinding.PacketAuthoredBinding.",
        "Local Open Scope N_scope.",
        f"Definition reader : list N := {packet_flow._vector(reader())}.",
        f"Definition owner : list N := {packet_flow._vector(owner())}.",
        "Lemma gate_instruction : owner = PacketOwner.lock :: tl owner. Proof. reflexivity. Qed.",
    ]
    for case in cases:
        key = case.replace("-", "_")
        # Chunk the literal lists to keep elaboration stack depth independent
        # of long instruction sequences. All fields come from the normalized
        # simulator output. No machine state is passed to the evaluator.
        samples = [_sample(*step) for step in packet_entry._instructions(records[case])]
        if not samples:
            raise ValueError(f"empty packet retirement sequence for {case}")
        chunks = ["[" + ";\n    ".join(chunk) + "]" for chunk in batched(samples, 64, strict=False)]
        lines.append(f"Definition transcript_{key} : list Sample :=\n    " + " ++\n    ".join(chunks) + ".")
        image = f"LinkedPacket.image_{key}"
        lines.extend(_sentry(key, image))
        refs.extend((f"ExecutedPacket.guard_{key}", f"ExecutedPacket.sentry_{key}", f"ExecutedPacket.metadata_{key}"))
        refs.append(f"ExecutedPacket.disclosure_{key}")
        refs.extend((f"ExecutedPacket.callbacks_{key}", f"ExecutedPacket.resumed_metadata_{key}"))
        refs.extend((f"ExecutedPacket.startup_{key}", f"ExecutedPacket.boundary_{key}"))
        refs.extend((f"ExecutedPacket.order_{key}", f"ExecutedPacket.schedule_{key}"))
        refs.extend((f"ExecutedPacket.progress_{key}", f"ExecutedPacket.control_{key}"))
        refs.append(f"ExecutedPacket.resumed_control_{key}")
        args = "CallerPacket.truncated_args" if case == "truncated" else f"ReviewedPacket.call_{key}"
        lines.extend(_control(key, image, args, f"LinkedPacket.frames_{key}", f"LinkedPacket.verified_{key}",
                              entered=case != "truncated"))
        lines.extend(_physical(key, image, f"LinkedPacket.frames_{key}", f"Nat.pred (length transcript_{key})"))
        refs.extend((f"ExecutedPacket.physical_{key}", f"ExecutedPacket.verdict_{key}"))
        if case == "truncated":
            lines.extend(_bootstrap(key, image, args))
            lines.extend((
                f"Lemma exact_{key} : project {image} false =",
                f"  Some (report transcript_{key} CallerPacket.truncated_args CallerPacket.truncated_stores",
                "    [] CallerPacket.truncated_stores).",
                "Proof. vm_compute. reflexivity. Qed.",
                f"Definition execution_{key} := no_metadata _ _ _ _ exact_{key} CallerPacket.supplied_{key}.",
                f"Theorem boundary_{key} : PacketStartup.refused {image} transcript_{key}",
                "  CallerPacket.truncated_args CallerPacket.truncated_stores.",
                f"Proof. exact (PacketStartup.refusal _ _ _ _ checked_sentry_{key} startup_{key}",
                f"  eq_refl exact_{key}). Qed.",
                f"Theorem order_{key} : PacketCallbackOrder.rejected {image} transcript_{key}",
                "  CallerPacket.truncated_args CallerPacket.truncated_stores.",
                f"Proof. exact (PacketCallbackOrder.refusal _ _ _ _ boundary_{key}). Qed.",
                f"Theorem schedule_{key} : PacketSchedule.denied {image} transcript_{key}",
                "  CallerPacket.truncated_args CallerPacket.truncated_stores.",
                f"Proof. exact (PacketSchedule.refusal _ _ _ _ boundary_{key}). Qed.",
                f"Theorem progress_{key} : PacketProgress.rejected {image} transcript_{key}",
                "  CallerPacket.truncated_args CallerPacket.truncated_stores.",
                f"Proof. exact (PacketProgress.refusal _ _ _ _ schedule_{key}). Qed.",
                f"Theorem independent_{key} : PacketResidue.independent {image} false",
                f"  transcript_{key} CallerPacket.truncated_args CallerPacket.truncated_stores [].",
                "Proof. apply PacketResidue.arbitrary_state.",
                "  destruct (proj2 execution_truncated) as [p [matching _]]. now exists p. Qed.",
            ))
        else:
            stores = f"ReviewedPacket.stores_{key}"
            trace = f"ReviewedPacket.trace_{key}"
            lines.extend(_bootstrap(key, image, args))
            lines.extend((
                f"Theorem execution_{key} : delivered extracted_model erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                "Proof.",
                f"  apply to_memory; [vm_compute; reflexivity |exact CallerPacket.supplied_{key}",
                f"    |exact CallerPacket.delivered_{key}].",
                "Qed.",
                f"Theorem boundary_{key} : PacketStartup.ready {image} {args} {stores}.",
                f"Proof. apply (PacketStartup.before_metadata _ _ _ _ checked_sentry_{key}",
                f"  startup_{key} CallerPacket.switch_{key} CallerPacket.supplied_{key}).",
                "  vm_compute. reflexivity. Qed.",
                f"Theorem independent_{key} : PacketResidue.independent {image} true",
                f"  transcript_{key} {args} {stores} {trace}.",
                "Proof. apply PacketResidue.arbitrary_state.",
                f"  destruct (proj2 execution_{key}) as [p [dst [pkt [_ [matching _]]]]]. now exists p. Qed.",
                f"Lemma access_{key} : PacketOwner.check reader (tl owner) {image} {args} {stores} = true.",
                "Proof. vm_compute. reflexivity. Qed.",
                f"Theorem view_{key} : PacketView.consumer reader erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketView.consume _ _ _ _ _ _ _ _ execution_{key}",
                f"  (PacketOwner.checked_reader _ _ _ _ _ access_{key})). Qed.",
                f"Theorem confined_{key} : PacketConsumer.protected reader erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketConsumer.handoff _ _ _ _ _ _ _ view_{key}). Qed.",
                f"Theorem private_{key} : PacketPrivacy.privacy reader erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketPrivacy.handoff _ _ _ _ _ _ _ confined_{key}). Qed.",
                f"Theorem reuse_{key} : PacketOwner.qualified reader (tl owner) erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketOwner.release _ _ _ _ _ _ _ _ _ execution_{key} access_{key}). Qed.",
                f"Theorem readers_{key} : PacketReaders.shared reader (tl owner) erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketReaders.last_close _ _ _ _ _ _ _ _ reuse_{key}). Qed.",
                f"Theorem dispatch_{key} : PacketDispatch.dispatched reader (tl owner) erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketDispatch.handoff _ _ _ _ _ _ _ _ reuse_{key}). Qed.",
                f"Theorem lifetime_{key} : PacketSession.lifetime reader (tl owner) erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketSession.invocation _ _ _ _ _ _ _ _ dispatch_{key}). Qed.",
                f"Lemma funded_{key} : PacketScratch.funded {image} {args} {stores} = true.",
                "Proof. vm_compute. reflexivity. Qed.",
                f"Theorem scratch_{key} : PacketScratch.covers {image} transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketScratch.coverage _ _ _ _ _ _ _ execution_{key} funded_{key}). Qed.",
                f"Theorem roundtrip_{key} : PacketRoundtrip.roundtrip erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketRoundtrip.through_validator _ _ _ _ _ _ _ _ checked_sentry_{key}",
                f"  startup_{key} CallerPacket.switch_{key} execution_{key} funded_{key}). Qed.",
                f"Theorem order_{key} : PacketCallbackOrder.serializable erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketCallbackOrder.linked _ _ _ _ _ _ _ _ startup_{key}",
                f"  CallerPacket.switch_{key} execution_{key} funded_{key}). Qed.",
                f"Lemma footprint_{key} : PacketHandoff.check reader (tl owner) {image} {args} {stores} = true.",
                "Proof. vm_compute. reflexivity. Qed.",
                f"Theorem handoff_{key} : PacketHandoff.complete reader (tl owner) erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketHandoff.through_close _ _ _ _ _ _ _ _ _ _ checked_sentry_{key}",
                f"  startup_{key} CallerPacket.switch_{key} execution_{key} funded_{key}",
                f"  access_{key} footprint_{key}). Qed.",
                f"Theorem schedule_{key} : PacketSchedule.joined reader (tl owner) erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. apply PacketSchedule.link. exact (PacketSchedule.handoff _ _ _ _ _ _ _ _ _ _ checked_sentry_{key}",
                f"  startup_{key} CallerPacket.switch_{key} execution_{key} funded_{key}",
                f"  access_{key} footprint_{key}). Qed.",
                f"Theorem progress_{key} : PacketProgress.served reader (tl owner) erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                f"Proof. exact (PacketProgress.validator _ _ _ _ _ _ _ _ schedule_{key}). Qed.",
                f"Theorem interrupted_{key} : PacketInterruption.joined erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                "Proof. exact (PacketInterruption.interrupt _ _ _ _ _ _ _ _ binding_erasure_canonical",
                f"  CallerPacket.supplied_{key} ReviewedPacket.reviewed_{key} CallerPacket.switch_{key}",
                f"  scratch_{key}). Qed.",
            ))
            refs.extend((f"ExecutedPacket.view_{key}", f"ExecutedPacket.confined_{key}", f"ExecutedPacket.private_{key}",
                         f"ExecutedPacket.reuse_{key}", f"ExecutedPacket.readers_{key}",
                         f"ExecutedPacket.dispatch_{key}", f"ExecutedPacket.lifetime_{key}",
                         f"ExecutedPacket.scratch_{key}", f"ExecutedPacket.interrupted_{key}",
                         f"ExecutedPacket.funded_{key}", f"ExecutedPacket.roundtrip_{key}",
                         f"ExecutedPacket.footprint_{key}", f"ExecutedPacket.handoff_{key}"))
        counts = visits[case]
        if (not counts or any(type(n) is not int or n < 0 for n in counts) or sum(counts) != len(samples)):
            raise ValueError(f"invalid packet retirement counts for {case}")
        groups = ["[" + "; ".join(map(str, group)) + "]" for group in batched(counts, 64, strict=False)]
        lines.extend((
            f"Definition storage_{key} := PacketStorageReplay.certify _ _ _ _ _ _ independent_{key}.",
            f"Definition visits_{key} : list N := " + " ++\n    ".join(groups) + ".",
            f"Theorem observations_{key} : PacketObservation.certified (F.linked {image})",
            f"    transcript_{key} visits_{key}.",
            f"Proof. apply (PacketObservation.certify _ _ _ _ _ _ _ independent_{key}).",
            "  vm_compute. reflexivity. Qed.",
        ))
        refs.extend((f"ExecutedPacket.execution_{key}", f"ExecutedPacket.independent_{key}",
                     f"ExecutedPacket.observations_{key}", f"ExecutedPacket.storage_{key}"))
    lines.extend(_session())
    return ("\n".join(lines) + "\n").encode(), refs


def _stored() -> tuple[bytes, list[str]]:
    """Specialize the [stored entry proof](../rocq/packet_storage_call.v#before_metadata) on each image."""
    lines = [
        "From Stdlib Require Import Lists.List.",
        "Require Import packet_storage_call packet_storage_owner packet_storage_sharing ExecutedPacket.",
        "Require LinkedPacket ReviewedPacket CallerPacket PacketAuthoredBinding.",
        "Import PacketAuthoredBinding.PacketAuthoredBinding.",
        "Theorem entry_truncated : PacketStorageCall.denied LinkedPacket.image_truncated",
        "  transcript_truncated CallerPacket.truncated_args CallerPacket.truncated_stores.",
        "Proof. exact (PacketStorageCall.refusal _ _ _ _ boundary_truncated). Qed.",
    ]
    refs = ["StoredPacket.entry_truncated"]
    for case in packet_entry.SCENARIOS:
        key = case.name.replace("-", "_")
        lines.extend((
            f"Theorem entry_{key} : PacketStorageCall.ready LinkedPacket.image_{key}",
            f"  ReviewedPacket.call_{key} ReviewedPacket.stores_{key}.",
            f"Proof. exact (PacketStorageCall.before_metadata _ _ _ _ boundary_{key}",
            f"  CallerPacket.switch_{key}). Qed.",
            f"Theorem returned_{key} : PacketStorageOwner.complete reader (tl owner) erased_run",
            f"  LinkedPacket.image_{key} transcript_{key} ReviewedPacket.call_{key}",
            f"  ReviewedPacket.stores_{key} ReviewedPacket.trace_{key}.",
            f"Proof. exact (PacketStorageOwner.through _ _ _ _ _ _ _ _ _ _ checked_sentry_{key}",
            f"  startup_{key} CallerPacket.switch_{key} execution_{key} access_{key} footprint_{key}). Qed.",
            f"Theorem shared_{key} : PacketStorageSharing.complete reader (tl owner) erased_run",
            f"  LinkedPacket.image_{key} transcript_{key} ReviewedPacket.call_{key}",
            f"  ReviewedPacket.stores_{key} ReviewedPacket.trace_{key}.",
            f"Proof. exact (PacketStorageSharing.through _ _ _ _ _ _ _ _ returned_{key}). Qed.",
        ))
        refs.extend((f"StoredPacket.entry_{key}", f"StoredPacket.returned_{key}", f"StoredPacket.shared_{key}"))
    return ("\n".join(lines) + "\n").encode(), refs


def units(
    root: Path, directory: Path, records: dict[str, list[str]], visits: dict[str, list[int]],
) -> tuple[list[tuple[str, bytes]], list[str]]:
    generated, refs = render(records, visits)
    stored, stored_refs = _stored()
    sources = [(name, (root / "tools/rocq" / name).read_bytes())
               for name in ("packet_steps.v", "packet_execution.v", "packet_residue.v", "packet_view.v",
                            "packet_scratch.v", "packet_capability_bits.v", "packet_storage.v",
                            "packet_storage_replay.v", "packet_observation.v",
                            "packet_registers.v", "packet_scrub.v", "packet_callback.v",
                            "packet_callback_privacy.v", "packet_callback_context.v", "packet_interruption.v",
                            "packet_consumer.v", "packet_privacy.v",
                            "packet_revocation.v", "packet_owner.v", "packet_readers.v", "packet_dispatch.v",
                            "packet_session.v", "packet_guard_execution.v", "packet_sentry.v",
                            "packet_sentry_switch.v", "packet_startup.v", "packet_roundtrip.v", "packet_storage_call.v",
                            "packet_callback_order.v", "packet_abi.v", "packet_handoff.v", "packet_restart.v",
                            "packet_storage_reader.v", "packet_storage_owner.v", "packet_storage_cleanup.v",
                            "packet_storage_dispatch.v", "packet_storage_sharing.v", "packet_storage_switch.v",
                            "packet_schedule.v", "packet_progress.v", "packet_transport.v", "packet_control.v",
                            "packet_resumed_control.v", "packet_physical_stack.v", "packet_verdict.v")]
    sources.extend(((GENERATED, generated), (STORED, stored)))
    for name, data in sources:
        source = data.decode()
        if solver_ledger.ledger(source):
            raise ValueError(f"unexpected assumptions in packet execution proof {name}")
    (directory / GENERATED).write_bytes(generated)
    (directory / STORED).write_bytes(stored)
    return sources, [*refs, *stored_refs]
