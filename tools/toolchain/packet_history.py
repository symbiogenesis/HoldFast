# SPDX-License-Identifier: Apache-2.0
"""Replay the [protected caller](packet_protected.py#observe) against the erased validator."""

from collections.abc import Sequence
from dataclasses import dataclass, field
from itertools import batched
from pathlib import Path

from toolchain import dialect, packet_entry, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes

_GETTERS = ("cgettag", "cgetsealed", "cgetbase", "cgetaddr", "cgetlen", "cgetperm")
_REVIEW_CASES = (
    "empty", "full", "partial", "short", "bad-magic", "oversized", "checksum",
    "overlap", "bad-flags-and-oversized", "truncated",
)
GENERATED_UNITS = ("ObservedPacket.v", "ReviewedPacket.v")


@dataclass
class Trace:
    """Keep byte stores in retirement order, including overlapping and overwritten bytes."""

    arguments: list[int] = field(default_factory=list)
    caller: list[tuple[int, int | None]] = field(default_factory=list)
    events: list[tuple[str, int, int]] = field(default_factory=list)

    @property
    def return_stores(self) -> list[tuple[int, int]]:
        return [(a, v) for op, a, v in self.events if op == "W"]

    def caller_store(self, address: int, data: bytes, tag: str) -> None:
        self.caller.extend((at, value if tag == "0" else None) for at, value in enumerate(data, address))

    def select_objects(self, frame: int, size: int) -> None:
        self.caller = [(at, value) for at, value in self.caller if frame <= at < frame + size]

    def guard_step(self, word: int, effects: list[str]) -> None:
        # The [guard reader](packet_protected.py#_guard_steps) has checked each complete instruction and effect.
        index = len(self.arguments)
        if index < 24 and dialect.matches_encoding(dialect.TABLE[_GETTERS[index % 6]], word):
            self.arguments.append(int(effects[0].split()[3], 16))

    @staticmethod
    def check_transfers(word: int, effects: list[str], registers: dict[int, tuple[int, int]]) -> None:
        parts = [effect.split() for effect in effects]
        packet_entry._check_capability_transfer(word, parts, registers)
        packet_entry._check_scalar_access(word, parts, registers)
        if any(row[0] in {"R", "W"} for row in parts):
            opcode = word & packet_entry.SCALAR_MEMORY_MASK
            if (opcode not in packet_entry.SCALAR_LOAD and opcode not in packet_entry.SCALAR_STORE
                    and not dialect.matches_encoding(packet_entry.SPILL_LOAD, word)
                    and not dialect.matches_encoding(packet_entry.SPILL_STORE, word)):
                raise ValueError("packet memory event has no corresponding transfer instruction")


def _stores(stores: Sequence[tuple[int, int | None]]) -> str:
    # The [last-write lookup](../rocq/packet_entry_bridge.v#last_write) searches newest first.
    return "[" + ";\n   ".join(f"({at}, {'None' if value is None else f'Some {value}'})"
                              for at, value in reversed(stores)) + "]"


def render(histories: dict[str, Trace]) -> tuple[bytes, list[str]]:
    cases = [case.name for case in packet_entry.SCENARIOS]
    if set(histories) != {*cases, "truncated"}:
        raise ValueError("packet history proof requires every validator scenario and the truncated control")
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith Lia.",
        "Require Import packet_history packet_publication packet_context packet_reentry packet_footprint.",
        "Require Import PacketAuthoredBinding.",
        "Import ListNotations PacketHistory PacketAuthoredBinding.PacketAuthoredBinding.",
        "Local Open Scope N_scope.",
    ]
    theorems = []
    for case in [*cases, "truncated"]:
        trace = histories[case]
        name = case.replace("-", "_")
        truncated = case == "truncated"
        if len(trace.arguments) != (23 if truncated else 24):
            raise ValueError(f"packet guard capability observations incomplete for {case}")
        arguments = [str(n) for n in trace.arguments]
        if truncated:
            arguments.append("permission")
        caps = ["(G.mkCapArg " + " ".join(arguments[i:i + 6]) + ")" for i in range(0, 24, 6)]
        args = "G.mkEntryArgs " + " ".join(caps)
        theorem = f"observed_{name}"
        theorems.append(theorem)
        if truncated:
            if trace.events:
                raise ValueError("packet truncated guard reached the validator")
            lines.extend((
                f"Theorem {theorem} : forall permission, G.run_entry_guard ({args}) = G.ExitRefuse 1.",
                "Proof. intro permission. reflexivity. Qed.",
            ))
            continue
        if any(op not in {"R", "W"} for op, _, _ in trace.events):
            raise ValueError(f"unknown packet history event for {case}")
        theorems.extend((f"isolated_{name}", f"callbacks_{name}", f"footprint_{name}"))
        events = ";\n   ".join(f"{'Read' if op == 'R' else 'Write'} {a} {v}" for op, a, v in trace.events)
        lines.extend((
            f"Definition args_{name} := {args}.",
            f"Definition input_{name} : B.Stores := {_stores(trace.caller)}.",
            f"Definition events_{name} : list Event := [{events}].",
            f"Definition writes_{name} := effects [] events_{name}.",
            f"Theorem {theorem} : observed extracted_model erased_run args_{name} input_{name} events_{name}.",
            "Proof. apply (observed_sound extracted_model erased_run binding_stored_result); vm_compute; reflexivity. Qed.",
            f"Theorem isolated_{name} : PacketPublication.isolated extracted_model erased_run",
            f"    args_{name} input_{name} events_{name}.",
            f"Proof. exact (PacketPublication.isolation _ _ _ _ _ binding_erasure_canonical {theorem}). Qed.",
            f"Theorem callbacks_{name} : PacketContext.protected_call extracted_model erased_run",
            f"    args_{name} input_{name} events_{name}.",
            f"Proof. exact (PacketContext.callbacks _ _ _ _ _ isolated_{name}). Qed.",
            f"Theorem footprint_{name} : PacketFootprint.guarantee args_{name} input_{name} events_{name}.",
            "Proof. apply PacketFootprint.sound; vm_compute; reflexivity. Qed.",
        ))
    theorems.extend(("result_alias_exposed", "changed_histories_refused", "nested_checksum", "same_frame_refused",
                     "changed_footprints_refused"))
    lines.extend((
        "Theorem result_alias_exposed : PacketPublication.exposed args_full input_full events_full.",
        "Proof.",
        "  split; [apply PacketPublication.insert_shuffle |].",
        "  vm_compute. repeat split; [intros [bad _] |intro bad]; discriminate.",
        "Qed.",
        "Theorem changed_histories_refused :",
        "  checked args_full input_full (Read (H.origin args_full + 128) 86 :: events_full) = false /\\",
        "  checked args_full input_full (Read (H.packet args_full + 8) 255 :: events_full) = false /\\",
        "  checked args_partial input_partial (events_partial ++ [Read (H.origin args_partial + 134) 222]) = false /\\",
        "  replay extracted_model args_full ((H.packet args_full + 35, None) :: input_full) = None /\\",
        "  replay extracted_model args_overlap ((H.destination args_overlap + 32, Some 0) :: input_overlap) = None /\\",
        "  replay extracted_model args_partial input_partial <> Some (skipn 4 writes_partial ++ input_partial) /\\",
        "  replay extracted_model args_short input_short <> Some (writes_short ++",
        "    (H.origin args_short + 64, Some 0) :: input_short) /\\",
        "  replay extracted_model args_full input_full <> Some (writes_full ++",
        "    (H.origin args_full + 64, Some 1) :: input_full).",
        "Proof. vm_compute. repeat split; discriminate. Qed.",
        "Definition inner_args := G.valid_entry_args (H.origin args_checksum + 4096).",
        "Theorem nested_checksum : PacketReentry.interposed erased_run args_full inner_args",
        "    input_full (PacketReentry.relocate input_checksum) events_full (PacketReentry.shift events_checksum).",
        "Proof.",
        "  eapply PacketReentry.interpose; [exact binding_erasure_canonical |exact observed_full | |].",
        "  - apply (observed_sound extracted_model erased_run binding_stored_result); vm_compute; reflexivity.",
        "  - intros q inside_call. apply Bool.not_true_is_false. intro overlap.",
        "    apply PacketPublication.region in inside_call, overlap.",
        "    cbv [inner_args args_checksum args_full H.origin H.packet H.destination P.output",
        "      G.valid_entry_args G.ea_arena G.ea_result G.ea_dst G.ea_pkt G.arg_addr G.ARENA_SIZE] in *.",
        "    lia.",
        "Qed.",
        "Theorem same_frame_refused : forall w, PacketContext.clean args_full w ->",
        "    ~ PacketContext.bounded_by (PacketContext.arguments args_full) (PacketContext.active w).",
        "Proof. intro w. exact (PacketReentry.same_frame_excluded _ _ _ _ _ w observed_full). Qed.",
        "Definition omitted_load := filter (fun e => match e with",
        "  | Read q _ => negb (N.eqb q (H.origin args_full + 135)) | _ => true end) events_full.",
        "Theorem changed_footprints_refused :",
        "  checked args_full input_full omitted_load = true /\\",
        "  effects [] omitted_load = writes_full /\\",
        "  PacketFootprint.check args_full input_full omitted_load = false /\\",
        "  PacketFootprint.check args_partial input_partial",
        "    (events_partial ++ [Read (H.origin args_partial + 134) 222]) = false /\\",
        "  PacketFootprint.check args_full input_full (Write (P.output args_full + 52) 0 :: events_full) = false /\\",
        "  PacketFootprint.check args_overlap input_overlap",
        "    (Write (H.origin args_overlap + 68) 86 :: events_overlap) = false.",
        "Proof. vm_compute. repeat split. Qed.",
    ))
    return ("\n".join(lines) + "\n").encode(), theorems


def _review(histories: dict[str, Trace]) -> tuple[bytes, list[str]]:
    """Reconstruct each expected type from the trace, independently of [render](packet_history.py#render)."""
    if set(histories) != set(_REVIEW_CASES):
        raise ValueError("packet histories differ from the reviewed theorem inventory")
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_history_review packet_history packet_publication_review packet_context_review.",
        "Require Import packet_footprint PacketAuthoredBinding.",
        "Require ObservedPacket.",
        "Import ListNotations PacketHistory PacketAuthoredBinding.PacketAuthoredBinding.",
        "Local Open Scope N_scope.",
    ]
    refs = ["PacketHistoryReview.reviewed_history", "PacketPublicationReview.reviewed_isolation",
            "PacketContextReview.reviewed_callbacks", "PacketContextReview.reviewed_reentry"]
    for case in _REVIEW_CASES:
        trace = histories[case]
        name = case.replace("-", "_")
        refs.append(f"ReviewedPacket.reviewed_{name}")
        args = list(map(str, trace.arguments))
        if case == "truncated":
            args.append("permission")
        caps = " ".join(f"(G.mkCapArg {' '.join(fields)})" for fields in batched(args, 6, strict=True))
        if case == "truncated":
            lines.extend((
                f"Definition reviewed_{name} :",
                f"  forall permission, G.run_entry_guard (G.mkEntryArgs {caps}) = G.ExitRefuse 1",
                f"  := ObservedPacket.observed_{name}.",
            ))
            continue
        events = {"R": "Read", "W": "Write"}
        accesses = ";\n    ".join(f"{events[op]} {addr} {byte}" for op, addr, byte in trace.events)
        stores = ";\n    ".join(f"({addr}, None)" if byte is None else f"({addr}, Some {byte})"
                                 for addr, byte in reversed(trace.caller))
        refs.extend((f"ReviewedPacket.reviewed_isolation_{name}", f"ReviewedPacket.reviewed_callbacks_{name}"))
        refs.append(f"ReviewedPacket.reviewed_footprint_{name}")
        subject = f"call_{name} stores_{name} trace_{name}"
        lines.extend((
            f"Definition call_{name} := G.mkEntryArgs {caps}.",
            f"Definition stores_{name} : B.Stores := [{stores}].",
            f"Definition trace_{name} : list Event := [{accesses}].",
            f"Definition reviewed_{name} :",
            f"  PacketHistoryReview.conclusion extracted_model erased_run {subject}",
            f"  := ObservedPacket.observed_{name}.",
            f"Definition reviewed_isolation_{name} :",
            f"  PacketPublicationReview.expected extracted_model erased_run {subject}",
            f"  := ObservedPacket.isolated_{name}.",
            f"Definition reviewed_callbacks_{name} :",
            f"  PacketContextReview.expected_call extracted_model erased_run {subject}",
            f"  := ObservedPacket.callbacks_{name}.",
            f"Definition reviewed_footprint_{name} : PacketFootprint.guarantee {subject}",
            f"  := ObservedPacket.footprint_{name}.",
        ))
    return ("\n".join(lines) + "\n").encode(), refs


def _proof_units(root: Path, generated: bytes, review: bytes) -> list[tuple[str, bytes]]:
    from toolchain import packet_clight

    _, units = packet_clight._proof_inputs(root)
    proofs = root / "tools/rocq"
    publisher = next(i for i, (name, _) in enumerate(units) if name == "packet_result_storage.v")
    units.insert(publisher, ("packet_history_claim.v", (proofs / "packet_history_claim.v").read_bytes()))
    units.extend((
        ("packet_history.v", (proofs / "packet_history.v").read_bytes()),
        ("packet_history_review.v", (proofs / "packet_history_review.v").read_bytes()),
        ("packet_publication.v", (proofs / "packet_publication.v").read_bytes()),
        ("packet_publication_review.v", (proofs / "packet_publication_review.v").read_bytes()),
        ("packet_context.v", (proofs / "packet_context.v").read_bytes()),
        ("packet_context_roots.v", (proofs / "packet_context_roots.v").read_bytes()),
        ("packet_reentry.v", (proofs / "packet_reentry.v").read_bytes()),
        ("packet_context_review.v", (proofs / "packet_context_review.v").read_bytes()),
        ("packet_switcher.v", (proofs / "packet_switcher.v").read_bytes()),
        ("packet_switcher_review.v", (proofs / "packet_switcher_review.v").read_bytes()),
        ("packet_footprint.v", (proofs / "packet_footprint.v").read_bytes()),
        *zip(GENERATED_UNITS, (generated, review), strict=True),
    ))
    for name, data in units:
        source = data.decode()
        if solver_ledger.ledger(source):
            raise ValueError(f"unexpected assumptions in packet history input {name}")
    return units


def replay(
    root: Path, directory: Path, histories: dict[str, Trace], *,
    caller: tuple[list[tuple[str, bytes]], list[str]] | None = None,
) -> dict[str, object]:
    generated, theorems = render(histories)
    review, reviewed = _review(histories)
    units = _proof_units(root, generated, review)
    refs = ["PacketHistory.publication_agrees", "PacketHistory.replay_sound",
            "PacketHistory.check_sound", "PacketHistory.observed_sound", "PacketPublication.confined",
            "PacketPublication.interleaving", "PacketPublication.release", "PacketPublication.isolation",
            "PacketPublication.root_separation", "PacketPublication.root_controls",
            "PacketPublication.noninterference", "PacketContext.initial", "PacketContext.no_amplification",
            "PacketContext.confinement", "PacketContext.callbacks", "PacketContext.prefixes",
            "PacketContext.clean_root", "PacketContext.dormant_alias", "PacketContext.callback_roundtrip",
            "PacketContextRoots.exact_closure", "PacketContextRoots.decision",
            "PacketContextRoots.private_tags", "PacketContextRoots.controls",
            "PacketSwitcher.suspended", "PacketSwitcher.match_path", "PacketSwitcher.indistinguishable",
            "PacketSwitcher.deliver", "PacketSwitcher.nested", "PacketSwitcherReview.reviewed_decision",
            "PacketSwitcher.deliver_from", "PacketSwitcherReview.reviewed_external",
            "PacketSwitcherReview.reviewed_paths", "PacketSwitcherReview.reviewed_switch",
            "PacketSwitcherReview.reviewed_nested",
            "PacketReentry.overlay_partition", "PacketReentry.disjoint_call", "PacketReentry.both_calls",
            "PacketReentry.same_frame_excluded", "PacketReentry.interpose",
            "PacketFootprint.checked_access", "PacketFootprint.untouched", "PacketFootprint.sound",
            "PacketFootprint.frame_reads",
            *theorems, *reviewed]
    imports = ["packet_history", "packet_publication", "packet_context", "packet_reentry", "ObservedPacket",
               "packet_history_review", "packet_publication_review", "packet_context_review", "packet_footprint",
               "packet_context_roots", "packet_switcher", "packet_switcher_review", "ReviewedPacket"]
    if caller is not None:
        units.extend(caller[0])
        refs.extend(caller[1])
        imports.extend(Path(name).stem for name, _ in caller[0])
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=imports,
        theorem_refs=refs,
        module_name="ObservedPacket", prefix="holdfast-packet-history-",
        # Overlap the linked caller's full assumption audit and [kernel check](rocq_cache.py#check_kernel).
        # Bound cold builds alongside the two [Clight replays](freehold_pilot.py#prepare).
        timeout=600 if caller is not None else 180,
        replay_workers=4 if caller is not None else None,
    )
    if axioms:
        raise ValueError(f"unexpected packet history axioms: {axioms}")
    for name, data in units:
        if name in GENERATED_UNITS:
            (directory / name).write_bytes(data)
    return {
        "unit_sha256": {name: sha256_bytes(data) for name, data in units},
        "theorems": refs, "axioms": [], "rocq_verified": True,
    }
