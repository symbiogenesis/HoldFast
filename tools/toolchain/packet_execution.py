# SPDX-License-Identifier: Apache-2.0
"""Compare the [machine derivation](../rocq/packet_execution.v) with every simulator effect."""

from itertools import batched
from pathlib import Path

from toolchain import packet_entry, solver_ledger

GENERATED = "ExecutedPacket.v"
_LAWS = (
    "PacketSteps.sound", "PacketSteps.compose", "PacketExecution.evaluated",
    "PacketExecution.object_byte", "PacketExecution.evidence", "PacketExecution.to_memory",
    "PacketExecution.no_metadata",
    "PacketResidue.instruction", "PacketResidue.replay", "PacketResidue.continuation",
    "PacketResidue.progress", "PacketResidue.arbitrary_state",
)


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


def render(records: dict[str, list[str]]) -> tuple[bytes, list[str]]:
    cases = [case.name for case in packet_entry.SCENARIOS] + ["truncated"]
    if set(records) != set(cases):
        raise ValueError("incomplete packet retirement inventory")
    refs = list(_LAWS)
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_steps packet_execution packet_residue PacketAuthoredBinding.",
        "Require LinkedPacket ReviewedPacket CallerPacket.",
        "Import ListNotations PacketSteps PacketExecution PacketAuthoredBinding.PacketAuthoredBinding.",
        "Local Open Scope N_scope.",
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
        if case == "truncated":
            lines.extend((
                f"Lemma exact_{key} : project {image} false =",
                f"  Some (report transcript_{key} CallerPacket.truncated_args CallerPacket.truncated_stores",
                "    [] CallerPacket.truncated_stores).",
                "Proof. vm_compute. reflexivity. Qed.",
                f"Definition execution_{key} := no_metadata _ _ _ _ exact_{key} CallerPacket.supplied_{key}.",
                f"Theorem independent_{key} : PacketResidue.independent {image} false",
                f"  transcript_{key} CallerPacket.truncated_args CallerPacket.truncated_stores [].",
                "Proof. apply PacketResidue.arbitrary_state. apply evidence. exact exact_truncated. Qed.",
            ))
        else:
            args = f"ReviewedPacket.call_{key}"
            stores = f"ReviewedPacket.stores_{key}"
            trace = f"ReviewedPacket.trace_{key}"
            lines.extend((
                f"Theorem execution_{key} : delivered extracted_model erased_run {image}",
                f"  transcript_{key} {args} {stores} {trace}.",
                "Proof.",
                f"  apply to_memory; [vm_compute; reflexivity |exact CallerPacket.supplied_{key}",
                f"    |exact CallerPacket.delivered_{key}].",
                "Qed.",
                f"Theorem independent_{key} : PacketResidue.independent {image} true",
                f"  transcript_{key} {args} {stores} {trace}.",
                "Proof. apply PacketResidue.arbitrary_state.",
                f"  destruct (proj2 execution_{key}) as [p [dst [pkt [matching _]]]]. now exists p. Qed.",
            ))
        refs.extend((f"ExecutedPacket.execution_{key}", f"ExecutedPacket.independent_{key}"))
    return ("\n".join(lines) + "\n").encode(), refs


def units(
    root: Path, directory: Path, records: dict[str, list[str]],
) -> tuple[list[tuple[str, bytes]], list[str]]:
    generated, refs = render(records)
    sources = [(name, (root / "tools/rocq" / name).read_bytes())
               for name in ("packet_steps.v", "packet_execution.v", "packet_residue.v")]
    sources.append((GENERATED, generated))
    for name, data in sources:
        source = data.decode()
        solver_ledger.check_kernel_profile(source)
        if solver_ledger.ledger(source):
            raise ValueError(f"unexpected assumptions in packet execution proof {name}")
    (directory / GENERATED).write_bytes(generated)
    return sources, refs
