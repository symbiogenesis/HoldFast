# SPDX-License-Identifier: Apache-2.0
"""Controls for [execution from linked words](../rocq/packet_execution.v)."""

import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packet_flow import _assembly, _mutate
from toolchain import packet_execution, packet_flow, packet_history, packet_protected, rocq_cache


def _transcripts() -> None:
    records = {name: ["I 0000000080000000 FEA0825B", "X 4 1 C800000000000000"]
               for name in packet_protected.ALL_CASES}
    records["full"] += [
        "I 0000000080000058 00128293", "R 000000008000C000 1 0 FF", "X 5 0 00000000000000FF",
        "I 000000008000005C 005FB023", "W 0000000080008000 8 0 0000000000000001",
    ]
    proof, refs = packet_execution.render(records)
    for name in records:
        key = name.replace("-", "_")
        ensure(f"ExecutedPacket.execution_{key}" in refs and f"ExecutedPacket.independent_{key}" in refs
               and f"transcript_{key}".encode() in proof,
               f"missing packet retirement evidence for {name}")
    ensure(b"retired 0x80000058 0x128293 [Load 0x8000c000 1 0 0xff; Register 5 0 0xff]" in proof
           and b"Store 0x80008000 8 0 0x1" in proof, "simulator fields or effect order changed")
    records["full"].append("T 0 2")
    with raises(ValueError, msg="trap accepted as a packet retirement"):
        packet_execution.render(records)
    records["full"] = []
    with raises(ValueError, msg="empty validator run"):
        packet_execution.render(records)
    del records["truncated"]
    with raises(ValueError, msg="omitted descriptor refusal"):
        packet_execution.render(records)


def _kernel() -> None:
    # The [caller](../toolchain/packet_protected.py#assembly) checks only
    # status and error. The independent oracle below also checks overwritten
    # data, the load value, and the exact order of the result stores.
    stub = _assembly().replace("call ComputePacketChecksum\n    call CopyPacketToDst", """
    lbu x7, 0(c13)
    sb x7, 64(c10)
    sb x0, 64(c10)
    addi x6, x0, 1
    sw x6, 0(c11)
    sw x0, 4(c11)""")
    image = packet_flow.project(packet_protected._history_image("full", stub)[1])
    truncated = packet_flow.project(packet_protected._history_image("truncated", stub)[1])
    first = image.procedures[9][0] + 16
    statements = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_steps packet_execution packet_image_flow packet_history packet_residue.",
        "Import ListNotations PacketSteps PacketExecution PacketImageFlow.",
        "Local Open Scope N_scope.",
        "Definition outcome i entered := option_map events (project i entered).",
        f"Definition good := {packet_flow._layout(image)}.",
        f"Definition bad := {packet_flow._layout(truncated)}.",
        "Definition expected byte := Some ([PacketHistory.Read (C.frame + 232) 128;",
        "  PacketHistory.Write (C.frame + 64) byte; PacketHistory.Write (C.frame + 64) 0] ++",
        "  expand PacketHistory.Write (C.frame + 136) 4 1 ++ expand PacketHistory.Write (C.frame + 140) 4 0).",
        "Example baseline : outcome good true = expected 128. Proof. vm_compute. reflexivity. Qed.",
        "Example refusal : outcome bad false = Some []. Proof. vm_compute. reflexivity. Qed.",
        "Example wrong_path : outcome bad true = None. Proof. vm_compute. reflexivity. Qed.",
        "Definition prior byte := PacketResidue.previous (fun _ => C.Scalar 42)",
        "  [(C.frame + 268, Some byte)] (fun _ => C.Link 0).",
        "Definition resume_with i byte := match run (linked i) (resume i) 2000 (prior byte) with",
        "  | Some (_, s) => bank s 7 | None => C.Unknown end.",
        "Example prior_ignored : resume_with good 71 = C.Scalar 128 /\\ resume_with good 72 = C.Scalar 128.",
        "Proof. vm_compute. split; reflexivity. Qed.",
    ]
    for name, pc, op, operands, expected in (
        ("transient", first + 4, "sb", [0, 64, 10], "expected 0"),
        ("permission", first + 4, "sb", [7, 0, 13], "None"),
        ("uninitialized", first, "lbu", [7, 36, 13], "None"),
        ("out_of_bounds", first, "lbu", [7, 40, 13], "None"),
        ("misaligned", first, "lw", [7, 1, 13], "None"),
        ("missing_tag", first + 4, "sb", [0, 8, 2], "None"),
        ("wrong_link", first + 4, "sc", [2, 8, 2], "None"),
        ("host_failure", first + 16, "sw", [0, 0, 11], "None"),
    ):
        changed = _mutate(image, pc, op, operands)
        statements.extend((
            f"Example {name} : outcome ({packet_flow._layout(changed)}) true = {expected}.",
            "Proof. vm_compute. reflexivity. Qed.",
        ))
        if name == "uninitialized":
            statements.extend((
                f"Definition depends := {packet_flow._layout(changed)}.",
                "Example stale_byte : resume_with depends 71 <> resume_with depends 72.",
                "Proof. vm_compute. discriminate. Qed.",
            ))

    with tempfile.TemporaryDirectory(prefix="packet-execution-") as work:
        path = Path(work)
        units = packet_history._proof_units(TOOLS.parent, b"", b"")[:-2]
        known = {name for name, _ in units}
        units.extend((name, data) for name, data in packet_flow._units(TOOLS.parent, b"")[:-1] if name not in known)
        units.extend((name, (TOOLS / "rocq" / name).read_bytes()) for name in (
            "packet_caller_words.v", "packet_caller_projection.v", "packet_steps.v", "packet_execution.v",
            "packet_residue.v",
        ))
        units.append(("ExecutionControls.v", ("\n".join(statements) + "\n").encode()))
        rocq_cache.materialize_units(path, units)
        check = b"""From Stdlib Require Import NArith.NArith.
Require Import ExecutionControls.
Local Open Scope N_scope.
Example forged : outcome good true = expected 0. Proof. vm_compute. reflexivity. Qed.
"""
        result = rocq_cache.compile_cached_unit(path, "WrongValue.v", check)
        ensure(result.returncode != 0 and "Unable to unify" in result.stderr,
               f"forged access was not rejected at the comparison: {result.stderr[:300]}")


def cases() -> list[Case]:
    return [
        Case("keep the exact simulator effect inventory for linked execution", _transcripts),
        Case("execute linked words and reject missing initialization, tags, bounds and changed bytes",
             _kernel, lane="toolchain"),
    ]
