# SPDX-License-Identifier: Apache-2.0
"""Controls for the [validator's checksum decision](../toolchain/packet_clight_decision.py)."""

import tempfile
from copy import deepcopy
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_clight, packet_clight_decision, packet_clight_representation
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]

_DIGEST = "c79f7802360cd66a74a86744d07b126c1b3c851b3fe6c6dd797b469c9a366fe1"


def _manifest() -> Record:
    operations = []
    for index, kind in zip((44, *range(95, 102)), ("I32", "Cap", "Cap", "I32", "I64", "I32", "I32", "I32"),
                           strict=True):
        operations.append({
            "token": f"__vos_typed_94_{index}", "function_id": 94, "operation_id": index,
            "operation": {"name": "move", "payload_kind": kind}, "parameter_kinds": [kind],
            "result_kind": [kind], "ordered_effects": ["pure"], "parameter_handle_ids": [[]], "result_handle_id": [],
        })
    return {"operations": operations}


def _observations() -> None:
    raw = ("\n".join(packet_clight_decision.NODES) + "\n").encode("ascii")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "observed/packet-decision.txt"
        path.parent.mkdir()
        path.write_bytes(raw)
        report = packet_clight_decision.observe(work)
        ensure(report["nodes_sha256"] == _DIGEST and report["refused_observations"] == [
            "signed_length", "guard_frame", "wrong_pointer", "wrong_length", "call_target",
            "result", "both_actual", "comparison", "branch",
        ], "missing validator controls")
        for changed in (raw[:-1], raw + b"skip\n", raw.replace(b"94_98_result#457", b"94_97_result#456"),
                        raw.replace(b"compartment#48", b"compartment#50"), raw.replace(b"seq\nseq", b"seq")):
            path.write_bytes(changed)
            with raises(ValueError, msg="unexpected validator observation"):
                packet_clight_decision.observe(work)


def _binding() -> None:
    nodes = list(packet_clight_decision.NODES)
    manifest = _manifest()
    moves, binding = packet_clight_decision.observed_equality(nodes, manifest)
    ensure([row["primitive"] for row in moves] == [
        "Move32", "MoveCap", "MoveCap", "Move32", "Move64", "Move32", "Move32", "Move32",
    ], "wrong typed arguments")
    ensure(binding.count("Sbuiltin ") == 8 and binding.count("Sset ") == 2
           and "Scall (Some 128%positive) (Evar 81%positive" in binding
           and "Ebinop One (Etempvar 459%positive" in binding and "type_int32s) reject Sskip" in binding
           and sha256_bytes(binding.encode()) == "e8630ea88a34571264e549e64e90c58441fc453094747be77736f78aaef898ba",
           "decision tree or dispatch differs from the replayed unit")
    for index, fields in ((0, {"operation_id": 45}), (1, {"function_id": 81}), (2, {"result_kind": ["I64"]}),
                          (3, {"parameter_kinds": ["Cap"]}), (4, {"ordered_effects": ["memory_read"]}),
                          (5, {"token": "__vos_typed_94_100"}), (6, {"operation": None}), (7, {"result_kind": []})):
        changed = deepcopy(manifest)
        cast("list[Record]", changed["operations"])[index].update(fields)
        with raises(ValueError, msg="changed validator move"):
            packet_clight_decision.observed_equality(nodes, changed)
    with tempfile.TemporaryDirectory() as temp, patch.object(packet_clight_representation, "_unit",
                                                             return_value={}) as replay:
        work = Path(temp)
        for lines, sha in ((nodes, "0" * 64), (nodes[1:], _DIGEST)):
            with raises(ValueError, msg="unbound decision"):
                packet_clight_representation._decision(work, b"proof", {"nodes": lines, "nodes_sha256": sha}, manifest)
        replay.assert_not_called()
        proof = (TOOLS / "toolchain/PacketClightDecision.v").read_bytes()
        report = packet_clight_representation._decision(work, proof, {"nodes": nodes, "nodes_sha256": _DIGEST}, manifest)
        _, name, unit, axioms, control, scrub = replay.call_args.args
        ensure(name == "PacketClightDecision.v" and unit == proof + binding.encode(), "wrong decision replay")
        ensure(binding.count(control[0]) == 1 and control[1] not in binding and "Oeq" in control[1],
               "invalid comparison reversal")
        ensure(proof.count(scrub[0].encode()) == 1 and scrub[0] == "if i <? 8 then 0 else before i"
               and scrub[1] == scrub[2] == "if i <? 7 then 0 else before i", "wrong rejection scrub control")
        ensure({key: len(value) for key, value in axioms.items()} == {
            "observed_decision": 0, "observed_validator_moves": 0, "checksum_symbol": 1,
            "decision_operation_types": 5, "guard_arguments": 7, "checksum_decision": 7, "checksum_rejection": 7,
        }, "unexpected decision theorem inventory")
        ensure(report["rejection_entry_memory_proved"] is True and report["shortened_scrub_refused"] is True,
               "missing rejection memory evidence")
        ensure(report["source_decision_proved"] is True and report["guard_execution_proved"] is False
               and report["exit_blocks_proved"] is False and report["external_call_laws_proved"] is False,
               "conditional execution lost its remaining premises")
        roots = ["PacketClight", "PacketClightMemory", "PacketClightRead", "PacketClightLink", "PacketClightCaller"]
        with patch.object(packet_clight, "_context", return_value=["a"]) as audit:
            packet_clight_representation._audit(work, {root: {} for root in roots}, {}, report)
            audit.assert_called_once_with(work, [*roots, "PacketClightLoop", "PacketClightDecision"])
            ensure(report["context_axioms"] == ["a"], "missing aggregate audit")
        decision: Record = {}
        header: Record = {}
        with patch.object(packet_clight, "_context", return_value=["b"]) as audit:
            packet_clight_representation._audit(work, {root: {} for root in roots}, {}, decision, header)
            audit.assert_called_once_with(work, [*roots, "PacketClightLoop", "PacketClightDecision",
                                                 "PacketClightGuards", "PacketClightHeader",
                                                 "PacketClightDisjoint", "PacketClightFill", "PacketClightReject",
                                                 "PacketClightWrite", "PacketClightCopy", "PacketClightPublish",
                                                 "PacketClightCoverage", "PacketClightOperations",
                                                 "PacketClightEntry", "PacketClightProgram"])
        ensure(header["context_axioms"] == ["b"] and not decision, "header replay altered the decision audit")


def _controls() -> None:
    seen: list[tuple[bytes, str | None]] = []

    def run(work: Path, command: list[str], *, refusal: str | None = None) -> str:
        seen.append(((work / command[-1]).read_bytes(), refusal))
        return ""

    with (tempfile.TemporaryDirectory() as temp,
          patch.object(packet_clight_representation.proofenv, "rocq_command", return_value=["rocq", "compile"]),
          patch.object(packet_clight, "_run", side_effect=run)):
        packet_clight_representation._unit(Path(temp), "Control.v", b"ne 8", {},
                                           ("ne", "eq", "comparison"), ("8", "7", "scrub"))
        ensure(seen == [(b"ne 8", None), (b"eq 8", "comparison"), (b"ne 7", "scrub")],
               "each refusal must start from the original proof")


def _batched_audit() -> None:
    closed = "Closed under the global context\n"
    pointer = "Axioms:\nArchi.ptr64 : bool\n"
    first = f"HoldFastAudit identity\n{closed}identity\n     : True\n"
    second = f"HoldFastAudit platform\n{pointer}platform\n     : Archi.ptr64 = true\n"
    expected: dict[str, tuple[str, ...]] = {"identity": (), "platform": packet_clight_representation._POINTER}
    with (tempfile.TemporaryDirectory() as temp,
          patch.object(packet_clight_representation.proofenv, "rocq_command", return_value=["rocq", "compile"]),
          patch.object(packet_clight, "_run") as run):
        work = Path(temp)

        def check(output: str) -> Record:
            run.side_effect = ["", "", output]
            return packet_clight_representation._unit(work, "Test.v", b"original", expected, ("original", "other", "x"))

        report = check(first + second)
        ensure(run.call_count == 3 and (work / "UnitAudit.v").read_text().count("Print Assumptions") == 2,
               "expected one proof compile, one mutation and one shared audit")
        ensure(report["statement_sha256"] == {
            "identity": sha256_bytes(b"     : True\n"), "platform": sha256_bytes(b"     : Archi.ptr64 = true\n"),
        }, "audit framing changed statement identities")
        for output in (second + first, first, first + first, first + second + second, first + second.replace(pointer, closed),
                       first.replace(closed, pointer) + second, "stray\n" + first + second):
            with raises(ValueError, msg="mixed, missing or repeated theorem audits must fail"):
                check(output)


def cases() -> list[Case]:
    return [
        Case("Clight validator rejects changed guard operands, call and checksum comparison", _observations),
        Case("Clight validator binds the decision to typed moves and the complete loop audit", _binding),
        Case("Clight validator checks the comparison and rejection scrub mutations independently", _controls),
        Case("Clight batch audits isolate theorem identities and assumption policies", _batched_audit),
    ]
