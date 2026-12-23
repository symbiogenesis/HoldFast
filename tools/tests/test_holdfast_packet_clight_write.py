# SPDX-License-Identifier: Apache-2.0
"""Check the [successful header copy](../toolchain/PacketClightWrite.v) against the internal Q39 observation."""

import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_clight_representation, packet_clight_write

type Record = dict[str, object]
_DIGEST = "9ee35bf0816d7fec3035af8edecaf82e149a16350072aca571f26c850620e0ed"


def _manifest() -> Record:
    operations = []
    for owner, numbers in ((52, range(1, 9)), (94, range(117, 129))):
        for index in numbers:
            effects = ["pure"]
            if index in (3, 6):
                args, result = ["Cap", "I64"], ["Cap"]
                operation = {"name": "advance"}
            elif index == 4:
                args, result = ["Cap"], ["I64"]
                operation = {"name": "load", "payload_kind": "I64", "width": 8, "extension": "none"}
                effects = ["memory_read"]
            elif index == 8:
                args, result = ["Cap", "I32"], []
                operation = {"name": "store", "payload_kind": "I32", "width": 1}
                effects = ["memory_write"]
            else:
                kind = "I32" if index in (7, 119, 122, 125, 128) else ("I64" if index == 5 else "Cap")
                args, result = [kind], [kind]
                operation = {"name": "move", "payload_kind": kind}
            operations.append({
                "token": f"__vos_typed_{owner}_{index}", "function_id": owner, "operation_id": index,
                "operation": operation, "parameter_kinds": args, "result_kind": result,
                "ordered_effects": effects, "parameter_handle_ids": [[] for _ in args], "result_handle_id": [],
            })
    return {"operations": operations}


def _observations() -> None:
    raw = ("\n".join(packet_clight_write.NODES) + "\n").encode("ascii")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "observed/packet-write.txt"
        path.parent.mkdir()
        path.write_bytes(raw)
        report = packet_clight_write.observe(work)
        ensure(report["nodes_sha256"] == _DIGEST and report["refused_observations"] == [
            "cursor", "stride", "store_address", "wrong_destination", "call_target",
            "duplicated_index", "computed_checksum", "missing_call", "adjacency",
        ], "missing packet writer observation or controls")
        for changed in (raw[:-1], raw + b"skip\n", raw.replace(b"seq\nseq\n", b"seq\n", 1),
                        raw.replace(b"idx#49", b"off#53"), raw.replace(b"void(*u8,u8)", b"void(*u8,u64)"),
                        raw.replace(b" 3:u64 ", b" 4:u64 "), raw.replace(b"flags#84", b"magic#82")):
            path.write_bytes(changed)
            with raises(ValueError, msg="accepted changed packet writer"):
                packet_clight_write.observe(work)


def _binding() -> None:
    nodes = list(packet_clight_write.NODES)
    ops, binding = packet_clight_write.observed_equality(nodes, _manifest())
    ensure(len(ops) == 20 and binding.count("Sbuiltin ") == 20 and binding.count("Sbuiltin None") == 1
           and binding.count("Scall None") == 4 and binding.count("Evar 52%positive") == 4
           and ops[-1]["primitive"] == "Store8", "missing writer call, argument or store")
    for index, fields in (
        (0, {"result_kind": ["I32"]}), (3, {"ordered_effects": ["pure"]}),
        (7, {"function_id": 94}), (7, {"operation_id": 7}), (7, {"ordered_effects": ["memory_read"]}),
        (7, {"parameter_kinds": ["I32", "Cap"]}), (7, {"parameter_handle_ids": [[]]}),
        (7, {"result_kind": ["I32"]}), (7, {"operation": {"name": "store", "payload_kind": "I32", "width": 4}}),
        (7, {"operation": {"name": "store", "payload_kind": "I32", "width": True}}),
        (12, {"token": "__vos_typed_94_120"}),
    ):
        manifest = _manifest()
        cast("list[Record]", manifest["operations"])[index].update(fields)
        with raises(ValueError, msg="accepted changed writer operation"):
            packet_clight_write.observed_equality(nodes, manifest)
    with patch.object(packet_clight_representation, "_unit", return_value={}) as replay:
        proof = (TOOLS / "toolchain/PacketClightWrite.v").read_bytes()
        for lines, digest in ((nodes, "0" * 64), (nodes[1:], _DIGEST)):
            with raises(ValueError, msg="unbound packet write observation"):
                packet_clight_representation._writer(Path(), proof, {"nodes": lines, "nodes_sha256": digest}, _manifest())
        replay.assert_not_called()
        report = packet_clight_representation._writer(Path(), proof, {"nodes": nodes, "nodes_sha256": _DIGEST}, _manifest())
        _, name, unit, axioms, offset, source = replay.call_args.args
        ensure(name == "PacketClightWrite.v" and unit == proof + binding.encode(), "wrong writer proof")
        for control in (offset, source):
            ensure(unit.count(control[0].encode()) == 1 and control[2] in control[1],
                   "writer mutation must identify exactly one observed site")
        ensure({key: len(value) for key, value in axioms.items()} == {
            "observed_writer": 0, "observed_header_writes": 0, "observed_writer_operations": 0,
            "writer_operation_types": 5, "writer_store_types": 1, "writer_execution": 7,
            "header_writes": 7, "framing_to_payload": 7,
        }, "unexpected packet writer theorem inventory")
        ensure(report["framing_to_payload_proved"] is True and report["payload_execution_proved"] is False
               and report["success_exit_proved"] is False and report["external_call_laws_proved"] is False,
               "writer report overstates coverage")


def cases() -> list[Case]:
    return [
        Case("Clight packet writer binds the successful continuation and four argument lists", _observations),
        Case("Clight packet writer binds byte stores and the source registers", _binding),
    ]
