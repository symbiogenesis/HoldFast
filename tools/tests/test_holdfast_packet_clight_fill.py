# SPDX-License-Identifier: Apache-2.0
"""Controls for the [packet clear](../toolchain/packet_clight_fill.py)."""

import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_clight_fill, packet_clight_representation
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]
_DIGEST = "e049563b090995f529bfe6272755d49272b41ccca094e9a8afeb75508c2c5d27"


def _manifest() -> Record:
    operations = []
    for owner, numbers in ((55, range(1, 13)), (94, range(30, 32))):
        for index in numbers:
            effects = ["pure"]
            if index in (5, 9):
                args, result = ["Cap", "I64"], ["Cap"]
                operation = {"name": "advance"}
            elif index == 6:
                args, result = ["Cap"], ["I64"]
                operation = {"name": "load", "payload_kind": "I64", "width": 8, "extension": "none"}
                effects = ["memory_read"]
            elif index == 11:
                args, result = ["Cap", "I32"], []
                operation = {"name": "store", "payload_kind": "I32", "width": 1}
                effects = ["memory_write"]
            else:
                kind = "Cap" if index in (3, 4, 30, 31) else ("I32" if index == 10 else "I64")
                args, result = [kind], [kind]
                operation = {"name": "move", "payload_kind": kind}
            operations.append({
                "token": f"__vos_typed_{owner}_{index}", "function_id": owner, "operation_id": index,
                "operation": operation, "parameter_kinds": args, "result_kind": result,
                "ordered_effects": effects, "parameter_handle_ids": [[] for _ in args], "result_handle_id": [],
            })
    return {"operations": operations}


def _observations() -> None:
    raw = ("\n".join(packet_clight_fill.NODES) + "\n").encode("ascii")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "observed/packet-fill.txt"
        path.parent.mkdir()
        path.write_bytes(raw)
        report = packet_clight_fill.observe(work)
        ensure(report["nodes_sha256"] == _DIGEST and report["refused_observations"] == [
            "guard", "cursor", "stride", "store_address", "increment", "wrong_destination", "call_target",
            "starting_offset", "short_fill", "fill_value", "adjacency",
        ], "missing packet fill controls")
        for changed in (raw[:-1], raw + b"skip\n", raw.replace(b"seq\nseq\n", b"seq\n", 1),
                        raw.replace(b"count#54", b"off#53"), raw.replace(b"void(*u8,u8)", b"void(*u8,u64)"),
                        raw.replace(b" 8:u64", b" 9:u64"), raw.replace(b"header\n", b"skip\nheader\n")):
            path.write_bytes(changed)
            with raises(ValueError, msg="changed internal packet fill observation"):
                packet_clight_fill.observe(work)


def _binding() -> None:
    nodes = list(packet_clight_fill.NODES)
    ops, binding = packet_clight_fill.observed_equality(nodes, _manifest())
    ensure(sha256_bytes(binding.encode()) == "20eb63258705ed3b13ab1955529484150e7214211432b42e06bd87c23192b3f2",
           "packet fill binding changed")
    ensure(len(ops) == 14 and binding.count("Sbuiltin ") == 14 and binding.count("Sbuiltin None") == 1
           and binding.count("Scall None") == 1 and "Sloop " in binding and ops[-1]["primitive"] == "Store8",
           "missing fill call, operation or loop")
    for index, fields in (
        (0, {"result_kind": ["Cap"]}), (5, {"ordered_effects": ["pure"]}),
        (10, {"function_id": 94}), (10, {"operation_id": 10}), (10, {"ordered_effects": ["memory_read"]}),
        (10, {"parameter_kinds": ["I32", "Cap"]}), (10, {"parameter_handle_ids": [[]]}),
        (10, {"result_kind": ["I32"]}), (10, {"operation": {"name": "store", "payload_kind": "I32", "width": 4}}),
        (10, {"operation": {"name": "store", "payload_kind": "I32", "width": True}}),
        (12, {"token": "__vos_typed_94_31"}),
    ):
        manifest = _manifest()
        cast("list[Record]", manifest["operations"])[index].update(fields)
        with raises(ValueError, msg="changed fill operation"):
            packet_clight_fill.observed_equality(nodes, manifest)
    with tempfile.TemporaryDirectory() as temp, patch.object(packet_clight_representation, "_unit",
                                                             return_value={}) as replay:
        work = Path(temp)
        proof = (TOOLS / "toolchain/PacketClightFill.v").read_bytes()
        for lines, digest in ((nodes, "0" * 64), (nodes[1:], _DIGEST)):
            with raises(ValueError, msg="unbound packet fill observation"):
                packet_clight_representation._fill(work, proof, {"nodes": lines, "nodes_sha256": digest}, _manifest())
        replay.assert_not_called()
        report = packet_clight_representation._fill(work, proof, {"nodes": nodes, "nodes_sha256": _DIGEST}, _manifest())
        _, name, unit, axioms, count, stride = replay.call_args.args
        ensure(name == "PacketClightFill.v" and unit == proof + binding.encode(), "wrong fill proof")
        for control in (count, stride):
            ensure(binding.count(control[0]) == 1 and control[1] not in binding and control[2] in control[1],
                   "fill mutation must identify exactly one observed site")
        ensure({key: len(value) for key, value in axioms.items()} == {
            "observed_fill": 0, "observed_scrub": 0, "observed_fill_operations": 0,
            "fill_operation_types": 5, "fill_store_types": 1, "fill_execution": 7,
            "scrub_execution": 7, "framing_to_decision": 7,
        }, "unexpected packet fill theorem inventory")
        ensure(report["framing_to_decision_proved"] is True and report["scrub_execution_proved"] is True
               and report["disjoint_helper_proved"] is False and report["exit_blocks_proved"] is False
               and report["external_call_laws_proved"] is False, "fill report overstates coverage")


def cases() -> list[Case]:
    return [
        Case("Clight packet fill binds its body and adjacency to framing and header", _observations),
        Case("Clight packet fill checks the write width, typed dispatch and kernel controls", _binding),
    ]
