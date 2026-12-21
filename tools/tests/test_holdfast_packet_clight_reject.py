# SPDX-License-Identifier: Apache-2.0
"""Controls for the [validator's four Clight error returns](../toolchain/packet_clight_reject.py)."""

import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_clight_reject, packet_clight_representation
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]
_DIGEST = "594fe162cbd80ddf65e30add277a7df2b73aa18479fffb8f288ff213ddc7df1f"


def _manifest() -> Record:
    rows: list[Record] = []
    for owner, first, count in ((57, 1, 27), (94, 15, 15), (94, 48, 15), (94, 80, 15), (94, 102, 15)):
        for i in range(count):
            effect = "pure"
            operation: Record = {"name": "move", "payload_kind": "Cap"}
            args, result = ["Cap"], ["Cap"]
            if i in ((5, 11, 17, 20, 23, 26) if owner == 57 else (2, 5, 9)):
                width = 8 if (i < 18 if owner == 57 else i == 9) else 4
                kind = "I64" if width == 8 else "I32"
                args, result = ["Cap", kind], []
                operation = {"name": "store", "payload_kind": kind, "width": width}
                effect = "memory_write"
            elif i in ((1, 3, 7, 9, 13, 15, 19, 22, 25) if owner == 57 else (1, 4, 7, 8, 11, 12)):
                args.append("I64")
                operation = {"name": "advance"}
            elif owner == 57 and i in (4, 10, 16):
                result = ["I64"]
                operation = {"name": "load", "payload_kind": "I64", "width": 8, "extension": "none"}
                effect = "memory_read"
            elif owner == 94 and i == 13:
                operation = {"name": "address"}
            rows.append({
                "token": f"__vos_typed_{owner}_{first + i}", "function_id": owner, "operation_id": first + i,
                "operation": operation, "parameter_kinds": args, "result_kind": result,
                "ordered_effects": [effect], "parameter_handle_ids": [[] for _ in args], "result_handle_id": [],
            })
    return {"operations": rows}


def _observations() -> None:
    raw = ("\n".join(packet_clight_reject.NODES) + "\n").encode("ascii")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "observed/packet-reject.txt"
        path.parent.mkdir()
        path.write_bytes(raw)
        report = packet_clight_reject.observe(work)
        ensure(report["nodes_sha256"] == _DIGEST and report["refused_observations"] == [
            "parameter_order", "input_descriptor", "retained_tag", "readable", "writable", "framing_status",
            "header_code", "length_code", "checksum_code", "copied_count", "view_offset", "call_target", "fallthrough",
        ], "missing packet rejection controls")
        for changed in (raw[:-1], raw + b"seq\n", raw.replace(b"reject 412", b"reject 441"),
                        raw.replace(b"reject 459!=460", b"reject 460!=459"), raw.replace(b" 16:i64", b" 8:i64", 1),
                        raw.replace(b"dst#61", b"pkt#64"), raw.replace(b" 4:i32", b" 1:i32")):
            path.write_bytes(changed)
            with raises(ValueError, msg="changed packet rejection tree"):
                packet_clight_reject.observe(work)


def _binding() -> None:
    nodes = list(packet_clight_reject.NODES)
    ops, binding = packet_clight_reject.observed_equality(nodes, _manifest())
    ensure(sha256_bytes(binding.encode()) == "25e0cd0ba3eb533cd3838235f38c22c879fa9706f231e135f73b7fffdda1acd2",
           "packet rejection binding changed")
    ensure(len(ops) == len({op["token"] for op in ops}) == binding.count("Sbuiltin ") == 87
           and binding.count("Sbuiltin None") == 18 and binding.count("Scall None") == 4
           and binding.count("Sreturn None") == 4 and binding.count(", FieldAddr)") == 4,
           "incomplete packet rejection binding")
    for index, fields in (
        (0, {"function_id": 94}), (1, {"operation_id": 1}), (4, {"ordered_effects": ["pure"]}),
        (5, {"operation": {"name": "store", "payload_kind": "I64", "width": 4}}),
        (17, {"parameter_kinds": ["I64", "Cap"]}), (20, {"ordered_effects": ["memory_read"]}),
        (26, {"result_kind": ["I32"]}), (27, {"token": "__vos_typed_94_16"}),
        (40, {"operation": {"name": "move", "payload_kind": "Cap"}}),
        (55, {"parameter_handle_ids": [[], []]}), (75, {"result_handle_id": [8]}),
    ):
        manifest = _manifest()
        cast("list[Record]", manifest["operations"])[index].update(fields)
        with raises(ValueError, msg="changed rejection operation"):
            packet_clight_reject.observed_equality(nodes, manifest)
    with tempfile.TemporaryDirectory() as temp, patch.object(packet_clight_representation, "_unit",
                                                             return_value={}) as replay:
        work = Path(temp)
        proof = (TOOLS / "toolchain/PacketClightReject.v").read_bytes()
        for lines, digest in ((nodes, "0" * 64), (nodes[1:], _DIGEST)):
            with raises(ValueError, msg="unbound packet rejection observation"):
                packet_clight_representation._rejections(work, proof, {"nodes": lines, "nodes_sha256": digest}, _manifest())
        replay.assert_not_called()
        obs: Record = {"nodes": nodes, "nodes_sha256": _DIGEST}
        report = packet_clight_representation._rejections(work, proof, obs, _manifest())
        _, name, unit, axioms, error, permission = replay.call_args.args
        ensure(name == "PacketClightReject.v" and unit == proof + binding.encode(), "wrong packet rejection proof")
        for control in (error, permission):
            ensure(binding.count(control[0]) == 1 and control[1] not in binding and control[2] in control[1],
                   "rejection mutation must identify exactly one observed site")
        ensure({key: len(value) for key, value in axioms.items()} == {
            "observed_invalidate": 0, "observed_validator_params": 0, "observed_rejections": 0,
            "observed_rejection_operations": 0, "reject_operation_types": 5, "fresh_result": 5, "rejection_result": 5,
            "invalidation_execution": 7, "rejection_execution": 7, "validator_entry": 1, "framing_to_rejection": 7,
        }, "unexpected rejection theorem inventory")
        ensure(report["framing_to_rejection_proved"] is True and report["success_exit_proved"] is False
               and report["external_call_laws_proved"] is False, "rejection report overstates coverage")


def cases() -> list[Case]:
    return [
        Case("Clight packet rejections bind all four guards, result fields and invalidation", _observations),
        Case("Clight packet rejections bind operation effects, kernel controls and audited assumptions", _binding),
    ]
