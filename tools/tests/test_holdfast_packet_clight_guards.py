# SPDX-License-Identifier: Apache-2.0
"""Controls for the [framing, header and length guards](../toolchain/packet_clight_guards.py)."""

import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_clight_guards, packet_clight_representation
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]

_DIGEST = "ea6adc093b034afc21b1ad750e6e5b9dab44b7e7cf766ae7cc861b726987dfe0"


def _manifest() -> Record:
    operations = []
    for index in (*range(1, 15), *range(45, 48), *range(63, 80)):
        effects = ["pure"]
        if index in (2, 7, 67, 75):
            kind, args = "Cap", ["Cap", "I64"]
            operation = {"name": "advance"}
        elif index in (3, 8, 68, 76):
            kind, args = "I64", ["Cap"]
            operation = {"name": "load", "payload_kind": kind, "width": 8, "extension": "none"}
            effects = ["memory_read"]
        else:
            if index in (1, 6, 11, 12, 66, 74):
                kind = "Cap"
            elif index in (4, 9, 63, 65, 69, 70, 73, 77, 78):
                kind = "I64"
            else:
                kind = "I32"
            args = [kind]
            operation = {"name": "move", "payload_kind": kind}
        operations.append({
            "token": f"__vos_typed_94_{index}", "function_id": 94, "operation_id": index,
            "operation": operation, "parameter_kinds": args, "result_kind": [kind],
            "ordered_effects": effects, "parameter_handle_ids": [[] for _ in args], "result_handle_id": [],
        })
    return {"operations": operations}


def _observations() -> None:
    raw = ("\n".join(packet_clight_guards.NODES) + "\n").encode("ascii")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "observed/packet-guards.txt"
        path.parent.mkdir()
        path.write_bytes(raw)
        report = packet_clight_guards.observe(work)
        ensure(report["nodes_sha256"] == _DIGEST and report["refused_observations"] == [
            "destination_minimum", "packet_minimum", "disjoint_target", "disjoint_result", "framing_exit",
            "magic", "flags", "boolean_cast", "header_exit", "limit", "short_circuit", "length_offset",
            "descriptor", "comparison", "length_exit",
        ], "missing validator control")
        for changed in (raw[:-1], raw + b"skip\n", raw.replace(b"seq\nseq\n", b"seq\n", 1),
                        raw.replace(b"380:*struct#1", b"379:*struct#1"),
                        raw.replace(b"16:i64", b"16:u64"), raw.replace(b"4:u64", b"5:u64"),
                        raw.replace(b"reject 441\nskip", b"skip\nreject 441")):
            path.write_bytes(changed)
            with raises(ValueError, msg="changed internal guard observation"):
                packet_clight_guards.observe(work)


def _binding() -> None:
    nodes = list(packet_clight_guards.NODES)
    operations, binding = packet_clight_guards.observed_equality(nodes, _manifest())
    ensure(sha256_bytes(binding.encode()) == "ba2c00245bdbdb8f3cea794edc20685258996db9b3c32610b5906cb17bcee90e",
           "guard tree or dispatch differs from the replayed unit")
    ensure(len(operations) == 34 and binding.count("Sbuiltin ") == 34
           and binding.count("Sifthenelse ") == 8 and binding.count("Eunop Onotbool") == 4
           and "Scall (Some 122%positive) (Evar 60%positive" in binding
           and binding.count("Econst_long (Int64.repr 16%Z) (Tlong Signed noattr)") == 4,
           "missing guarded call, comparison or length field")
    for index, fields in (
        (0, {"function_id": 81}), (1, {"parameter_kinds": ["Cap"]}),
        (2, {"ordered_effects": ["pure"]}), (10, {"token": "__vos_typed_94_12"}),
        (17, {"operation_id": 64}), (21, {"parameter_handle_ids": [[]]}),
        (22, {"operation": {"name": "load", "payload_kind": "I64", "width": 4, "extension": "none"}}),
        (30, {"result_kind": ["I32"]}),
    ):
        manifest = _manifest()
        cast("list[Record]", manifest["operations"])[index].update(fields)
        with raises(ValueError, msg="changed guard builtin"):
            packet_clight_guards.observed_equality(nodes, manifest)
    with tempfile.TemporaryDirectory() as temp, patch.object(packet_clight_representation, "_unit",
                                                             return_value={}) as replay:
        work = Path(temp)
        proof = (TOOLS / "toolchain/PacketClightGuards.v").read_bytes()
        for lines, digest in ((nodes, "0" * 64), (nodes[1:], _DIGEST)):
            with raises(ValueError, msg="unbound guard observation"):
                packet_clight_representation._guards(work, proof, {"nodes": lines, "nodes_sha256": digest}, _manifest())
        replay.assert_not_called()
        report = packet_clight_representation._guards(work, proof, {"nodes": nodes, "nodes_sha256": _DIGEST}, _manifest())
        _, name, unit, axioms, magic, target = replay.call_args.args
        ensure(name == "PacketClightGuards.v" and unit == proof + binding.encode(), "wrong guard proof")
        for control in (magic, target):
            ensure(binding.count(control[0]) == 1 and control[1] not in binding and control[2] in control[1],
                   "guard mutation must identify exactly one observed site")
        ensure({key: len(value) for key, value in axioms.items()} == {
            "observed_framing": 0, "observed_guards": 0, "observed_guard_operations": 0,
            "guard_operation_types": 5, "length_after_scrub": 5, "framing_execution": 7, "guard_execution": 7,
        }, "unexpected guard theorem inventory")
        ensure(report["guard_execution_proved"] is True and report["framing_branch_proved"] is True
               and report["disjoint_helper_proved"] is False and report["scrub_execution_proved"] is False
               and report["exit_blocks_proved"] is False and report["external_call_laws_proved"] is False,
               "guard report overstates coverage")


def cases() -> list[Case]:
    return [
        Case("Clight validator refuses changed framing, header and length control flow", _observations),
        Case("Clight validator binds guard operations to the typed record and kernel controls", _binding),
    ]
