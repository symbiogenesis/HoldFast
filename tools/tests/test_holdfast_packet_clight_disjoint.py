# SPDX-License-Identifier: Apache-2.0
"""Controls for [the two orders of the disjointness check](../toolchain/packet_clight_disjoint.py)."""

import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_clight_disjoint, packet_clight_representation
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]
_DIGEST = "0942afe9fdd81090209b168484a74c6650771e47bb22a85b6da5a6cab2ed9fb8"


def _manifest() -> Record:
    operations = []
    for index in range(1, 32):
        kind = "Cap"
        effects = ["pure"]
        if index in (2, 5, 9, 12, 15, 18, 21, 24, 27, 30):
            args = ["Cap", "I64"]
            operation = {"name": "advance"}
        elif index in (3, 6, 10, 13, 16, 19, 22, 25, 28, 31):
            args, kind = ["Cap"], "I64"
            operation = {"name": "load", "payload_kind": "I64", "width": 8, "extension": "none"}
            effects = ["memory_read"]
        else:
            if index == 7:
                kind = "I32"
            args = [kind]
            operation = {"name": "move", "payload_kind": kind}
        operations.append({
            "token": f"__vos_typed_60_{index}", "function_id": 60, "operation_id": index,
            "operation": operation, "parameter_kinds": args, "result_kind": [kind],
            "ordered_effects": effects, "parameter_handle_ids": [[] for _ in args], "result_handle_id": [],
        })
    return {"operations": operations}


def _observations() -> None:
    raw = ("\n".join(packet_clight_disjoint.NODES) + "\n").encode("ascii")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "observed/packet-disjoint.txt"
        path.parent.mkdir()
        path.write_bytes(raw)
        report = packet_clight_disjoint.observe(work)
        ensure(report["nodes_sha256"] == _DIGEST and report["refused_observations"] == [
            "empty", "length", "base", "order", "touching", "forward_gap", "reverse_gap",
        ], "missing disjointness controls")
        for changed in (raw[:-1], raw + b"skip\n", raw.replace(b"seq\nseq\n", b"seq\n", 1),
                        raw.replace(b"return 1:i32", b"return 0:i32"), raw.replace(b" 8:i64", b" 0:i64"),
                        raw.replace(b"b#59", b"a#58"), raw.replace(b"sub:u64", b"add:u64")):
            path.write_bytes(changed)
            with raises(ValueError, msg="changed internal disjointness observation"):
                packet_clight_disjoint.observe(work)


def _binding() -> None:
    nodes = list(packet_clight_disjoint.NODES)
    ops, binding = packet_clight_disjoint.observed_equality(nodes, _manifest())
    ensure(sha256_bytes(binding.encode()) == "6c992f6b3a6741f92de7d27e476c6b47870bfa398ad5bf3f397f4ac96367d25e",
           "disjointness binding differs from the replayed unit")
    ensure(len(ops) == 31 and binding.count("Sbuiltin ") == 31 and binding.count("Ebinop Osub") == 2
           and binding.count("Sreturn ") == 3, "missing disjointness reads or returns")
    for index, fields in (
        (0, {"function_id": 55}), (8, {"parameter_kinds": ["Cap"]}),
        (9, {"ordered_effects": ["pure"]}), (6, {"operation_id": 1}),
        (30, {"operation": {"name": "load", "payload_kind": "I64", "width": 4, "extension": "none"}}),
    ):
        manifest = _manifest()
        cast("list[Record]", manifest["operations"])[index].update(fields)
        with raises(ValueError, msg="changed disjointness operation"):
            packet_clight_disjoint.observed_equality(nodes, manifest)
    with tempfile.TemporaryDirectory() as temp, patch.object(packet_clight_representation, "_unit",
                                                             return_value={}) as replay:
        work = Path(temp)
        proof = (TOOLS / "toolchain/PacketClightDisjoint.v").read_bytes()
        check = packet_clight_representation._disjoint
        for lines, digest in ((nodes, "0" * 64), (nodes[1:], _DIGEST)):
            with raises(ValueError, msg="unbound disjointness observation"):
                check(work, proof, {"nodes": lines, "nodes_sha256": digest}, _manifest())
        replay.assert_not_called()
        report = check(work, proof, {"nodes": nodes, "nodes_sha256": _DIGEST}, _manifest())
        _, name, unit, axioms, touching, gap = replay.call_args.args
        ensure(name == "PacketClightDisjoint.v" and unit == proof + binding.encode(), "wrong disjointness proof")
        for control in (touching, gap):
            ensure(binding.count(control[0]) == 1 and control[1] not in binding and control[2] in control[1],
                   "disjointness mutation must identify exactly one observed site")
        ensure({key: len(value) for key, value in axioms.items()} == {
            "observed_disjoint": 0, "observed_disjoint_operations": 0,
            "disjoint_operation_types": 5, "disjoint_execution": 7,
        }, "unexpected disjointness theorem inventory")
        ensure(report["nonempty_spans_proved"] is True and report["external_call_laws_proved"] is False,
               "disjointness report overstates coverage")


def cases() -> list[Case]:
    return [
        Case("Clight disjointness binds both interval orders and all descriptor reads", _observations),
        Case("Clight disjointness checks the typed record and the kernel controls", _binding),
    ]
