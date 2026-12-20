# SPDX-License-Identifier: Apache-2.0
"""Controls for the [four validator header reads](../toolchain/packet_clight_header.py)."""

import tempfile
from pathlib import Path
from typing import cast

from tests.harness import Case, ensure, raises
from toolchain import packet_clight_header
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]

_DIGEST = "e05ef4b7cb56472c174b2a04ffbe3f1d73633b6b1bd9df83ab30d9003814ef97"


def _manifest() -> Record:
    operations = []
    for index, kind in enumerate(("Cap", "Cap", "I32") * 4, 32):
        operations.append({
            "token": f"__vos_typed_94_{index}", "function_id": 94, "operation_id": index,
            "operation": {"name": "move", "payload_kind": kind}, "parameter_kinds": [kind],
            "result_kind": [kind], "ordered_effects": ["pure"], "parameter_handle_ids": [[]], "result_handle_id": [],
        })
    return {"operations": operations}


def _observations() -> None:
    raw = ("\n".join(packet_clight_header.NODES) + "\n").encode("ascii")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "observed/packet-header.txt"
        path.parent.mkdir()
        path.write_bytes(raw)
        report = packet_clight_header.observe(work)
        ensure(report["nodes_sha256"] == _DIGEST and report["refused_observations"] == [
            "sequence_tree", "wrong_packet", "read_target", "length_index", "checksum_index", "result_move",
            "flags_destination", "widening",
        ], "missing validator header controls")
        for changed in (raw[:-1], raw + b"skip\n", raw.replace(b" 0:u64\n", b" 3:u64\n"),
                        raw.replace(b" 3:u64\n", b" 3:i64\n"), raw.replace(b"compartment#48", b"compartment#47"),
                        raw.replace(b"set magic#82", b"set flags#84"), raw.replace(b"call $124#124", b"call $123#123")):
            path.write_bytes(changed)
            with raises(ValueError, msg="unexpected validator header observation"):
                packet_clight_header.observe(work)


def _binding() -> None:
    nodes = list(packet_clight_header.NODES)
    moves, binding = packet_clight_header.observed_equality(nodes, _manifest())
    ensure([row["primitive"] for row in moves] == ["MoveCap", "MoveCap", "Move32"] * 4,
           "wrong typed header moves")
    ensure(binding.count("Sbuiltin ") == 12 and binding.count("Ssequence ") == 20 and binding.count("Scall ") == 4
           and sha256_bytes(binding.encode()) == "a4cea9b6ebd4a992bba70d8a6ee3531a323e3fa99aa2f28609fedeb8fec506cc",
           "header tree or dispatch differs from the replayed unit")
    for index, dest in enumerate((82, 78, 83, 84)):
        call = f"Scall (Some {123 + index}%positive) (Evar 50%positive"
        offset = f"Econst_long (Int64.repr {index}%Z) (Tlong Unsigned noattr)"
        cast_byte = f"Sset {dest}%positive (Ecast (Etempvar {399 + index * 3}%positive"
        ensure(binding.count(offset) == 1 and binding.index(call) < binding.index(offset) < binding.index(cast_byte),
               f"wrong header read at byte {index}")
    for changed in (nodes[1:], [*nodes, "seq"], [line.replace(" 2:u64", " 3:u64") for line in nodes]):
        with raises(ValueError, msg="unreviewed header statement"):
            packet_clight_header.observed_equality(changed, _manifest())
    for index, fields in (
        (0, {"function_id": 81}), (3, {"operation_id": 32}), (6, {"token": "__vos_typed_94_32"}),
        (7, {"ordered_effects": ["memory_read"]}), (8, {"parameter_kinds": ["Cap"]}),
        (11, {"result_kind": ["I64"], "parameter_kinds": ["I64"], "operation": {"name": "move", "payload_kind": "I64"}}),
    ):
        manifest = _manifest()
        cast("list[Record]", manifest["operations"])[index].update(fields)
        with raises(ValueError, msg="changed validator header move"):
            packet_clight_header.observed_equality(nodes, manifest)


def cases() -> list[Case]:
    return [
        Case("Clight validator binds all four header reads immediately before length widening", _observations),
        Case("Clight validator binds header indices, return casts and typed operations to the observed tree", _binding),
    ]
