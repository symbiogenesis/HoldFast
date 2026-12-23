# SPDX-License-Identifier: Apache-2.0
"""Check the [nested payload calls and prefix loop](../toolchain/PacketClightCopy.v)."""

import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_clight_copy as copy
from toolchain import packet_clight_representation as replay

type Record = dict[str, object]
_DIGEST = "40c91c8dd5fddee638755eca398e206b3cdd5d99e47ea7cc475eee5d319ed12a"


def _manifest() -> Record:
    operations = []
    for owner, numbers in ((63, range(1, 18)), (77, range(1, 11)), (94, range(129, 133))):
        for index in numbers:
            effects = ["pure"]
            if owner == 63 and index in (5, 8, 11, 14):
                args, result = ["Cap", "I64"], ["Cap"]
                operation = {"name": "advance"}
            elif owner == 63 and index in (6, 12, 15):
                kind, width, ext = ("I64", 8, "none") if index < 15 else ("I32", 1, "unsigned")
                args, result = ["Cap"], [kind]
                operation = {"name": "load", "payload_kind": kind, "width": width, "extension": ext}
                effects = ["memory_read"]
            elif owner == 63 and index == 16:
                args, result = ["Cap", "I32"], []
                operation = {"name": "store", "payload_kind": "I32", "width": 1}
                effects = ["memory_write"]
            elif owner == 77 and index in (1, 4, 8, 9):
                args, result = ["Cap"], ["Cap"]
                operation = {"name": "address"}
            else:
                wide = {63: (1, 2, 7, 13, 17), 77: (3, 6, 10), 94: (132,)}
                kind = "I64" if index in wide[owner] else "Cap"
                args, result = [kind], [kind]
                operation = {"name": "move", "payload_kind": kind}
            operations.append({
                "token": f"__vos_typed_{owner}_{index}", "function_id": owner, "operation_id": index,
                "operation": operation, "parameter_kinds": args, "result_kind": result,
                "ordered_effects": effects, "parameter_handle_ids": [[] for _ in args], "result_handle_id": [],
            })
    return {"operations": operations}


def _observation() -> None:
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        observed = work / "observed"
        observed.mkdir()
        prefix = observed / "packet-prefix.txt"
        helper = observed / "packet-copy.txt"
        prefix.write_bytes(copy._PREFIX)
        helper.write_bytes(copy._HELPER)
        report = copy.observe(work)
        ensure(report["nodes_sha256"] == _DIGEST and report["refused_observations"] == [
            "loop_guard", "read_from_destination", "store_to_source", "skipped_byte", "wrong_slice",
            "shifted_window", "copy_extent", "unbound_count", "call_target",
        ], "unexpected copy digest or missing control")
        for file, original, replacement in (
            (prefix, b"count#54", b"i#45"),
            (prefix, b"0:i64", b"4:i64"),
            (prefix, b"1:i64", b"2:i64"),
            (helper, b"__vos_typed_77_1", b"__vos_typed_77_2"),
            (helper, b"locals payloadView#75", b"locals payloadView#76"),
            (helper, b"dst#61", b"pkt#64"),
            (helper, b"payload\n", b"payload\nskip\n"),
            (helper, b"publish\n", b""),
        ):
            file.write_bytes((copy._PREFIX if file == prefix else copy._HELPER).replace(original, replacement, 1))
            with raises(ValueError, msg="accepted changed packet copy tree"):
                copy.observe(work)
            file.write_bytes(copy._PREFIX if file == prefix else copy._HELPER)


def _binding() -> None:
    nodes = list(copy.NODES)
    ops, binding = copy.observed_equality(nodes, _manifest())
    ensure(len(ops) == 31 and binding.count("Sbuiltin ") == 31 and binding.count("Sbuiltin None") == 1
           and binding.count("Scall None") == 4 and binding.count("Eaddrof ") == 4
           and binding.count("Evar 56%positive") == 2 and binding.count("FieldAddr") == 4
           and "Sloop " in binding, "missing nested calls, local addresses or copy loop")
    for index, fields in (
        (1, {"result_kind": ["I32"]}), (5, {"ordered_effects": ["pure"]}),
        (14, {"operation": {"name": "load", "payload_kind": "I32", "width": 1, "extension": "signed"}}),
        (15, {"operation": {"name": "store", "payload_kind": "I32", "width": 4}}),
        (17, {"operation": {"name": "move", "payload_kind": "Cap"}}),
        (20, {"ordered_effects": ["memory_read"]}), (24, {"parameter_handle_ids": [[74]]}),
        (25, {"operation_id": 8}), (30, {"function_id": 77}),
    ):
        manifest = _manifest()
        cast("list[Record]", manifest["operations"])[index].update(fields)
        with raises(ValueError, msg="accepted changed copy primitive"):
            copy.observed_equality(nodes, manifest)
    proof = (TOOLS / "toolchain/PacketClightCopy.v").read_bytes()
    with patch.object(replay, "_unit", return_value={}) as unit:
        for lines, digest in ((nodes, "0" * 64), (nodes[1:], _DIGEST)):
            with raises(ValueError, msg="unbound packet copy observation"):
                replay._copy(Path(), proof, {"nodes": lines, "nodes_sha256": digest}, _manifest())
        unit.assert_not_called()
        report = replay._copy(Path(), proof, {"nodes": nodes, "nodes_sha256": _DIGEST}, _manifest())
        _, name, source, assumptions, read, alias = unit.call_args.args
    ensure(name == "PacketClightCopy.v" and source == proof + binding.encode(), "wrong copy proof")
    ensure(report["framing_to_publication_proved"] is True and report["slice_execution_required"] is True
           and report["external_call_laws_proved"] is False, "missing copy law or publication boundary")
    ensure({key: len(value) for key, value in assumptions.items()} == {
        "observed_prefix": 0, "observed_payload": 0, "observed_payload_call": 0, "observed_copy_operations": 0,
        "copy_operation_types": 5, "copy_store_types": 1, "payload_operation_types": 5, "local_address_types": 5,
        "prefix_execution": 7, "prefix_call": 7, "payload_steps": 7, "payload_execution": 7, "framing_to_publication": 7,
    }, "wrong copy replay assumptions")
    for control in (read, alias):
        ensure(source.count(control[0].encode()) == 1 and control[2] in control[1], "missing copy proof mutation")


def cases() -> list[Case]:
    return [
        Case("Clight copy binds the prefix loop, local descriptors and validator call", _observation),
        Case("Clight copy joins the exact typed operations to the source post-state", _binding),
    ]
