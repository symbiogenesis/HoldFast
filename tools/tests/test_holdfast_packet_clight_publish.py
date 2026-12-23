# SPDX-License-Identifier: Apache-2.0
"""Bind the [published payload view](../toolchain/PacketClightPublish.v) to Q39's slice and return."""

import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_clight, packet_clight_publish, packet_clight_representation

type Record = dict[str, object]
_DIGEST = "0aa53cef2edab8d35922fb54221ee3a990601fb98845e1fce8eb1313bb9b4538"


class _Block:
    def __init__(self, owner: int, first: int, temporary: int) -> None:
        self.owner = owner
        self.number = first
        self.temporary = temporary
        self.nodes: list[str] = []
        self.temps: list[str] = []

    def emit(self, signature: str, *args: str, seq: int = 0) -> str:
        token = f"__vos_typed_{self.owner}_{self.number}"
        self.number += 1
        kind = signature.partition("(")[0]
        ident = "-" if kind == "void" else str(self.temporary)
        self.nodes.extend(["seq"] * seq)
        self.nodes.append(" ".join(("builtin", ident, token, signature, *args)))
        if kind == "void":
            return ""
        self.temporary += 1
        result = f"{token}_result#{ident}:{kind}"
        self.temps.append(result)
        return result


def _slice() -> list[str]:
    helper = _Block(56, 1, 225)
    for offset in (0, 8, 16, 24, 28, 32):
        kind = "u64" if offset < 24 else "i32"
        out = helper.emit("*struct#1(*struct#1)", "out#44:*struct#1", seq=2 if offset == 32 else 3)
        destination = helper.emit(f"*{kind}(*struct#1,i64)", out, f"{offset}:i64")
        if offset == 16:
            value = helper.emit("u64(u64)", "count#54:u64", seq=1)
        else:
            src = helper.emit("*struct#1(*struct#1)", "s#48:*struct#1", seq=4 if offset < 16 else 3)
            address = helper.emit(f"*{kind}(*struct#1,i64)", src, f"{offset}:i64")
            value = helper.emit(f"{kind}(*{kind})", address)
            if offset < 16:
                shift = helper.emit("u64(u64)", "off#53:u64")
                value = f"add:u64({value},{shift})"
        helper.emit(f"void(*{kind},{kind})", destination, value)
    return [
        "holdfast_span_slice#56 compartment#48 void default",
        "parameters out#44:*struct#1 s#48:*struct#1 off#53:u64 count#54:u64",
        "temporaries " + " ".join(reversed(helper.temps)),
        *helper.nodes,
    ]


def _publication() -> list[str]:
    body = _Block(94, 133, 489)
    for offset, value in ((0, 1), (4, 0)):
        out = body.emit("*struct#11(*struct#11)", "out#44:*struct#11", seq=3)
        flag = body.emit("*i32(*struct#11,i64)", out, f"{offset}:i64")
        body.emit("void(*i32,i32)", flag, f"{value}:i32")

    def record(seq: int) -> str:
        out = body.emit("*struct#11(*struct#11)", "out#44:*struct#11", seq=seq)
        return body.emit("*struct#8(*struct#11,i64)", out, "8:i64")

    count = body.emit("*u64(*struct#8,i64)", record(4), "0:i64")
    size = body.emit("u64(u64)", "payloadLen#74:u64", seq=1)
    body.emit("void(*u64,u64)", count, size)
    view = body.emit("*struct#1(*struct#8,i64)", record(6), "8:i64")
    target = body.emit("*struct#1(*struct#1)", view)
    src = body.emit("*struct#1(*struct#1)", "dst#61:*struct#1", seq=1)
    size = body.emit("u64(u64)", "payloadLen#74:u64")
    body.nodes.append(f"call holdfast_span_slice#56 void(*struct#1,*struct#1,u64,u64) {target} {src} 4:u64 {size}")
    view = body.emit("*struct#1(*struct#8,i64)", record(5), "8:i64")
    permission = body.emit("*i32(*struct#1,i64)", view, "32:i64")
    body.emit("void(*i32,i32)", permission, "0:i32")
    return ["publication", *body.nodes, "return"]


NODES = (*_slice(), *_publication())


def _manifest() -> Record:
    operations = []
    for owner, numbers in ((56, range(1, 37)), (94, range(133, 155))):
        for index in numbers:
            effects = ["pure"]
            if index in (2, 4, 9, 11, 16, 20, 22, 26, 28, 32, 34, 134, 137, 140, 141, 145, 146, 151, 152, 153):
                args, result = ["Cap", "I64"], ["Cap"]
                operation = {"name": "advance"}
            elif index == 147:
                args, result = ["Cap"], ["Cap"]
                operation = {"name": "address"}
            elif index in (5, 12, 23, 29, 35):
                kind, width = ("I64", 8) if index < 18 else ("I32", 4)
                args, result = ["Cap"], [kind]
                operation = {"name": "load", "payload_kind": kind, "width": width, "extension": "none"}
                effects = ["memory_read"]
            elif index in (7, 14, 18, 24, 30, 36, 135, 138, 143, 154):
                kind, width = ("I64", 8) if index in (7, 14, 18, 143) else ("I32", 4)
                args, result = ["Cap", kind], []
                operation = {"name": "store", "payload_kind": kind, "width": width}
                effects = ["memory_write"]
            else:
                kind = "I64" if index in (6, 13, 17, 142, 149) else "Cap"
                args, result = [kind], [kind]
                operation = {"name": "move", "payload_kind": kind}
            operations.append({
                "token": f"__vos_typed_{owner}_{index}", "function_id": owner, "operation_id": index,
                "operation": operation, "parameter_kinds": args, "result_kind": result,
                "ordered_effects": effects, "parameter_handle_ids": [[] for _ in args], "result_handle_id": [],
            })
    return {"operations": operations}


_RAW = ("\n".join(NODES) + "\n").encode("ascii")


def _observations() -> None:
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        path = work / "observed/packet-publish.txt"
        path.parent.mkdir()
        proof = (TOOLS / "toolchain/PacketClightPublish.v").read_bytes()
        with patch.object(packet_clight_representation, "_unit", return_value={}) as replay:
            for changed in (
                _RAW[:-1], _RAW + b"return\n", _RAW.replace(b"seq\nseq\n", b"seq\n", 1),
                _RAW.replace(b"count#54:u64", b"off#53:u64", 1),
                _RAW.replace(b"void(*u64,u64)", b"void(*u64,i64)", 1),
                _RAW.replace(b"slice#56 void", b"slice#57 void"),
                _RAW.replace(b" 4:u64 ", b" 5:u64 "),
                _RAW.replace(b"dst#61", b"pkt#64"),
                _RAW.replace(b"505:*struct#1 32:i64", b"505:*struct#1 28:i64"),
                _RAW.replace(b"506:*i32 0:i32", b"506:*i32 1:i32"),
            ):
                path.write_bytes(changed)
                with raises(ValueError, msg="accepted changed slice or successful publication"):
                    packet_clight_publish.qualify(work, proof, _manifest())
            replay.assert_not_called()
            path.write_bytes(_RAW)
            report = packet_clight_publish.qualify(work, proof, _manifest())
            replay.assert_called_once()
        _, name, unit, axioms, shift, permission = replay.call_args.args
        ops, binding = packet_clight_publish.observed_equality(_RAW, _manifest())
        ensure(name == "PacketClightPublish.v" and unit == proof + binding.encode(),
               "the published proof must use the exact Q39 observation")
        for old, changed, failure in (shift, permission):
            ensure(unit.count(old.encode()) == 1 and failure in changed and changed != old,
                   "a publication mutation must select one site and name its changed operand")
        ensure("Int64.repr 5" in shift[1] and "492%positive" in permission[1],
               "missing shifted slice or redirected write permission control")
        ensure(axioms == {
            "observed_slice": (), "observed_publication": (), "observed_publication_ops": (),
            "publication_types": packet_clight._USED,
            "slice_contract": packet_clight_representation._CALL_ASSUMPTIONS,
            "published_result": packet_clight._USED,
            "success_return": packet_clight_representation._CALL_ASSUMPTIONS,
            "framing_to_success": packet_clight_representation._CALL_ASSUMPTIONS,
        }, "unexpected publication theorem inventory")
        ensure(report["nodes_sha256"] == _DIGEST and report["nodes"] == list(NODES)
               and report["additional_operations"] == ops and report["slice_execution_proved"] is True
               and report["publication_from_copy_exit_proved"] is True
               and report["external_call_laws_proved"] is False,
               "publication must leave external laws open and bind the complete observation")


def _binding() -> None:
    ops, binding = packet_clight_publish.observed_equality(_RAW, _manifest())
    ensure(len(ops) == 58 and binding.count("Sbuiltin ") == 58 and binding.count("Sbuiltin None") == 10
           and binding.count("Scall None") == 1 and binding.count("Evar 56%positive") == 1
           and ops[-1]["primitive"] == "StoreFlag" and ops[-8]["primitive"] == "Address",
           "missing field store, address operation or call to the slice helper")
    for index, fields in (
        (1, {"parameter_kinds": ["I64", "Cap"]}), (4, {"ordered_effects": ["pure"]}),
        (6, {"operation": {"name": "store", "width": 4, "payload_kind": "I64"}}),
        (12, {"function_id": 94}), (17, {"operation_id": 17}),
        (22, {"result_handle_id": [1]}), (35, {"result_kind": ["I32"]}),
        (37, {"token": "__vos_typed_94_133"}), (-8, {"function_id": 56}),
        (-1, {"operation": {"name": "store", "payload_kind": "I32", "width": 1}}),
        (-1, {"parameter_handle_ids": [[]]}), (-1, {"ordered_effects": ["memory_read"]}),
    ):
        manifest = _manifest()
        cast("list[Record]", manifest["operations"])[index].update(fields)
        with raises(ValueError, msg="accepted malformed publication operation"):
            packet_clight_publish.observed_equality(_RAW, manifest)
    manifest = _manifest()
    cast("list[Record]", manifest["operations"])[-8]["operation"] = {"name": "move", "payload_kind": "Cap"}
    _, changed = packet_clight_publish.observed_equality(_RAW, manifest)
    ensure(changed == binding.replace('("__vos_typed_94_147", Address)', '("__vos_typed_94_147", Ptr)')
           and changed != binding, "same-signature address substitution must reach the kernel equality")


def cases() -> list[Case]:
    return [
        Case("Clight successful return binds the slice and freezes the destination view", _observations),
        Case("Clight publication binds helper operations, typed arguments and field stores", _binding),
    ]
