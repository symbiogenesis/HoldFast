# SPDX-License-Identifier: Apache-2.0
"""Controls for the [complete packet reader](../toolchain/packet_clight_reader.py)."""

import tempfile
from copy import deepcopy
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from tests.test_holdfast_packet_clight_dump import _typed_input
from toolchain import packet_clight_dump, packet_clight_nodes, packet_clight_reader
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]


def _input() -> tuple[bytes, Record]:
    """Give the [synthetic dump](test_holdfast_packet_clight_dump.py) the packet reader's exact identifiers."""
    dump, manifest = _typed_input()
    functions = cast("list[Record]", manifest["functions"])
    functions[0].update(function_id=50, compartment_id=48)
    values = cast("list[Record]", functions[0]["values"])
    for value, ident in zip(values, [43, 48, 49, 206, 205, 204, 203, 202, 201, 200], strict=True):
        value["value_id"] = ident
    for fn in functions[1:3]:
        cast("list[Record]", fn["values"])[0]["value_id"] = 43
    operations = cast("list[Record]", manifest["operations"])
    for number, op in enumerate(operations[:7], 1):
        token = f"__vos_typed_50_{number}"
        op.update(function_id=50, token=token, label=token + "_site")
    # Add the two byte moves around the selected region of the checksum fixture.
    checksum = functions[1]
    checksum.update(function_id=81, compartment_id=48)
    values = cast("list[Record]", checksum["values"])
    values[-1]["value_id"] = 121
    byte: Record = {"kind": "I32", "handle_id": []}
    values.insert(5, byte.copy())
    values.insert(12, byte.copy())
    for index, value in enumerate(reversed(values[4:13]), 357):
        value["value_id"] = index
    dump = dump.replace(b"__vos_typed_11_", b"__vos_typed_50_").replace(b"$42", b"$121")
    for old, new in enumerate((2, 3, 4, 5, 6, 7, 9), 1):
        dump = dump.replace(f"__vos_typed_22_{old}".encode(), f"__vos_typed_81_{new}".encode())
    for number, before in ((1, 2), (8, 9)):
        decl = b"  register unsigned long long $__vos_typed_81_" + str(before).encode() + b"_result;\n"
        dump = dump.replace(decl, decl + f"  register unsigned char $__vos_typed_81_{number}_result;\n".encode())
        operations.insert(6 + number, {
            "operation": {"name": "move", "payload_kind": "I32"}, "ordered_effects": ["pure"],
            "parameter_kinds": ["I32"], "result_kind": ["I32"], "parameter_handle_ids": [[]], "result_handle_id": [],
        })
    for number, op in enumerate(operations[7:16], 1):
        token = f"__vos_typed_81_{number}"
        op.update(function_id=81, operation_id=number, token=token, label=token + "_site")
    dump = dump.replace(b"$i = 0LLU;",
                        b'$__vos_typed_81_1_result = builtin builtin "__vos_typed_81_1"($rawLen);\n  $i = 0LLU;')
    call_end = b"$__vos_typed_81_7_result);"
    dump = dump.replace(call_end, call_end + b'\n      $__vos_typed_81_8_result = builtin builtin "__vos_typed_81_8"($121);')
    return dump.replace(b"return $121;", b"return $__vos_typed_81_8_result;"), manifest


def _declarations() -> None:
    dump, manifest = _input()
    temps = packet_clight_dump.typed_temporaries(dump, manifest)
    packet_clight_reader._declarations(dump, manifest, temps)
    for table, index, changes in (
        ("functions", 1, {"compartment_id": 47}), ("functions", 1, {"function_id": 82}),
        ("operations", 14, {"ordered_effects": ["memory_read"]}),
    ):
        changed = deepcopy(manifest)
        cast("list[Record]", changed[table])[index].update(changes)
        with raises(ValueError, msg=f"changed caller {changes}"):
            packet_clight_reader._declarations(dump, changed, temps)
    for old, new in ((b"($121)", b"($rawLen)"), (b"$121 =", b"$rawLen =")):
        with raises(ValueError, msg="changed checksum result"):
            packet_clight_reader._declarations(dump.replace(old, new), manifest, temps)
    for key, value in (("compartment_id", 49), ("compartment_id", 48.0), ("function_id", 51)):
        changed = deepcopy(manifest)
        cast("list[Record]", changed["functions"])[0][key] = value
        with raises(ValueError, msg=f"changed {key}"):
            packet_clight_reader._declarations(dump, changed, temps)
    for index, ident in ((1, 501), (2, 502), (3, 207), (9, 199)):
        changed = deepcopy(manifest)
        function = cast("list[Record]", changed["functions"])[0]
        cast("list[Record]", function["values"])[index]["value_id"] = ident
        # Even a consistent renumbering in the report and manifest must fail.
        altered = packet_clight_dump.typed_temporaries(dump, changed)
        with raises(ValueError, msg=f"renumbered value {index}"):
            packet_clight_reader._declarations(dump, changed, altered)
    temps["$__vos_typed_50_7_result"]["value_id"] = 207
    with raises(ValueError, msg="detached temporary inventory"):
        packet_clight_reader._declarations(dump, manifest, temps)


def _observations() -> None:
    raw = ("\n".join(packet_clight_reader.NODES) + "\n").encode("ascii")
    ensure(sha256_bytes(raw) == "81b234d1027894e91187fed841adbe3db3a4d606affa698de3b734e8a8ddf359",
           "the reviewed reader projection changed")
    for old, new in (
        (b"u8 default", b"u8 variadic"), (b"compartment#48", b"compartment#49"),
        (b"backing#43", b"backing#42"), (b"builtin 205", b"builtin 206"),
        (b"*u64(*struct#1,i64)", b"*u64(*struct#1,u64)"),
        (b"builtin 206 __vos_typed_50_7", b"builtin 206 __vos_typed_50_6"),
        (b"return __vos_typed_50_7", b"return __vos_typed_50_5"),
        (b"call #121:u8", b"call #120:u8"), (b"ComputePacketChecksum#81", b"ComputePacketChecksum#82"),
        (b"next builtin 364", b"next builtin 365"), (b"call #121:u8", b"call #121:i32"),
    ):
        with raises(ValueError, msg=f"modified reader {old!r}"):
            packet_clight_reader._check(raw.replace(old, new, 1))
    dump, manifest = _input()
    sites = packet_clight_dump.addition_sites(dump)
    temps = packet_clight_dump.typed_temporaries(dump, manifest)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "observed").mkdir()
        path = work / "observed/packet-reader.txt"

        def run(data: bytes, tag: int = 1) -> Record:
            path.write_bytes(data)
            with patch.object(packet_clight_nodes, "observe", return_value={"span_tag": tag}) as launch:
                report = packet_clight_reader.observe(work, work / "ccomp", b"observer", sites, dump, temps, {},
                                                      manifest=manifest)
                launch.assert_called_once_with(work, work / "ccomp", b"observer", sites, dump, temps, {})
            return report

        ensure(run(raw)["reader"] == {
            "nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": ["sequence_tree", "cursor_field", "index_move", "read_signature",
                                     "return_temporary", "call_result", "caller_compartment", "result_move"],
        }, "wrong reader report")
        for changed in (raw[:-1], raw + b"\x00", raw * 2, raw.replace(b"\n", b"\r\n")):
            with raises(ValueError, msg="unexpected packet reader bytes"):
                run(changed)
        with raises(ValueError, msg="different structure tag in the expression replay"):
            run(raw, 2)


def cases() -> list[Case]:
    return [
        Case("Clight reader binds parameter, compartment and operation identifiers to the manifest", _declarations),
        Case("Clight reader checks every builtin, return and sequence node in the observed function", _observations),
    ]
