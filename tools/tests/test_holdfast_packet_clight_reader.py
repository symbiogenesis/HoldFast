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
    for number, op in enumerate(cast("list[Record]", manifest["operations"])[:7], 1):
        token = f"__vos_typed_50_{number}"
        op.update(function_id=50, token=token, label=token + "_site")
    return dump.replace(b"__vos_typed_11_", b"__vos_typed_50_"), manifest


def _declarations() -> None:
    dump, manifest = _input()
    temps = packet_clight_dump.typed_temporaries(dump, manifest)
    packet_clight_reader._declarations(dump, manifest, temps)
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
    ensure(sha256_bytes(raw) == "fa3b85b720eeea0385720b9346a01fd1ba5f8478ddef591ed2c58a0dbd413abe",
           "the reviewed reader projection changed")
    for old, new in (
        (b"u8 default", b"u8 variadic"), (b"compartment#48", b"compartment#49"),
        (b"backing#43", b"backing#42"), (b"builtin 205", b"builtin 206"),
        (b"*u64(*struct#1,i64)", b"*u64(*struct#1,u64)"),
        (b"builtin 206 __vos_typed_50_7", b"builtin 206 __vos_typed_50_6"),
        (b"return __vos_typed_50_7", b"return __vos_typed_50_5"),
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
            "refused_observations": ["sequence_tree", "cursor_field", "index_move", "read_signature", "return_temporary"],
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
