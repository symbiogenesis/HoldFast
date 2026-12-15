# SPDX-License-Identifier: Apache-2.0
"""Independent controls for the [checksum caller fragment](../toolchain/packet_clight_caller.py)."""

import tempfile
from copy import deepcopy
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from tests.test_holdfast_packet_clight_reader import _input
from toolchain import (
    packet_clight_caller,
    packet_clight_dump,
    packet_clight_nodes,
    packet_clight_reader,
)
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]


def _fixture() -> tuple[bytes, Record]:
    """Extend the synthetic reader with the remaining checksum registers, cast and byte moves."""
    dump, manifest = _input()
    dump = dump.replace(b"__vos_typed_81_9", b"__vos_typed_81_11")
    increment = b"  register unsigned long long $__vos_typed_81_11_result;\n"
    dump = dump.replace(increment, b"  register unsigned char $__vos_typed_81_12_result;\n" + increment
                        + b"  register unsigned char $__vos_typed_81_10_result;\n"
                        + b"  register unsigned char $__vos_typed_81_9_result;\n")
    dump = dump.replace(b"  register unsigned long long $i;\n",
                        b"  register unsigned char $acc;\n  register unsigned long long $i;\n"
                        b"  register unsigned char $holdfast_eval_0;\n")
    dump = dump.replace(b"($121);", b"""($121);
      $holdfast_eval_0 = (unsigned char) $__vos_typed_81_8_result;
      $__vos_typed_81_9_result = builtin builtin "__vos_typed_81_9"($acc);
      $__vos_typed_81_10_result = builtin builtin "__vos_typed_81_10"($holdfast_eval_0);""")
    dump = dump.replace(b"return $__vos_typed_81_8_result;",
                        b'$__vos_typed_81_12_result = builtin builtin "__vos_typed_81_12"($acc);\n'
                        b"  return $__vos_typed_81_12_result;")
    functions = cast("list[Record]", manifest["functions"])
    values = cast("list[Record]", functions[1]["values"])
    byte: Record = {"kind": "I32", "handle_id": []}
    values[4:5] = [byte.copy(), values[4], byte.copy(), byte.copy()]
    values[-2:-1] = [byte.copy(), values[-2], byte.copy()]
    for row, ident in zip(values, [43, 64, 78, 74, *range(368, 356, -1), 79, 45, 80, 121], strict=True):
        row["value_id"] = ident
    validator = cast("list[Record]", functions[2]["values"])
    validator[3]["value_id"], validator[-8]["value_id"], validator[-7]["value_id"] = 64, 78, 74
    operations = cast("list[Record]", manifest["operations"])
    move = operations[14]
    operations[15:16] = [move.copy(), move.copy(), operations[15], move.copy()]
    for number, row in enumerate(operations[15:19], 9):
        token = f"__vos_typed_81_{number}"
        row.update(token=token, label=token + "_site", operation_id=number)
    return dump, manifest


def _declarations() -> None:
    dump, manifest = _fixture()
    packet_clight_caller._declarations(dump, manifest)
    for index, ident in ((1, 65), (3, 45), (5, 370), (17, 45.0), (18, 79), (19, 120)):
        changed = deepcopy(manifest)
        function = cast("list[Record]", changed["functions"])[1]
        cast("list[Record]", function["values"])[index]["value_id"] = ident
        with raises(ValueError, msg=f"changed checksum identifier {index}"):
            packet_clight_caller._declarations(dump, changed)
    for old, new in (
        (b"register unsigned char $acc", b"register int $acc"),
        (b"$holdfast_eval_0 =", b"$acc ="),
        (b"(unsigned char) $__vos_typed_81_8_result", b"(unsigned char) $121"),
        (b"(unsigned char) $__vos_typed_81_8_result", b"$__vos_typed_81_8_result"),
    ):
        with raises(ValueError, msg="changed checksum result cast or register"):
            packet_clight_caller._declarations(dump.replace(old, new), manifest)


def _observations() -> None:
    dump, manifest = _fixture()
    temps = packet_clight_dump.typed_temporaries(dump, manifest)
    sites = packet_clight_dump.addition_sites(dump)
    raw = ("\n".join(packet_clight_caller.NODES) + "\n").encode("ascii")
    digest = "fd2b390ae352b963bb8f6381b0d633e033b89bfd30146a4ec8ccb0214ac1ae1e"
    ensure(sha256_bytes(raw) == digest, "unexpected checksum branch observation")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        observed = work / "observed"
        observed.mkdir()
        reader = observed / "packet-reader.txt"
        reader.write_bytes(("\n".join(packet_clight_reader.NODES) + "\n").encode("ascii"))

        def run(data: bytes) -> Record:
            (observed / "packet-caller.txt").write_bytes(data)
            with patch.object(packet_clight_nodes, "observe", return_value={"span_tag": 1}) as launch:
                report = packet_clight_caller.observe(work, work / "ccomp", b"observer", sites, dump, temps, {},
                                                      manifest=manifest)
                launch.assert_called_once_with(work, work / "ccomp", b"observer", sites, dump, temps, {})
            return report

        report = run(raw)
        ensure(report["caller"] == {
            "nodes": list(packet_clight_caller.NODES), "nodes_sha256": digest,
            "refused_observations": ["duplicate_reader", "caller_locals", "argument_source", "argument_type",
                                     "move_token", "call_result", "cast_destination", "cast_source", "sequence_tree"],
        } and "reader" in report, "missing caller evidence")
        for changed in (raw[:-1], raw + b"\x00", raw.replace(b"compartment#48", b"compartment#49"),
                        raw.replace(b"guard lt", b"guard gt"), raw.replace(b"call 121", b"call 122"),
                        raw.replace(b"set 80 cast:u8", b"set 80 cast:u64")):
            with raises(ValueError, msg="changed or incomplete checksum observation"):
                run(changed)
        reader.write_bytes(reader.read_bytes().replace(b"call #121", b"call #120"))
        with raises(ValueError, msg="detached reader call"):
            run(raw)


def _binding() -> None:
    nodes = list(packet_clight_caller.NODES)
    binding = packet_clight_caller.observed_equality(nodes)
    ensure(binding.count("(Ssequence ") == 6 and binding.count("(Sbuiltin ") == 4
           and binding.count("Etempvar 45%positive (Tlong Unsigned noattr)") == 1
           and "read_site) (Ssequence (Sbuiltin (Some 364%positive)" in binding
           and "(Sset 80%positive (Ecast (Etempvar 364%positive" in binding,
           "caller binding lost a move, call or assignment")
    ensure("mkfunction cp (Tint I8 Unsigned noattr) cc_default [(43%positive," in binding
           and "[] [(368%positive," in binding and "(121%positive, (Tint I8 Unsigned noattr))] body" in binding
           and "Sifthenelse (Ebinop Olt (Etempvar 359%positive" in binding
           and "(Etempvar 360%positive (Tlong Unsigned noattr)) type_int32s)" in binding
           and "(Ssequence checksum_fragment tail) Sskip" in binding, "wrong caller declarations or guard")
    for old, new in (("call 121", "call 120"), ("i#45", "payloadLen#74"), ("(364,80)", "(80,364)")):
        with raises(ValueError, msg="unreviewed caller binding"):
            packet_clight_caller.observed_equality([line.replace(old, new) for line in nodes])


def cases() -> list[Case]:
    return [
        Case("Clight checksum caller joins typed declarations and the returned byte cast", _declarations),
        Case("Clight checksum caller checks the selected branch with the reader observation", _observations),
        Case("Clight checksum caller preserves the binary tree around the read site in Rocq", _binding),
    ]
