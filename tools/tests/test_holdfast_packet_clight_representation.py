# SPDX-License-Identifier: Apache-2.0
"""Consumer controls for the [internal Clight replay](../toolchain/packet_clight_representation.py)."""

import tempfile
from copy import deepcopy
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packet_clight_dump import _typed_input
from tests.test_holdfast_packet_clight_reader import _input
from toolchain import (
    packet_clight_binding,
    packet_clight_caller,
    packet_clight_dump,
    packet_clight_nodes,
    packet_clight_representation,
    solver_ledger,
)
from toolchain.hashing import sha256_bytes

_NODES = (
    b"span 7 cursor:u64 base:u64 length:u64 tag:i32 perm_read:i32 perm_write:i32\n"
    b"holdfast_span_read#11 signature u8(*u8,*struct#7,u64)\n"
    b"holdfast_span_read#11 builtin __vos_typed_11_6 __vos_typed_11_1_result#1102:*u8 "
    b"mul:i64(cast:i64(add:u64(__vos_typed_11_4_result#1108:u64,__vos_typed_11_5_result#1110:u64)),1:i64)\n"
    b"ComputePacketChecksum#22 guard lt:i32(__vos_typed_22_1_result#2202:u64,4:u64)\n"
    b"ComputePacketChecksum#22 guard lt:i32(__vos_typed_22_2_result#2204:u64,__vos_typed_22_3_result#2206:u64)\n"
    b"ComputePacketChecksum#22 call holdfast_span_read#11 u8(*u8,*struct#7,u64) "
    b"__vos_typed_22_4_result#2208:*u8 __vos_typed_22_5_result#2210:*struct#7 add:u64(4:u64,__vos_typed_22_6_result#2212:u64)\n"
    b"PrepareAndValidatePacket#33 set cast:u64(__vos_typed_33_1_result#3302:u8)\n"
    b"PrepareAndValidatePacket#33 set gt:i32(__vos_typed_33_2_result#3304:u64,4:u64)\n"
    b"PrepareAndValidatePacket#33 set add:u64(4:u64,__vos_typed_33_4_result#3308:u64)\n"
    b"PrepareAndValidatePacket#33 set gt:i32(__vos_typed_33_8_result#3316:u64,__vos_typed_33_9_result#3318:u64)\n"
    b"PrepareAndValidatePacket#33 set add:u64(4:u64,__vos_typed_33_12_result#3324:u64)\n"
    b"PrepareAndValidatePacket#33 set gt:i32(__vos_typed_33_16_result#3332:u64,__vos_typed_33_17_result#3334:u64)\n"
)


def _annotations() -> None:
    dump, manifest = _typed_input()
    temps = packet_clight_dump.typed_temporaries(dump, manifest)
    names = packet_clight_nodes._operands(packet_clight_dump.addition_sites(dump), dump)
    tag, lines = packet_clight_nodes._check(_NODES, names, temps)
    ensure(tag == 7 and lines == _NODES.decode().splitlines(), "lost the compiler's actual span identity")
    ensure(packet_clight_nodes._controls(_NODES, names, temps) == [
        "signed_sum", "unsigned_displacement", "wrong_span_tag", "narrow_comparison",
    ], "missing annotation refusal")
    for old, new in (
        (b"span 7", b"span 0"), (b"span 7", b"span 4"), (b"cursor:u64", b"cursor:i64"),
        (b"perm_read", b"perm_write"), (b"signature u8", b"signature i32"),
        (b"2210:*struct#7", b"2210:*struct#8"), (b"2212:u64", b"2212:i64"),
        (b"holdfast_span_read#11", b"holdfast_span_read#12"), (b"cast:u64", b"cast:i64"),
        (b"gt:i32", b"lt:i32"), (b"3308", b"3324"), (b"1108", b"1110"),
        (b"1:i64", b"1:u64"), (b"4:u64", b"4:i64"), (b"4:u64", b"5:u64"),
    ):
        with raises(ValueError, msg=f"changed internal node {old!r}"):
            packet_clight_nodes._check(_NODES.replace(old, new, 1), names, temps)
    for changed in (_NODES[:-1], _NODES * 2, b"\n".join(reversed(_NODES.splitlines()))):
        with raises(ValueError, msg="inexact observed node inventory"):
            packet_clight_nodes._check(changed, names, temps)


def _rebuild() -> None:
    dump, manifest = _typed_input()
    temps = packet_clight_dump.typed_temporaries(dump, manifest)
    sites = packet_clight_dump.addition_sites(dump)
    evidence: dict[str, object] = {"preprocessed_sha256": sha256_bytes(b"input"),
                                   "stripped_assembly_sha256": sha256_bytes(b"asm")}
    for drift in ("", "input", "first_slice.light.c", "first_slice.s", "first_slice.i", "packet-nodes.txt", "compiler"):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            exe = work / "compiler"
            exe.write_bytes(b"probe")
            (work / "first_slice").mkdir()
            (work / "first_slice/first_slice.i").write_bytes(b"other" if drift == "input" else b"input")

            def run(argv: list[str], *, cwd: Path, exe: Path = exe, drift: str = drift, **kwargs: object) -> object:
                ensure(kwargs["env"] == {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}, "inherited compiler environment")
                ensure(argv == [str(exe), "-typed", "-dclight", "-S", "first_slice.i", "-o", "first_slice.s"],
                       "unexpected observer invocation")
                ensure((cwd / "first_slice.i").read_bytes() == b"input", "observer compiled changed input")
                ensure(len((cwd / "packet-operands.txt").read_text().split()) == 16, "wrong operand inventory")
                (cwd / "first_slice.light.c").write_bytes(dump)
                (cwd / "first_slice.s").write_bytes(b"asm")
                (cwd / "packet-nodes.txt").write_bytes(_NODES)
                if drift:
                    (exe if drift == "compiler" else cwd / drift).write_bytes(b"other")
                return packet_clight_nodes.subprocess.CompletedProcess(argv, 0)

            with (patch.object(packet_clight_nodes.packet_clight_observer, "build",
                               return_value=(exe, {"instrumented_compiler_sha256": sha256_bytes(b"probe")})),
                  patch.object(packet_clight_nodes.env, "typed_ccomp_flag", return_value="-typed"),
                  patch.object(packet_clight_nodes.subprocess, "run", side_effect=run) as launch):
                if drift:
                    with raises(ValueError, msg=f"accepted changed {drift}"):
                        packet_clight_nodes.observe(work, exe, b"visitor", sites, dump, temps, evidence)
                    if drift == "input":
                        launch.assert_not_called()
                else:
                    report = packet_clight_nodes.observe(work, exe, b"visitor", sites, dump, temps, evidence)
                    ensure(report["nodes_sha256"] == sha256_bytes(_NODES), "wrong internal node digest")


def _closure() -> None:
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        (root / "tools/toolchain").mkdir(parents=True)
        for name in ("PacketObserver.ml", "PacketClightMemory.v", "PacketReader.ml", "PacketClightRead.v",
                     "PacketCaller.ml", "PacketClightLink.v", "PacketClightCaller.v",
                     "PacketLoop.ml", "PacketClightLoop.v"):
            path = f"tools/toolchain/{name}"
            (root / path).write_bytes(b"unit")
            for closure in ({}, {path: sha256_bytes(b"other")}):
                with raises(ValueError, msg=f"uncommitted {name}"):
                    packet_clight_representation._committed(root, closure, name)
            ensure(packet_clight_representation._committed(root, {path: sha256_bytes(b"unit")}, name) == b"unit",
                   "wrong isolated compiler unit")
        (root / "ccomp").write_bytes(b"other")
        with raises(ValueError, msg="unreviewed compiler"):
            packet_clight_representation.qualify(root, root / "receipt", root / "ccomp")


def _read_binding() -> None:
    from toolchain import packet_clight_reader

    nodes = list(packet_clight_reader.NODES)
    proof = (TOOLS / "toolchain/PacketClightRead.v").read_bytes()
    binding = packet_clight_binding.observed_equality(nodes)
    ensure(not solver_ledger.ledger(proof.decode() + binding), "solver assumption in packet reader")
    ensure(binding.count("(Sbuiltin ") == 7 and binding.count("(Ssequence ") == 7
           and "(Sreturn (Some (Etempvar 206%positive" in binding
           and "Scall (Some 121%positive) (Evar 50%positive" in binding, "lost the observed helper or return")
    digest = sha256_bytes(("\n".join(nodes) + "\n").encode("ascii"))
    with tempfile.TemporaryDirectory() as temp, patch.object(packet_clight_representation, "_unit",
                                                             return_value={}) as replay:
        work = Path(temp)
        changed = [line.replace(" 0:i64", " 8:i64") for line in nodes]
        for lines, sha in ((nodes, "0" * 64), (changed, sha256_bytes(("\n".join(changed) + "\n").encode()))):
            with raises(ValueError, msg="mismatched reader allowed into the generated proof"):
                packet_clight_representation._read(work, proof, {"nodes": lines, "nodes_sha256": sha})
        replay.assert_not_called()
        report = packet_clight_representation._read(work, proof, {"nodes": nodes, "nodes_sha256": digest})
        _, name, unit, axioms, control = replay.call_args.args
        ensure(name == "PacketClightRead.v" and unit == proof + binding.encode(), "wrong reader proof replay")
        ensure({key: len(items) for key, items in axioms.items()} == {
            "observed_read": 0, "checksum_operations": 5, "reader_controls": 5, "checksum_call": 7, "checksum_site": 7,
        }, "incorrect theorem or assumption inventory")
        ensure(binding.count(control[0]) == 1 and control[1] not in binding, "wrong call substitution")
        ensure(report["nodes_sha256"] == digest and report["external_call_laws_proved"] is False,
               "conditional execution must retain its call premises")


def _operation_binding() -> None:
    _, manifest = _input()
    operations, binding = packet_clight_caller.observed_operations(manifest)
    ensure([row["primitive"] for row in operations] == [
        "MoveCap", "MoveCap", "Advance", "Load64", "Move64", "Advance", "Load8",
        "MoveCap", "MoveCap", "Move64", "Move32",
    ], "wrong interpretation of the reader or caller operations")
    ensure(binding.count("typed_builtin") == 11
           and 'typed_builtin "__vos_typed_50_4" Load64' in binding
           and 'typed_builtin "__vos_typed_50_7" Load8' in binding
           and 'typed_builtin "__vos_typed_81_7" Move64' in binding, "lost the typed operation binding")
    for index, fields in (
        (0, {"token": "__vos_typed_50_2"}), (2, {"function_id": 81}), (3, {"operation_id": 4.0}),
        (3, {"operation": {"name": "load", "payload_kind": "I64", "width": 1, "extension": "none"}}),
        (6, {"operation": {"name": "load", "payload_kind": "I32", "width": 1, "extension": "signed"}}),
        (6, {"ordered_effects": ["pure"]}), (11, {"parameter_kinds": ["I64"]}),
        (12, {"operation": None}), (13, {"result_kind": []}), (14, {"result_kind": ["Cap"]}),
    ):
        changed = deepcopy(manifest)
        cast("list[dict[str, object]]", changed["operations"])[index].update(fields)
        with raises(ValueError, msg=f"unexpected operation {fields}"):
            packet_clight_caller.observed_operations(changed)


def cases() -> list[Case]:
    return [
        Case("Clight caller dispatch checks operation kinds, widths, extensions and effects", _operation_binding),
        Case("Clight reader binding checks the observed call and separates external assumptions", _read_binding),
        Case("Clight internal types, identifiers and tag agree with the expression proofs", _annotations),
        Case("Clight observer checks compiler and artifact identity on both sides of execution", _rebuild),
        Case("Clight representation requires committed observer and memory inputs", _closure),
    ]
