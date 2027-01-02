# SPDX-License-Identifier: Apache-2.0
"""Controls for the [checksum loop](../toolchain/packet_clight_loop.py)."""

from copy import deepcopy
from pathlib import Path
from threading import Barrier
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from tests.test_holdfast_packet_clight_caller import _fixture
from toolchain import packet_clight, packet_clight_loop, packet_clight_representation
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]


def _observations() -> None:
    raw = ("\n".join(packet_clight_loop.NODES) + "\n").encode("ascii")
    with temporary_directory() as work:
        path = work / "observed/packet-loop.txt"
        path.parent.mkdir()
        path.write_bytes(raw)
        report = packet_clight_loop.observe(work)
        ensure(report["nodes_sha256"] == sha256_bytes(raw) and report["refused_observations"] == [
            "seed", "loop_bound", "exit", "selected_byte", "xor", "increment", "result",
        ], "checksum observation missed a substitution")
        for bad in (raw[:-1], raw + b"skip\n", raw.replace(b"loop\n", b"seq\n"),
                    raw.replace(b"set 45 0", b"set 45 1"), raw.replace(b"read 121", b"read 120"),
                    raw.replace(b"cast:u32", b"cast:i32"), raw.replace(b"move 368", b"move 365")):
            path.write_bytes(bad)
            with raises(ValueError, msg="changed checksum body"):
                packet_clight_loop.observe(work)


def _binding() -> None:
    nodes = list(packet_clight_loop.NODES)
    binding = packet_clight_loop.observed_equality(nodes)
    ensure(binding.count("(Sloop ") == 1 and binding.count("(Sbuiltin ") == 12
           and binding.count("Ebinop Oxor") == 2 and binding.count("Ebinop Olt") == 2
           and binding.count("read_site") == 1 and binding.count("(Sset 79%positive") == 2
           and "Sskip Sbreak" in binding and "Econst_int (Int.repr 1%Z) type_int32s" in binding
           and "Sreturn (Some (Etempvar 368%positive" in binding, "incomplete checksum loop binding")
    _, manifest = _fixture()
    moves, dispatch = packet_clight_loop.observed_moves(manifest)
    ensure([move["primitive"] for move in moves] == [
        "Move32", "Move64", "Move64", "Move64", "Move32", "Move32", "Move64", "Move32",
    ] and dispatch.count("typed_builtin") == 8, "incorrect loop moves")
    for index, fields in ((7, {"token": "__vos_typed_81_2"}), (8, {"operation_id": 1}),
                          (9, {"function_id": 50}), (10, {"ordered_effects": ["memory_read"]}),
                          (15, {"parameter_kinds": ["I64"]}), (16, {"result_kind": ["I64"]}),
                          (17, {"result_kind": ["I32"]}), (18, {"operation": None})):
        changed = deepcopy(manifest)
        cast("list[Record]", changed["operations"])[index].update(fields)
        with raises(ValueError, msg="changed typed checksum move"):
            packet_clight_loop.observed_moves(changed)
    digest = sha256_bytes(("\n".join(nodes) + "\n").encode("ascii"))
    with temporary_directory() as work, patch.object(packet_clight_representation, "_unit",
                                                     return_value={}) as replay:
        for lines, sha in ((nodes, "0" * 64), (nodes[:-1], digest)):
            with raises(ValueError, msg="unbound checksum loop"):
                packet_clight_representation._loop(work, b"proof", {"nodes": lines, "nodes_sha256": sha}, manifest)
        replay.assert_not_called()
        report = packet_clight_representation._loop(work, b"proof", {"nodes": nodes, "nodes_sha256": digest}, manifest)
        _, name, unit, axioms, control = replay.call_args.args
        ensure(name == "PacketClightLoop.v" and unit == b"proof" + (binding + dispatch).encode(),
               "wrong checksum loop proof unit")
        ensure({key: len(items) for key, items in axioms.items()} == {
            "observed_loop": 0, "observed_moves": 0, "loop_operation_types": 5, "checksum_loop": 7,
        }, "incorrect assumption or theorem inventory")
        ensure(binding.count(control[0]) == 1 and control[1] not in binding, "wrong checksum seed control")
        ensure(report["whole_loop_proved"] is True and report["external_call_laws_proved"] is False,
               "conditional proof lost its external premises")


def _recursive_check() -> None:
    modules = ["PacketClight", "PacketClightMemory", "PacketClightRead", "PacketClightLink", "PacketClightCaller"]
    reports: dict[str, Record] = {name: {} for name in modules}
    whole: Record = {}
    with temporary_directory() as work, patch.object(packet_clight, "_context", return_value=["a"]) as audit:
        packet_clight_representation._audit(work, reports, whole)
        roots = [*modules, "PacketClightLoop"]
        audit.assert_called_once_with(work, roots)
        ensure(whole == {"checked_modules": roots, "context_axioms": ["a"]}, "missing aggregate context")
        audit.reset_mock()
        packet_clight_representation._audit(work, reports, None)
        ensure(audit.call_count == len(modules) and all(r["context_axioms"] == ["a"] for r in reports.values()),
               "legacy standalone contexts changed")
        audit.side_effect = ValueError("unexpected context")
        with raises(ValueError, msg="failed recursive audit"):
            packet_clight_representation._audit(work, reports, {})


def _concurrent_contexts() -> None:
    roots = ("first", "second", "third")
    reports: dict[str, Record] = {module: {} for module in roots}
    with temporary_directory() as work:
        def check(directory: Path, modules: list[str]) -> list[str]:
            ensure(directory == work and len(modules) == 1, "mixed standalone roots")
            waiting.wait(timeout=10)
            if fail:
                raise ValueError(modules[0])
            return modules

        with (patch.object(packet_clight_representation.os, "process_cpu_count", return_value=12),
              patch.object(packet_clight.rocq_cache, "cache_disabled", return_value=False),
              patch.object(packet_clight, "_context", side_effect=check)):
            waiting = Barrier(3)
            fail = False
            packet_clight_representation._audit(work, reports, None)
            ensure(all(report == {"context_axioms": [name]} for name, report in reports.items()),
                   "kernel results changed order")
            fail = True
            try:
                packet_clight_representation._audit(work, reports, None)
            except ValueError as error:
                ensure(str(error) == "first", "wrong standalone failure")
            else:
                raise AssertionError("missing standalone failure")


def cases() -> list[Case]:
    return [
        Case("Clight standalone contexts overlap and retain root order", _concurrent_contexts),
        Case("Clight loop checks every observed statement and refuses edited guards and updates", _observations),
        Case("Clight loop binds the complete computation and typed operations", _binding),
        Case("Clight loop audits the six proof roots together and propagates refusal", _recursive_check),
    ]
