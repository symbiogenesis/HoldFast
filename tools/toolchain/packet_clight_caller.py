# SPDX-License-Identifier: Apache-2.0
"""Check the selected [checksum branch](PacketCaller.ml) around the [reader call](packet_clight_reader.py)."""

import re
from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight_binding, packet_clight_dump, packet_clight_reader
from toolchain.hashing import read_bounded, sha256_bytes

type Record = dict[str, object]

NODES: Final = (
    "ComputePacketChecksum#81 compartment#48 u8 default locals 0",
    "definitions holdfast_span_read#50 1 ComputePacketChecksum#81 1",
    "parameters backing#43:*u8 pkt#64:*struct#1 rawLen#78:u8 payloadLen#74:u64",
    "temporaries __vos_typed_81_12_result#368:u8 __vos_typed_81_11_result#367:u64 "
    "__vos_typed_81_10_result#366:u8 __vos_typed_81_9_result#365:u8 __vos_typed_81_8_result#364:u8 "
    "__vos_typed_81_7_result#363:u64 __vos_typed_81_6_result#362:*struct#1 __vos_typed_81_5_result#361:*u8 "
    "__vos_typed_81_4_result#360:u64 __vos_typed_81_3_result#359:u64 __vos_typed_81_2_result#358:u64 "
    "__vos_typed_81_1_result#357:u8 acc#79:u8 i#45:u64 holdfast_eval_0#80:u8 $121#121:u8",
    "guard lt:i32(__vos_typed_81_3_result#359:u64,__vos_typed_81_4_result#360:u64)",
    "builtin 361 __vos_typed_81_5 *u8(*u8) backing#43:*u8",
    "builtin 362 __vos_typed_81_6 *struct#1(*struct#1) pkt#64:*struct#1",
    "builtin 363 __vos_typed_81_7 u64(u64) i#45:u64",
    "call 121 holdfast_span_read#50",
    "builtin 364 __vos_typed_81_8 u8(u8) $121#121:u8",
    "set 80 cast:u8(__vos_typed_81_8_result#364:u8)",
    "body (((361,(362,363)),call),(364,80))",
)
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")
_TYPES: Final = {
    "unsigned char *": "*u8", "struct holdfast_span_byte *": "*struct#1",
    "unsigned char": "u8", "unsigned long long": "u64",
}


def _declarations(dump: bytes, manifest: Record) -> None:
    """Join all caller declarations in printed order to the typed manifest and internal projection."""
    _, (_, checksum, _) = packet_clight_dump._parse(dump)
    caller, = (row for row in packet_clight_dump._records(manifest, "functions") if row.get("name") == checksum.name)
    values = packet_clight_dump._records(caller, "values")
    registers = [(name if name[1:].isdigit() else name[1:], ty) for name, ty in checksum.types.items()]
    declarations = [*checksum.parameters.items(), *registers]
    for (name, ty), row, node in zip(declarations, values, NODES[2].split()[1:] + NODES[3].split()[1:], strict=True):
        ident = packet_clight_dump._identifier(row, "value_id")
        if node != f"{name}#{ident}:{_TYPES.get(ty)}":
            raise ValueError(f"checksum declaration differs for {name}")
    move = checksum.builtin("unsigned char", "$121")
    checksum.expect("$holdfast_eval_0", "=", "(", "unsigned", "char", ")", move, ";")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal checksum branch differs from the checked statement tree")


def _controls(raw: bytes) -> list[str]:
    """Keep the original reader observation and the printed function fixed."""
    refused = []
    for label, old, new in (
        ("duplicate_reader", b"holdfast_span_read#50 1", b"holdfast_span_read#50 2"),
        ("caller_locals", b"locals 0", b"locals 1"),
        ("argument_source", b"u64(u64) i#45", b"u64(u64) payloadLen#74"),
        ("argument_type", b"*u8(*u8) backing", b"*u8(*u64) backing"),
        ("move_token", b"361 __vos_typed_81_5", b"361 __vos_typed_81_6"),
        ("call_result", b"call 121", b"call 120"),
        ("cast_destination", b"set 80", b"set 79"),
        ("cast_source", b"cast:u8(__vos_typed_81_8_result#364", b"cast:u8(__vos_typed_81_9_result#365"),
        ("sequence_tree", b"(361,(362,363))", b"((361,362),363)"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"checksum caller control passed unexpectedly: {label}")
    return refused


def observe(work: Path, compiler: Path, observer: bytes, sites: list[Record], dump: bytes,
            temps: dict[str, Record], typed_record: Record, *, manifest: Record) -> Record:
    """Check the caller, helper and operand nodes from one instrumented compiler run."""
    _declarations(dump, manifest)
    report = packet_clight_reader.observe(work, compiler, observer, sites, dump, temps, typed_record,
                                          manifest=manifest)
    with packet_bundle.subject(work / "observed", "packet-caller.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    report["caller"] = {
        "nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
        "refused_observations": _controls(raw),
    }
    return report


def observed_equality(nodes: list[str]) -> str:
    """Reconstruct the binary sequence around the [checked call](PacketClightRead.v#read_site)."""
    if tuple(nodes) != NODES:
        raise ValueError("unexpected checksum caller observation")
    # The unique call has its own equality in the [reader binding](packet_clight_binding.py).
    statements = {"call": "read_site"}
    for line in nodes[5:-2]:
        if line.startswith("builtin "):
            _, dest, name, signature, arg = line.split()
            result, types = packet_clight_binding._signature(signature)
            ef = f'(EF_builtin "{name}" (signature_of_type {types} {result} cc_default))'
            expr = packet_clight_binding._expression(arg)
            statements[dest] = f"(Sbuiltin (Some {int(dest)}%positive) {ef} {types} [{expr}])"
    _, dest, value = nodes[-2].split()
    statements[dest] = f"(Sset {int(dest)}%positive {packet_clight_binding._expression(value)})"
    tree = nodes[-1].split()[1].replace("(", "(Ssequence ").replace(",", " ")
    code = re.sub(r"[0-9]+|call", lambda m: statements[m[0]], tree)
    result_type = packet_clight_binding._TYPES[nodes[0].split()[2]]
    params, temps = (packet_clight_binding._declarations(line) for line in nodes[2:4])
    left, right = nodes[4].removeprefix("guard lt:i32(").removesuffix(")").split(",")
    guard = f"(Ebinop Olt {packet_clight_binding._expression(left)} {packet_clight_binding._expression(right)} type_int32s)"
    return f"""
Theorem observed_caller :
  checksum_fragment = {code} /\\
  (forall cp body, checksum_function cp body =
    mkfunction cp {result_type} cc_default {params} [] {temps} body) /\\
  (forall tail, checksum_branch tail =
    Sifthenelse {guard} (Ssequence checksum_fragment tail) Sskip).
Proof. split; [reflexivity |]. split; intros; reflexivity. Qed.
"""


_PRIMITIVES: Final = {
    ("move", "Cap"): "MoveCap", ("move", "I64"): "Move64", ("move", "I32"): "Move32",
    ("advance", "Cap"): "Advance", ("load", "I64"): "Load64", ("load", "I32"): "Load8",
}


def operation_terms(manifest: Record, groups: tuple[tuple[int, range], ...]) -> tuple[list[Record], str]:
    """Translate selected Q39 operations into the [dispatch table](PacketClightCaller.v)."""
    operations = packet_clight_dump._records(manifest, "operations")
    selected: list[Record] = []
    terms = []
    for owner, numbers in groups:
        for number in numbers:
            token = f"__vos_typed_{owner}_{number}"
            row, = (item for item in operations if item.get("token") == token)
            if (packet_clight_dump._identifier(row, "function_id") != owner
                    or packet_clight_dump._identifier(row, "operation_id") != number):
                raise ValueError(f"wrong owner or operation number for {token}")
            operation = row.get("operation")
            result = row.get("result_kind")
            if not isinstance(operation, dict) or not isinstance(result, list) or len(result) != 1:
                raise ValueError(f"invalid typed operation for {token}")
            role, kind = str(operation.get("name")), str(result[0])
            primitive = _PRIMITIVES.get((role, kind))
            if primitive is None:
                raise ValueError(f"unsupported typed operation for {token}")
            checked = packet_clight_dump._producer(row, role, kind)
            selected.append({"token": token, "operation": checked, "primitive": primitive})
            terms.append(f'(typed_builtin "{token}" {primitive}, {primitive})')
    return selected, ";\n    ".join(terms)


def observed_operations(manifest: Record) -> tuple[list[Record], str]:
    selected, terms = operation_terms(manifest, ((50, range(1, 8)), (81, range(5, 9))))
    return selected, """
Theorem observed_operations :
  packet_operations = [""" + terms + """].
Proof. reflexivity. Qed.
"""
