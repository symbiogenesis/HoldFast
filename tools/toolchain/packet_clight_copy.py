# SPDX-License-Identifier: Apache-2.0
"""Bind the [copy loop and both call sites](PacketClightCopy.v) to the [internal observer](PacketFill.ml)."""

from pathlib import Path
from typing import Final

from toolchain import (
    packet_bundle,
    packet_clight_binding,
    packet_clight_caller,
    packet_clight_dump,
    packet_clight_fill,
    packet_clight_sites,
)
from toolchain.hashing import read_bounded, sha256_bytes

type Record = dict[str, object]

NODES: Final = (
    "holdfast_span_copy_prefix#63 compartment#48 void default",
    "parameters backing#43:*u8 dst#61:*struct#1 src#62:*struct#1 count#54:u64",
    "temporaries __vos_typed_63_17_result#322:u64 __vos_typed_63_15_result#321:u8 "
    "__vos_typed_63_14_result#320:*u8 __vos_typed_63_13_result#319:u64 __vos_typed_63_12_result#318:u64 "
    "__vos_typed_63_11_result#317:*u64 __vos_typed_63_10_result#316:*struct#1 "
    "__vos_typed_63_9_result#315:*u8 __vos_typed_63_8_result#314:*u8 __vos_typed_63_7_result#313:u64 "
    "__vos_typed_63_6_result#312:u64 __vos_typed_63_5_result#311:*u64 __vos_typed_63_4_result#310:*struct#1 "
    "__vos_typed_63_3_result#309:*u8 __vos_typed_63_2_result#308:u64 __vos_typed_63_1_result#307:u64 "
    "i#45:u64",
    "seq",
    "set i#45:u64 0:u64",
    "loop",
    "seq",
    "seq",
    "seq",
    "builtin 307 __vos_typed_63_1 u64(u64) i#45:u64",
    "builtin 308 __vos_typed_63_2 u64(u64) count#54:u64",
    "if lt:i32(__vos_typed_63_1_result#307:u64,__vos_typed_63_2_result#308:u64)",
    "skip",
    "break",
    "seq",
    "seq",
    "builtin 309 __vos_typed_63_3 *u8(*u8) backing#43:*u8",
    "seq",
    "seq",
    "seq",
    "seq",
    "builtin 310 __vos_typed_63_4 *struct#1(*struct#1) dst#61:*struct#1",
    "builtin 311 __vos_typed_63_5 *u64(*struct#1,i64) __vos_typed_63_4_result#310:*struct#1 "
    "0:i64",
    "builtin 312 __vos_typed_63_6 u64(*u64) __vos_typed_63_5_result#311:*u64",
    "builtin 313 __vos_typed_63_7 u64(u64) i#45:u64",
    "builtin 314 __vos_typed_63_8 *u8(*u8,i64) __vos_typed_63_3_result#309:*u8 "
    "mul:i64(cast:i64(add:u64(__vos_typed_63_6_result#312:u64,__vos_typed_63_7_result#313:u64)),1:i64)",
    "seq",
    "seq",
    "seq",
    "builtin 315 __vos_typed_63_9 *u8(*u8) backing#43:*u8",
    "seq",
    "seq",
    "seq",
    "seq",
    "builtin 316 __vos_typed_63_10 *struct#1(*struct#1) src#62:*struct#1",
    "builtin 317 __vos_typed_63_11 *u64(*struct#1,i64) __vos_typed_63_10_result#316:*struct#1 "
    "0:i64",
    "builtin 318 __vos_typed_63_12 u64(*u64) __vos_typed_63_11_result#317:*u64",
    "builtin 319 __vos_typed_63_13 u64(u64) i#45:u64",
    "builtin 320 __vos_typed_63_14 *u8(*u8,i64) __vos_typed_63_9_result#315:*u8 "
    "mul:i64(cast:i64(add:u64(__vos_typed_63_12_result#318:u64,__vos_typed_63_13_result#319:u64)),1:i64)",
    "builtin 321 __vos_typed_63_15 u8(*u8) __vos_typed_63_14_result#320:*u8",
    "builtin - __vos_typed_63_16 void(*u8,u8) __vos_typed_63_8_result#314:*u8 "
    "__vos_typed_63_15_result#321:u8",
    "seq",
    "builtin 322 __vos_typed_63_17 u64(u64) i#45:u64",
    "set i#45:u64 add:u64(__vos_typed_63_17_result#322:u64,1:i32)",
    "CopyPacketToDst#77 compartment#48 void default",
    "parameters backing#43:*u8 dst#61:*struct#1 pkt#64:*struct#1 payloadLen#74:u64",
    "temporaries __vos_typed_77_10_result#356:u64 __vos_typed_77_9_result#355:*struct#1 "
    "__vos_typed_77_8_result#354:*struct#1 __vos_typed_77_7_result#353:*u8 __vos_typed_77_6_result#352:u64 "
    "__vos_typed_77_5_result#351:*struct#1 __vos_typed_77_4_result#350:*struct#1 "
    "__vos_typed_77_3_result#349:u64 __vos_typed_77_2_result#348:*struct#1 "
    "__vos_typed_77_1_result#347:*struct#1",
    "locals payloadView#75:struct#1 pktPayload#76:struct#1",
    "seq",
    "seq",
    "seq",
    "builtin 347 __vos_typed_77_1 *struct#1(*struct#1) &payloadView#75:*struct#1",
    "seq",
    "builtin 348 __vos_typed_77_2 *struct#1(*struct#1) dst#61:*struct#1",
    "builtin 349 __vos_typed_77_3 u64(u64) payloadLen#74:u64",
    "call holdfast_span_slice#56 void(*struct#1,*struct#1,u64,u64) __vos_typed_77_1_result#347:*struct#1 "
    "__vos_typed_77_2_result#348:*struct#1 4:u64 __vos_typed_77_3_result#349:u64",
    "seq",
    "seq",
    "seq",
    "builtin 350 __vos_typed_77_4 *struct#1(*struct#1) &pktPayload#76:*struct#1",
    "seq",
    "builtin 351 __vos_typed_77_5 *struct#1(*struct#1) pkt#64:*struct#1",
    "builtin 352 __vos_typed_77_6 u64(u64) payloadLen#74:u64",
    "call holdfast_span_slice#56 void(*struct#1,*struct#1,u64,u64) __vos_typed_77_4_result#350:*struct#1 "
    "__vos_typed_77_5_result#351:*struct#1 4:u64 __vos_typed_77_6_result#352:u64",
    "seq",
    "seq",
    "builtin 353 __vos_typed_77_7 *u8(*u8) backing#43:*u8",
    "seq",
    "builtin 354 __vos_typed_77_8 *struct#1(*struct#1) &payloadView#75:*struct#1",
    "seq",
    "builtin 355 __vos_typed_77_9 *struct#1(*struct#1) &pktPayload#76:*struct#1",
    "builtin 356 __vos_typed_77_10 u64(u64) payloadLen#74:u64",
    "call holdfast_span_copy_prefix#63 void(*u8,*struct#1,*struct#1,u64) __vos_typed_77_7_result#353:*u8 "
    "__vos_typed_77_8_result#354:*struct#1 __vos_typed_77_9_result#355:*struct#1 "
    "__vos_typed_77_10_result#356:u64",
    "payload",
    "seq",
    "seq",
    "builtin 485 __vos_typed_94_129 *u8(*u8) backing#43:*u8",
    "seq",
    "builtin 486 __vos_typed_94_130 *struct#1(*struct#1) dst#61:*struct#1",
    "seq",
    "builtin 487 __vos_typed_94_131 *struct#1(*struct#1) pkt#64:*struct#1",
    "builtin 488 __vos_typed_94_132 u64(u64) payloadLen#74:u64",
    "call CopyPacketToDst#77 void(*u8,*struct#1,*struct#1,u64) __vos_typed_94_129_result#485:*u8 "
    "__vos_typed_94_130_result#486:*struct#1 __vos_typed_94_131_result#487:*struct#1 "
    "__vos_typed_94_132_result#488:u64",
    "publish",
)
_BOUNDARY: Final = NODES.index("CopyPacketToDst#77 compartment#48 void default")
_PREFIX: Final = ("\n".join(NODES[:_BOUNDARY]) + "\n").encode("ascii")
_HELPER: Final = ("\n".join(NODES[_BOUNDARY:]) + "\n").encode("ascii")


def _check(prefix: bytes, helper: bytes) -> None:
    if prefix != _PREFIX or helper != _HELPER:
        raise ValueError("internal packet copy helper, prefix loop or validator call differs")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-prefix.txt").open("rb") as stream:
        prefix = read_bounded(stream, len(_PREFIX))
    with packet_bundle.subject(work / "observed", "packet-copy.txt").open("rb") as stream:
        helper = read_bounded(stream, len(_HELPER))
    _check(prefix, helper)
    refused = []
    for label, original, replacement in (
        ("loop_guard", b"skip\nbreak", b"break\nskip"),
        ("read_from_destination", b"src#62:*struct#1\n", b"dst#61:*struct#1\n"),
        ("store_to_source", b"void(*u8,u8) __vos_typed_63_8", b"void(*u8,u8) __vos_typed_63_14"),
        ("skipped_byte", b"1:i32)", b"2:i32)"),
        ("wrong_slice", b"&pktPayload#76", b"&payloadView#75"),
        ("shifted_window", b" 4:u64 ", b" 5:u64 "),
        ("copy_extent", b"__vos_typed_77_10_result#356:u64\npayload", b"payloadLen#74:u64\npayload"),
        ("unbound_count", b"payloadLen#74:u64\ncall CopyPacketToDst", b"count#54:u64\ncall CopyPacketToDst"),
        ("call_target", b"call holdfast_span_copy_prefix#63", b"call CopyPacketToDst#77"),
    ):
        try:
            _check(prefix.replace(original, replacement, 1), helper.replace(original, replacement, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"packet copy control passed unexpectedly: {label}")
    return {"nodes": (prefix + helper).decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(prefix + helper),
            "refused_observations": refused}


def observed_equality(nodes: list[str], manifest: Record) -> tuple[list[Record], str]:
    if tuple(nodes) != NODES:
        raise ValueError("unexpected packet copy observation")
    ops, terms = packet_clight_caller.operation_terms(manifest, ((63, range(1, 16)), (63, range(17, 18))))
    store = packet_clight_fill.byte_store(manifest, 63, 16)
    moves, move_terms = packet_clight_caller.operation_terms(manifest, (
        (77, range(2, 4)), (77, range(5, 8)), (77, range(10, 11)), (94, range(129, 133)),
    ))
    addresses: list[Record] = []
    for index in (1, 4, 8, 9):
        token = f"__vos_typed_77_{index}"
        row, = (item for item in packet_clight_dump._records(manifest, "operations") if item.get("token") == token)
        if (packet_clight_dump._identifier(row, "function_id") != 77
                or packet_clight_dump._identifier(row, "operation_id") != index
                or packet_clight_sites.instruction(row).rejection != "FieldAddr"):
            raise ValueError(f"expected local descriptor address for {token}")
        addresses.append({"token": token, "operation": row["operation"], "primitive": "FieldAddr"})
    address_terms = "; ".join(f'("{row["token"]}", FieldAddr)' for row in addresses)
    rows = iter(nodes[3:])
    prefix = packet_clight_fill.statement(rows)
    if next(rows) != NODES[_BOUNDARY]:
        raise ValueError("missing payload helper")
    params, temps, locals_ = next(rows), next(rows), next(rows)
    body = packet_clight_fill.statement(rows)
    if next(rows) != "payload":
        raise ValueError("missing validator payload call")
    call = packet_clight_fill.statement(rows)
    if list(rows) != ["publish"]:
        raise ValueError("unexpected statements after payload copy")
    return [*ops, store, *moves, *addresses], f"""
Theorem observed_prefix cp :
  prefix_function cp = mkfunction cp Tvoid cc_default
    {packet_clight_binding._declarations(nodes[1])} [] {packet_clight_binding._declarations(nodes[2])}
    {prefix}.
Proof. reflexivity. Qed.

Theorem observed_payload cp :
  payload_function cp = mkfunction cp Tvoid cc_default
    {packet_clight_binding._declarations(params)} {packet_clight_binding._declarations(locals_)}
    {packet_clight_binding._declarations(temps)} {body}.
Proof. reflexivity. Qed.

Theorem observed_payload_call : call_payload = {call}.
Proof. reflexivity. Qed.

Theorem observed_copy_operations :
  copy_ops = [{terms}] /\\
  copy_store = op "{store['token']}" [byte_pointer; byte_type] Tvoid /\\
  payload_ops = [{move_terms}] /\\ locals_ops = [{address_terms}].
Proof. repeat split; reflexivity. Qed.
"""
