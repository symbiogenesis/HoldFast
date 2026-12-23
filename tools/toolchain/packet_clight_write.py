# SPDX-License-Identifier: Apache-2.0
"""Bind [successful header writes](PacketClightWrite.v) to the same [Q39 observation](PacketFill.ml)."""

from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight_binding, packet_clight_caller, packet_clight_fill
from toolchain.hashing import read_bounded, sha256_bytes

type Record = dict[str, object]


def _nodes() -> tuple[str, ...]:
    helper = (
        "holdfast_span_write#52 compartment#48 void default",
        "parameters backing#43:*u8 s#48:*struct#1 idx#49:u64 val#51:u8",
        "temporaries __vos_typed_52_7_result#213:u8 __vos_typed_52_6_result#212:*u8 "
        "__vos_typed_52_5_result#211:u64 __vos_typed_52_4_result#210:u64 __vos_typed_52_3_result#209:*u64 "
        "__vos_typed_52_2_result#208:*struct#1 __vos_typed_52_1_result#207:*u8",
        "seq", "seq",
        "builtin 207 __vos_typed_52_1 *u8(*u8) backing#43:*u8",
        "seq", "seq", "seq", "seq",
        "builtin 208 __vos_typed_52_2 *struct#1(*struct#1) s#48:*struct#1",
        "builtin 209 __vos_typed_52_3 *u64(*struct#1,i64) __vos_typed_52_2_result#208:*struct#1 0:i64",
        "builtin 210 __vos_typed_52_4 u64(*u64) __vos_typed_52_3_result#209:*u64",
        "builtin 211 __vos_typed_52_5 u64(u64) idx#49:u64",
        "builtin 212 __vos_typed_52_6 *u8(*u8,i64) __vos_typed_52_1_result#207:*u8 "
        "mul:i64(cast:i64(add:u64(__vos_typed_52_4_result#210:u64,__vos_typed_52_5_result#211:u64)),1:i64)",
        "seq",
        "builtin 213 __vos_typed_52_7 u8(u8) val#51:u8",
        "builtin - __vos_typed_52_8 void(*u8,u8) __vos_typed_52_6_result#212:*u8 __vos_typed_52_7_result#213:u8",
        "accepted",
    )
    statements = []
    for i, source in enumerate(("magic#82", "rawLen#78", "expectedChecksum#83", "flags#84")):
        r, op = 473 + 3 * i, 117 + 3 * i
        statements.extend((
            "seq", "seq", "seq",
            f"builtin {r} __vos_typed_94_{op} *u8(*u8) backing#43:*u8",
            "seq",
            f"builtin {r+1} __vos_typed_94_{op+1} *struct#1(*struct#1) dst#61:*struct#1",
            f"builtin {r+2} __vos_typed_94_{op+2} u8(u8) {source}:u8",
            f"call holdfast_span_write#52 void(*u8,*struct#1,u64,u8) __vos_typed_94_{op}_result#{r}:*u8 "
            f"__vos_typed_94_{op+1}_result#{r+1}:*struct#1 {i}:u64 __vos_typed_94_{op+2}_result#{r+2}:u8",
        ))
    return (*helper, *statements, "payload")


NODES: Final = _nodes()
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal packet writer or accepted header differs from the checked statements")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-write.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    refused = []
    for label, old, new in (
        ("cursor", b" 0:i64\n", b" 8:i64\n"),
        ("stride", b"1:i64)", b"2:i64)"),
        ("store_address", b"void(*u8,u8) __vos_typed_52_6", b"void(*u8,u8) __vos_typed_52_1"),
        ("wrong_destination", b"dst#61", b"pkt#64"),
        ("call_target", b"call holdfast_span_write#52", b"call holdfast_span_write#53"),
        ("duplicated_index", b" 2:u64 ", b" 3:u64 "),
        ("computed_checksum", b"expectedChecksum#83", b"actualChecksum#85"),
        ("missing_call", b"call holdfast_span_write#52", b"skip"),
        ("adjacency", b"accepted\n", b"accepted\nskip\n"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"packet writer control passed unexpectedly: {label}")
    return {"nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": refused}


def observed_equality(nodes: list[str], manifest: Record) -> tuple[list[Record], str]:
    if tuple(nodes) != NODES:
        raise ValueError("unexpected packet writer observation")
    ops, terms = packet_clight_caller.operation_terms(manifest, ((52, range(1, 8)), (94, range(117, 129))))
    store = packet_clight_fill.byte_store(manifest, 52, 8)
    _, parameters, temporaries, *tree = nodes
    rows = iter(tree)
    body = packet_clight_fill.statement(rows)
    if next(rows) != "accepted":
        raise ValueError("missing packet success boundary")
    calls = packet_clight_fill.statement(rows)
    if next(rows, None) is not None:
        raise ValueError("unexpected statements before payload copy")
    return [*ops, store], f"""
Theorem observed_writer cp :
  writer cp = mkfunction cp Tvoid cc_default
    {packet_clight_binding._declarations(parameters)} [] {packet_clight_binding._declarations(temporaries)}
    {body}.
Proof. reflexivity. Qed.

Theorem observed_header_writes tail :
  write_header tail = {calls}.
Proof. reflexivity. Qed.

Theorem observed_writer_operations :
  writer_ops = [{terms}] /\\
  writer_store = op "{store['token']}" [byte_pointer; byte_type] Tvoid.
Proof. split; reflexivity. Qed.
"""
