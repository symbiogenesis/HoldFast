# SPDX-License-Identifier: Apache-2.0
"""Reconstruct the [observed clear](PacketFill.ml) from its Clight declarations, tree and typed operations."""

from collections.abc import Iterator
from pathlib import Path
from typing import Final

from toolchain import (
    packet_bundle,
    packet_clight_binding,
    packet_clight_caller,
    packet_clight_dump,
    packet_clight_guards,
)
from toolchain.hashing import read_bounded, sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Record = dict[str, object]

NODES: Final = (
    "holdfast_span_fill#55 compartment#48 void default",
    "parameters backing#43:*u8 s#48:*struct#1 off#53:u64 count#54:u64 val#51:u8",
    "temporaries __vos_typed_55_12_result#224:u64 __vos_typed_55_10_result#223:u8 __vos_typed_55_9_result#222:*u8 "
    "__vos_typed_55_8_result#221:u64 __vos_typed_55_7_result#220:u64 __vos_typed_55_6_result#219:u64 "
    "__vos_typed_55_5_result#218:*u64 __vos_typed_55_4_result#217:*struct#1 __vos_typed_55_3_result#216:*u8 "
    "__vos_typed_55_2_result#215:u64 __vos_typed_55_1_result#214:u64 i#45:u64",
    "seq",
    "set i#45:u64 0:u64",
    "loop",
    "seq",
    "seq",
    "seq",
    "builtin 214 __vos_typed_55_1 u64(u64) i#45:u64",
    "builtin 215 __vos_typed_55_2 u64(u64) count#54:u64",
    "if lt:i32(__vos_typed_55_1_result#214:u64,__vos_typed_55_2_result#215:u64)",
    "skip",
    "break",
    "seq",
    "seq",
    "builtin 216 __vos_typed_55_3 *u8(*u8) backing#43:*u8",
    "seq",
    "seq",
    "seq",
    "seq",
    "seq",
    "builtin 217 __vos_typed_55_4 *struct#1(*struct#1) s#48:*struct#1",
    "builtin 218 __vos_typed_55_5 *u64(*struct#1,i64) __vos_typed_55_4_result#217:*struct#1 0:i64",
    "builtin 219 __vos_typed_55_6 u64(*u64) __vos_typed_55_5_result#218:*u64",
    "builtin 220 __vos_typed_55_7 u64(u64) off#53:u64",
    "builtin 221 __vos_typed_55_8 u64(u64) i#45:u64",
    "builtin 222 __vos_typed_55_9 *u8(*u8,i64) __vos_typed_55_3_result#216:*u8 "
    "mul:i64(cast:i64(add:u64(add:u64(__vos_typed_55_6_result#219:u64,__vos_typed_55_7_result#220:u64),"
    "__vos_typed_55_8_result#221:u64)),1:i64)",
    "seq",
    "builtin 223 __vos_typed_55_10 u8(u8) val#51:u8",
    "builtin - __vos_typed_55_11 void(*u8,u8) __vos_typed_55_9_result#222:*u8 __vos_typed_55_10_result#223:u8",
    "seq",
    "builtin 224 __vos_typed_55_12 u64(u64) i#45:u64",
    "set i#45:u64 add:u64(__vos_typed_55_12_result#224:u64,1:i32)",
    "framed",
    "seq",
    "seq",
    "builtin 395 __vos_typed_94_30 *u8(*u8) backing#43:*u8",
    "builtin 396 __vos_typed_94_31 *struct#1(*struct#1) dst#61:*struct#1",
    "call holdfast_span_fill#55 void(*u8,*struct#1,u64,u64,u8) __vos_typed_94_30_result#395:*u8 "
    "__vos_typed_94_31_result#396:*struct#1 0:u64 8:u64 cast:u8(0:u32)",
    "header",
)
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal packet fill call or loop differs from the checked statements")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-fill.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    refused = []
    for label, old, new in (
        ("guard", b"skip\nbreak", b"break\nskip"),
        ("cursor", b" 0:i64\n", b" 8:i64\n"),
        ("stride", b"1:i64)", b"2:i64)"),
        ("store_address", b"void(*u8,u8) __vos_typed_55_9", b"void(*u8,u8) __vos_typed_55_3"),
        ("increment", b"1:i32)", b"2:i32)"),
        ("wrong_destination", b"dst#61", b"pkt#64"),
        ("call_target", b"call holdfast_span_fill#55", b"call holdfast_span_fill#56"),
        ("starting_offset", b" 0:u64 8:u64", b" 1:u64 8:u64"),
        ("short_fill", b" 8:u64", b" 7:u64"),
        ("fill_value", b"0:u32", b"1:u32"),
        ("adjacency", b"header\n", b"skip\nheader\n"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"packet fill control passed unexpectedly: {label}")
    return {"nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": refused}


def byte_store(manifest: Record, owner: int, index: int) -> Record:
    """Bind the sole write separately from the register-producing operations."""
    store_id = f"__vos_typed_{owner}_{index}"
    row, = (item for item in packet_clight_dump._records(manifest, "operations") if item.get("token") == store_id)
    operation = {"name": "store", "payload_kind": "I32", "width": 1}
    if (packet_clight_dump._identifier(row, "function_id") != owner
            or packet_clight_dump._identifier(row, "operation_id") != index
            or canonical_bytes(row.get("operation")) != canonical_bytes(operation)
            or row.get("parameter_kinds") != ["Cap", "I32"] or row.get("result_kind") != []
            or row.get("parameter_handle_ids") != [[], []] or row.get("result_handle_id") != []
            or row.get("ordered_effects") != ["memory_write"]):
        raise ValueError("packet writer requires a silent, single-byte store")
    return {"token": store_id, "operation": operation, "primitive": "Store8"}


def _expression(token: str) -> str:
    if token.startswith("&"):
        ident, ptr = packet_clight_binding._variable(token)
        return f"(Eaddrof (Evar {ident} (Tstruct 1%positive noattr)) {ptr})"
    if token.startswith("mul:"):
        return packet_clight_binding._expression(token)
    return packet_clight_guards._expression(token)


def statement(rows: Iterator[str]) -> str:
    op, *args = next(rows).split()
    if op in ("seq", "loop"):
        constructor = "Ssequence" if op == "seq" else "Sloop"
        return f"({constructor} {statement(rows)} {statement(rows)})"
    if op == "return":
        return f"(Sreturn (Some {_expression(args[0])}))" if args else "(Sreturn None)"
    if op == "payload":
        return "tail"
    if op == "if":
        return f"(Sifthenelse {_expression(args[0])} {statement(rows)} {statement(rows)})"
    if op == "set":
        return f"(Sset {packet_clight_binding._variable(args[0])[0]} {_expression(args[1])})"
    if op in ("skip", "break"):
        return "Sskip" if op == "skip" else "Sbreak"
    if op in ("call", "invoke"):
        dest, target, sig, *operands = ["-", *args] if op == "call" else args
        result, types = packet_clight_binding._signature(sig)
        function = f"(Evar {int(target.split('#')[1])}%positive (Tfunction {types} {result} cc_default))"
        output = "None" if dest == "-" else f"(Some {int(dest)}%positive)"
        return f"(Scall {output} {function} [{'; '.join(map(_expression, operands))}])"
    if op != "builtin":
        raise ValueError(f"unexpected packet statement {op}")
    dest, name, sig, *operands = args
    result, types = packet_clight_binding._signature(sig)
    ef = f'(EF_builtin "{name}" (signature_of_type {types} {result} cc_default))'
    output = "None" if dest == "-" else f"(Some {int(dest)}%positive)"
    return f"(Sbuiltin {output} {ef} {types} [{'; '.join(map(_expression, operands))}])"


def observed_equality(nodes: list[str], manifest: Record) -> tuple[list[Record], str]:
    if tuple(nodes) != NODES:
        raise ValueError("unexpected packet fill observation")
    ops, terms = packet_clight_caller.operation_terms(manifest, (
        (94, range(30, 32)), (55, range(1, 11)), (55, range(12, 13)),
    ))
    store = byte_store(manifest, 55, 11)
    _, parameters, temporaries, *tree = nodes
    rows = iter(tree)

    body = statement(rows)
    if next(rows) != "framed":
        raise ValueError("missing packet framing boundary")
    call = statement(rows)
    if list(rows) != ["header"]:
        raise ValueError("unexpected statements before packet header")
    return [*ops, store], f"""
Theorem observed_fill cp :
  fill_function cp = mkfunction cp Tvoid cc_default
    {packet_clight_binding._declarations(parameters)} [] {packet_clight_binding._declarations(temporaries)}
    {body}.
Proof. reflexivity. Qed.

Theorem observed_scrub :
  scrub_code = {call}.
Proof. reflexivity. Qed.

Theorem observed_fill_operations :
  fill_operations = [{terms}] /\\
  fill_store = op "{store['token']}" [byte_pointer; byte_type] Tvoid.
Proof. split; reflexivity. Qed.
"""
