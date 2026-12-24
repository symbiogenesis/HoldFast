# SPDX-License-Identifier: Apache-2.0
"""Bind the [intervening validator guards](PacketHeader.ml) to the typed record and the Clight proof."""

from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight_binding, packet_clight_caller
from toolchain.hashing import read_bounded, sha256_bytes

type Record = dict[str, object]

NODES: Final = (
    "seq",
    "seq",
    "seq",
    "seq",
    "builtin __vos_typed_94_1_result#369:*struct#1 __vos_typed_94_1 dst#61:*struct#1",
    "builtin __vos_typed_94_2_result#370:*u64 __vos_typed_94_2 __vos_typed_94_1_result#369:*struct#1 16:i64",
    "builtin __vos_typed_94_3_result#371:u64 __vos_typed_94_3 __vos_typed_94_2_result#370:*u64",
    "set holdfast_eval_0#80:u64 __vos_typed_94_3_result#371:u64",
    "seq",
    "seq",
    "builtin __vos_typed_94_4_result#372:u64 __vos_typed_94_4 holdfast_eval_0#80:u64",
    "set holdfast_eval_2#87:i32 lt:i32(__vos_typed_94_4_result#372:u64,8:u64)",
    "seq",
    "seq",
    "builtin __vos_typed_94_5_result#373:i32 __vos_typed_94_5 holdfast_eval_2#87:i32",
    "if not:i32(__vos_typed_94_5_result#373:i32)",
    "seq",
    "seq",
    "seq",
    "seq",
    "builtin __vos_typed_94_6_result#374:*struct#1 __vos_typed_94_6 pkt#64:*struct#1",
    "builtin __vos_typed_94_7_result#375:*u64 __vos_typed_94_7 __vos_typed_94_6_result#374:*struct#1 16:i64",
    "builtin __vos_typed_94_8_result#376:u64 __vos_typed_94_8 __vos_typed_94_7_result#375:*u64",
    "set holdfast_eval_1#86:u64 __vos_typed_94_8_result#376:u64",
    "seq",
    "builtin __vos_typed_94_9_result#377:u64 __vos_typed_94_9 holdfast_eval_1#86:u64",
    "set holdfast_eval_2#87:i32 lt:i32(__vos_typed_94_9_result#377:u64,4:u64)",
    "skip",
    "seq",
    "seq",
    "seq",
    "builtin __vos_typed_94_10_result#378:i32 __vos_typed_94_10 holdfast_eval_2#87:i32",
    "if __vos_typed_94_10_result#378:i32",
    "set $121#121:i32 1:i32",
    "seq",
    "seq",
    "seq",
    "builtin __vos_typed_94_11_result#379:*struct#1 __vos_typed_94_11 dst#61:*struct#1",
    "builtin __vos_typed_94_12_result#380:*struct#1 __vos_typed_94_12 pkt#64:*struct#1",
    "call $122#122:i32 holdfast_span_disjoint#60 __vos_typed_94_11_result#379:*struct#1 __vos_typed_94_12_result#380:*struct#1",
    "seq",
    "builtin __vos_typed_94_13_result#381:i32 __vos_typed_94_13 $122#122:i32",
    "set $121#121:i32 cast:i32(cast:bool(not:i32(__vos_typed_94_13_result#381:i32)))",
    "seq",
    "builtin __vos_typed_94_14_result#382:i32 __vos_typed_94_14 $121#121:i32",
    "if __vos_typed_94_14_result#382:i32",
    "reject 382",
    "skip",
    "framed",
    "seq",
    "seq",
    "seq",
    "builtin __vos_typed_94_45_result#410:u8 __vos_typed_94_45 magic#82:u8",
    "if ne:i32(__vos_typed_94_45_result#410:u8,86:u32)",
    "set $127#127:i32 1:i32",
    "seq",
    "builtin __vos_typed_94_46_result#411:u8 __vos_typed_94_46 flags#84:u8",
    "set $127#127:i32 cast:i32(cast:bool(ne:i32(__vos_typed_94_46_result#411:u8,1:u32)))",
    "seq",
    "builtin __vos_typed_94_47_result#412:i32 __vos_typed_94_47 $127#127:i32",
    "if __vos_typed_94_47_result#412:i32",
    "reject 412",
    "skip",
    "seq",
    "seq",
    "builtin __vos_typed_94_63_result#425:u64 __vos_typed_94_63 payloadLen#74:u64",
    "set holdfast_eval_5#90:i32 gt:i32(__vos_typed_94_63_result#425:u64,4:u64)",
    "seq",
    "seq",
    "builtin __vos_typed_94_64_result#426:i32 __vos_typed_94_64 holdfast_eval_5#90:i32",
    "if not:i32(__vos_typed_94_64_result#426:i32)",
    "seq",
    "seq",
    "builtin __vos_typed_94_65_result#427:u64 __vos_typed_94_65 payloadLen#74:u64",
    "set holdfast_eval_3#88:u64 add:u64(4:u64,__vos_typed_94_65_result#427:u64)",
    "seq",
    "seq",
    "seq",
    "seq",
    "builtin __vos_typed_94_66_result#428:*struct#1 __vos_typed_94_66 pkt#64:*struct#1",
    "builtin __vos_typed_94_67_result#429:*u64 __vos_typed_94_67 __vos_typed_94_66_result#428:*struct#1 16:i64",
    "builtin __vos_typed_94_68_result#430:u64 __vos_typed_94_68 __vos_typed_94_67_result#429:*u64",
    "set holdfast_eval_4#89:u64 __vos_typed_94_68_result#430:u64",
    "seq",
    "seq",
    "builtin __vos_typed_94_69_result#431:u64 __vos_typed_94_69 holdfast_eval_3#88:u64",
    "builtin __vos_typed_94_70_result#432:u64 __vos_typed_94_70 holdfast_eval_4#89:u64",
    "set holdfast_eval_5#90:i32 gt:i32(__vos_typed_94_69_result#431:u64,__vos_typed_94_70_result#432:u64)",
    "skip",
    "seq",
    "seq",
    "builtin __vos_typed_94_71_result#433:i32 __vos_typed_94_71 holdfast_eval_5#90:i32",
    "set holdfast_eval_8#93:i32 __vos_typed_94_71_result#433:i32",
    "seq",
    "seq",
    "builtin __vos_typed_94_72_result#434:i32 __vos_typed_94_72 holdfast_eval_8#93:i32",
    "if not:i32(__vos_typed_94_72_result#434:i32)",
    "seq",
    "seq",
    "builtin __vos_typed_94_73_result#435:u64 __vos_typed_94_73 payloadLen#74:u64",
    "set holdfast_eval_6#91:u64 add:u64(4:u64,__vos_typed_94_73_result#435:u64)",
    "seq",
    "seq",
    "seq",
    "seq",
    "builtin __vos_typed_94_74_result#436:*struct#1 __vos_typed_94_74 dst#61:*struct#1",
    "builtin __vos_typed_94_75_result#437:*u64 __vos_typed_94_75 __vos_typed_94_74_result#436:*struct#1 16:i64",
    "builtin __vos_typed_94_76_result#438:u64 __vos_typed_94_76 __vos_typed_94_75_result#437:*u64",
    "set holdfast_eval_7#92:u64 __vos_typed_94_76_result#438:u64",
    "seq",
    "seq",
    "builtin __vos_typed_94_77_result#439:u64 __vos_typed_94_77 holdfast_eval_6#91:u64",
    "builtin __vos_typed_94_78_result#440:u64 __vos_typed_94_78 holdfast_eval_7#92:u64",
    "set holdfast_eval_8#93:i32 gt:i32(__vos_typed_94_77_result#439:u64,__vos_typed_94_78_result#440:u64)",
    "skip",
    "seq",
    "seq",
    "builtin __vos_typed_94_79_result#441:i32 __vos_typed_94_79 holdfast_eval_8#93:i32",
    "if __vos_typed_94_79_result#441:i32",
    "reject 441",
    "skip",
    "decision",
)
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")
_TYPES: Final = {
    "i32": "type_int32s", "u32": "(Tint I32 Unsigned noattr)", "bool": "type_bool",
    **packet_clight_binding._TYPES,
}


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal validator guards differ from the checked statements")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-guards.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    refused = []
    for label, old, new in (
        ("destination_minimum", b"372:u64,8:u64", b"372:u64,7:u64"),
        ("packet_minimum", b"377:u64,4:u64", b"377:u64,3:u64"),
        ("disjoint_target", b"holdfast_span_disjoint#60", b"holdfast_span_disjoint#61"),
        ("disjoint_result", b"not:i32(__vos_typed_94_13", b"cast:i32(__vos_typed_94_13"),
        ("framing_exit", b"reject 382", b"reject 412"),
        ("magic", b"86:u32", b"85:u32"),
        ("flags", b"flags#84", b"magic#82"),
        ("boolean_cast", b"cast:bool", b"cast:i32"),
        ("header_exit", b"reject 412", b"reject 441"),
        ("limit", b"425:u64,4:u64", b"425:u64,5:u64"),
        ("short_circuit", b"if not:i32", b"if cast:i32"),
        ("length_offset", b"16:i64", b"8:i64"),
        ("descriptor", b"dst#61", b"pkt#64"),
        ("comparison", b"gt:i32(__vos_typed_94_77", b"lt:i32(__vos_typed_94_77"),
        ("length_exit", b"reject 441\nskip", b"skip\nreject 441"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"validator guard control passed unexpectedly: {label}")
    return {"nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": refused}


def _expression(token: str) -> str:
    """Translate the fixed expression inventory, including the nested Boolean conversion."""
    head, _, args = token.partition("(")
    op, ty = head.split(":")
    result = _TYPES[ty]
    if not args:
        if "#" in op:
            return f"(Etempvar {int(op.split('#')[1])}%positive {result})"
        value = int(op)
        if ty in ("i32", "u32"):
            return f"(Econst_int (Int.repr {value}%Z) {result})"
        return f"(Econst_long (Int64.repr {value}%Z) {result})"
    args = args.removesuffix(")")
    if op == "cast":
        return f"(Ecast {_expression(args)} {result})"
    if op == "not":
        return f"(Eunop Onotbool {_expression(args)} {result})"
    left, right = args.split(",", 1)
    operator = {"ne": "One", "lt": "Olt", "gt": "Ogt", "add": "Oadd",
                "eq": "Oeq", "le": "Ole", "sub": "Osub", "xor": "Oxor"}[op]
    return f"(Ebinop {operator} {_expression(left)} {_expression(right)} {result})"


def observed_equality(nodes: list[str], manifest: Record) -> tuple[list[Record], str]:
    """Reconstruct the framing and header guards with their observed signatures, including I32 branch moves."""
    if tuple(nodes) != NODES:
        raise ValueError("unexpected validator guard observation")
    operations, _ = packet_clight_caller.operation_terms(manifest, (
        (94, range(1, 15)), (94, range(45, 48)), (94, range(63, 80)),
    ))
    rows = iter(nodes)
    terms = []

    def statement() -> str:
        op, *fields = next(rows).split()
        if op == "seq":
            return f"(Ssequence {statement()} {statement()})"
        if op == "if":
            return f"(Sifthenelse {_expression(fields[0])} {statement()} {statement()})"
        if op == "skip":
            return "Sskip"
        if op == "reject":
            return {"382": "bad_frame", "412": "bad_header", "441": "bad_length"}[fields[0]]
        if op == "framed":
            return "scrub"
        if op == "decision":
            return "tail"
        dest, *args = fields
        var, result = dest.split(":")
        ident = f"{int(var.split('#')[1])}%positive"
        if op == "set":
            return f"(Sset {ident} {_expression(args[0])})"
        name, *operands = args
        types = "[" + "; ".join(_TYPES[arg.split(":")[1]] for arg in operands) + "]"
        values = "[" + "; ".join(_expression(arg) for arg in operands) + "]"
        if op == "call":
            target = f"(Evar {int(name.split('#')[1])}%positive (Tfunction {types} {_TYPES[result]} cc_default))"
            return f"(Scall (Some {ident}) {target} {values})"
        ef = f'(EF_builtin "{name}" (signature_of_type {types} {_TYPES[result]} cc_default))'
        record = operations[len(terms)]
        if record["token"] != name:
            raise ValueError("guard token order differs from the observed statements")
        terms.append(f"({ef}, {record['primitive']})")
        return f"(Sbuiltin (Some {ident}) {ef} {types} {values})"

    framing, body = statement(), statement()
    if next(rows, None) is not None or len(terms) != len(operations):
        raise ValueError("unconsumed guard statement or operation")
    table = ";\n    ".join(terms)
    return operations, f"""
Theorem observed_framing bad_frame scrub :
  framing_code bad_frame scrub = {framing}.
Proof. reflexivity. Qed.

Theorem observed_guards bad_header bad_length tail :
  guard_code bad_header bad_length tail = {body}.
Proof. reflexivity. Qed.

Theorem observed_guard_operations :
  guard_operations = [{table}].
Proof. reflexivity. Qed.
"""
