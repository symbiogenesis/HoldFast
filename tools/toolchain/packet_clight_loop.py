# SPDX-License-Identifier: Apache-2.0
"""Check the [whole checksum tree](PacketLoop.ml) from the same rebuild as the reader and branch."""

from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight_binding, packet_clight_caller
from toolchain.hashing import read_bounded, sha256_bytes

type Record = dict[str, object]

NODES: Final = (
    "seq",
    "seq",
    "move 357 __vos_typed_81_1 rawLen#78:u8",
    "set 79 cast:u8(cast:u8(xor:u32(cast:u32(90:u32),cast:u32(__vos_typed_81_1_result#357:u8))))",
    "seq",
    "seq",
    "set 45 0:u64",
    "loop",
    "seq",
    "seq",
    "move 358 __vos_typed_81_2 i#45:u64",
    "if lt:i32(__vos_typed_81_2_result#358:u64,4:u64)",
    "skip",
    "break",
    "seq",
    "seq",
    "move 359 __vos_typed_81_3 i#45:u64",
    "move 360 __vos_typed_81_4 payloadLen#74:u64",
    "if lt:i32(__vos_typed_81_3_result#359:u64,__vos_typed_81_4_result#360:u64)",
    "seq",
    "seq",
    "seq",
    "seq",
    "move 361 __vos_typed_81_5 backing#43:*u8",
    "seq",
    "move 362 __vos_typed_81_6 pkt#64:*struct#1",
    "move 363 __vos_typed_81_7 i#45:u64",
    "read 121",
    "seq",
    "move 364 __vos_typed_81_8 $121#121:u8",
    "set 80 cast:u8(__vos_typed_81_8_result#364:u8)",
    "seq",
    "seq",
    "move 365 __vos_typed_81_9 acc#79:u8",
    "move 366 __vos_typed_81_10 holdfast_eval_0#80:u8",
    "set 79 cast:u8(cast:u8(xor:u32(cast:u32(__vos_typed_81_9_result#365:u8),cast:u32(__vos_typed_81_10_result#366:u8))))",
    "skip",
    "seq",
    "move 367 __vos_typed_81_11 i#45:u64",
    "set 45 add:u64(__vos_typed_81_11_result#367:u64,1:i32)",
    "seq",
    "move 368 __vos_typed_81_12 acc#79:u8",
    "return __vos_typed_81_12_result#368:u8",
)
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal checksum loop differs from the checked statement tree")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-loop.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    refused = []
    for label, old, new in (
        ("seed", b"90:u32", b"91:u32"),
        ("loop_bound", b"4:u64)", b"5:u64)"),
        ("exit", b"skip\nbreak", b"break\nskip"),
        ("selected_byte", b"holdfast_eval_0#80", b"acc#79"),
        ("xor", b"xor:u32", b"add:u32"),
        ("increment", b"1:i32", b"2:i32"),
        ("result", b"return __vos_typed_81_12_result#368", b"return __vos_typed_81_10_result#366"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"checksum loop control passed unexpectedly: {label}")
    return {"nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": refused}


def _expression(token: str) -> str:
    """Decode only expressions in the reviewed preorder inventory."""
    types = {"u32": "(Tint I32 Unsigned noattr)", "i32": "type_int32s", **packet_clight_binding._TYPES}
    if "(" not in token:
        value, ty = token.split(":")
        if ty in ("u32", "i32"):
            return f"(Econst_int (Int.repr {int(value)}%Z) {types[ty]})"
        return packet_clight_binding._expression(token)
    head, args = token.removesuffix(")").split("(", 1)
    op, ty = head.split(":")
    if op == "cast":
        return f"(Ecast {_expression(args)} {types[ty]})"
    # In this tree the operands are temporaries, constants or unary casts.
    left, right = args.split(",")
    operator = {"xor": "Oxor", "lt": "Olt", "add": "Oadd"}[op]
    return f"(Ebinop {operator} {_expression(left)} {_expression(right)} {types[ty]})"


def observed_equality(nodes: list[str]) -> str:
    if tuple(nodes) != NODES:
        raise ValueError("unexpected checksum loop observation")
    rows = iter(nodes)

    def statement() -> str:
        op, *args = next(rows).split()
        if op in ("seq", "loop"):
            constructor = "Ssequence" if op == "seq" else "Sloop"
            return f"({constructor} {statement()} {statement()})"
        if op == "if":
            return f"(Sifthenelse {_expression(args[0])} {statement()} {statement()})"
        if op == "set":
            return f"(Sset {int(args[0])}%positive {_expression(args[1])})"
        if op == "move":
            dest, name, arg = args
            ty = packet_clight_binding._TYPES[arg.split(":")[1]]
            ef = f'(EF_builtin "{name}" (signature_of_type [{ty}] {ty} cc_default))'
            return f"(Sbuiltin (Some {int(dest)}%positive) {ef} [{ty}] [{_expression(arg)}])"
        if op == "return":
            return f"(Sreturn (Some {_expression(args[0])}))"
        # The [reader equality](packet_clight_binding.py) identifies the unique call.
        return {"skip": "Sskip", "break": "Sbreak", "read": "read_site"}[op]

    body = statement()
    if next(rows, None) is not None:
        raise ValueError("trailing checksum statement")
    return f"""
Theorem observed_loop :
  checksum_body_code = {body}.
Proof. reflexivity. Qed.
"""


def observed_moves(manifest: Record) -> tuple[list[Record], str]:
    moves, terms = packet_clight_caller.operation_terms(manifest, ((81, range(1, 5)), (81, range(9, 13))))
    return moves, """
Theorem observed_moves :
  loop_moves = [""" + terms + """].
Proof. reflexivity. Qed.
"""
