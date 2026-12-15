# SPDX-License-Identifier: Apache-2.0
"""Bind the [validator's checksum decision](PacketDecision.ml) to the Q39 program and move records."""

from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight_binding, packet_clight_caller
from toolchain.hashing import read_bounded, sha256_bytes

type Record = dict[str, object]

NODES: Final = (
    "PrepareAndValidatePacket#94 compartment#48 default locals 0",
    "seq",
    "move __vos_typed_94_44_result#409:u8 __vos_typed_94_44 rawLen#78:u8",
    "set payloadLen#74:u64 cast:u64(__vos_typed_94_44_result#409:u8)",
    "guards 6 preserve operands",
    "seq",
    "seq",
    "seq",
    "move __vos_typed_94_95_result#454:*u8 __vos_typed_94_95 backing#43:*u8",
    "seq",
    "move __vos_typed_94_96_result#455:*struct#1 __vos_typed_94_96 pkt#64:*struct#1",
    "seq",
    "move __vos_typed_94_97_result#456:u8 __vos_typed_94_97 rawLen#78:u8",
    "move __vos_typed_94_98_result#457:u64 __vos_typed_94_98 payloadLen#74:u64",
    "call $128#128:u8 ComputePacketChecksum#81 u8(*u8,*struct#1,u8,u64) "
    "__vos_typed_94_95_result#454:*u8 __vos_typed_94_96_result#455:*struct#1 "
    "__vos_typed_94_97_result#456:u8 __vos_typed_94_98_result#457:u64",
    "seq",
    "move __vos_typed_94_99_result#458:u8 __vos_typed_94_99 $128#128:u8",
    "set actualChecksum#85:u8 cast:u8(__vos_typed_94_99_result#458:u8)",
    "seq",
    "move __vos_typed_94_100_result#459:u8 __vos_typed_94_100 actualChecksum#85:u8",
    "move __vos_typed_94_101_result#460:u8 __vos_typed_94_101 expectedChecksum#83:u8",
    "if ne:i32(__vos_typed_94_100_result#459:u8,__vos_typed_94_101_result#460:u8) reject skip",
)
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal validator checksum decision differs from the checked statements")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-decision.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    refused = []
    for label, old, new in (
        ("signed_length", b"cast:u64", b"cast:i64"),
        ("guard_frame", b"guards 6", b"guards 5"),
        ("wrong_pointer", b"pkt#64", b"dst#61"),
        ("wrong_length", b"97 rawLen#78", b"97 expectedChecksum#83"),
        ("call_target", b"Checksum#81", b"Checksum#80"),
        ("result", b"call $128", b"call $127"),
        ("both_actual", b"101 expectedChecksum#83", b"101 actualChecksum#85"),
        ("comparison", b"if ne:", b"if eq:"),
        ("branch", b"reject skip", b"skip reject"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"validator checksum control passed unexpectedly: {label}")
    return {"nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": refused}


def observed_equality(nodes: list[str], manifest: Record) -> tuple[list[Record], str]:
    """Translate the reviewed preorder trees, including the complete call and both comparison operands."""
    if tuple(nodes) != NODES:
        raise ValueError("unexpected validator decision observation")
    rows = iter(nodes[1:])

    def statement() -> str:
        op, *fields = next(rows).split()
        if op == "seq":
            return f"(Ssequence {statement()} {statement()})"
        dest, *args = fields
        ident, ty = packet_clight_binding._variable(dest)
        if op == "move":
            name, operand = args
            ef = f'(EF_builtin "{name}" (signature_of_type [{ty}] {ty} cc_default))'
            return f"(Sbuiltin (Some {ident}) {ef} [{ty}] [{packet_clight_binding._expression(operand)}])"
        if op == "set":
            return f"(Sset {ident} {packet_clight_binding._expression(args[0])})"
        target, signature, *operands = args
        result, types = packet_clight_binding._signature(signature)
        function = f"(Evar {int(target.split('#')[1])}%positive (Tfunction {types} {result} cc_default))"
        return f"(Scall (Some {ident}) {function} {packet_clight_binding._arguments(operands)})"

    widen = statement()
    if next(rows) != "guards 6 preserve operands":
        raise ValueError("unexpected guard sequence")
    invoke, compare = statement(), statement()
    a, b = next(rows).split()[1].removeprefix("ne:i32(").removesuffix(")").split(",")
    test = f"(Ebinop One {packet_clight_binding._expression(a)} {packet_clight_binding._expression(b)} type_int32s)"
    moves, terms = packet_clight_caller.operation_terms(manifest, ((94, range(44, 45)), (94, range(95, 102))))
    return moves, f"""
Theorem observed_decision :
  widen_length = {widen} /\\
  (forall reject tail, decision reject tail =
    Ssequence {invoke} (Ssequence (Ssequence {compare} (Sifthenelse {test} reject Sskip)) tail)).
Proof. split; [reflexivity |intros; reflexivity]. Qed.

Theorem observed_validator_moves :
  decision_moves = [{terms}].
Proof. reflexivity. Qed.
"""
