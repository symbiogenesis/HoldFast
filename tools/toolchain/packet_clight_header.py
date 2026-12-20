# SPDX-License-Identifier: Apache-2.0
"""Bind the [validator header calls](PacketHeader.ml) to their Clight statements and Q39 operations."""

from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight_binding, packet_clight_caller
from toolchain.hashing import read_bounded, sha256_bytes

type Record = dict[str, object]


def _read_nodes(index: int, field: str) -> tuple[str, ...]:
    """One read followed by its continuation, with binary sequences in preorder."""
    first = 32 + index * 3
    backing = f"__vos_typed_94_{first}"
    packet = f"__vos_typed_94_{first + 1}"
    byte = f"__vos_typed_94_{first + 2}"
    ptr = f"{backing}_result#{365 + first}:*u8"
    span = f"{packet}_result#{366 + first}:*struct#1"
    value = f"{byte}_result#{367 + first}:u8"
    result = f"${123 + index}#{123 + index}:u8"
    return (
        "seq", "seq", "seq", "seq",
        f"move {ptr} {backing} backing#43:*u8",
        f"move {span} {packet} pkt#64:*struct#1",
        f"call {result} holdfast_span_read#50 u8(*u8,*struct#1,u64) {ptr} {span} {index}:u64",
        "seq",
        f"move {value} {byte} {result}",
        f"set {field}:u8 cast:u8({value})",
    )


NODES: Final = (
    "PrepareAndValidatePacket#94 compartment#48 default locals 0",
    *_read_nodes(0, "magic#82"),
    *_read_nodes(1, "rawLen#78"),
    *_read_nodes(2, "expectedChecksum#83"),
    *_read_nodes(3, "flags#84"),
    "before payloadLen#74:u64",
)
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal validator header reads differ from the checked statements")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-header.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    refused = []
    for label, old, new in (
        ("sequence_tree", b"seq\nseq\nseq\nseq\n", b"seq\nseq\nseq\n"),
        ("wrong_packet", b"pkt#64", b"dst#61"),
        ("read_target", b"holdfast_span_read#50", b"holdfast_span_read#51"),
        ("length_index", b" 1:u64\n", b" 0:u64\n"),
        ("checksum_index", b" 2:u64\n", b" 3:u64\n"),
        ("result_move", b"94_40 $125#125", b"94_40 $124#124"),
        ("flags_destination", b"set flags#84", b"set rawLen#78"),
        ("widening", b"before payloadLen#74", b"before rawLen#78"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"validator header control passed unexpectedly: {label}")
    return {"nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": refused}


def observed_equality(nodes: list[str], manifest: Record) -> tuple[list[Record], str]:
    """Reconstruct each move, read and byte cast with the observed argument types and identifiers."""
    if tuple(nodes) != NODES:
        raise ValueError("unexpected validator header observation")
    rows = iter(nodes[1:])

    def statement() -> str:
        op, *fields = next(rows).split()
        if op == "seq":
            return f"(Ssequence {statement()} {statement()})"
        if op == "before":
            return "tail"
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

    body = statement()
    if next(rows, None) is not None:
        raise ValueError("trailing validator header statement")
    moves, terms = packet_clight_caller.operation_terms(manifest, ((94, range(32, 44)),))
    if [move["primitive"] for move in moves] != ["MoveCap", "MoveCap", "Move32"] * 4:
        raise ValueError("unexpected validator header move types")
    return moves, f"""
Theorem observed_header tail :
  header_code tail = {body}.
Proof. reflexivity. Qed.

Theorem observed_header_moves :
  header_moves = [{terms}].
Proof. reflexivity. Qed.
"""
