# SPDX-License-Identifier: Apache-2.0
"""Check the [disjointness helper](PacketDisjoint.ml) and reconstruct its whole body in Rocq."""

from pathlib import Path
from typing import Final

from toolchain import (
    packet_bundle,
    packet_clight_binding,
    packet_clight_caller,
    packet_clight_guards,
)
from toolchain.hashing import read_bounded, sha256_bytes

type Record = dict[str, object]
_FIELDS: Final = (1, 4, 8, 11, 14, 17, 20, 23, 26, 29)


def _register(index: int, ty: str) -> str:
    return f"__vos_typed_60_{index}_result#{275 + index}:{ty}"


def _declarations() -> str:
    regs = {7: _register(7, "i32")}
    for start in _FIELDS:
        for index, ty in enumerate(("*struct#1", "*u64", "u64"), start):
            regs[index] = _register(index, ty)
    return "temporaries " + " ".join(regs[index] for index in range(31, 0, -1)) + " $121#121:i32"


def _read(index: int, source: str, offset: int) -> tuple[str, ...]:
    return (
        "seq", "seq",
        f"builtin {275 + index} __vos_typed_60_{index} *struct#1(*struct#1) {source}:*struct#1",
        f"builtin {276 + index} __vos_typed_60_{index + 1} *u64(*struct#1,i64) {_register(index, '*struct#1')} {offset}:i64",
        f"builtin {277 + index} __vos_typed_60_{index + 2} u64(*u64) {_register(index + 1, '*u64')}",
    )


def _gap(index: int, left: str, right: str) -> tuple[str, ...]:
    size, hi, lo = (_register(index + i, "u64") for i in (2, 5, 8))
    return (
        "seq", "seq", *_read(index, left, 16), "seq", *_read(index + 3, right, 8), *_read(index + 6, left, 8),
        f"return le:i32({size},sub:u64({hi},{lo}))",
    )


NODES: Final = (
    "holdfast_span_disjoint#60 compartment#48 i32 default",
    "parameters a#58:*struct#1 b#59:*struct#1",
    _declarations(),
    "seq", "seq", "seq", *_read(1, "a#58", 16),
    "if eq:i32(__vos_typed_60_3_result#278:u64,0:u64)",
    "set 121 1:i32",
    "seq", *_read(4, "b#59", 16),
    "set 121 cast:i32(cast:bool(eq:i32(__vos_typed_60_6_result#281:u64,0:u64)))",
    "seq", "builtin 282 __vos_typed_60_7 i32(i32) $121#121:i32",
    "if __vos_typed_60_7_result#282:i32",
    "return 1:i32", "skip",
    "seq", "seq", "seq", *_read(8, "a#58", 8), *_read(11, "b#59", 8),
    "if le:i32(__vos_typed_60_10_result#285:u64,__vos_typed_60_13_result#288:u64)",
    *_gap(14, "a#58", "b#59"), "skip", *_gap(23, "b#59", "a#58"),
)
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal disjointness helper differs from the checked statements")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-disjoint.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    refused = []
    for label, old, new in (
        ("empty", b"if eq:i32", b"if le:i32"),
        ("length", b" 16:i64", b" 8:i64"),
        ("base", b" 8:i64", b" 0:i64"),
        ("order", b"if le:i32", b"if lt:i32"),
        ("touching", b"return le:i32", b"return lt:i32"),
        ("forward_gap", b"sub:u64", b"add:u64"),
        ("reverse_gap", b"sub:u64(__vos_typed_60_28", b"sub:u64(__vos_typed_60_31"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"disjointness control passed unexpectedly: {label}")
    return {"nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": refused}


def observed_equality(nodes: list[str], manifest: Record) -> tuple[list[Record], str]:
    if tuple(nodes) != NODES:
        raise ValueError("unexpected disjointness observation")
    operations, _ = packet_clight_caller.operation_terms(manifest, ((60, range(1, 32)),))
    _, parameters, temporaries, *tree = nodes
    rows = iter(tree)
    terms = []
    expression = packet_clight_guards._expression

    def statement() -> str:
        op, *args = next(rows).split()
        if op == "seq":
            return f"(Ssequence {statement()} {statement()})"
        if op == "if":
            return f"(Sifthenelse {expression(args[0])} {statement()} {statement()})"
        if op == "set":
            return f"(Sset {int(args[0])}%positive {expression(args[1])})"
        if op == "return":
            return f"(Sreturn (Some {expression(args[0])}))"
        if op == "skip":
            return "Sskip"
        dest, name, sig, *operands = args
        result, types = packet_clight_binding._signature(sig)
        ef = f'(EF_builtin "{name}" (signature_of_type {types} {result} cc_default))'
        record = operations[len(terms)]
        if record["token"] != name:
            raise ValueError("disjointness token order differs from the observed statements")
        terms.append(f"({ef}, {record['primitive']})")
        return f"(Sbuiltin (Some {int(dest)}%positive) {ef} {types} [{'; '.join(map(expression, operands))}])"

    body = statement()
    if next(rows, None) is not None or len(terms) != len(operations):
        raise ValueError("unconsumed disjointness statement or operation")
    # The one Boolean move is separate from the ten groups of three field operations.
    terms.insert(0, terms.pop(6))
    table = ";\n    ".join(terms)
    return operations, f"""
Theorem observed_disjoint cp :
  helper cp = mkfunction cp type_int32s cc_default
    {packet_clight_binding._declarations(parameters)} [] {packet_clight_binding._declarations(temporaries)}
    {body}.
Proof. reflexivity. Qed.

Theorem observed_disjoint_operations :
  operations = [{table}].
Proof. reflexivity. Qed.
"""
