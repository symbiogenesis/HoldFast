# SPDX-License-Identifier: Apache-2.0
"""Check packet observations and translate [reader nodes](packet_clight_reader.py) into a Clight equality in Rocq."""

import re
from pathlib import Path
from typing import Final

from toolchain import packet_bundle
from toolchain.hashing import read_bounded, sha256_bytes

_TYPES: Final = {
    "i32": "type_int32s",
    "u8": "(Tint I8 Unsigned noattr)",
    "u64": "(Tlong Unsigned noattr)",
    "i64": "(Tlong Signed noattr)",
    "*i32": "(Tpointer type_int32s noattr)",
    "*struct#8": "(Tpointer (Tstruct 8%positive noattr) noattr)",
    "*struct#11": "(Tpointer (Tstruct 11%positive noattr) noattr)",
    "*u8": "(Tpointer (Tint I8 Unsigned noattr) noattr)",
    "*u64": "(Tpointer (Tlong Unsigned noattr) noattr)",
    "struct#1": "(Tstruct 1%positive noattr)",
    "*struct#1": "(Tpointer (Tstruct 1%positive noattr) noattr)",
}


def observe_statements(
    work: Path, filename: str, nodes: tuple[str, ...], mutations: tuple[tuple[str, bytes, bytes], ...],
    *, mismatch: str, subject: str,
) -> dict[str, object]:
    """Match a complete statement tree, then check that each changed observation fails."""
    expected = ("\n".join(nodes) + "\n").encode("ascii")

    def check(data: bytes) -> None:
        if data != expected:
            raise ValueError(mismatch)

    with packet_bundle.subject(work / "observed", filename).open("rb") as stream:
        raw = read_bounded(stream, len(expected))
    check(raw)
    refused = []
    for label, old, new in mutations:
        try:
            check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"{subject} control passed unexpectedly: {label}")
    return {
        "nodes": raw.decode("ascii").splitlines(),
        "nodes_sha256": sha256_bytes(raw),
        "refused_observations": refused,
    }


def _variable(token: str) -> tuple[str, str]:
    name, ty = token.split(":")
    return f"{int(name.split('#')[1])}%positive", _TYPES[ty]


def _declarations(line: str) -> str:
    entries = (_variable(token) for token in line.split()[1:])
    return "[" + "; ".join(f"({ident}, {ty})" for ident, ty in entries) + "]"


def _signature(token: str) -> tuple[str, str]:
    result, args = token.removesuffix(")").split("(")
    output = "Tvoid" if result == "void" else _TYPES[result]
    return output, "[" + "; ".join(_TYPES[arg] for arg in args.split(",")) + "]"


def _expression(token: str) -> str:
    """Decode the fixed register, constant, cast and binary trees after exact inventory comparison."""
    if "(" not in token:
        if "#" in token:
            ident, ty = _variable(token)
            return f"(Etempvar {ident} {ty})"
        value, ty = token.split(":")
        return f"(Econst_long (Int64.repr {int(value)}%Z) {_TYPES[ty]})"
    head, args = token.removesuffix(")").split("(", 1)
    op, ty = head.split(":")
    if op == "cast":
        return f"(Ecast {_expression(args)} {_TYPES[ty]})"
    # Only the left argument of multiplication contains a nested operator.
    left, right = args.rsplit(",", 1)
    operator = {"mul": "Omul", "add": "Oadd"}[op]
    return f"(Ebinop {operator} {_expression(left)} {_expression(right)} {_TYPES[ty]})"


def _arguments(tokens: list[str]) -> str:
    return "[" + "; ".join(_expression(token) for token in tokens) + "]"


def observed_equality(nodes: list[str]) -> str:
    """Reconstruct the parameterized function and the caller's statement from the observed operands."""
    from toolchain import packet_clight_reader

    if tuple(nodes) != packet_clight_reader.NODES:
        raise ValueError("unexpected packet reader observation")
    header, params, temps, *operations, ret, body, call, _move = nodes
    statements = {"return": f"(Sreturn (Some {_expression(ret.split()[1])}))"}
    for line in operations:
        _, dest, name, signature, *args = line.split()
        result, types = _signature(signature)
        ef = f'(EF_builtin "{name}" (signature_of_type {types} {result} cc_default))'
        statements[dest] = f"(Sbuiltin (Some {int(dest)}%positive) {ef} {types} {_arguments(args)})"

    # Preserve binary grouping. The observer visits both children before printing each pair.
    tree = body.split()[1].replace("(", "(Ssequence ").replace(",", " ")
    code = re.sub(r"[0-9]+|return", lambda m: statements[m[0]], tree)
    _, _, _, output, callee, signature, *args = call.split()
    result, types = _signature(signature)
    function = f"(Evar {int(callee.split('#')[1])}%positive (Tfunction {types} {result} cc_default))"
    return f"""
Theorem observed_read (cp : compartment) :
  reader cp = mkfunction cp {_TYPES[header.split()[2]]} cc_default
    {_declarations(params)} [] {_declarations(temps)} {code} /\\
  read_site = Scall (Some {_variable(output)[0]}) {function} {_arguments(args)}.
Proof. split; reflexivity. Qed.
"""
