# SPDX-License-Identifier: Apache-2.0
"""Translate the [checked reader nodes](packet_clight_reader.py) into a Clight equality in Rocq."""

import re
from typing import Final

from toolchain import packet_clight_dump

type Record = dict[str, object]

_TYPES: Final = {
    "u8": "(Tint I8 Unsigned noattr)",
    "u64": "(Tlong Unsigned noattr)",
    "i64": "(Tlong Signed noattr)",
    "*u8": "(Tpointer (Tint I8 Unsigned noattr) noattr)",
    "*u64": "(Tpointer (Tlong Unsigned noattr) noattr)",
    "*struct#1": "(Tpointer (Tstruct 1%positive noattr) noattr)",
}


def _variable(token: str) -> tuple[str, str]:
    name, ty = token.split(":")
    return f"{int(name.split('#')[1])}%positive", _TYPES[ty]


def _declarations(line: str) -> str:
    entries = (_variable(token) for token in line.split()[1:])
    return "[" + "; ".join(f"({ident}, {ty})" for ident, ty in entries) + "]"


def _signature(token: str) -> tuple[str, str]:
    result, args = token.removesuffix(")").split("(")
    return _TYPES[result], "[" + "; ".join(_TYPES[arg] for arg in args.split(",")) + "]"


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


_PRIMITIVES: Final = {
    ("move", "Cap"): "MoveCap", ("move", "I64"): "Move64", ("move", "I32"): "Move32",
    ("advance", "Cap"): "Advance", ("load", "I64"): "Load64", ("load", "I32"): "Load8",
}


def observed_operations(manifest: Record) -> tuple[list[Record], str]:
    """Translate the Q39 operation records used by the [caller and reader](PacketClightCaller.v)."""
    operations = packet_clight_dump._records(manifest, "operations")
    selected: list[Record] = []
    terms = []
    for owner, numbers in ((50, range(1, 8)), (81, range(5, 9))):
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
    return selected, """
Theorem observed_operations :
  packet_operations = [""" + ";\n    ".join(terms) + """].
Proof. reflexivity. Qed.
"""
