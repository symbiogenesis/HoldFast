# SPDX-License-Identifier: Apache-2.0
"""Join the four [refusal arms and invalidation helper](PacketReject.ml) to their Q39 operations."""

from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight_binding, packet_clight_dump
from toolchain.hashing import read_bounded, sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Record = dict[str, object]
_ARMS: Final = (
    ("382", "Short", 383, 15),
    ("412", "Header", 413, 48),
    ("441", "Length", 442, 80),
    ("459!=460", "Checksum", 461, 102),
)


def _nodes() -> tuple[str, ...]:
    """Expected preorder, retaining all binary sequence nodes and temporary declarations."""
    lines: list[str] = ["holdfast_span_invalidate#57 compartment#48 void default", "parameters out#44:*struct#1 s#48:*struct#1"]
    temps: list[str] = []
    owner, reg, op = 57, 255, 1

    def builtin(signature: str, *args: str) -> str:
        nonlocal reg, op
        token = f"__vos_typed_{owner}_{op}"
        op += 1
        ty = signature.partition("(")[0]
        dest = "-" if ty == "void" else str(reg)
        lines.append(f"builtin {dest} {token} {signature} {' '.join(args)}")
        result = f"{token}_result#{reg}:{ty}"
        if ty != "void":
            reg += 1
            if owner == 57:
                temps.append(result)
        return result

    def pointer(arg: str, field: str, delta: int) -> str:
        ty = arg.split(":")[1]
        lines.extend(("seq", "seq"))
        ptr = builtin(f"{ty}({ty})", arg)
        return builtin(f"{field}({ty},i64)", ptr, f"{delta}:i64")

    for offset in (0, 8, 16):
        lines.append("seq")
        target = pointer("out#44:*struct#1", "*u64", offset)
        lines.append("seq")
        source = pointer("s#48:*struct#1", "*u64", offset)
        builtin("void(*u64,u64)", target, builtin("u64(*u64)", source))
    for offset in (24, 28, 32):
        if offset != 32:
            lines.append("seq")
        target = pointer("out#44:*struct#1", "*i32", offset)
        builtin("void(*i32,i32)", target, "0:i32")
    lines.insert(2, "temporaries " + " ".join(reversed(temps)))
    lines.append("validator backing#43:*u8 out#44:*struct#11 dst#61:*struct#1 pkt#64:*struct#1")
    owner = 94
    for reason, (guard, _, first_reg, first_op) in enumerate(_ARMS, start=1):
        reg, op = first_reg, first_op
        lines.append(f"reject {guard}")
        out = "out#44:*struct#11"
        for field, value in ((0, 0), (4, reason)):
            lines.append("seq")
            target = pointer(out, "*i32", field)
            builtin("void(*i32,i32)", target, f"{value}:i32")
        lines.extend(("seq", "seq"))
        record = pointer(out, "*struct#8", 8)
        count = builtin("*u64(*struct#8,i64)", record, "0:i64")
        builtin("void(*u64,u64)", count, "0:u64")
        lines.extend(("seq",) * 4)
        record = pointer(out, "*struct#8", 8)
        span = builtin("*struct#1(*struct#8,i64)", record, "8:i64")
        address = builtin("*struct#1(*struct#1)", span)
        dst = builtin("*struct#1(*struct#1)", "dst#61:*struct#1")
        lines.extend((f"call holdfast_span_invalidate#57 void(*struct#1,*struct#1) {address} {dst}", "return"))
    return tuple(lines)


NODES: Final = _nodes()
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal validator rejection or invalidation differs from the checked statements")


def observe(work: Path) -> Record:
    with packet_bundle.subject(work / "observed", "packet-reject.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    refused = []
    for label, old, new in (
        ("parameter_order", b"dst#61:*struct#1 pkt#64", b"pkt#64:*struct#1 dst#61"),
        ("input_descriptor", b"s#48:*struct#1\nbuiltin 258", b"out#44:*struct#1\nbuiltin 258"),
        ("retained_tag", b"#271:*i32 0:i32", b"#271:*i32 1:i32"),
        ("readable", b"#273:*i32 0:i32", b"#273:*i32 1:i32"),
        ("writable", b"#275:*i32 0:i32", b"#275:*i32 1:i32"),
        ("framing_status", b"#384:*i32 0:i32", b"#384:*i32 1:i32"),
        ("header_code", b"#416:*i32 2:i32", b"#416:*i32 3:i32"),
        ("length_code", b"#445:*i32 3:i32", b"#445:*i32 2:i32"),
        ("checksum_code", b"#464:*i32 4:i32", b"#464:*i32 1:i32"),
        ("copied_count", b" 0:u64\n", b" 1:u64\n"),
        ("view_offset", b"#469:*struct#8 8:i64", b"#469:*struct#8 0:i64"),
        ("call_target", b"call holdfast_span_invalidate#57", b"call holdfast_span_invalidate#56"),
        ("fallthrough", b"return\n", b"skip\n"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"packet rejection control passed unexpectedly: {label}")
    return {"nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
            "refused_observations": refused}


def _operation(manifest: Record, token: str) -> Record:
    row, = (op for op in packet_clight_dump._records(manifest, "operations") if op.get("token") == token)
    owner, index = map(int, token.split("_")[-2:])
    if (packet_clight_dump._identifier(row, "function_id") != owner
            or packet_clight_dump._identifier(row, "operation_id") != index):
        raise ValueError(f"wrong owner or operation number for {token}")
    number = index if owner == 57 else next(index - op for _, _, _, op in _ARMS if op <= index < op + 15)
    if owner == 57:
        primitive = (["CopyPtr", "Shift", "CopyPtr", "Shift", "ReadLong", "WriteLong"] * 3
                     + ["CopyPtr", "Shift", "WriteInt"] * 3)[number - 1]
    else:
        primitive = ("CopyPtr", "Shift", "WriteInt", "CopyPtr", "Shift", "WriteInt", "CopyPtr", "Shift",
                     "Shift", "WriteLong", "CopyPtr", "Shift", "Shift", "FieldAddr", "CopyPtr")[number]
    if primitive in ("WriteInt", "WriteLong", "FieldAddr"):
        args = ["Cap"]
        result = ["Cap"]
        operation: Record = {"name": "address"}
        if primitive != "FieldAddr":
            kind = "I32" if primitive == "WriteInt" else "I64"
            args.append(kind)
            result = []
            operation = {"name": "store", "payload_kind": kind, "width": 4 if kind == "I32" else 8}
        if (canonical_bytes(row.get("operation")) != canonical_bytes(operation)
                or row.get("parameter_kinds") != args or row.get("result_kind") != result
                or row.get("parameter_handle_ids") != [[] for _ in args] or row.get("result_handle_id") != []
                or row.get("ordered_effects") != ["pure" if result else "memory_write"]):
            raise ValueError(f"wrong address or store operation for {token}")
    else:
        role = {"CopyPtr": "move", "Shift": "advance", "ReadLong": "load"}[primitive]
        operation = packet_clight_dump._producer(row, role, "I64" if role == "load" else "Cap")
    return {"token": token, "operation": operation, "primitive": primitive}


def observed_equality(nodes: list[str], manifest: Record) -> tuple[list[Record], str]:
    if tuple(nodes) != NODES:
        raise ValueError("unexpected packet rejection observation")
    rows = iter(nodes[3:])
    ops: list[Record] = []

    def expression(arg: str) -> str:
        if arg.endswith(":i32"):
            return f"(Econst_int (Int.repr {int(arg.removesuffix(':i32'))}%Z) type_int32s)"
        return packet_clight_binding._expression(arg)

    def statement() -> str:
        op, *args = next(rows).split()
        if op == "seq":
            return f"(Ssequence {statement()} {statement()})"
        if op == "return":
            return "(Sreturn None)"
        if op == "call":
            target, sig, *operands = args
            result, types = packet_clight_binding._signature(sig)
            function = f"(Evar {int(target.split('#')[1])}%positive (Tfunction {types} {result} cc_default))"
            return f"(Scall None {function} {packet_clight_binding._arguments(operands)})"
        dest, token, sig, *operands = args
        ops.append(_operation(manifest, token))
        result, types = packet_clight_binding._signature(sig)
        ef = f'(EF_builtin "{token}" (signature_of_type {types} {result} cc_default))'
        output = "None" if dest == "-" else f"(Some {int(dest)}%positive)"
        return f"(Sbuiltin {output} {ef} {types} [{'; '.join(map(expression, operands))}])"

    body = statement()
    parameters = packet_clight_binding._declarations(next(rows))
    arms = []
    for guard, reason, _, _ in _ARMS:
        if next(rows) != f"reject {guard}":
            raise ValueError("wrong rejection guard")
        arms.append(f"reject_code {reason} = {statement()}")
    if next(rows, None) is not None:
        raise ValueError("unexpected statements after rejection")
    cases = " /\\\n    ".join(arms)
    terms = ";\n    ".join(f'("{row["token"]}", {row["primitive"]})' for row in ops)
    return ops, f"""
Theorem observed_invalidate cp :
  invalidate cp = mkfunction cp Tvoid cc_default
    {packet_clight_binding._declarations(nodes[1])} [] {packet_clight_binding._declarations(nodes[2])}
    {body}.
Proof. reflexivity. Qed.

Theorem observed_validator_params : validator_params = {parameters}.
Proof. reflexivity. Qed.

Theorem observed_rejections :
  {cases}.
Proof. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. Qed.

Theorem observed_rejection_operations :
  reject_ops = [{terms}].
Proof. reflexivity. Qed.
"""
