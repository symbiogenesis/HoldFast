# SPDX-License-Identifier: Apache-2.0
"""Independent typed Clight fragments for the packet addition checks."""

import re
from copy import deepcopy
from typing import cast

from tests.harness import Case, ensure, raises
from toolchain.packet_clight_dump import addition_sites, typed_temporaries

type Record = dict[str, object]


def _fragment(signature: str, registers: dict[str, str], statements: str) -> str:
    """Expand numbered typed temporaries and their producer names in a small fixture."""
    declarations = "".join(
        f"  register {kind} {name};\n" for kind, names in registers.items() for name in names.split())
    body = re.sub(r"@(\d+)", r'builtin builtin "__vos_typed_1_\1"', statements)
    return signature + "\n{\n" + re.sub(r"%(\d+)", r"$__vos_typed_1_\1_result", declarations + body) + "}\n"


CLIGHT_DUMP = (_fragment(
    "unsigned char holdfast_span_read(unsigned char *backing, struct holdfast_span_byte *s, unsigned long long idx)",
    {
        "unsigned char *": "%27 %32",
        "struct holdfast_span_byte *": "%28",
        "unsigned long long *": "%29",
        "unsigned long long": "%30 %31",
        "unsigned char": "%33",
    },
    """  %27 = @27($backing);
  %28 = @28($s);
  %29 = @29(%28, 0LL);
  %30 = @30(%29);
  %31 = @31($idx);
  %32 = @32(%27, (long long) (%30 + %31) * 1LL);
  %33 = @33(%32);
  return %33;
""") + _fragment(
    "unsigned char ComputePacketChecksum(unsigned char *backing, struct holdfast_span_byte *pkt, "
    "unsigned char rawLen, unsigned long long payloadLen)",
    {
        "unsigned long long": "$i %1 %2 %3 %4 %7",
        "unsigned char *": "%5",
        "struct holdfast_span_byte *": "%6",
        "unsigned char": "$42",
    },
    """  $i = 0LLU;
  for (; 1; %1 = @1($i);, $i = %1 + 1) {
    %2 = @2($i);
    if (! (%2 < 4LLU)) { break; }
    %3 = @3($i);
    %4 = @4($payloadLen);
    if (%3 < %4) {
      %5 = @5($backing);
      %6 = @6($pkt);
      %7 = @7($i);
      $42 = holdfast_span_read(%5, %6, 4LLU + %7);
    }
  }
  return $42;
""") + _fragment(
    "void PrepareAndValidatePacket(unsigned char *backing, struct holdfast_Result_ValidatedPacket_ValidationError *out, "
    "struct holdfast_span_byte *dst, struct holdfast_span_byte *pkt)",
    {
        "unsigned char": "$rawLen %9",
        "unsigned long long": "$payloadLen $holdfast_eval_3 $holdfast_eval_4 $holdfast_eval_6 "
                              "$holdfast_eval_7 %10 %12 %15 %16 %17 %20 %23 %24 %25",
        "struct holdfast_span_byte *": "%13 %21",
        "unsigned long long *": "%14 %22",
        "int": "$holdfast_eval_5 $holdfast_eval_8 %11 %18 %19 %26",
    },
    """  $rawLen = 4U;
  %9 = @9($rawLen);
  $payloadLen = (unsigned long long) %9;
  %10 = @10($payloadLen);
  $holdfast_eval_5 = %10 > 4LLU;
  %11 = @11($holdfast_eval_5);
  if (!%11) {
    %12 = @12($payloadLen);
    $holdfast_eval_3 = 4LLU + %12;
    %13 = @13($pkt);
    %14 = @14(%13, 16LL);
    %15 = @15(%14);
    $holdfast_eval_4 = %15;
    %16 = @16($holdfast_eval_3);
    %17 = @17($holdfast_eval_4);
    $holdfast_eval_5 = %16 > %17;
  }
  %18 = @18($holdfast_eval_5);
  $holdfast_eval_8 = %18;
  %19 = @19($holdfast_eval_8);
  if (!%19) {
    %20 = @20($payloadLen);
    $holdfast_eval_6 = 4LLU + %20;
    %21 = @21($dst);
    %22 = @22(%21, 16LL);
    %23 = @23(%22);
    $holdfast_eval_7 = %23;
    %24 = @24($holdfast_eval_6);
    %25 = @25($holdfast_eval_7);
    $holdfast_eval_8 = %24 > %25;
  }
  %26 = @26($holdfast_eval_8);
  if (%26) { return; }
""")).encode()


def _sites() -> None:
    for dump, prefix in ((CLIGHT_DUMP, "1"), (CLIGHT_DUMP.replace(b"typed_1_", b"typed_201_"), "201")):
        expected = (
            ("ComputePacketChecksum", "i", 7, "holdfast_span_read"),
            ("PrepareAndValidatePacket", "payloadLen", 12, "pkt.Length"),
            ("PrepareAndValidatePacket", "payloadLen", 20, "dst.Length"),
        )

        temp = {number: f"$__vos_typed_{prefix}_{number}_result" for number in range(1, 34)}
        expressions = (
            {"bound": f"{temp[2]} < 4LLU", "selected": f"{temp[3]} < {temp[4]}",
             "pointers": f"{temp[5]}, {temp[6]}", "read_offset": f"(long long) ({temp[30]} + {temp[31]}) * 1LL"},
            {"widen": f"(unsigned long long) {temp[9]}", "limit": f"{temp[10]} > 4LLU",
             "packet_test": f"{temp[16]} > {temp[17]}"},
            {"destination_test": f"{temp[24]} > {temp[25]}"},
        )
        for index, (site, row) in enumerate(zip(addition_sites(dump), expected, strict=True)):
            declaration, operand, number, consumer = row
            name = f"__vos_typed_{prefix}_{number}"
            var = f"${name}_result"
            start, end = cast("list[int]", site["span"])
            ensure(dump[start:end] == f"4LLU + {var}".encode(), "incorrect Clight byte interval")
            spans = cast("dict[str, list[int]]", site.pop("expression_spans"))
            ensure({key: dump[begin:stop].decode() for key, (begin, stop) in spans.items()} == expressions[index],
                   "incorrect Clight expression spans")
            ensure(site == {"site_index": index, "declaration": declaration, "operand": operand,
                            "temporary": var, "builtin": name, "consumer": consumer, "span": [start, end]},
                   "Clight addition does not match its producer and consumer")


def _refusals() -> None:
    for before, after in (
        ("$i = 0LLU", "$i = 1LLU"),
        ("< 4LLU", "<= 4LLU"),
        ("< $__vos_typed_1_4_result", "> $__vos_typed_1_4_result"),
        ("holdfast_span_read", "different_read"),
        ("holdfast_span_read($__vos_typed_", "different_read($__vos_typed_"),
        ("holdfast_span_read($__vos_typed_1_5_result", "holdfast_span_read($__vos_typed_1_6_result"),
        ("0LL)", "8LL)"),
        ('"__vos_typed_1_31"($idx)', '"__vos_typed_1_31"($other)'),
        ("(long long)", "(int)"),
        ("* 1LL", "* 2LL"),
        ('"__vos_typed_1_33"($__vos_typed_1_32_result)', '"__vos_typed_1_33"($__vos_typed_1_27_result)'),
        ("return $__vos_typed_1_33_result;", "return 0;"),
        ('"__vos_typed_1_7"($i)', '"__vos_typed_1_7"($payloadLen)'),
        ('"__vos_typed_1_9"($rawLen)', '"__vos_typed_1_9"($flags)'),
        ("(unsigned long long)", "(unsigned long)"),
        (" > 4LLU", " >= 4LLU"),
        (" > $__vos_typed_1_17_result", " < $__vos_typed_1_17_result"),
        ('"__vos_typed_1_12"', '"__vos_typed_1_99"'),
        ("unsigned long long $__vos_typed_1_12_result", "long long $__vos_typed_1_12_result"),
        ("unsigned long long $holdfast_eval_6", "unsigned int $holdfast_eval_6"),
        ("$holdfast_eval_3 = 4LLU +", "$holdfast_eval_3 = 4LLU -"),
        ("$holdfast_eval_6 = 4LLU +", "$holdfast_eval_6 = 5LLU +"),
        ("4LLU + $__vos_typed_1_20_result", "4LLU + $__vos_typed_1_12_result"),
        ("4LLU + $__vos_typed_1_7_result", "4LLU + $__vos_typed_1_7_result + 1"),
        ("if (!$__vos_typed_1_19_result)", "if ($__vos_typed_1_19_result)"),
        ('"__vos_typed_1_13"($pkt)', '"__vos_typed_1_13"($dst)'),
        ("($dst)", "($pkt)"),
        ("16LL", "8LL"),
        ("($holdfast_eval_3)", "($holdfast_eval_4)"),
        (" > $__vos_typed_1_25_result", " >= $__vos_typed_1_25_result"),
        ("$holdfast_eval_6 = ", "$holdfast_eval_6 = 4LLU + $__vos_typed_1_20_result; $holdfast_eval_6 = "),
    ):
        changed = CLIGHT_DUMP.replace(before.encode(), after.encode(), 1)
        ensure(changed != CLIGHT_DUMP, f"fixture missing {before}")
        with raises(ValueError, msg=before):
            addition_sites(changed)
    checksum, validator = CLIGHT_DUMP.split(b"void PrepareAndValidatePacket")
    for dump in (b"", CLIGHT_DUMP + CLIGHT_DUMP, CLIGHT_DUMP[:-6],
                 b"void PrepareAndValidatePacket" + validator + checksum):
        with raises(ValueError):
            addition_sites(dump)


def _typed_input() -> tuple[bytes, Record]:
    """Give the three fragments separate operation spaces and nonconsecutive value identifiers."""
    functions: list[Record] = []
    operations: list[Record] = []
    fragments = CLIGHT_DUMP.decode().split("\n}\n")
    bodies: list[str] = []
    names: dict[str, int] = {}
    functions_and_operations = (
        (11, "holdfast_span_read", ["Cap", "Cap", "I64"], list(range(27, 34))),
        (22, "ComputePacketChecksum", ["Cap", "Cap", "I32", "I64"], [2, 3, 4, 5, 6, 7, 1]),
        (33, "PrepareAndValidatePacket", ["Cap"] * 4, list(range(9, 27))),
    )
    for fragment, (fid, name, arguments, order) in zip(fragments[:-1], functions_and_operations, strict=True):
        header, block = fragment.split("\n{\n")
        original = re.findall(r"  register .*?;\n", block)
        locals_ = [line for line in original if "__vos_typed_" not in line]
        body = block[len("".join(original)):]
        declarations: list[str] = []
        values = []
        for number, old in enumerate(order, 1):
            previous = f"__vos_typed_1_{old}"
            token = f"__vos_typed_{fid}_{number}"
            line, = (line for line in original if previous + "_result" in line)
            declarations.insert(0, line.replace(previous, token))
            body = re.sub(previous + r"(?!\d)", token, body)
            kind = "Cap" if "*" in line else "I64" if "long" in line else "I32"
            values.insert(0, {"value_id": fid * 100 + 2 * number, "kind": kind, "handle_id": []})
            if old in (14, 22, 29, 32):
                op, args = {"name": "advance"}, ["Cap", "I64"]
            elif old in (15, 23, 30, 33):
                op = {"name": "load", "payload_kind": kind, "width": 1 if old == 33 else 8,
                      "extension": "unsigned" if old == 33 else "none"}
                args = ["Cap"]
            else:
                op, args = {"name": "move", "payload_kind": kind}, [kind]
            operations.append({
                "function_id": fid, "operation_id": number, "token": token, "label": token + "_site",
                "operation": op, "parameter_kinds": args, "result_kind": [kind],
                "parameter_handle_ids": [[] for _ in args], "result_handle_id": [],
                "ordered_effects": ["memory_read" if op["name"] == "load" else "pure"],
            })
        params = header.split("(")[1].removesuffix(")").split(", ")
        parameters = [{"value_id": names.setdefault(param.split()[-1].lstrip("*"), 100 + len(names)),
                       "kind": kind, "handle_id": []} for param, kind in zip(params, arguments, strict=True)]
        for line in locals_:
            local = line.split("$")[1].strip(";\n")
            ident = int(local) if local.isdigit() else names.setdefault(local, 100 + len(names))
            values.append({"value_id": ident, "kind": "I64" if "long" in line else "I32", "handle_id": []})
        functions.append({
            "function_id": fid, "name": name, "defined": 1, "parameter_kinds": arguments,
            "result_kind": [] if fid == 33 else ["I32"], "values": parameters + values,
            "parameter_handle_ids": [[] for _ in arguments], "result_handle_id": [],
        })
        bodies.append(header + "\n{\n" + "".join(declarations + locals_) + body + "\n}\n")
    functions.extend([{"function_id": 4, "name": "external", "defined": 0}] * 2)
    return "".join(bodies).encode(), {"functions": functions, "operations": operations}


def _typed_results() -> None:
    dump, manifest = _typed_input()
    bound = typed_temporaries(dump, manifest)
    ensure(len(bound) == 32, "each checked producer must have one mapping")
    ensure(bound["$__vos_typed_11_7_result"] == {
        "function_id": 11, "kind": "I32", "type": "unsigned char", "value_id": 1114,
        "operation": {"name": "load", "payload_kind": "I32", "width": 1, "extension": "unsigned"},
    }, "unsigned load at end of read helper")
    for site, expected in zip(addition_sites(dump), [2212, 3308, 3324], strict=True):
        record = bound[cast("str", site["temporary"])]
        ensure(record["value_id"] == expected and record["operation"] == {"name": "move", "payload_kind": "I64"},
               "wrong typed source for a guarded addition")


def _typed_refusals() -> None:
    dump, manifest = _typed_input()
    for table, index, changes in (
        ("functions", 0, {"defined": True}), ("functions", 2, {"result_kind": ["I32"]}),
        ("functions", 1, {"parameter_kinds": ["Cap", "Cap", "I64", "I32"]}),
        ("functions", 0, {"function_id": 22}), ("functions", 0, {"name": "other"}),
        ("operations", 0, {"function_id": 33}), ("operations", 0, {"operation_id": True}),
        ("operations", 2, {"operation": {"name": "move", "payload_kind": "Cap"}}),
        ("operations", 2, {"parameter_kinds": ["I64", "Cap"]}),
        ("operations", 3, {"ordered_effects": ["pure"]}),
        ("operations", 4, {"token": "__vos_typed_11_4"}),
        ("operations", 6, {"result_kind": ["I64"]}),
        ("operations", 6, {"operation": {"name": "load", "payload_kind": "I32", "width": 1, "extension": "signed"}}),
        ("operations", 6, {"operation": {"name": "load", "payload_kind": "I32", "width": True, "extension": "unsigned"}}),
        ("operations", 13, {"result_handle_id": [1]}),
        ("operations", 22, {"label": "__vos_typed_33_10_site"}),
    ):
        changed = deepcopy(manifest)
        cast("list[Record]", changed[table])[index].update(changes)
        with raises(ValueError, msg=f"{table} {index} {changes}"):
            typed_temporaries(dump, changed)
    for changes in ({"value_id": True}, {"value_id": 0}, {"value_id": 1112}, {"kind": "Cap"}, {"handle_id": [7]}):
        changed = deepcopy(manifest)
        values = cast("list[Record]", cast("list[Record]", changed["functions"])[0]["values"])
        values[3].update(changes)
        with raises(ValueError, msg=f"invalid value {changes}"):
            typed_temporaries(dump, changed)
    changed = deepcopy(manifest)
    parameters = cast("list[Record]", cast("list[Record]", changed["functions"])[1]["values"])
    parameters[0], parameters[1] = parameters[1], parameters[0]
    with raises(ValueError, msg="shared backing parameter has a different identifier"):
        typed_temporaries(dump, changed)
    first, second = (f"$__vos_typed_22_{i}_result".encode() for i in (1, 2))
    swapped = dump.replace(first, b"placeholder", 1).replace(second, first, 1).replace(b"placeholder", second)
    with raises(ValueError, msg="swapped same-kind printed declarations"):
        typed_temporaries(swapped, manifest)
    values = cast("list[Record]", cast("list[Record]", manifest["functions"])[1]["values"])
    values[-3], values[-4] = values[-4], values[-3]
    with raises(ValueError, msg="swapped same-kind value IDs"):
        typed_temporaries(dump, manifest)


def cases() -> list[Case]:
    return [
        Case("clight-addition-byte-spans-and-consumers", _sites),
        Case("clight-refuses-changed-types-operands-guards-and-consumers", _refusals),
        Case("clight-binds-checked-results-to-typed-values", _typed_results),
        Case("clight-refuses-changed-typed-values-and-producers", _typed_refusals),
    ]
