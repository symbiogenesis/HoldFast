# SPDX-License-Identifier: Apache-2.0
"""Independent typed Clight fragments for the packet addition checks."""

import re
from typing import cast

from tests.harness import Case, ensure, raises
from toolchain.packet_clight_dump import addition_sites


def _fragment(signature: str, registers: dict[str, str], statements: str) -> str:
    """Expand numbered typed temporaries and their producer names in a small fixture."""
    declarations = "".join(
        f"  register {kind} {name};\n" for kind, names in registers.items() for name in names.split())
    body = re.sub(r"@(\d+)", r'builtin builtin "__vos_typed_1_\1"', statements)
    return signature + "\n{\n" + re.sub(r"%(\d+)", r"$__vos_typed_1_\1_result", declarations + body) + "}\n"


CLIGHT_DUMP = (_fragment(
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
        for index, (site, row) in enumerate(zip(addition_sites(dump), expected, strict=True)):
            declaration, operand, number, consumer = row
            name = f"__vos_typed_{prefix}_{number}"
            var = f"${name}_result"
            start, end = cast("list[int]", site["span"])
            ensure(dump[start:end] == f"4LLU + {var}".encode(), "incorrect Clight byte interval")
            ensure(site == {"site_index": index, "declaration": declaration, "operand": operand,
                            "temporary": var, "builtin": name, "consumer": consumer, "span": [start, end]},
                   "Clight addition does not match its producer and consumer")


def _refusals() -> None:
    for before, after in (
        ("$i = 0LLU", "$i = 1LLU"),
        ("< 4LLU", "<= 4LLU"),
        ("< $__vos_typed_1_4_result", "> $__vos_typed_1_4_result"),
        ("holdfast_span_read", "different_read"),
        ('"__vos_typed_1_7"($i)', '"__vos_typed_1_7"($payloadLen)'),
        ('"__vos_typed_1_9"($rawLen)', '"__vos_typed_1_9"($flags)'),
        ("(unsigned long long)", "(unsigned long)"),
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


def cases() -> list[Case]:
    return [
        Case("clight-addition-byte-spans-and-consumers", _sites),
        Case("clight-refuses-changed-types-operands-guards-and-consumers", _refusals),
    ]
