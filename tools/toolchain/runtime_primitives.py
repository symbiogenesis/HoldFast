# SPDX-License-Identifier: Apache-2.0
"""Check [scalar operations](../../docs/language/first-release.md#primitive-semantics),
[UTF-8 and bounded formatting](../../docs/language/first-release.md#bytes-and-text).
"""

from __future__ import annotations

import subprocess
import tempfile
from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Final

from toolchain import rocq_cache, solver_ledger, utf8_scan
from toolchain.hashing import inner_worker_budget, sha256_bytes

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
RUNTIME_PRIMITIVES_V: Final = TOOLS_DIR / "rocq" / "runtime_primitives.v"
TEXT_BUILDER_INLINE_MAX: Final = 256

RUNTIME_PRIMITIVE_THEOREMS: Final[tuple[str, ...]] = (
    "trunc_div_rem_identity",
    "checked_add_sound",
    "checked_sub_sound",
    "checked_mul_sound",
    "checked_div_zero_before_overflow",
    "wrapping_in_range",
    "saturating_in_range_and_exact",
    "checked_shift_sound",
    "widening_from_exact",
    "try_from_range_sound",
    "char_scalar_boundaries",
    "utf8_boundary_controls",
    "utf8_chunk_correct",
    "utf8_join_correct",
    "utf8_join_laws",
    "utf8_ordered_validation",
    "tb_write_exact_fit",
    "tb_write_exhaustion_preserves_state",
    "tb_write_rejects_malformed_chunk",
    "tb_write_preflight_equivalent",
    "tb_write_bounded_equivalent",
    "format_u8_dec_valid_utf8_and_bounded",
    "format_u8_dec_exact",
    "word_count_full_buffer_hit_and_failed_insert_frame",
)


@dataclass(frozen=True, slots=True)
class WidthSpec:
    """Target representation metadata for a first-release integer width."""

    name: str
    bits: int
    signed: bool
    c_type: str
    unsigned_c_type: str

    @property
    def min_val(self) -> int:
        return -(1 << (self.bits - 1)) if self.signed else 0

    @property
    def max_val(self) -> int:
        return (1 << (self.bits - 1)) - 1 if self.signed else (1 << self.bits) - 1


INT_WIDTHS: Final[tuple[WidthSpec, ...]] = (
    WidthSpec("u8", 8, False, "unsigned char", "unsigned char"),
    WidthSpec("u16", 16, False, "unsigned short", "unsigned short"),
    WidthSpec("u32", 32, False, "unsigned int", "unsigned int"),
    WidthSpec("u64", 64, False, "unsigned long", "unsigned long"),
    WidthSpec("usize", 64, False, "unsigned long", "unsigned long"),
    WidthSpec("i8", 8, True, "signed char", "unsigned char"),
    WidthSpec("i16", 16, True, "short", "unsigned short"),
    WidthSpec("i32", 32, True, "int", "unsigned int"),
    WidthSpec("i64", 64, True, "long", "unsigned long"),
)
WIDTH_BY_NAME: Final[dict[str, WidthSpec]] = {spec.name: spec for spec in INT_WIDTHS}


@dataclass(frozen=True, slots=True)
class RepresentationLaw:
    """Published mapping from a HoldFast type/operation to its C symbol and Rocq law."""

    holdfast_op: str
    c_type: str
    c_symbol: str
    rocq_theorem: str

    def as_json(self) -> dict[str, str]:
        return {
            "holdfast_op": self.holdfast_op,
            "c_type": self.c_type,
            "c_symbol": self.c_symbol,
            "rocq_theorem": self.rocq_theorem,
        }


def _build_primitive_representations() -> dict[str, RepresentationLaw]:
    table: dict[str, RepresentationLaw] = {
        "type:bool": RepresentationLaw("bool", "int", "int", "RuntimePrimitives.widening_from_exact"),
        "type:char": RepresentationLaw("char", "unsigned int", "unsigned int", "RuntimePrimitives.char_scalar_boundaries"),
        "type:Unit": RepresentationLaw("Unit", "void", "void", "RuntimePrimitives.widening_from_exact"),
        "type:byte": RepresentationLaw("byte", "unsigned char", "unsigned char", "RuntimePrimitives.wrapping_in_range"),
        "type:ArithmeticError": RepresentationLaw(
            "ArithmeticError", "int", "int", "RuntimePrimitives.checked_add_sound"
        ),
        "type:ConversionError": RepresentationLaw(
            "ConversionError", "int", "int", "RuntimePrimitives.try_from_range_sound"
        ),
        "type:CapacityError": RepresentationLaw(
            "CapacityError", "int", "int", "RuntimePrimitives.tb_write_exhaustion_preserves_state"
        ),
        "char.TryFrom(u32)": RepresentationLaw(
            "char.TryFrom(u32)",
            "struct holdfast_result_char_conv",
            "holdfast_char_try_from_u32",
            "RuntimePrimitives.char_scalar_boundaries",
        ),
        "utf8.Valid": RepresentationLaw(
            "ValidUtf8",
            "int",
            "holdfast_utf8_valid",
            "RuntimePrimitives.utf8_boundary_controls",
        ),
        "TextBuilder.Empty": RepresentationLaw(
            "TextBuilder.Empty",
            "struct holdfast_text_builder",
            "holdfast_tb_init",
            "RuntimePrimitives.tb_write_exact_fit",
        ),
        "TextBuilder.Write": RepresentationLaw(
            "TextBuilder.Write",
            "struct holdfast_result_usize_cap",
            "holdfast_tb_write_bytes",
            "RuntimePrimitives.tb_write_preflight_equivalent",
        ),
        "TextBuilder.WriteBound": RepresentationLaw(
            "TextBuilder.WriteBound",
            "int",
            "holdfast_tb_has_room",
            "RuntimePrimitives.tb_write_bounded_equivalent",
        ),
        "IFormat<u8>": RepresentationLaw(
            "IFormat<u8>.Format",
            "struct holdfast_result_usize_cap",
            "holdfast_tb_write_u8",
            "RuntimePrimitives.format_u8_dec_valid_utf8_and_bounded",
        ),
        "IFormat<i32>": RepresentationLaw(
            "IFormat<i32>.Format",
            "struct holdfast_result_usize_cap",
            "holdfast_tb_write_i32",
            "RuntimePrimitives.tb_write_exact_fit",
        ),
        "IFormat<usize>": RepresentationLaw(
            "IFormat<usize>.Format",
            "struct holdfast_result_usize_cap",
            "holdfast_tb_write_usize",
            "RuntimePrimitives.tb_write_exact_fit",
        ),
        "IFormat<bool>": RepresentationLaw(
            "IFormat<bool>.Format",
            "struct holdfast_result_usize_cap",
            "holdfast_tb_write_bool",
            "RuntimePrimitives.tb_write_exact_fit",
        ),
    }
    for spec in INT_WIDTHS:
        w = spec.name
        table[f"type:{w}"] = RepresentationLaw(w, spec.c_type, spec.c_type, "RuntimePrimitives.wrapping_in_range")
        for op, thm in (
            ("CheckedAdd", "RuntimePrimitives.checked_add_sound"),
            ("CheckedSub", "RuntimePrimitives.checked_sub_sound"),
            ("CheckedMul", "RuntimePrimitives.checked_mul_sound"),
            ("CheckedNeg", "RuntimePrimitives.checked_add_sound"),
            ("CheckedDiv", "RuntimePrimitives.checked_div_zero_before_overflow"),
            ("CheckedRem", "RuntimePrimitives.checked_div_zero_before_overflow"),
        ):
            table[f"{w}.{op}"] = RepresentationLaw(
                f"{w}.{op}", f"struct holdfast_result_{w}_arith", f"holdfast_{op.lower()}_{w}", thm
            )
        for op in ("CheckedShiftLeft", "CheckedShiftRight"):
            table[f"{w}.{op}"] = RepresentationLaw(
                f"{w}.{op}",
                f"struct holdfast_result_{w}_arith",
                f"holdfast_{op.lower()}_{w}",
                "RuntimePrimitives.checked_shift_sound",
            )
        for op in ("WrappingAdd", "WrappingSub", "WrappingMul", "WrappingNeg", "WrappingShiftLeft"):
            table[f"{w}.{op}"] = RepresentationLaw(
                f"{w}.{op}", spec.c_type, f"holdfast_{op.lower()}_{w}", "RuntimePrimitives.wrapping_in_range"
            )
        for op in ("SaturatingAdd", "SaturatingSub", "SaturatingMul", "SaturatingNeg"):
            table[f"{w}.{op}"] = RepresentationLaw(
                f"{w}.{op}", spec.c_type, f"holdfast_{op.lower()}_{w}", "RuntimePrimitives.saturating_in_range_and_exact"
            )
        for dst in INT_WIDTHS:
            table[f"{dst.name}.TryFrom({w})"] = RepresentationLaw(
                f"{dst.name}.TryFrom({w})",
                f"struct holdfast_result_{dst.name}_conv",
                f"holdfast_try_from_{w}_to_{dst.name}",
                "RuntimePrimitives.try_from_range_sound",
            )
    return table


PRIMITIVE_REPRESENTATIONS: Final[dict[str, RepresentationLaw]] = _build_primitive_representations()


def _emit_int_helpers_c() -> str:
    lines: list[str] = [
        "#ifndef HOLDFAST_RUNTIME_PRIMITIVES_H",
        "#define HOLDFAST_RUNTIME_PRIMITIVES_H",
        "",
        "/* Freestanding HoldFast Q25aw runtime primitives (zero heap, zero libc, UB-free). */",
        "#define HF_ARITH_OVERFLOW 1",
        "#define HF_ARITH_ZERO_DIVISOR 2",
        "#define HF_ARITH_INVALID_SHIFT 3",
        "#define HF_CONV_OUT_OF_RANGE 1",
        "#define HF_CAP_EXHAUSTED 1",
        "",
        "struct holdfast_result_char_conv { int is_ok; int err; unsigned int ok; };",
        "struct holdfast_result_usize_cap { int is_ok; int err; unsigned long ok; };",
        "",
    ]
    for spec in INT_WIDTHS:
        w = spec.name
        c_ty = spec.c_type
        u_ty = spec.unsigned_c_type
        bits = spec.bits
        lo = spec.min_val
        hi = spec.max_val
        if spec.signed:
            lo_lit = f"(-{abs(lo) - 1}L - 1L)" if bits == 64 else f"({lo})"
            hi_lit = f"{hi}L" if bits == 64 else f"{hi}"
        else:
            lo_lit = "0UL" if bits == 64 else "0U"
            hi_lit = f"{hi}UL" if bits == 64 else f"{hi}U"
        mask_expr = "(~0UL)" if bits == 64 else f"((1UL << {bits}) - 1UL)"
        sign_bit_expr = f"(1UL << ({bits} - 1))"

        lines.extend([
            f"struct holdfast_result_{w}_arith {{ int is_ok; int err; {c_ty} ok; }};",
            f"struct holdfast_result_{w}_conv {{ int is_ok; int err; {c_ty} ok; }};",
            "",
            f"static inline {c_ty} holdfast_wrap_{w}(unsigned long bits) {{",
            f"    unsigned long masked = bits & {mask_expr};",
        ])
        if spec.signed:
            lines.extend([
                f"    if (masked & {sign_bit_expr}) {{",
                f"        unsigned long neg_mag = ((~masked) + 1UL) & {mask_expr};",
                f"        if (neg_mag == {sign_bit_expr}) return ({c_ty}){lo_lit};",
                f"        return ({c_ty})(-(long)neg_mag);",
                "    }",
                f"    return ({c_ty})masked;",
            ])
        else:
            lines.append(f"    return ({c_ty})masked;")
        lines.extend([
            "}",
            "",
            f"static inline unsigned long holdfast_bits_{w}({c_ty} x) {{",
            f"    return (unsigned long)({u_ty})x;",
            "}",
            "",
            f"static inline {c_ty} holdfast_wrappingadd_{w}({c_ty} a, {c_ty} b) {{",
            f"    return holdfast_wrap_{w}(holdfast_bits_{w}(a) + holdfast_bits_{w}(b));",
            "}",
            f"static inline {c_ty} holdfast_wrappingsub_{w}({c_ty} a, {c_ty} b) {{",
            f"    return holdfast_wrap_{w}(holdfast_bits_{w}(a) - holdfast_bits_{w}(b));",
            "}",
            f"static inline {c_ty} holdfast_wrappingmul_{w}({c_ty} a, {c_ty} b) {{",
            f"    return holdfast_wrap_{w}(holdfast_bits_{w}(a) * holdfast_bits_{w}(b));",
            "}",
            f"static inline {c_ty} holdfast_wrappingneg_{w}({c_ty} a) {{",
            f"    return holdfast_wrap_{w}(0UL - holdfast_bits_{w}(a));",
            "}",
            f"static inline {c_ty} holdfast_wrappingshiftleft_{w}({c_ty} a, unsigned long count) {{",
            f"    if (count >= {bits}UL) return ({c_ty})0;",
            f"    return holdfast_wrap_{w}(holdfast_bits_{w}(a) << (unsigned int)count);",
            "}",
            "",
            f"static inline struct holdfast_result_{w}_arith holdfast_checkedadd_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r = {{0, 0, ({c_ty})0}};",
            f"    {c_ty} sum = holdfast_wrappingadd_{w}(a, b);",
        ])
        if spec.signed:
            lines.append("    if ((b > 0 && a > " + hi_lit + " - b) || (b < 0 && a < " + lo_lit + " - b)) {")
        else:
            lines.append("    if (sum < a) {")
        lines.extend([
            "        r.err = HF_ARITH_OVERFLOW; return r;",
            "    }",
            "    r.is_ok = 1; r.ok = sum; return r;",
            "}",
            "",
            f"static inline struct holdfast_result_{w}_arith holdfast_checkedsub_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r = {{0, 0, ({c_ty})0}};",
            f"    {c_ty} diff = holdfast_wrappingsub_{w}(a, b);",
        ])
        if spec.signed:
            lines.append("    if ((b > 0 && a < " + lo_lit + " + b) || (b < 0 && a > " + hi_lit + " + b)) {")
        else:
            lines.append("    if (a < b) {")
        lines.extend([
            "        r.err = HF_ARITH_OVERFLOW; return r;",
            "    }",
            "    r.is_ok = 1; r.ok = diff; return r;",
            "}",
            "",
            f"static inline struct holdfast_result_{w}_arith holdfast_checkedmul_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r = {{0, 0, ({c_ty})0}};",
            f"    {c_ty} prod = holdfast_wrappingmul_{w}(a, b);",
        ])
        if spec.signed:
            lines.extend([
                "    if (a == 0 || b == 0) { r.is_ok = 1; r.ok = 0; return r; }",
                f"    if ((a == ({c_ty})-1 && b == ({c_ty}){lo_lit}) || (b == ({c_ty})-1 && a == ({c_ty}){lo_lit})) {{",
                "        r.err = HF_ARITH_OVERFLOW; return r;",
                "    }",
                "    if ((a > 0 && b > 0 && a > " + hi_lit + " / b) ||",
                "        (a > 0 && b < 0 && b < " + lo_lit + " / a) ||",
                "        (a < 0 && b > 0 && a < " + lo_lit + " / b) ||",
                "        (a < 0 && b < 0 && a < " + hi_lit + " / b)) {",
                "        r.err = HF_ARITH_OVERFLOW; return r;",
                "    }",
            ])
        else:
            lines.append(f"    if (b != 0 && a > ({c_ty})({hi_lit}) / b) {{ r.err = HF_ARITH_OVERFLOW; return r; }}")
        lines.extend([
            "    r.is_ok = 1; r.ok = prod; return r;",
            "}",
            "",
            f"static inline struct holdfast_result_{w}_arith holdfast_checkedneg_{w}({c_ty} a) {{",
            f"    struct holdfast_result_{w}_arith r = {{0, 0, ({c_ty})0}};",
        ])
        if spec.signed:
            lines.append(f"    if (a == ({c_ty}){lo_lit}) {{ r.err = HF_ARITH_OVERFLOW; return r; }}")
            lines.append(f"    r.is_ok = 1; r.ok = ({c_ty})(-a); return r;")
        else:
            lines.append("    if (a != 0) { r.err = HF_ARITH_OVERFLOW; return r; }")
            lines.append(f"    r.is_ok = 1; r.ok = ({c_ty})0; return r;")
        lines.extend([
            "}",
            "",
            f"static inline struct holdfast_result_{w}_arith holdfast_checkeddiv_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r = {{0, 0, ({c_ty})0}};",
            "    if (b == 0) { r.err = HF_ARITH_ZERO_DIVISOR; return r; }",
        ])
        if spec.signed:
            lines.append(f"    if (a == ({c_ty}){lo_lit} && b == ({c_ty})-1) {{ r.err = HF_ARITH_OVERFLOW; return r; }}")
        lines.extend([
            f"    r.is_ok = 1; r.ok = ({c_ty})(a / b); return r;",
            "}",
            "",
            f"static inline struct holdfast_result_{w}_arith holdfast_checkedrem_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r = {{0, 0, ({c_ty})0}};",
            "    if (b == 0) { r.err = HF_ARITH_ZERO_DIVISOR; return r; }",
        ])
        if spec.signed:
            lines.append(f"    if (a == ({c_ty}){lo_lit} && b == ({c_ty})-1) {{ r.is_ok = 1; r.ok = ({c_ty})0; return r; }}")
        lines.extend([
            f"    r.is_ok = 1; r.ok = ({c_ty})(a % b); return r;",
            "}",
            "",
            f"static inline {c_ty} holdfast_saturatingadd_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r = holdfast_checkedadd_{w}(a, b);",
            "    if (r.is_ok) return r.ok;",
        ])
        if spec.signed:
            lines.append(f"    return (b < 0) ? ({c_ty}){lo_lit} : ({c_ty}){hi_lit};")
        else:
            lines.append(f"    return ({c_ty}){hi_lit};")
        lines.extend([
            "}",
            f"static inline {c_ty} holdfast_saturatingsub_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r = holdfast_checkedsub_{w}(a, b);",
            "    if (r.is_ok) return r.ok;",
        ])
        if spec.signed:
            lines.append(f"    return (b > 0) ? ({c_ty}){lo_lit} : ({c_ty}){hi_lit};")
        else:
            lines.append(f"    return ({c_ty})0;")
        lines.extend([
            "}",
            f"static inline {c_ty} holdfast_saturatingmul_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r = holdfast_checkedmul_{w}(a, b);",
            "    if (r.is_ok) return r.ok;",
        ])
        if spec.signed:
            lines.append(f"    return ((a < 0) != (b < 0)) ? ({c_ty}){lo_lit} : ({c_ty}){hi_lit};")
        else:
            lines.append(f"    return ({c_ty}){hi_lit};")
        lines.extend([
            "}",
            f"static inline {c_ty} holdfast_saturatingneg_{w}({c_ty} a) {{",
            f"    struct holdfast_result_{w}_arith r = holdfast_checkedneg_{w}(a);",
            "    if (r.is_ok) return r.ok;",
        ])
        if spec.signed:
            lines.append(f"    return ({c_ty}){hi_lit};")
        else:
            lines.append(f"    return ({c_ty})0;")
        lines.extend([
            "}",
            "",
            f"static inline struct holdfast_result_{w}_arith holdfast_checkedshiftleft_{w}({c_ty} a, unsigned long count) {{",
            f"    struct holdfast_result_{w}_arith r = {{0, 0, ({c_ty})0}};",
            f"    if (count >= {bits}UL) {{ r.err = HF_ARITH_INVALID_SHIFT; return r; }}",
            "    if (count == 0UL) { r.is_ok = 1; r.ok = a; return r; }",
        ])
        if spec.signed:
            lines.extend([
                f"    unsigned long limit = 1UL << (unsigned int)({bits - 1}UL - count);",
                "    long max_a = (long)(limit - 1UL);",
                "    long min_a = -(long)limit;",
                "    if ((long)a > max_a || (long)a < min_a) { r.err = HF_ARITH_OVERFLOW; return r; }",
                f"    r.is_ok = 1; r.ok = holdfast_wrap_{w}(holdfast_bits_{w}(a) << (unsigned int)count); return r;",
            ])
        else:
            lines.extend([
                f"    if (({u_ty})a > ({u_ty})({hi_lit}) >> (unsigned int)count) {{",
                "        r.err = HF_ARITH_OVERFLOW; return r;",
                "    }",
                f"    r.is_ok = 1; r.ok = ({c_ty})(({u_ty})a << (unsigned int)count); return r;",
            ])
        lines.extend([
            "}",
            "",
            f"static inline struct holdfast_result_{w}_arith holdfast_checkedshiftright_{w}({c_ty} a, unsigned long count) {{",
            f"    struct holdfast_result_{w}_arith r = {{0, 0, ({c_ty})0}};",
            f"    if (count >= {bits}UL) {{ r.err = HF_ARITH_INVALID_SHIFT; return r; }}",
        ])
        if spec.signed:
            lines.extend([
                "    if (count == 0UL) { r.is_ok = 1; r.ok = a; return r; }",
                "    if (a >= 0) {",
                f"        r.is_ok = 1; r.ok = ({c_ty})(({u_ty})a >> (unsigned int)count); return r;",
                "    } else {",
                f"        unsigned long mag = (0UL - holdfast_bits_{w}(a)) & {mask_expr};",
                "        unsigned long shifted = mag >> (unsigned int)count;",
                "        unsigned long rem_mask = (1UL << (unsigned int)count) - 1UL;",
                "        if ((mag & rem_mask) != 0UL) shifted += 1UL;",
                f"        r.is_ok = 1; r.ok = holdfast_wrap_{w}(0UL - shifted); return r;",
                "    }",
            ])
        else:
            lines.append(f"    r.is_ok = 1; r.ok = ({c_ty})(({u_ty})a >> (unsigned int)count); return r;")
        lines.extend(["}", ""])

    for src in INT_WIDTHS:
        for dst in INT_WIDTHS:
            sname, dname = src.name, dst.name
            s_ty, d_ty = src.c_type, dst.c_type
            d_lo = f"(-{abs(dst.min_val) - 1}L - 1L)" if (dst.signed and dst.bits == 64) else (
                f"({dst.min_val})" if dst.signed else "0UL"
            )
            d_hi = f"{dst.max_val}L" if (dst.signed and dst.bits == 64) else (
                f"{dst.max_val}" if dst.signed else f"{dst.max_val}UL"
            )
            lines.extend([
                f"static inline struct holdfast_result_{dname}_conv holdfast_try_from_{sname}_to_{dname}({s_ty} x) {{",
                f"    struct holdfast_result_{dname}_conv r = {{0, 0, ({d_ty})0}};",
            ])
            if src.signed and not dst.signed:
                lines.append("    if (x < 0) { r.err = HF_CONV_OUT_OF_RANGE; return r; }")
                if src.max_val > dst.max_val:
                    lines.append(f"    if ((unsigned long)x > {d_hi}) {{ r.err = HF_CONV_OUT_OF_RANGE; return r; }}")
                lines.append(f"    r.is_ok = 1; r.ok = ({d_ty})x; return r;")
            elif not src.signed and dst.signed:
                if src.max_val > dst.max_val:
                    lines.append(
                        f"    if ((unsigned long)x > (unsigned long){d_hi}) {{ r.err = HF_CONV_OUT_OF_RANGE; return r; }}"
                    )
                lines.append(f"    r.is_ok = 1; r.ok = ({d_ty})x; return r;")
            elif src.signed and dst.signed:
                if src.min_val < dst.min_val or src.max_val > dst.max_val:
                    lines.append(f"    if ((long)x < (long){d_lo} || (long)x > (long){d_hi}) {{ r.err = HF_CONV_OUT_OF_RANGE; return r; }}")
                lines.append(f"    r.is_ok = 1; r.ok = ({d_ty})x; return r;")
            else:
                if src.max_val > dst.max_val:
                    lines.append(f"    if ((unsigned long)x > {d_hi}) {{ r.err = HF_CONV_OUT_OF_RANGE; return r; }}")
                lines.append(f"    r.is_ok = 1; r.ok = ({d_ty})x; return r;")
            lines.append("}")

    lines.extend([
        "",
        "static inline struct holdfast_result_char_conv holdfast_char_try_from_u32(unsigned int c) {",
        "    struct holdfast_result_char_conv r = {0, 0, 0U};",
        "    if (c > 0x10FFFFU || (c >= 0xD800U && c <= 0xDFFFU)) {",
        "        r.err = HF_CONV_OUT_OF_RANGE; return r;",
        "    }",
        "    r.is_ok = 1; r.ok = c; return r;",
        "}",
        "",
        "static inline int holdfast_utf8_valid(const unsigned char *bytes, unsigned long len) {",
        "    unsigned long i = 0UL;",
        "    while (i < len) {",
        "        unsigned char b0 = bytes[i];",
        "        if (b0 < 0x80U) { i += 1UL; continue; }",
        "        if (b0 < 0xC2U) return 0;",
        "        if (b0 < 0xE0U) {",
        "            if (i + 1UL >= len) return 0;",
        "            unsigned char b1 = bytes[i + 1UL];",
        "            if (b1 < 0x80U || b1 > 0xBFU) return 0;",
        "            i += 2UL;",
        "        } else if (b0 < 0xF0U) {",
        "            if (i + 2UL >= len) return 0;",
        "            unsigned char b1 = bytes[i + 1UL];",
        "            unsigned char b2 = bytes[i + 2UL];",
        "            unsigned char lo = (b0 == 0xE0U) ? 0xA0U : 0x80U;",
        "            unsigned char hi = (b0 == 0xEDU) ? 0x9FU : 0xBFU;",
        "            if (b1 < lo || b1 > hi || b2 < 0x80U || b2 > 0xBFU) return 0;",
        "            i += 3UL;",
        "        } else if (b0 <= 0xF4U) {",
        "            if (i + 3UL >= len) return 0;",
        "            unsigned char b1 = bytes[i + 1UL];",
        "            unsigned char b2 = bytes[i + 2UL];",
        "            unsigned char b3 = bytes[i + 3UL];",
        "            unsigned char lo = (b0 == 0xF0U) ? 0x90U : 0x80U;",
        "            unsigned char hi = (b0 == 0xF4U) ? 0x8FU : 0xBFU;",
        "            if (b1 < lo || b1 > hi || b2 < 0x80U || b2 > 0xBFU || b3 < 0x80U || b3 > 0xBFU) return 0;",
        "            i += 4UL;",
        "        } else {",
        "            return 0;",
        "        }",
        "    }",
        "    return 1;",
        "}",
        "",
        f"#define HOLDFAST_TB_INLINE_MAX {TEXT_BUILDER_INLINE_MAX}UL",
        "struct holdfast_text_builder {",
        "    unsigned long capacity;",
        "    unsigned long written;",
        "    int fits;",
        "    unsigned char bytes[HOLDFAST_TB_INLINE_MAX];",
        "};",
        "",
        "static inline int holdfast_tb_has_room(const struct holdfast_text_builder *tb, unsigned long bound) {",
        "    return tb->written <= tb->capacity && tb->capacity <= HOLDFAST_TB_INLINE_MAX",
        "        && bound <= tb->capacity - tb->written;",
        "}",
        "",
        "static inline struct holdfast_text_builder holdfast_tb_init(unsigned long cap) {",
        "    struct holdfast_text_builder tb;",
        "    unsigned long i;",
        "    tb.capacity = (cap <= HOLDFAST_TB_INLINE_MAX) ? cap : HOLDFAST_TB_INLINE_MAX;",
        "    tb.written = 0UL;",
        "    tb.fits = 1;",
        "    for (i = 0UL; i < HOLDFAST_TB_INLINE_MAX; i += 1UL) tb.bytes[i] = 0U;",
        "    return tb;",
        "}",
        "",
        "static inline struct holdfast_result_usize_cap holdfast_tb_write_bytes(",
        "    struct holdfast_text_builder *tb, const unsigned char *src, unsigned long len) {",
        "    struct holdfast_result_usize_cap r = {0, 0, 0UL};",
        "    unsigned long i;",
        "    if (len > tb->capacity - tb->written || !holdfast_utf8_valid(src, len)) {",
        "        r.err = HF_CAP_EXHAUSTED;",
        "        return r;",
        "    }",
        "    for (i = 0UL; i < len; i += 1UL) {",
        "        tb->bytes[tb->written + i] = src[i];",
        "    }",
        "    tb->written += len;",
        "    tb->fits = 1;",
        "    r.is_ok = 1; r.ok = len; return r;",
        "}",
        "",
        "static inline struct holdfast_result_usize_cap holdfast_tb_write_usize(",
        "    struct holdfast_text_builder *tb, unsigned long val) {",
        "    unsigned char buf[24];",
        "    unsigned long n = 0UL;",
        "    unsigned long i;",
        "    unsigned char rev[24];",
        "    if (val == 0UL) { buf[0] = (unsigned char)'0'; return holdfast_tb_write_bytes(tb, buf, 1UL); }",
        "    while (val > 0UL) { rev[n++] = (unsigned char)('0' + (val % 10UL)); val /= 10UL; }",
        "    for (i = 0UL; i < n; i += 1UL) buf[i] = rev[n - 1UL - i];",
        "    return holdfast_tb_write_bytes(tb, buf, n);",
        "}",
        "",
        "static inline struct holdfast_result_usize_cap holdfast_tb_write_u8(",
        "    struct holdfast_text_builder *tb, unsigned char val) {",
        "    return holdfast_tb_write_usize(tb, (unsigned long)val);",
        "}",
        "",
        "static inline struct holdfast_result_usize_cap holdfast_tb_write_i32(",
        "    struct holdfast_text_builder *tb, int val) {",
        "    unsigned char buf[24];",
        "    unsigned long n = 0UL;",
        "    unsigned long mag;",
        "    unsigned long i;",
        "    unsigned char rev[24];",
        "    if (val >= 0) return holdfast_tb_write_usize(tb, (unsigned long)val);",
        "    buf[0] = (unsigned char)'-';",
        "    mag = (0UL - (unsigned long)(unsigned int)val) & 0xFFFFFFFFUL;",
        "    while (mag > 0UL) { rev[n++] = (unsigned char)('0' + (mag % 10UL)); mag /= 10UL; }",
        "    for (i = 0UL; i < n; i += 1UL) buf[1UL + i] = rev[n - 1UL - i];",
        "    return holdfast_tb_write_bytes(tb, buf, 1UL + n);",
        "}",
        "",
        "static inline struct holdfast_result_usize_cap holdfast_tb_write_bool(",
        "    struct holdfast_text_builder *tb, int val) {",
        "    if (val) {",
        "        const unsigned char t[4] = {'t', 'r', 'u', 'e'};",
        "        return holdfast_tb_write_bytes(tb, t, 4UL);",
        "    }",
        "    {",
        "        const unsigned char f[5] = {'f', 'a', 'l', 's', 'e'};",
        "        return holdfast_tb_write_bytes(tb, f, 5UL);",
        "    }",
        "}",
        "",
        "#endif /* HOLDFAST_RUNTIME_PRIMITIVES_H */",
    ])
    return "\n".join(lines) + "\n"


RUNTIME_PRIMITIVES_C_PREAMBLE: Final[str] = _emit_int_helpers_c()


def _oracle_boundary_values(spec: WidthSpec) -> list[int]:
    vals = {0, 1, 2, spec.min_val, spec.min_val + 1, spec.max_val - 1, spec.max_val}
    if spec.signed:
        vals |= {-1, -2, spec.min_val // 2}
    return sorted(v for v in vals if spec.min_val <= v <= spec.max_val)


def _decimal_format_values(spec: WidthSpec) -> list[int]:
    if spec.name == "u8":
        return list(range(256))
    values = set(_oracle_boundary_values(spec))
    power = 10
    while power <= spec.max_val:
        for magnitude in (power - 1, power, power + 1):
            values.add(magnitude)
            if spec.signed:
                values.add(-magnitude)
        power *= 10
    return sorted(values)


def _oracle_wrap(spec: WidthSpec, value: int) -> int:
    return spec.min_val + (value - spec.min_val) % (1 << spec.bits)


def _oracle_clamp(spec: WidthSpec, value: int) -> int:
    return min(spec.max_val, max(spec.min_val, value))


def _oracle_quot(a: int, b: int) -> int:
    return int(Fraction(a, b))


def _oracle_rem(a: int, b: int) -> int:
    return a - b * _oracle_quot(a, b)


def _oracle_utf8_valid(data: bytes) -> bool:
    try:
        data.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return False
    else:
        return True


def _c_literal(spec: WidthSpec, value: int) -> str:
    if spec.signed and spec.bits == 64:
        if value == spec.min_val:
            return f"(-{abs(value) - 1}L - 1L)"
        return f"{value}L"
    if not spec.signed and spec.bits == 64:
        return f"{value}UL"
    if spec.signed:
        return f"({spec.c_type})({value})"
    return f"({spec.c_type})({value}U)"


def _run_c11_oracle_and_wordcount(*, mutate_fault: str | None = None) -> dict[str, object]:
    """Compile and execute the C11 oracle across all 9 widths, char, UTF-8, TextBuilder, IFormat, and WordCount."""
    preamble = RUNTIME_PRIMITIVES_C_PREAMBLE
    if mutate_fault == "min_div_minus_one":
        target = "    if (a == (long)(-9223372036854775807L - 1L) && b == (long)-1) { r.err = HF_ARITH_OVERFLOW; return r; }"
        replacement = "    if (0 && a == (long)(-9223372036854775807L - 1L) && b == (long)-1) { r.err = HF_ARITH_OVERFLOW; return r; }"
        if target not in preamble:
            raise LookupError("failed to inject min_div_minus_one fault")
        preamble = preamble.replace(target, replacement, 1)
    elif mutate_fault == "shift_bound_guard":
        target = "    if (count >= 8UL) { r.err = HF_ARITH_INVALID_SHIFT; return r; }"
        replacement = "    if (count >= 99UL) { r.err = HF_ARITH_INVALID_SHIFT; return r; }"
        if target not in preamble:
            raise LookupError("failed to inject shift_bound_guard fault")
        preamble = preamble.replace(target, replacement, 1)
    elif mutate_fault == "tb_no_rollback":
        target = "    if (len > tb->capacity - tb->written || !holdfast_utf8_valid(src, len)) {\n        r.err = HF_CAP_EXHAUSTED;\n        return r;\n    }"
        replacement = (
            "    if (len > tb->capacity - tb->written || !holdfast_utf8_valid(src, len)) {\n"
            "        tb->written += 1UL; r.err = HF_CAP_EXHAUSTED; return r;\n    }"
        )
        if target not in preamble:
            raise LookupError("failed to inject tb_no_rollback fault")
        preamble = preamble.replace(target, replacement, 1)
    elif mutate_fault == "tb_skip_utf8_validation":
        target = " || !holdfast_utf8_valid(src, len)"
        if target not in preamble:
            raise LookupError("failed to inject tb_skip_utf8_validation fault")
        preamble = preamble.replace(target, "", 1)
    elif mutate_fault == "format_wrong_digit":
        target = "holdfast_tb_write_u8(\n    struct holdfast_text_builder *tb, unsigned char val) {"
        if target not in preamble:
            raise LookupError("failed to inject format_wrong_digit fault")
        preamble = preamble.replace(target, target + "\n    if (val == 42U) val = 41U;", 1)

    expected_lines: list[str] = []
    width_fault_map = {
        "min_div_minus_one": (WIDTH_BY_NAME["i64"],),
        "shift_bound_guard": (WIDTH_BY_NAME["u8"],),
    }
    if mutate_fault in width_fault_map:
        selected_widths: tuple[WidthSpec, ...] = width_fault_map[mutate_fault]
        check_char_and_utf8 = False
        format_widths: tuple[str, ...] = ()
        check_builder_and_word_count = False
    elif mutate_fault == "utf8_reverse_join":
        selected_widths = ()
        check_char_and_utf8 = True
        format_widths = ()
        check_builder_and_word_count = False
    elif mutate_fault == "format_wrong_digit":
        selected_widths = ()
        check_char_and_utf8 = False
        format_widths = ("u8",)
        check_builder_and_word_count = False
    elif mutate_fault in {"tb_no_rollback", "tb_skip_utf8_validation"}:
        selected_widths = ()
        check_char_and_utf8 = False
        format_widths = ()
        check_builder_and_word_count = True
    else:
        selected_widths = INT_WIDTHS
        check_char_and_utf8 = True
        format_widths = ("u8", "i32", "usize")
        check_builder_and_word_count = True

    driver_lines: list[str] = [
        "#include <stdio.h>",
        "#include <string.h>",
        preamble,
        "",
    ]
    call_order: list[str] = []

    case_count = 0
    for spec in selected_widths:
        w = spec.name
        driver_lines.append(f"static void check_width_{w}(void) {{")
        call_order.append(f"check_width_{w}")
        vals = _oracle_boundary_values(spec)
        fmt = "%ld" if spec.signed else "%lu"
        cast_fmt = "long" if spec.signed else "unsigned long"
        for a in vals:
            ca = _c_literal(spec, a)
            for op, res in (
                ("checkedneg", (1, 0, -a) if spec.min_val <= -a <= spec.max_val else (0, 1, 0)),
                ("wrappingneg", (1, 0, _oracle_wrap(spec, -a))),
                ("saturatingneg", (1, 0, _oracle_clamp(spec, -a))),
            ):
                if op == "checkedneg":
                    driver_lines.append(
                        f'    {{ struct holdfast_result_{w}_arith r = holdfast_checkedneg_{w}({ca}); '
                        f'printf("{w}.{op} %d %d {fmt}\\n", r.is_ok, r.err, ({cast_fmt})r.ok); }}'
                    )
                    expected_lines.append(f"{w}.{op} {res[0]} {res[1]} {res[2]}")
                else:
                    driver_lines.append(
                        f'    printf("{w}.{op} {fmt}\\n", ({cast_fmt})holdfast_{op}_{w}({ca}));'
                    )
                    expected_lines.append(f"{w}.{op} {res[2]}")
                case_count += 1

            for b in vals:
                cb = _c_literal(spec, b)
                for op, exact in (("add", a + b), ("sub", a - b), ("mul", a * b)):
                    ok = spec.min_val <= exact <= spec.max_val
                    driver_lines.append(
                        f'    {{ struct holdfast_result_{w}_arith r = holdfast_checked{op}_{w}({ca}, {cb}); '
                        f'printf("{w}.chk_{op} %d %d {fmt}\\n", r.is_ok, r.err, ({cast_fmt})r.ok); }}'
                    )
                    expected_lines.append(f"{w}.chk_{op} {1 if ok else 0} {0 if ok else 1} {exact if ok else 0}")
                    driver_lines.append(
                        f'    printf("{w}.wrap_{op} {fmt}\\n", ({cast_fmt})holdfast_wrapping{op}_{w}({ca}, {cb}));'
                    )
                    expected_lines.append(f"{w}.wrap_{op} {_oracle_wrap(spec, exact)}")
                    driver_lines.append(
                        f'    printf("{w}.sat_{op} {fmt}\\n", ({cast_fmt})holdfast_saturating{op}_{w}({ca}, {cb}));'
                    )
                    expected_lines.append(f"{w}.sat_{op} {_oracle_clamp(spec, exact)}")
                    case_count += 3

                if b == 0:
                    div_res = (0, 2, 0)
                    rem_res = (0, 2, 0)
                else:
                    q = _oracle_quot(a, b)
                    if spec.min_val <= q <= spec.max_val:
                        div_res = (1, 0, q)
                        rem_res = (1, 0, _oracle_rem(a, b))
                    else:
                        div_res = (0, 1, 0)
                        rem_res = (1, 0, 0)
                driver_lines.append(
                    f'    {{ struct holdfast_result_{w}_arith r = holdfast_checkeddiv_{w}({ca}, {cb}); '
                    f'printf("{w}.chk_div %d %d {fmt}\\n", r.is_ok, r.err, ({cast_fmt})r.ok); }}'
                )
                expected_lines.append(f"{w}.chk_div {div_res[0]} {div_res[1]} {div_res[2]}")
                driver_lines.append(
                    f'    {{ struct holdfast_result_{w}_arith r = holdfast_checkedrem_{w}({ca}, {cb}); '
                    f'printf("{w}.chk_rem %d %d {fmt}\\n", r.is_ok, r.err, ({cast_fmt})r.ok); }}'
                )
                expected_lines.append(f"{w}.chk_rem {rem_res[0]} {rem_res[1]} {rem_res[2]}")
                case_count += 2

            for count in (0, 1, spec.bits - 1, spec.bits, spec.bits + 1):
                if count >= spec.bits:
                    shl_res = (0, 3, 0)
                    shr_res = (0, 3, 0)
                else:
                    shl_exact = a * (1 << count)
                    shl_ok = spec.min_val <= shl_exact <= spec.max_val
                    shl_res = (1 if shl_ok else 0, 0 if shl_ok else 1, shl_exact if shl_ok else 0)
                    shr_res = (1, 0, a >> count)
                driver_lines.append(
                    f'    {{ struct holdfast_result_{w}_arith r = holdfast_checkedshiftleft_{w}({ca}, {count}UL); '
                    f'printf("{w}.chk_shl %d %d {fmt}\\n", r.is_ok, r.err, ({cast_fmt})r.ok); }}'
                )
                expected_lines.append(f"{w}.chk_shl {shl_res[0]} {shl_res[1]} {shl_res[2]}")
                driver_lines.append(
                    f'    {{ struct holdfast_result_{w}_arith r = holdfast_checkedshiftright_{w}({ca}, {count}UL); '
                    f'printf("{w}.chk_shr %d %d {fmt}\\n", r.is_ok, r.err, ({cast_fmt})r.ok); }}'
                )
                expected_lines.append(f"{w}.chk_shr {shr_res[0]} {shr_res[1]} {shr_res[2]}")
                case_count += 2

            for dst in INT_WIDTHS:
                d_fmt = "%ld" if dst.signed else "%lu"
                d_cast = "long" if dst.signed else "unsigned long"
                fits = dst.min_val <= a <= dst.max_val
                driver_lines.append(
                    f'    {{ struct holdfast_result_{dst.name}_conv r = holdfast_try_from_{w}_to_{dst.name}({ca}); '
                    f'printf("{dst.name}.try_from.{w} %d %d {d_fmt}\\n", r.is_ok, r.err, ({d_cast})r.ok); }}'
                )
                expected_lines.append(
                    f"{dst.name}.try_from.{w} {1 if fits else 0} {0 if fits else 1} {a if fits else 0}"
                )
                case_count += 1
        driver_lines.extend(["}", ""])

    if check_char_and_utf8:
        scan = utf8_scan.tables().c_preamble()
        if mutate_fault == "utf8_reverse_join":
            scan = scan.replace("hf_utf8_join[left][right]", "hf_utf8_join[right][left]")
        driver_lines.extend((scan, Path(utf8_scan.__file__).with_suffix(".c").read_text(encoding="utf-8")))
        call_order.append("check_utf8_scan")
        expected_lines.append("utf8.scan 1604041")
        case_count += 1
        driver_lines.append("static void check_char_utf8(void) {")
        call_order.append("check_char_utf8")
        # char scalar checks
        for cp in (0, 0x41, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000):
            valid = 0 <= cp <= 0x10FFFF and not (0xD800 <= cp <= 0xDFFF)
            driver_lines.append(
                f'    {{ struct holdfast_result_char_conv r = holdfast_char_try_from_u32({cp}U); '
                'printf("char %d %d %u\\n", r.is_ok, r.err, r.ok); }'
            )
            expected_lines.append(f"char {1 if valid else 0} {0 if valid else 1} {cp if valid else 0}")
            case_count += 1

        # UTF-8 validation checks
        utf8_corpus: tuple[tuple[str, bytes], ...] = (
            ("empty", b""),
            ("embedded_nul", b"a\x00b"),
            ("accented", "é".encode()),
            ("euro", "€".encode()),
            ("emoji", "😀".encode()),
            ("overlong", b"\xc0\x80"),
            ("surrogate", b"\xed\xa0\x80"),
            ("truncated", b"\xc3"),
            ("above_max", b"\xf4\x90\x80\x80"),
        )
        for label, raw in utf8_corpus:
            if raw:
                hex_bytes = ", ".join(f"0x{b:02x}U" for b in raw)
                driver_lines.append(
                    f'    {{ const unsigned char bs[{len(raw)}] = {{{hex_bytes}}}; '
                    f'printf("utf8.{label} %d\\n", holdfast_utf8_valid(bs, {len(raw)}UL)); }}'
                )
            else:
                driver_lines.append(
                    '    { const unsigned char bs[1] = {0U}; '
                    f'printf("utf8.{label} %d\\n", holdfast_utf8_valid(bs, 0UL)); }}'
                )
            expected_lines.append(f"utf8.{label} {1 if _oracle_utf8_valid(raw) else 0}")
            case_count += 1
        driver_lines.extend(["}", ""])

    if format_widths:
        driver_lines.append("static void check_decimal_fmt(void) {")
        call_order.append("check_decimal_fmt")
        for name in format_widths:
            spec = WIDTH_BY_NAME[name]
            values = _decimal_format_values(spec)
            driver_lines.extend([
                "    {",
                f"        static const struct {{ {spec.c_type} value; const char *text; }} cases[] = {{",
            ])
            for value in values:
                decimal = str(value)
                driver_lines.append(f'            {{{_c_literal(spec, value)}, "{decimal}"}},')
                expected_lines.extend([
                    f"fmt.{name} {decimal} fit 1 {len(decimal)} {1 + len(decimal)} 1 [{decimal}]",
                    f"fmt.{name} {decimal} short 0 1 1 1 []",
                ])
            driver_lines.extend([
                "        };",
                "        for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {",
                "            unsigned long len = strlen(cases[i].text);",
                "            for (unsigned long shortage = 0; shortage <= 1; ++shortage) {",
                "                unsigned long cap = 1 + len - shortage;",
                "                struct holdfast_text_builder tb = holdfast_tb_init(cap);",
                "                memset(tb.bytes, 0xA5, sizeof tb.bytes);",
                "                tb.bytes[0] = '#';",
                "                tb.written = 1;",
                "                unsigned char before[sizeof tb.bytes];",
                "                memcpy(before, tb.bytes, sizeof before);",
                "                unsigned long end = shortage ? 1UL : cap;",
                f"                struct holdfast_result_usize_cap r = holdfast_tb_write_{name}(&tb, cases[i].value);",
                "                int frame_ok = tb.capacity == cap && tb.bytes[0] == before[0] &&",
                "                               memcmp(before + end, tb.bytes + end, sizeof before - end) == 0;",
                f'                printf("fmt.{name} %s %s %d %lu %lu %d [", cases[i].text, shortage ? "short" : "fit",',
                "                       r.is_ok, r.is_ok ? r.ok : (unsigned long)r.err, tb.written, frame_ok);",
                "                for (unsigned long j = 1; j < end; ++j) {",
                "                    int ch = tb.bytes[j];",
                "                    putchar(ch >= ' ' && ch <= '~' ? ch : '?');",
                "                }",
                '                puts("]");',
                "            }",
                "        }",
                "    }",
            ])
            case_count += 2 * len(values)
        driver_lines.extend(["}", ""])

    if check_builder_and_word_count:
        driver_lines.extend([
            "struct wc_entry { unsigned long offset; unsigned long length; unsigned long count; };",
            "struct wc_table { struct holdfast_text_builder keys; struct wc_entry first; struct wc_entry second; };",
            "static int wc_matches(const struct holdfast_text_builder *keys, struct wc_entry entry, const unsigned char *word, unsigned long word_length) {",
            "    unsigned long i;",
            "    if (entry.count == 0UL || entry.length != word_length || entry.offset + entry.length > keys->written) return 0;",
            "    for (i = 0UL; i < word_length; i += 1UL) if (keys->bytes[entry.offset + i] != word[i]) return 0;",
            "    return 1;",
            "}",
            "static int wc_count_word(struct wc_table *table, const unsigned char *word, unsigned long word_length) {",
            "    if (wc_matches(&table->keys, table->first, word, word_length)) { table->first.count += 1UL; return 0; }",
            "    if (wc_matches(&table->keys, table->second, word, word_length)) { table->second.count += 1UL; return 0; }",
            "    if (table->first.count != 0UL && table->second.count != 0UL) return 2;",
            "    {",
            "        unsigned long offset = table->keys.written;",
            "        struct holdfast_result_usize_cap write_result = holdfast_tb_write_bytes(&table->keys, word, word_length);",
            "        if (!write_result.is_ok) return 1;",
            "        if (table->first.count == 0UL) { table->first.offset = offset; table->first.length = word_length; table->first.count = 1UL; }",
            "        else { table->second.offset = offset; table->second.length = word_length; table->second.count = 1UL; }",
            "        return 0;",
            "    }",
            "}",
            "",
            "static void check_builder_and_word_count(void) {",
            "    {",
            "        struct holdfast_text_builder tb = holdfast_tb_init(4UL);",
            "        const unsigned char ab[2] = {'a', 'b'};",
            "        const unsigned char cd[2] = {'c', 'd'};",
            "        const unsigned char ef[1] = {'e'};",
            "        struct holdfast_result_usize_cap r1 = holdfast_tb_write_bytes(&tb, ab, 2UL);",
            "        struct holdfast_result_usize_cap r2 = holdfast_tb_write_bytes(&tb, cd, 2UL);",
            "        struct holdfast_result_usize_cap r3 = holdfast_tb_write_bytes(&tb, ef, 1UL);",
            '        printf("tb.fit %d %d %lu %d %lu %c%c%c%c\\n",',
            "               r1.is_ok && r2.is_ok, r3.is_ok, tb.written, r3.err, tb.capacity,",
            "               tb.bytes[0], tb.bytes[1], tb.bytes[2], tb.bytes[3]);",
            "    }",
            "    {",
            "        struct holdfast_text_builder tb = holdfast_tb_init(9UL);",
            "        const unsigned char prefix[] = {0U, 0xC2U, 0x80U};",
            "        const unsigned char malformed[][4] = {",
            "            {0x61U, 0xC0U, 0x80U, 0x62U},",
            "            {0x61U, 0xEDU, 0xA0U, 0x80U},",
            "            {0x61U, 0xF0U, 0x90U, 0x80U},",
            "        };",
            "        const unsigned char suffix[] = {0xEFU, 0xBFU, 0xBFU, 0xE0U, 0xA0U, 0x80U};",
            "        struct holdfast_result_usize_cap r = holdfast_tb_write_bytes(&tb, prefix, sizeof prefix);",
            '        printf("tb.utf8.prefix %d %d %lu %lu\\n", r.is_ok, r.err, r.ok, tb.written);',
            "        struct holdfast_text_builder before = tb;",
            "        for (unsigned int i = 0U; i < sizeof malformed / sizeof malformed[0]; ++i) {",
            "            r = holdfast_tb_write_bytes(&tb, malformed[i], sizeof malformed[i]);",
            "            int unchanged = tb.capacity == before.capacity && tb.written == before.written &&",
            "                            tb.fits == before.fits && !memcmp(tb.bytes, before.bytes, sizeof tb.bytes);",
            '            printf("tb.utf8.reject %u %d %d %lu %d\\n", i, r.is_ok, r.err, r.ok, unchanged);',
            "        }",
            "        r = holdfast_tb_write_bytes(&tb, suffix, sizeof suffix);",
            '        printf("tb.utf8.suffix %d %d %lu %lu", r.is_ok, r.err, r.ok, tb.written);',
            '        for (unsigned int i = 0U; i < 9U; ++i) printf(" %02x", (unsigned int)tb.bytes[i]);',
            '        printf("\\n");',
            "    }",
            "    {",
            "        struct holdfast_text_builder fmt_tb = holdfast_tb_init(16UL);",
            "        struct holdfast_result_usize_cap f1 = holdfast_tb_write_u8(&fmt_tb, 255U);",
            "        struct holdfast_result_usize_cap f2 = holdfast_tb_write_i32(&fmt_tb, -42);",
            "        struct holdfast_result_usize_cap f3 = holdfast_tb_write_bool(&fmt_tb, 1);",
            '        printf("fmt %d %lu %.*s\\n", f1.is_ok && f2.is_ok && f3.is_ok, fmt_tb.written,',
            "               (int)fmt_tb.written, (const char *)fmt_tb.bytes);",
            "    }",
            "    {",
            "        struct wc_table table = { holdfast_tb_init(3UL), {0UL, 0UL, 0UL}, {0UL, 0UL, 0UL} };",
            "        unsigned char scratch[4] = {'a', 0U, 0U, 0U};",
            "        int insert_a = wc_count_word(&table, scratch, 1UL);",
            "        scratch[0] = 'b';",
            "        int insert_b = wc_count_word(&table, scratch, 1UL);",
            "        scratch[0] = 'a';",
            "        int repeat_a = wc_count_word(&table, scratch, 1UL);",
            "        scratch[0] = 'c';",
            "        int insert_c = wc_count_word(&table, scratch, 1UL);",
            '        printf("wc.scratch %d %d %d %d %lu %c%c %lu %lu\\n",',
            "               insert_a, insert_b, repeat_a, insert_c, table.keys.written, table.keys.bytes[0], table.keys.bytes[1],",
            "               table.first.count, table.second.count);",
            "    }",
            "    {",
            "        struct wc_table table = { holdfast_tb_init(3UL), {0UL, 0UL, 0UL}, {0UL, 0UL, 0UL} };",
            "        const unsigned char red[3] = {'r', 'e', 'd'};",
            "        const unsigned char blue[4] = {'b', 'l', 'u', 'e'};",
            "        int insert_red = wc_count_word(&table, red, 3UL);",
            "        int repeat_red = wc_count_word(&table, red, 3UL);",
            "        int insert_blue = wc_count_word(&table, blue, 4UL);",
            '        printf("wc.full_hit %d %d %d %lu %c%c%c %lu %lu\\n",',
            "               insert_red, repeat_red, insert_blue, table.keys.written, table.keys.bytes[0], table.keys.bytes[1], table.keys.bytes[2],",
            "               table.first.count, table.second.count);",
            "    }",
            "}",
            "",
        ])
        call_order.append("check_builder_and_word_count")
        expected_lines.extend([
            "tb.fit 1 0 4 1 4 abcd",
            "tb.utf8.prefix 1 0 3 3",
            "tb.utf8.reject 0 0 1 0 1",
            "tb.utf8.reject 1 0 1 0 1",
            "tb.utf8.reject 2 0 1 0 1",
            "tb.utf8.suffix 1 0 6 9 00 c2 80 ef bf bf e0 a0 80",
            "fmt 1 10 255-42true",
            "wc.scratch 0 0 0 2 2 ab 2 1",
            "wc.full_hit 0 0 1 3 red 2 0",
        ])
        case_count += 9

    driver_lines.append("int main(void) {")
    driver_lines.extend(f"    {fn}();" for fn in call_order)
    driver_lines.extend(["    return 0;", "}"])

    c_source = "\n".join(driver_lines) + "\n"
    expected_output = "\n".join(expected_lines) + "\n"

    opt_results: dict[str, dict[str, object]] = {}
    with tempfile.TemporaryDirectory(prefix="holdfast-primitives-c-") as tmp:
        tmp_dir = Path(tmp)
        c_path = tmp_dir / "primitives_oracle.c"
        c_path.write_text(c_source, encoding="utf-8")

        def compile_and_run(opt: str) -> dict[str, object]:
            exe_path = tmp_dir / f"primitives_oracle_{opt[1:]}"
            comp = subprocess.run(
                ["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror", str(c_path), "-o", str(exe_path)],
                capture_output=True,
                text=True,
                check=False,
                timeout=120,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"C11 primitives oracle failed to compile at {opt}: {comp.stderr.strip()}")
            run = subprocess.run([str(exe_path)], cwd=exe_path.parent, capture_output=True, text=True, check=False, timeout=120)
            if run.returncode != 0:
                raise RuntimeError(f"C11 primitives oracle exited {run.returncode} at {opt}: {run.stderr.strip()}")
            if run.stdout != expected_output:
                exp_list = expected_output.splitlines()
                act_list = run.stdout.splitlines()
                for idx, (exp_line, act_line) in enumerate(zip(exp_list, act_list, strict=False), 1):
                    if exp_line != act_line:
                        raise ValueError(
                            f"primitives oracle mismatch at {opt} line {idx}: expected {exp_line!r}, got {act_line!r}"
                        )
                raise ValueError(
                    f"primitives oracle line count mismatch at {opt}: expected {len(exp_list)}, got {len(act_list)}"
                )
            return {
                "returncode": run.returncode,
                "stdout_sha256": sha256_bytes(run.stdout.encode("utf-8")),
                "cases_checked": case_count,
            }

        opts = ("-O0",) if mutate_fault is not None else ("-O0", "-O2")
        if len(opts) > 1 and inner_worker_budget(2) >= 2:
            with ThreadPoolExecutor(max_workers=2) as pool:
                opt_futures = {opt: pool.submit(compile_and_run, opt) for opt in opts}
                for opt in opts:
                    opt_results[opt] = opt_futures[opt].result()
        else:
            for opt in opts:
                opt_results[opt] = compile_and_run(opt)

    return {
        "cases_checked": case_count,
        "optimizations": opt_results,
        "word_count_verified": True,
    }


def qualify_primitives(root: Path, *, verify_rocq: bool = True) -> dict[str, object]:
    """Check scalar and UTF-8 operations, bounded formatting and word counts."""
    rocq_path = root / "tools" / "rocq" / "runtime_primitives.v"
    rocq_text = rocq_path.read_text(encoding="utf-8")
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"runtime_primitives.v must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    scan = utf8_scan.tables()
    certificate = scan.certificate()
    solver_ledger.check_kernel_profile(certificate)
    if verify_rocq:
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            [("runtime_primitives.v", rocq_text.encode("utf-8")), ("utf8_tables.v", certificate.encode())],
            audit_imports=("runtime_primitives", "utf8_tables"),
            theorem_refs=[*(f"RuntimePrimitives.{name}" for name in RUNTIME_PRIMITIVE_THEOREMS), "Utf8Tables.checked"],
            module_name="RuntimePrimitives",
            audit_filename="AuditRuntimePrimitives.v",
            prefix="holdfast-runtime-primitives-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in RuntimePrimitives: {axioms}")
        rocq_verified = True

    c_oracle = _run_c11_oracle_and_wordcount()
    fault_names = (
        "min_div_minus_one", "shift_bound_guard", "tb_no_rollback", "tb_skip_utf8_validation", "format_wrong_digit",
        "utf8_reverse_join",
    )

    def run_fault_control(fault_name: str) -> str:
        try:
            _run_c11_oracle_and_wordcount(mutate_fault=fault_name)
        except (ValueError, RuntimeError) as exc:
            if fault_name == "format_wrong_digit" and not str(exc).endswith("got 'fmt.u8 42 fit 1 2 3 1 [41]'"):
                raise
            if fault_name == "tb_skip_utf8_validation" and not str(exc).endswith("got 'tb.utf8.reject 0 1 0 4 0'"):
                raise
            if fault_name == "utf8_reverse_join" and not str(exc).endswith("got 'utf8.scan 0'"):
                raise
            return f"caught: {exc}"
        raise AssertionError(f"fault control {fault_name!r} unexpectedly passed the primitives oracle")

    fault_controls: dict[str, str] = {}
    workers = inner_worker_budget(4)
    if workers >= 2:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            fault_futures: dict[str, Future[str]] = {
                name: pool.submit(run_fault_control, name) for name in fault_names
            }
            for name in fault_names:
                fault_controls[name] = fault_futures[name].result()
    else:
        for name in fault_names:
            fault_controls[name] = run_fault_control(name)

    return {
        "schema": 1,
        "item": "Q25aw",
        "accepted": True,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(RUNTIME_PRIMITIVE_THEOREMS),
        "c_preamble_sha256": sha256_bytes(RUNTIME_PRIMITIVES_C_PREAMBLE.encode("utf-8")),
        "utf8_scan": {
            "byte_classes": len(set(scan.byte_ids)), "summaries": len(scan.joins),
            "table_bytes": len(scan.byte_ids) + sum(map(len, scan.joins)) + len(scan.final),
            "preamble_sha256": sha256_bytes(scan.c_preamble().encode()),
            "certificate_sha256": sha256_bytes(certificate.encode()),
        },
        "c_oracle": c_oracle,
        "word_count_verified": bool(c_oracle["word_count_verified"]),
        "fault_controls": fault_controls,
        "operation_receipts": [law.as_json() for law in PRIMITIVE_REPRESENTATIONS.values()],
        "pending_external_producers": {
            "Q25ba": "accepted packet validator receipt for production release",
            "Q25an": "concrete CHERI-RISC-V byte and scoped-resource laws over canonical Sail",
            "Q25ao": "retained source-to-target compiler refinement through CHERI-CompCert",
        },
    }
