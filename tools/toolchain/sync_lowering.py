# SPDX-License-Identifier: Apache-2.0
"""Lower synchronous HoldFast to freestanding C11/Clight and record the
[source map and evidence](../../docs/tooling/tooling-protocols.md#retained-lowering-snapshots).
"""

from __future__ import annotations

import json
import re
import subprocess
import tempfile
from collections import Counter
from collections.abc import Mapping, Sequence
from contextvars import ContextVar
from dataclasses import dataclass
from itertools import zip_longest
from pathlib import Path
from typing import Final, Literal, cast

from toolchain import (
    compiler_diff,
    env,
    runtime_ownership,
    runtime_primitives,
    solver_ledger,
)
from toolchain import (
    elaborate as holdfast_elaborate,
)
from toolchain import (
    parser as holdfast_parser,
)
from toolchain.ast import trivia_end
from toolchain.atomic import atomic_path, write_report
from toolchain.elaborate_types import (
    _INT_SPECS,
    MAX_STRING_BYTES,
    CheckedElaboration,
    RuntimeSignature,
    RuntimeSite,
    _parse_numeric_magnitude,
    runtime_site,
)
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes
from toolchain.source import SourceIndex
from toolchain.surface_syntax import arm_alternatives, nodes, scoped_using_projection

_INT_WIDTH_NAMES: Final[frozenset[str]] = frozenset(_INT_SPECS.keys())
_FLOAT_TYPE_NAMES: Final[frozenset[str]] = frozenset({"f32", "f64", "float", "double"})
_PURE_UNARY_MODES: Final[frozenset[str]] = frozenset({"in", "ref", "out", "move"})
_C_KEYWORDS: Final = frozenset({
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
    "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict",
    "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned",
    "void", "volatile", "while", "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic",
    "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
})
_CHECKED_BIN_OPS: Final[frozenset[str]] = frozenset({
    "+", "-", "*", "/", "%", "&", "|", "^", "<", "<=", ">", ">=",
})
_NUMERIC_INTRINSICS: Final[frozenset[str]] = frozenset({
    "CheckedAdd", "CheckedSub", "CheckedMul", "CheckedNeg", "CheckedDiv", "CheckedRem",
    "CheckedShiftLeft", "CheckedShiftRight",
    "WrappingAdd", "WrappingSub", "WrappingMul", "WrappingNeg", "WrappingShiftLeft",
    "SaturatingAdd", "SaturatingSub", "SaturatingMul", "SaturatingNeg",
    "ShiftLeft", "ShiftRight",
})
_SPAN_METHODS: Final[frozenset[str]] = frozenset({
    "ReadOnly", "Invalidate", "Disjoint", "Write", "Fill", "Slice", "CopyPrefix", "Restore",
})
_SLOTS_METHODS: Final[frozenset[str]] = frozenset({
    "AllocVacant", "Push", "Read", "Write", "Clear", "Disjoint", "CopyRepresentation", "TransferType",
})

PENDING_EXTERNAL_PRODUCERS: Final[dict[str, str]] = {
    "Q25am": "machine-logic operational/resource interpretation and adequacy on qualified canonical Sail",
    "Q25an": "concrete CHERI-RISC-V byte, frame, initialization, and scoped-resource laws over canonical Sail",
    "Q25ao": "retained source-to-target Clight/CompCert refinement through CHERI-CompCert to canonical Sail",
    "Q25aq": "independently checked TAL and exact-image admission receipt (FreeHold Q35/Q39)",
}


@dataclass(frozen=True, slots=True)
class LoweredModule:
    """Lowered freestanding C11/Clight unit with exact source map and schema-1 receipt."""

    module_name: str
    c_source: str
    source_map: tuple[dict[str, object], ...]
    receipt: dict[str, object]


@dataclass(frozen=True, slots=True)
class _TypeRef:
    name: str
    args: tuple[_TypeRef, ...] = ()
    capacity: int | None = None
    distinct_width: str | None = None

    @property
    def canonical(self) -> str:
        if self.name == "byte":
            return "u8"
        return self.name

    @property
    def mangle(self) -> str:
        base = re.sub(r"[^A-Za-z0-9_]", "_", self.canonical)
        if self.name == "Span":
            return "span_byte"
        if self.name == "TextBuilder":
            return "text_builder"
        if self.name == "Slots" and self.args:
            return f"slots_{self.args[0].mangle}"
        if not self.args:
            return base
        return f"{base}__" + "__".join(arg.mangle for arg in self.args)

    def is_scalar(self, unions: Mapping[str, _UnionDecl]) -> bool:
        c = self.canonical
        if self.distinct_width is not None:
            return True
        if c in _INT_WIDTH_NAMES or c in {"bool", "char", "Unit", "ArithmeticError", "ConversionError", "CapacityError"}:
            return True
        return c in unions and not unions[c].has_payload

    def is_composite_return(self, unions: Mapping[str, _UnionDecl]) -> bool:
        return self.canonical != "Unit" and not self.is_scalar(unions)


@dataclass(frozen=True, slots=True)
class _RecordFieldDecl:
    name: str
    type_ref: _TypeRef
    modifier: str | None


@dataclass(frozen=True, slots=True)
class _RecordDecl:
    name: str
    generic_names: tuple[str, ...]
    runtime_generics: tuple[str, ...]
    fields: tuple[_RecordFieldDecl, ...]
    node: dict[str, object]


@dataclass(frozen=True, slots=True)
class _UnionCtorDecl:
    name: str
    tag_value: int
    fields: tuple[tuple[str, _TypeRef], ...]


@dataclass(frozen=True, slots=True)
class _UnionDecl:
    name: str
    generic_names: tuple[str, ...]
    runtime_generics: tuple[str, ...]
    ctors: tuple[_UnionCtorDecl, ...]
    has_payload: bool
    node: dict[str, object]


@dataclass(frozen=True, slots=True)
class _AliasDecl:
    name: str
    generic_names: tuple[str, ...]
    target_node: dict[str, object]


@dataclass(frozen=True, slots=True)
class _DisposeImpl:
    target_type_name: str
    param_name: str
    param_mode: str | None
    fn_name: str
    decl_node: dict[str, object]


@dataclass(frozen=True, slots=True)
class _PendingMap:
    start_idx: int
    end_idx: int
    span: list[int]
    line: int
    column: int
    declaration: str
    rule_family: str


@dataclass(frozen=True, slots=True)
class _PendingOpReceipt:
    start_idx: int
    end_idx: int
    span: list[int]
    line: int
    column: int
    declaration: str
    holdfast_op: str
    c_symbol: str
    rocq_theorem: str


@dataclass(frozen=True, slots=True)
class _PendingCall:
    start_idx: int
    end_idx: int
    caller: str
    span: list[int]
    callee: str
    callee_span: list[int]


@dataclass(frozen=True, slots=True)
class _UsingEntry:
    var_name: str
    type_ref: _TypeRef
    dispose_impl: _DisposeImpl
    span: list[int]


@dataclass(frozen=True, slots=True)
class _ImplMethod:
    target_type: _TypeRef
    interface_name: str
    method_name: str
    fn_name: str
    self_param_name: str
    self_mode: str | None
    view_fields: tuple[str, ...]
    param_order: tuple[tuple[str, _TypeRef, str | None], ...]
    result_type: _TypeRef
    decl_node: dict[str, object]
    sig: RuntimeSignature


@dataclass(slots=True)
class _PendingTwoPhase:
    buf_id: int
    start_idx: int
    end_idx: int
    caller: str
    span: list[int]
    line: int
    column: int
    receiver_expr: str
    callee: str
    method: str
    mode: str
    field_path: list[str]


def _node_text(node: object) -> str:
    if isinstance(node, str):
        return node
    if isinstance(node, dict):
        if isinstance(node.get("text"), str):
            return str(node["text"])
        if isinstance(node.get("name"), dict):
            return _node_text(node["name"])
    raise ValueError(f"expected named AST node, got {node!r}")


def _unwrap_group(node: dict[str, object]) -> dict[str, object]:
    cur = node
    while cur.get("kind") == "group" and isinstance(cur.get("value"), dict):
        cur = cast("dict[str, object]", cur["value"])
    return cur


def _unwrap_arg(node: object) -> dict[str, object]:
    if not isinstance(node, dict):
        raise TypeError(f"expected AST argument node, got {node!r}")
    if node.get("kind") == "argument":
        val = node.get("value")
        if isinstance(val, dict):
            return cast("dict[str, object]", val)
    return cast("dict[str, object]", node)


def _contains_call(expr: object) -> bool:
    return any(n["kind"] == "call" for n in nodes(cast("holdfast_parser.Json", expr)))


def _can_defer_value(expr: dict[str, object], *, before_call: bool) -> bool:
    """A C operand left inline must still denote its value at the source evaluation point."""
    kind = expr.get("kind")
    return kind in {"nat", "bool", "character", "unit"} or (kind == "name" and not before_call)


def _c_int_literal(width: str, value: int) -> str:
    canonical = "u8" if width == "byte" else width
    spec = runtime_primitives.WIDTH_BY_NAME[canonical]
    if spec.signed and spec.bits == 64:
        if value == spec.min_val:
            return f"(-{abs(value) - 1}L - 1L)"
        return f"{value}L"
    if not spec.signed and spec.bits == 64:
        return f"{value}UL"
    if spec.signed:
        if value == spec.min_val and spec.bits == 32:
            return f"(-{abs(value) - 1} - 1)"
        return f"({spec.c_type})({value})"
    return f"({spec.c_type})({value}U)"


def _c_integer_expression(op: str, width: str, lhs: str, rhs: str) -> str:
    spec = runtime_primitives.WIDTH_BY_NAME[width]
    if op == "%" and spec.signed:
        return f"holdfast_sync_rem_{width}({lhs}, {rhs})"
    if op in {"&", "|", "^"}:
        promoted = "unsigned int" if spec.bits < 32 else spec.unsigned_c_type
        return f"({spec.c_type})(({promoted})({lhs}) {op} ({promoted})({rhs}))"
    return f"({spec.c_type})(({lhs}) {op} ({rhs}))"


def _decode_escaped_segment(segment: str) -> bytes:
    escapes = {"\\": "\\", '"': '"', "'": "'", "n": "\n", "r": "\r", "t": "\t", "0": "\0"}
    chars: list[str] = []
    index = 0
    while index < len(segment):
        ch = segment[index]
        if ch != "\\":
            chars.append(ch)
            index += 1
            continue
        if index + 1 >= len(segment):
            raise ValueError("unterminated escape sequence in string literal")
        nxt = segment[index + 1]
        if nxt in escapes:
            chars.append(escapes[nxt])
            index += 2
            continue
        if nxt == "u" and index + 2 < len(segment) and segment[index + 2] == "{":
            end = segment.find("}", index + 3)
            if end == -1:
                raise ValueError("unterminated \\u{...} escape sequence")
            codepoint = int(segment[index + 3:end], 16)
            chars.append(chr(codepoint))
            index = end + 1
            continue
        raise ValueError(f"unsupported string escape '\\{nxt}'")
    return "".join(chars).encode("utf-8")


def _decode_char_literal(spelling: str) -> int:
    body = spelling[1:-1]
    raw = _decode_escaped_segment(body)
    decoded = raw.decode("utf-8")
    if len(decoded) != 1:
        raise ValueError(f"character literal {spelling!r} must decode to one Unicode scalar")
    return ord(decoded[0])


def _decode_string_literal(spelling: str) -> bytes:
    if spelling.startswith('"""'):
        quotes = len(spelling) - len(spelling.lstrip('"'))
        body = spelling[quotes:-quotes]
        if "\n" in body or "\r" in body:
            normalized = body.replace("\r\n", "\n").replace("\r", "\n")
            lines = normalized.split("\n")
            closing_indent = lines[-1]
            dedented: list[str] = []
            for content_line in lines[1:-1]:
                if content_line == "":
                    dedented.append("")
                else:
                    dedented.append(content_line[len(closing_indent):])
            raw_bytes = "\n".join(dedented).encode("utf-8")
        else:
            raw_bytes = body.encode("utf-8")
    else:
        raw_bytes = _decode_escaped_segment(spelling[1:-1])
    if len(raw_bytes) > MAX_STRING_BYTES:
        raise ValueError(f"string literal exceeds {MAX_STRING_BYTES} UTF-8 bytes")
    return raw_bytes


def _dotted_path(node: dict[str, object]) -> str | None:
    cur = _unwrap_group(node)
    parts: list[str] = []
    while cur.get("kind") == "member":
        parts.append(_node_text(cur.get("name")))
        cur = _unwrap_group(cast("dict[str, object]", cur.get("value")))
    if cur.get("kind") == "name":
        parts.append(_node_text(cur))
        return ".".join(reversed(parts))
    return None


@dataclass(frozen=True, slots=True)
class _TextChunk:
    """One atomic encoder call. Only [proved bounds](../rocq/runtime_primitives.v#tb_bound) allow one pass."""

    statement: str
    bound: int | None = None


def _extra_c_helpers() -> str:
    """Emit freestanding C11/Clight helpers for Span<byte> and extended TextBuilder formatting."""
    return """\
#ifndef HOLDFAST_SYNC_EXTRA_HELPERS_H
#define HOLDFAST_SYNC_EXTRA_HELPERS_H

struct holdfast_span_byte {
    unsigned long cursor;
    unsigned long base;
    unsigned long length;
    int tag;
    int perm_read;
    int perm_write;
};

static inline void holdfast_span_copy_meta(
    struct holdfast_span_byte *dst, const struct holdfast_span_byte *src) {
    dst->cursor = src->cursor;
    dst->base = src->base;
    dst->length = src->length;
    dst->tag = src->tag;
    dst->perm_read = src->perm_read;
    dst->perm_write = src->perm_write;
}

static inline void holdfast_span_alloc_zeroed(
    unsigned char *backing, struct holdfast_span_byte *out,
    unsigned long base, unsigned long length) {
    unsigned long i;
    for (i = 0UL; i < length; i += 1UL) {
        backing[base + i] = 0U;
    }
    out->cursor = base;
    out->base = base;
    out->length = length;
    out->tag = 1;
    out->perm_read = 1;
    out->perm_write = 1;
}

static inline unsigned char holdfast_span_read(
    const unsigned char *backing, const struct holdfast_span_byte *s, unsigned long idx) {
    return backing[s->cursor + idx];
}

static inline void holdfast_span_write(
    unsigned char *backing, struct holdfast_span_byte *s, unsigned long idx, unsigned char val) {
    backing[s->cursor + idx] = val;
}

static inline void holdfast_span_fill(
    unsigned char *backing, struct holdfast_span_byte *s,
    unsigned long off, unsigned long count, unsigned char val) {
    unsigned long i;
    for (i = 0UL; i < count; i += 1UL) {
        backing[s->cursor + off + i] = val;
    }
}

static inline void holdfast_span_slice(
    struct holdfast_span_byte *out, const struct holdfast_span_byte *s,
    unsigned long off, unsigned long count) {
    out->cursor = s->cursor + off;
    out->base = s->base + off;
    out->length = count;
    out->tag = s->tag;
    out->perm_read = s->perm_read;
    out->perm_write = s->perm_write;
}

static inline void holdfast_span_readonly(
    struct holdfast_span_byte *out, const struct holdfast_span_byte *s) {
    holdfast_span_copy_meta(out, s);
    out->perm_write = 0;
}

static inline void holdfast_span_invalidate(
    struct holdfast_span_byte *out, const struct holdfast_span_byte *s) {
    holdfast_span_copy_meta(out, s);
    out->tag = 0;
    out->perm_read = 0;
    out->perm_write = 0;
}

static inline int holdfast_span_disjoint(
    const struct holdfast_span_byte *a, const struct holdfast_span_byte *b) {
    return holdfast_extents_disjoint(a->base, a->length, b->base, b->length);
}

static inline void holdfast_span_copy_prefix(
    unsigned char *backing, struct holdfast_span_byte *dst,
    const struct holdfast_span_byte *src, unsigned long count) {
    unsigned long i;
    for (i = 0UL; i < count; i += 1UL) {
        backing[dst->cursor + i] = backing[src->cursor + i];
    }
}

static inline void holdfast_slots_u32_init_out(
    struct holdfast_slots_u32 *out, unsigned long base, unsigned long capacity,
    unsigned int *data, unsigned int *rep_staging) {
    out->base = base;
    out->capacity = capacity;
    out->live_count = 0UL;
    out->tag = 1;
    out->perm_read = 1;
    out->perm_write = 1;
    out->data = data;
    out->rep_staging = rep_staging;
    out->has_rep_copy = 0;
    out->rep_copied_from_base = 0UL;
    out->rep_copied_count = 0UL;
}

static inline void holdfast_sync_tb_init(struct holdfast_text_builder *tb, unsigned long cap) {
    unsigned long i;
    tb->capacity = (cap <= HOLDFAST_TB_INLINE_MAX) ? cap : HOLDFAST_TB_INLINE_MAX;
    tb->written = 0UL;
    tb->fits = 1;
    for (i = 0UL; i < HOLDFAST_TB_INLINE_MAX; i += 1UL) tb->bytes[i] = 0U;
}

struct holdfast_sync_tb_cursor {
    unsigned char *next;
    unsigned long remaining;
};

static inline int holdfast_sync_tb_begin(
    struct holdfast_sync_tb_cursor *cursor, struct holdfast_text_builder *tb, int write) {
    if (!tb->fits || !holdfast_tb_has_room(tb, 0UL)) return 0;
    cursor->remaining = tb->capacity - tb->written;
    cursor->next = write ? tb->bytes + tb->written : 0;
    return 1;
}

static inline int holdfast_sync_tb_write_bytes(
    struct holdfast_sync_tb_cursor *tb, const unsigned char *src, unsigned long len) {
    unsigned long i;
    if (len > tb->remaining || !holdfast_utf8_valid(src, len)) {
        return 0;
    }
    if (tb->next) {
        for (i = 0UL; i < len; i += 1UL) tb->next[i] = src[i];
        tb->next += len;
    }
    tb->remaining -= len;
    return 1;
}

static inline int holdfast_sync_tb_write_usize(
    struct holdfast_sync_tb_cursor *tb, unsigned long val) {
    unsigned char buf[24];
    unsigned long n = 0UL;
    unsigned long i;
    unsigned char rev[24];
    if (val == 0UL) { buf[0] = (unsigned char)'0'; return holdfast_sync_tb_write_bytes(tb, buf, 1UL); }
    while (val > 0UL) { rev[n++] = (unsigned char)('0' + (val % 10UL)); val /= 10UL; }
    for (i = 0UL; i < n; i += 1UL) buf[i] = rev[n - 1UL - i];
    return holdfast_sync_tb_write_bytes(tb, buf, n);
}

static inline int holdfast_sync_tb_write_u8(
    struct holdfast_sync_tb_cursor *tb, unsigned char val) {
    return holdfast_sync_tb_write_usize(tb, (unsigned long)val);
}

static inline int holdfast_sync_tb_write_i32(
    struct holdfast_sync_tb_cursor *tb, int val) {
    unsigned char buf[24];
    unsigned long n = 0UL;
    unsigned long mag;
    unsigned long i;
    unsigned char rev[24];
    if (val >= 0) return holdfast_sync_tb_write_usize(tb, (unsigned long)val);
    buf[0] = (unsigned char)'-';
    mag = (0UL - (unsigned long)(unsigned int)val) & 0xFFFFFFFFUL;
    while (mag > 0UL) { rev[n++] = (unsigned char)('0' + (mag % 10UL)); mag /= 10UL; }
    for (i = 0UL; i < n; i += 1UL) buf[1UL + i] = rev[n - 1UL - i];
    return holdfast_sync_tb_write_bytes(tb, buf, 1UL + n);
}

static inline int holdfast_sync_tb_write_bool(
    struct holdfast_sync_tb_cursor *tb, int val) {
    if (val) {
        const unsigned char t[4] = {'t', 'r', 'u', 'e'};
        return holdfast_sync_tb_write_bytes(tb, t, 4UL);
    }
    {
        const unsigned char f[5] = {'f', 'a', 'l', 's', 'e'};
        return holdfast_sync_tb_write_bytes(tb, f, 5UL);
    }
}

static inline int holdfast_sync_tb_write_char(
    struct holdfast_sync_tb_cursor *tb, unsigned int cp) {
    unsigned char buf[4];
    if (cp > 0x10FFFFU || (cp >= 0xD800U && cp <= 0xDFFFU)) return 0;
    if (cp <= 0x7FU) {
        buf[0] = (unsigned char)cp;
        return holdfast_sync_tb_write_bytes(tb, buf, 1UL);
    }
    if (cp <= 0x7FFU) {
        buf[0] = (unsigned char)(0xC0U | (cp >> 6U));
        buf[1] = (unsigned char)(0x80U | (cp & 0x3FU));
        return holdfast_sync_tb_write_bytes(tb, buf, 2UL);
    }
    if (cp <= 0xFFFFU) {
        buf[0] = (unsigned char)(0xE0U | (cp >> 12U));
        buf[1] = (unsigned char)(0x80U | ((cp >> 6U) & 0x3FU));
        buf[2] = (unsigned char)(0x80U | (cp & 0x3FU));
        return holdfast_sync_tb_write_bytes(tb, buf, 3UL);
    }
    buf[0] = (unsigned char)(0xF0U | (cp >> 18U));
    buf[1] = (unsigned char)(0x80U | ((cp >> 12U) & 0x3FU));
    buf[2] = (unsigned char)(0x80U | ((cp >> 6U) & 0x3FU));
    buf[3] = (unsigned char)(0x80U | (cp & 0x3FU));
    return holdfast_sync_tb_write_bytes(tb, buf, 4UL);
}

static inline int holdfast_sync_tb_write_i64(
    struct holdfast_sync_tb_cursor *tb, long val) {
    unsigned char buf[24];
    unsigned char rev[24];
    unsigned long n = 0UL;
    unsigned long mag;
    unsigned long i;
    if (val >= 0L) return holdfast_sync_tb_write_usize(tb, (unsigned long)val);
    buf[0] = (unsigned char)'-';
    mag = 0UL - (unsigned long)val;
    while (mag > 0UL) {
        rev[n++] = (unsigned char)('0' + (mag % 10UL));
        mag /= 10UL;
    }
    for (i = 0UL; i < n; i += 1UL) buf[1UL + i] = rev[n - 1UL - i];
    return holdfast_sync_tb_write_bytes(tb, buf, 1UL + n);
}

static inline int holdfast_sync_tb_write_hex(
    struct holdfast_sync_tb_cursor *tb, unsigned long val, unsigned long min_w, int upper) {
    unsigned char buf[24];
    unsigned char rev[24];
    unsigned long n = 0UL;
    unsigned long i;
    const char *digits = upper ? "0123456789ABCDEF" : "0123456789abcdef";
    do {
        rev[n++] = (unsigned char)digits[val & 0xFUL];
        val >>= 4U;
    } while (val > 0UL);
    while (n < min_w && n < 24UL) {
        rev[n++] = (unsigned char)'0';
    }
    for (i = 0UL; i < n; i += 1UL) buf[i] = rev[n - 1UL - i];
    return holdfast_sync_tb_write_bytes(tb, buf, n);
}

static inline int holdfast_sync_tb_write_bin(
    struct holdfast_sync_tb_cursor *tb, unsigned long val) {
    unsigned char buf[64];
    unsigned char rev[64];
    unsigned long n = 0UL;
    unsigned long i;
    do {
        rev[n++] = (unsigned char)('0' + (val & 1UL));
        val >>= 1U;
    } while (val > 0UL);
    for (i = 0UL; i < n; i += 1UL) buf[i] = rev[n - 1UL - i];
    return holdfast_sync_tb_write_bytes(tb, buf, n);
}

static inline void holdfast_sync_char_try_from_u32(
    struct holdfast_result_char_conv *out, unsigned int c) {
    out->is_ok = 0;
    out->err = 0;
    out->ok = 0U;
    if (c > 0x10FFFFU || (c >= 0xD800U && c <= 0xDFFFU)) {
        out->err = HF_CONV_OUT_OF_RANGE;
        return;
    }
    out->is_ok = 1;
    out->ok = c;
}
""" + _emit_out_ptr_primitive_helpers() + """
#endif /* HOLDFAST_SYNC_EXTRA_HELPERS_H */
"""


def _emit_out_ptr_primitive_helpers() -> str:
    """Emit out-pointer and scalar arithmetic/conversion helpers free of struct-by-value returns."""
    lines: list[str] = []
    for spec in runtime_primitives.INT_WIDTHS:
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

        lines.extend([
            f"static inline void holdfast_sync_checkedadd_{w}(struct holdfast_result_{w}_arith *out, {c_ty} a, {c_ty} b) {{",
            f"    {c_ty} sum = holdfast_wrappingadd_{w}(a, b);",
            f"    out->is_ok = 0; out->err = 0; out->ok = ({c_ty})0;",
        ])
        if spec.signed:
            lines.append("    if ((b > 0 && a > " + hi_lit + " - b) || (b < 0 && a < " + lo_lit + " - b)) {")
        else:
            lines.append("    if (sum < a) {")
        lines.extend([
            "        out->err = HF_ARITH_OVERFLOW; return;",
            "    }",
            "    out->is_ok = 1; out->ok = sum;",
            "}",
            f"static inline void holdfast_sync_checkedsub_{w}(struct holdfast_result_{w}_arith *out, {c_ty} a, {c_ty} b) {{",
            f"    {c_ty} diff = holdfast_wrappingsub_{w}(a, b);",
            f"    out->is_ok = 0; out->err = 0; out->ok = ({c_ty})0;",
        ])
        if spec.signed:
            lines.append("    if ((b > 0 && a < " + lo_lit + " + b) || (b < 0 && a > " + hi_lit + " + b)) {")
        else:
            lines.append("    if (a < b) {")
        lines.extend([
            "        out->err = HF_ARITH_OVERFLOW; return;",
            "    }",
            "    out->is_ok = 1; out->ok = diff;",
            "}",
            f"static inline void holdfast_sync_checkedmul_{w}(struct holdfast_result_{w}_arith *out, {c_ty} a, {c_ty} b) {{",
            f"    {c_ty} prod = holdfast_wrappingmul_{w}(a, b);",
            f"    out->is_ok = 0; out->err = 0; out->ok = ({c_ty})0;",
        ])
        if spec.signed:
            lines.extend([
                "    if (a == 0 || b == 0) { out->is_ok = 1; out->ok = 0; return; }",
                f"    if ((a == ({c_ty})-1 && b == ({c_ty}){lo_lit}) || (b == ({c_ty})-1 && a == ({c_ty}){lo_lit})) {{",
                "        out->err = HF_ARITH_OVERFLOW; return;",
                "    }",
                "    if ((a > 0 && b > 0 && a > " + hi_lit + " / b) ||",
                "        (a > 0 && b < 0 && b < " + lo_lit + " / a) ||",
                "        (a < 0 && b > 0 && a < " + lo_lit + " / b) ||",
                "        (a < 0 && b < 0 && a < " + hi_lit + " / b)) {",
                "        out->err = HF_ARITH_OVERFLOW; return;",
                "    }",
            ])
        else:
            lines.append(f"    if (b != 0 && a > ({c_ty})({hi_lit}) / b) {{ out->err = HF_ARITH_OVERFLOW; return; }}")
        lines.extend([
            "    out->is_ok = 1; out->ok = prod;",
            "}",
            f"static inline void holdfast_sync_checkedneg_{w}(struct holdfast_result_{w}_arith *out, {c_ty} a) {{",
            f"    out->is_ok = 0; out->err = 0; out->ok = ({c_ty})0;",
        ])
        if spec.signed:
            lines.append(f"    if (a == ({c_ty}){lo_lit}) {{ out->err = HF_ARITH_OVERFLOW; return; }}")
            lines.append(f"    out->is_ok = 1; out->ok = ({c_ty})(-a);")
        else:
            lines.append("    if (a != 0) { out->err = HF_ARITH_OVERFLOW; return; }")
            lines.append(f"    out->is_ok = 1; out->ok = ({c_ty})0;")
        lines.extend([
            "}",
            f"static inline void holdfast_sync_checkeddiv_{w}(struct holdfast_result_{w}_arith *out, {c_ty} a, {c_ty} b) {{",
            f"    out->is_ok = 0; out->err = 0; out->ok = ({c_ty})0;",
            "    if (b == 0) { out->err = HF_ARITH_ZERO_DIVISOR; return; }",
        ])
        if spec.signed:
            lines.append(f"    if (a == ({c_ty}){lo_lit} && b == ({c_ty})-1) {{ out->err = HF_ARITH_OVERFLOW; return; }}")
        lines.extend([
            f"    out->is_ok = 1; out->ok = ({c_ty})(a / b);",
            "}",
        ])
        if spec.signed:
            # C remainder is undefined if the signed quotient is unrepresentable.
            lines.extend([
                f"static inline {c_ty} holdfast_sync_rem_{w}({c_ty} a, {c_ty} b) {{",
                f"    return b == -1 ? ({c_ty})0 : ({c_ty})(a % b);",
                "}",
            ])
        lines.extend([
            f"static inline void holdfast_sync_checkedrem_{w}(struct holdfast_result_{w}_arith *out, {c_ty} a, {c_ty} b) {{",
            f"    out->is_ok = 0; out->err = 0; out->ok = ({c_ty})0;",
            "    if (b == 0) { out->err = HF_ARITH_ZERO_DIVISOR; return; }",
            f"    out->is_ok = 1; out->ok = {_c_integer_expression('%', w, 'a', 'b')};",
            "}",
            f"static inline {c_ty} holdfast_sync_saturatingadd_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r;",
            f"    holdfast_sync_checkedadd_{w}(&r, a, b);",
            "    if (r.is_ok) return r.ok;",
            f"    return (b < 0) ? ({c_ty}){lo_lit} : ({c_ty}){hi_lit};" if spec.signed else f"    return ({c_ty}){hi_lit};",
            "}",
            f"static inline {c_ty} holdfast_sync_saturatingsub_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r;",
            f"    holdfast_sync_checkedsub_{w}(&r, a, b);",
            "    if (r.is_ok) return r.ok;",
            f"    return (b > 0) ? ({c_ty}){lo_lit} : ({c_ty}){hi_lit};" if spec.signed else f"    return ({c_ty})0;",
            "}",
            f"static inline {c_ty} holdfast_sync_saturatingmul_{w}({c_ty} a, {c_ty} b) {{",
            f"    struct holdfast_result_{w}_arith r;",
            f"    holdfast_sync_checkedmul_{w}(&r, a, b);",
            "    if (r.is_ok) return r.ok;",
            f"    return ((a < 0) != (b < 0)) ? ({c_ty}){lo_lit} : ({c_ty}){hi_lit};" if spec.signed else f"    return ({c_ty}){hi_lit};",
            "}",
            f"static inline {c_ty} holdfast_sync_saturatingneg_{w}({c_ty} a) {{",
            f"    struct holdfast_result_{w}_arith r;",
            f"    holdfast_sync_checkedneg_{w}(&r, a);",
            "    if (r.is_ok) return r.ok;",
            f"    return ({c_ty}){hi_lit};" if spec.signed else f"    return ({c_ty})0;",
            "}",
            f"static inline void holdfast_sync_checkedshiftleft_{w}(struct holdfast_result_{w}_arith *out, {c_ty} a, unsigned long count) {{",
            f"    out->is_ok = 0; out->err = 0; out->ok = ({c_ty})0;",
            f"    if (count >= {bits}UL) {{ out->err = HF_ARITH_INVALID_SHIFT; return; }}",
            "    if (count == 0UL) { out->is_ok = 1; out->ok = a; return; }",
        ])
        if spec.signed:
            lines.extend([
                f"    unsigned long limit = 1UL << (unsigned int)({bits - 1}UL - count);",
                "    long max_a = (long)(limit - 1UL);",
                "    long min_a = -(long)limit;",
                "    if ((long)a > max_a || (long)a < min_a) { out->err = HF_ARITH_OVERFLOW; return; }",
                f"    out->is_ok = 1; out->ok = holdfast_wrap_{w}(holdfast_bits_{w}(a) << (unsigned int)count);",
            ])
        else:
            lines.extend([
                f"    if (({u_ty})a > ({u_ty})({hi_lit}) >> (unsigned int)count) {{ out->err = HF_ARITH_OVERFLOW; return; }}",
                f"    out->is_ok = 1; out->ok = ({c_ty})(({u_ty})a << (unsigned int)count);",
            ])
        lines.extend([
            "}",
            f"static inline void holdfast_sync_checkedshiftright_{w}(struct holdfast_result_{w}_arith *out, {c_ty} a, unsigned long count) {{",
            f"    out->is_ok = 0; out->err = 0; out->ok = ({c_ty})0;",
            f"    if (count >= {bits}UL) {{ out->err = HF_ARITH_INVALID_SHIFT; return; }}",
        ])
        if spec.signed:
            lines.extend([
                "    if (count == 0UL) { out->is_ok = 1; out->ok = a; return; }",
                "    if (a >= 0) {",
                f"        out->is_ok = 1; out->ok = ({c_ty})(({u_ty})a >> (unsigned int)count); return;",
                "    } else {",
                f"        unsigned long mag = (0UL - holdfast_bits_{w}(a)) & {mask_expr};",
                "        unsigned long shifted = mag >> (unsigned int)count;",
                "        unsigned long rem_mask = (1UL << (unsigned int)count) - 1UL;",
                "        if ((mag & rem_mask) != 0UL) shifted += 1UL;",
                f"        out->is_ok = 1; out->ok = holdfast_wrap_{w}(0UL - shifted); return;",
                "    }",
            ])
        else:
            lines.append(f"    out->is_ok = 1; out->ok = ({c_ty})(({u_ty})a >> (unsigned int)count);")
        lines.extend([
            "}",
            f"static inline {c_ty} holdfast_sync_shiftright_{w}({c_ty} a, unsigned long count) {{",
            f"    struct holdfast_result_{w}_arith r;",
            f"    holdfast_sync_checkedshiftright_{w}(&r, a, count);",
            "    return r.ok;",
            "}",
        ])

    for src in runtime_primitives.INT_WIDTHS:
        for dst in runtime_primitives.INT_WIDTHS:
            sname, dname = src.name, dst.name
            s_ty, d_ty = src.c_type, dst.c_type
            d_lo = f"(-{abs(dst.min_val) - 1}L - 1L)" if (dst.signed and dst.bits == 64) else (
                f"({dst.min_val})" if dst.signed else "0UL"
            )
            d_hi = f"{dst.max_val}L" if (dst.signed and dst.bits == 64) else (
                f"{dst.max_val}" if dst.signed else f"{dst.max_val}UL"
            )
            lines.extend([
                f"static inline void holdfast_sync_try_from_{sname}_to_{dname}(struct holdfast_result_{dname}_conv *out, {s_ty} x) {{",
                f"    out->is_ok = 0; out->err = 0; out->ok = ({d_ty})0;",
            ])
            if src.signed and not dst.signed:
                lines.append("    if (x < 0) { out->err = HF_CONV_OUT_OF_RANGE; return; }")
                if src.max_val > dst.max_val:
                    lines.append(f"    if ((unsigned long)x > {d_hi}) {{ out->err = HF_CONV_OUT_OF_RANGE; return; }}")
                lines.append(f"    out->is_ok = 1; out->ok = ({d_ty})x;")
            elif not src.signed and dst.signed:
                if src.max_val > dst.max_val:
                    lines.append(f"    if ((unsigned long)x > (unsigned long){d_hi}) {{ out->err = HF_CONV_OUT_OF_RANGE; return; }}")
                lines.append(f"    out->is_ok = 1; out->ok = ({d_ty})x;")
            elif src.signed and dst.signed:
                if src.min_val < dst.min_val or src.max_val > dst.max_val:
                    lines.append(f"    if ((long)x < (long){d_lo} || (long)x > (long){d_hi}) {{ out->err = HF_CONV_OUT_OF_RANGE; return; }}")
                lines.append(f"    out->is_ok = 1; out->ok = ({d_ty})x;")
            else:
                if src.max_val > dst.max_val:
                    lines.append(f"    if ((unsigned long)x > {d_hi}) {{ out->err = HF_CONV_OUT_OF_RANGE; return; }}")
                lines.append(f"    out->is_ok = 1; out->ok = ({d_ty})x;")
            lines.append("}")

    return "\n".join(lines) + "\n"


def _emit_generic_slots_c(mangle: str, c_elem: str) -> str:
    return f"""\
struct holdfast_slots_{mangle} {{
    unsigned long base;
    unsigned long capacity;
    unsigned long live_count;
    int tag;
    int perm_read;
    int perm_write;
    {c_elem} *data;
    {c_elem} *rep_staging;
    int has_rep_copy;
    unsigned long rep_copied_from_base;
    unsigned long rep_copied_count;
}};

static inline void holdfast_slots_{mangle}_init_out(
    struct holdfast_slots_{mangle} *out,
    unsigned long base, unsigned long capacity, {c_elem} *data, {c_elem} *rep_staging) {{
    out->base = base;
    out->capacity = capacity;
    out->live_count = 0UL;
    out->tag = 1;
    out->perm_read = 1;
    out->perm_write = 1;
    out->data = data;
    out->rep_staging = rep_staging;
    out->has_rep_copy = 0;
    out->rep_copied_from_base = 0UL;
    out->rep_copied_count = 0UL;
}}

static inline struct holdfast_slots_{mangle} holdfast_slots_{mangle}_init(
    unsigned long base, unsigned long capacity, {c_elem} *data, {c_elem} *rep_staging) {{
    struct holdfast_slots_{mangle} s;
    holdfast_slots_{mangle}_init_out(&s, base, capacity, data, rep_staging);
    return s;
}}

static inline int holdfast_slots_{mangle}_disjoint(
    const struct holdfast_slots_{mangle} *a, const struct holdfast_slots_{mangle} *b) {{
    return holdfast_extents_disjoint(a->base, a->capacity, b->base, b->capacity);
}}

static inline void holdfast_slots_{mangle}_read_out(
    const struct holdfast_slots_{mangle} *s, unsigned long idx, {c_elem} *out) {{
    {c_elem} zero = {{0}};
    if (!s->tag || !s->perm_read || idx >= s->live_count) {{
        *out = zero;
        return;
    }}
    *out = s->data[idx];
}}

static inline {c_elem} holdfast_slots_{mangle}_read(
    const struct holdfast_slots_{mangle} *s, unsigned long idx) {{
    {c_elem} res;
    holdfast_slots_{mangle}_read_out(s, idx, &res);
    return res;
}}

static inline int holdfast_slots_{mangle}_push(
    struct holdfast_slots_{mangle} *s, {c_elem} val) {{
    if (!s->tag || !s->perm_write || s->live_count >= s->capacity) return -1;
    s->data[s->live_count] = val;
    s->live_count += 1UL;
    s->has_rep_copy = 0;
    return 0;
}}

static inline int holdfast_slots_{mangle}_copy_representation(
    const struct holdfast_slots_{mangle} *src, struct holdfast_slots_{mangle} *dst, unsigned long count) {{
    unsigned long i;
    if (!src->tag || !src->perm_read || !dst->tag || !dst->perm_write) return -1;
    if (!holdfast_slots_{mangle}_disjoint(src, dst)) return -1;
    if (count > src->live_count || dst->live_count + count > dst->capacity) return -1;
    for (i = 0UL; i < count; i += 1UL) dst->rep_staging[i] = src->data[i];
    dst->has_rep_copy = 1;
    dst->rep_copied_from_base = src->base;
    dst->rep_copied_count = count;
    return 0;
}}

static inline int holdfast_slots_{mangle}_transfer_type(
    struct holdfast_slots_{mangle} *src, struct holdfast_slots_{mangle} *dst, unsigned long count) {{
    unsigned long i;
    if (!src->tag || !src->perm_write || !dst->tag || !dst->perm_write) return -1;
    if (!holdfast_slots_{mangle}_disjoint(src, dst)) return -1;
    if (count != src->live_count || dst->live_count + count > dst->capacity) return -1;
    if (!dst->has_rep_copy || dst->rep_copied_from_base != src->base || dst->rep_copied_count != count) return -1;
    for (i = 0UL; i < count; i += 1UL) dst->data[dst->live_count + i] = dst->rep_staging[i];
    dst->live_count += count;
    dst->has_rep_copy = 0;
    dst->rep_copied_from_base = 0UL;
    dst->rep_copied_count = 0UL;
    src->live_count = 0UL;
    src->has_rep_copy = 0;
    src->rep_copied_from_base = 0UL;
    src->rep_copied_count = 0UL;
    return 0;
}}
"""


class _ModuleLowerer:
    """Lower one checked HoldFast surface module to freestanding C11/Clight."""

    def __init__(self, index: SourceIndex, ast_root: dict[str, object], checked: CheckedElaboration) -> None:
        self.source = index.source
        self.ast_root = ast_root
        self.checked = checked
        self.locator = index
        self.module_name = _node_text(ast_root["name"])
        self.records: dict[str, _RecordDecl] = {}
        self.distinct: dict[str, dict[str, object]] = {}
        self.unions: dict[str, _UnionDecl] = {}
        self.union_ctors: dict[str, tuple[str, _UnionCtorDecl]] = {}
        self.aliases: dict[str, _AliasDecl] = {}
        self.dispose_impls: dict[str, _DisposeImpl] = {}
        self.impl_methods: dict[tuple[str, str], list[_ImplMethod]] = {}
        self.impl_methods_by_name: dict[str, _ImplMethod] = {}
        self.impl_method_names: set[str] = set()
        self.all_impl_list: list[_ImplMethod] = []
        self.record_views: dict[str, dict[str, tuple[str, ...]]] = {}
        self.constants: dict[str, tuple[_TypeRef, dict[str, object]]] = {}
        self.string_constants: dict[str, bytes] = {}
        self.functions: list[tuple[dict[str, object], RuntimeSignature]] = []
        self.functions_by_site: dict[int, tuple[dict[str, object], RuntimeSignature]] = {}
        self.functions_by_name: dict[str, tuple[dict[str, object], RuntimeSignature]] = {}
        self.span_imports: dict[RuntimeSite, tuple[dict[str, object], RuntimeSignature]] = {}
        self.erased_proof_sites: list[dict[str, object]] = []
        self.emitted_types: dict[str, str] = {}
        self.type_defs: list[str] = []
        self.extra_slots_types: set[str] = set()
        self.eq_helpers: dict[str, str] = {}
        self.fn_needs_backing: dict[str, bool] = {}

    def _refuse(self, message: str, node: dict[str, object] | None = None) -> ValueError:
        if node is not None and isinstance(node.get("span"), list):
            start = cast("list[int]", node["span"])[0]
            line, col = self.locator.line_col(start)
            return ValueError(f"{self.module_name}:{line}:{col}: {message}")
        return ValueError(f"{self.module_name}: {message}")

    def _distinct_scalar(self, name: str) -> _TypeRef:
        """Keep the [nominal identity](../../docs/tooling/elaboration-prototype.md#nominal-types-resources-and-modules)
        through type selection. Only the ABI uses the integer carrier.
        """
        decl = self.distinct[name]
        underlying = cast("dict[str, object]", decl["type"])
        width = _node_text(underlying["name"]) if underlying.get("kind") == "type" else ""
        if (decl.get("generics") or decl.get("contracts") or decl.get("declarations")
                or underlying.get("arguments")
                or width not in _INT_WIDTH_NAMES | {"byte"}):
            raise self._refuse(f"distinct {name} requires a plain fixed-width integer carrier", decl)
        return _TypeRef(name, distinct_width="u8" if width == "byte" else width)

    def _parse_type_node(
        self,
        node: object,
        generic_subst: Mapping[str, _TypeRef] | None = None,
        *,
        allow_nat_capacity: bool = False,
    ) -> _TypeRef:
        if not isinstance(node, dict):
            raise self._refuse(f"invalid type AST node: {node!r}")
        kind = str(node.get("kind", ""))
        while kind in {"group_type", "type_argument"}:
            inner = node.get("type")
            if not isinstance(inner, dict):
                raise self._refuse("malformed grouped type node", node)
            node = inner
            kind = str(node.get("kind", ""))
        if kind == "modified_type":
            return self._parse_type_node(node.get("type"), generic_subst, allow_nat_capacity=allow_nat_capacity)
        if kind == "unit":
            return _TypeRef("Unit")
        if kind == "tuple_type":
            types = cast("list[object]", node.get("types", []))
            if not types:
                return _TypeRef("Unit")
            return _TypeRef("tuple", tuple(self._parse_type_node(t, generic_subst) for t in types))
        if kind != "type":
            raise self._refuse(f"unsupported runtime type node {kind!r}", node)
        raw_name = _node_text(node.get("name"))
        if raw_name in _FLOAT_TYPE_NAMES:
            raise self._refuse(f"floating-point type {raw_name!r} is outside the synchronous release subset", node)
        if generic_subst is not None and raw_name in generic_subst and not node.get("arguments"):
            return generic_subst[raw_name]
        if raw_name == "byte":
            raw_name = "u8"
        if raw_name == "Nat" and not allow_nat_capacity:
            raise self._refuse("unconstrained Nat type is outside executable C11 lowering", node)
        if raw_name in self.distinct:
            return self._distinct_scalar(raw_name)
        if raw_name in self.aliases:
            alias = self.aliases[raw_name]
            raw_args = cast("list[object]", node.get("arguments", []))
            if len(raw_args) != len(alias.generic_names):
                raise self._refuse(f"alias {raw_name} arity mismatch", node)
            sub = dict(generic_subst or {})
            for gname, arg_node in zip(alias.generic_names, raw_args, strict=True):
                sub[gname] = self._parse_type_node(arg_node, generic_subst)
            return self._parse_type_node(alias.target_node, sub, allow_nat_capacity=allow_nat_capacity)
        raw_args = cast("list[object]", node.get("arguments", []))
        if raw_name == "TextBuilder":
            cap = self._extract_capacity_arg(raw_args[0]) if len(raw_args) == 1 else None
            if cap is not None and cap > runtime_primitives.TEXT_BUILDER_INLINE_MAX:
                raise self._refuse(f"C11 TextBuilder capacity {cap} exceeds {runtime_primitives.TEXT_BUILDER_INLINE_MAX} bytes", node)
            return _TypeRef("TextBuilder", capacity=cap)
        if raw_name == "Slots":
            if len(raw_args) != 2:
                raise self._refuse("Slots requires <T, capacity> type arguments", node)
            elem_ref = self._parse_type_node(raw_args[0], generic_subst)
            cap = self._extract_capacity_arg(raw_args[1])
            return _TypeRef("Slots", (elem_ref,), capacity=cap)
        if raw_name == "Span":
            if len(raw_args) != 1:
                raise self._refuse("Span requires 1 type argument", node)
            elem_ref = self._parse_type_node(raw_args[0], generic_subst)
            if elem_ref.canonical != "u8":
                raise self._refuse(f"only Span<byte> is supported, got Span<{elem_ref.canonical}>", node)
            return _TypeRef("Span", (_TypeRef("u8"),))
        parsed_args: list[_TypeRef] = []
        for arg in raw_args:
            if isinstance(arg, dict):
                ak = str(arg.get("kind", ""))
                if ak == "lifetime":
                    continue
                if ak == "type_argument":
                    inner = cast("dict[str, object]", arg.get("type"))
                    if inner.get("kind") == "lifetime":
                        continue
                    if inner.get("kind") == "nat":
                        continue
                if ak == "nat":
                    continue
            parsed_args.append(self._parse_type_node(arg, generic_subst))
        if raw_name in self.records:
            rec = self.records[raw_name]
            if len(parsed_args) != len(rec.runtime_generics):
                # Region generics are erased; filter to match runtime_generics count.
                parsed_args = parsed_args[:len(rec.runtime_generics)]
        elif raw_name in self.unions:
            un = self.unions[raw_name]
            parsed_args = parsed_args[:len(un.runtime_generics)]
        return _TypeRef(raw_name, tuple(parsed_args))

    def _extract_capacity_arg(self, arg: object) -> int | None:
        if not isinstance(arg, dict):
            return None
        cur = arg
        if cur.get("kind") == "type_argument" and isinstance(cur.get("type"), dict):
            cur = cast("dict[str, object]", cur["type"])
        if cur.get("kind") == "nat":
            return _parse_numeric_magnitude(cast("str", cur["value"]))
        return None

    def _param_modifier(self, type_node: object) -> str | None:
        if not isinstance(type_node, dict):
            return None
        cur = type_node
        while cur.get("kind") in {"group_type", "type_argument"} and isinstance(cur.get("type"), dict):
            cur = cast("dict[str, object]", cur["type"])
        if cur.get("kind") == "modified_type":
            return cast("str", cur.get("modifier"))
        return None

    def _type_from_rep(self, rep: str) -> _TypeRef:
        if rep == "byte":
            return _TypeRef("u8")
        if rep == "Span":
            return _TypeRef("Span", (_TypeRef("u8"),))
        return _TypeRef(rep)

    def _c_type(self, ref: _TypeRef) -> str:
        c = ref.canonical
        if ref.distinct_width is not None:
            return runtime_primitives.WIDTH_BY_NAME[ref.distinct_width].c_type
        if c in _INT_WIDTH_NAMES:
            return runtime_primitives.WIDTH_BY_NAME[c].c_type
        if c == "bool":
            return "int"
        if c == "char":
            return "unsigned int"
        if c == "Unit":
            return "void"
        if c in {"ArithmeticError", "ConversionError", "CapacityError"}:
            return "int"
        if c == "Span":
            return "struct holdfast_span_byte"
        if c == "TextBuilder":
            return "struct holdfast_text_builder"
        if c == "Slots":
            if not ref.args:
                return "struct holdfast_slots_u32"
            elem = ref.args[0]
            if elem.canonical == "u32":
                return "struct holdfast_slots_u32"
            self._ensure_slots_type(elem)
            return f"struct holdfast_slots_{elem.mangle}"
        if c == "Result":
            if len(ref.args) != 2:
                raise self._refuse(f"Result requires 2 type arguments, got {ref}")
            val_ref, err_ref = ref.args
            vc, ec = val_ref.canonical, err_ref.canonical
            if vc in _INT_WIDTH_NAMES and ec == "ArithmeticError":
                return f"struct holdfast_result_{vc}_arith"
            if vc in _INT_WIDTH_NAMES and ec == "ConversionError":
                return f"struct holdfast_result_{vc}_conv"
            if vc == "char" and ec == "ConversionError":
                return "struct holdfast_result_char_conv"
            if vc == "usize" and ec == "CapacityError":
                return "struct holdfast_result_usize_cap"
            self._ensure_result_type(val_ref, err_ref)
            return f"struct holdfast_result_{val_ref.mangle}__{err_ref.mangle}"
        if c == "tuple":
            self._ensure_tuple_type(ref)
            return f"struct holdfast_{ref.mangle}"
        if c in self.records:
            self._ensure_record_type(ref)
            return f"struct holdfast_{ref.mangle}"
        if c in self.unions:
            un = self.unions[c]
            self._ensure_union_type(ref)
            if not un.has_payload:
                return "int"
            return f"struct holdfast_{ref.mangle}"
        raise self._refuse(f"unsupported C type {ref!r}")

    def _c_field_type(self, ref: _TypeRef) -> str:
        if ref.canonical == "Unit":
            return "int"
        return self._c_type(ref)

    def _ensure_slots_type(self, elem: _TypeRef) -> None:
        key = f"slots:{elem.mangle}"
        if key in self.emitted_types:
            return
        self.emitted_types[key] = key
        c_elem = self._c_field_type(elem)
        self.type_defs.append(_emit_generic_slots_c(elem.mangle, c_elem))

    def _ensure_result_type(self, val_ref: _TypeRef, err_ref: _TypeRef) -> None:
        mangle = f"result_{val_ref.mangle}__{err_ref.mangle}"
        if mangle in self.emitted_types:
            return
        self.emitted_types[mangle] = mangle
        c_val = self._c_field_type(val_ref)
        c_err = self._c_field_type(err_ref)
        self.type_defs.append(
            f"struct holdfast_{mangle} {{\n"
            f"    int is_ok;\n"
            f"    {c_err} err;\n"
            f"    {c_val} ok;\n"
            f"}};"
        )

    def _ensure_tuple_type(self, ref: _TypeRef) -> None:
        mangle = ref.mangle
        if mangle in self.emitted_types:
            return
        self.emitted_types[mangle] = mangle
        lines = [f"struct holdfast_{mangle} {{"]
        for idx, elem in enumerate(ref.args, 1):
            lines.append(f"    {self._c_field_type(elem)} Item{idx};")
        lines.append("};")
        self.type_defs.append("\n".join(lines))

    def _record_fields(self, ref: _TypeRef) -> list[tuple[str, _TypeRef]]:
        rec = self.records[ref.canonical]
        subst = dict(zip(rec.runtime_generics, ref.args, strict=False))
        return [(f.name, self._subst_type(f.type_ref, subst)) for f in rec.fields]

    def _union_ctors(self, ref: _TypeRef) -> list[_UnionCtorDecl]:
        un = self.unions[ref.canonical]
        subst = dict(zip(un.runtime_generics, ref.args, strict=False))
        out: list[_UnionCtorDecl] = []
        for ctor in un.ctors:
            fields = tuple((fn, self._subst_type(ft, subst)) for fn, ft in ctor.fields)
            out.append(_UnionCtorDecl(ctor.name, ctor.tag_value, fields))
        return out

    def _subst_type(self, ref: _TypeRef, subst: Mapping[str, _TypeRef]) -> _TypeRef:
        if not ref.args and ref.name in subst:
            return subst[ref.name]
        if not ref.args:
            return ref
        return _TypeRef(ref.name, tuple(self._subst_type(a, subst) for a in ref.args), ref.capacity)

    def _ensure_record_type(self, ref: _TypeRef) -> None:
        mangle = ref.mangle
        if mangle in self.emitted_types:
            return
        self.emitted_types[mangle] = mangle
        fields = self._record_fields(ref)
        lines = [f"struct holdfast_{mangle} {{"]
        if not fields:
            lines.append("    int _hf_unit;")
        else:
            for fname, ftype in fields:
                lines.append(f"    {self._c_field_type(ftype)} {fname};")
        lines.append("};")
        self.type_defs.append("\n".join(lines))

    def _ensure_union_type(self, ref: _TypeRef) -> None:
        mangle = ref.mangle
        if mangle in self.emitted_types:
            return
        self.emitted_types[mangle] = mangle
        un = self.unions[ref.canonical]
        ctors = self._union_ctors(ref)
        lines = [f"#define HF_TAG_{mangle}_{ctor.name} {ctor.tag_value}" for ctor in ctors]
        if un.has_payload:
            lines.append(f"struct holdfast_{mangle} {{")
            lines.append("    int tag;")
            if any(ctor.fields for ctor in ctors):
                lines.append("    union {")
                for ctor in ctors:
                    if not ctor.fields:
                        continue
                    f_decls = " ".join(f"{self._c_field_type(ft)} {fn};" for fn, ft in ctor.fields)
                    lines.append(f"        struct {{ {f_decls} }} {ctor.name};")
                lines.append("    } data;")
            lines.append("};")
        self.type_defs.append("\n".join(lines))

    def _tag_const(self, union_ref: _TypeRef, ctor_name: str) -> str:
        c = union_ref.canonical
        if c == "ArithmeticError":
            return {
                "Overflow": "HF_ARITH_OVERFLOW",
                "ZeroDivisor": "HF_ARITH_ZERO_DIVISOR",
                "InvalidShift": "HF_ARITH_INVALID_SHIFT",
            }[ctor_name]
        if c == "ConversionError":
            return {"OutOfRange": "HF_CONV_OUT_OF_RANGE"}[ctor_name]
        if c == "CapacityError":
            return {"CapacityExhausted": "HF_CAP_EXHAUSTED"}[ctor_name]
        self._ensure_union_type(union_ref)
        return f"HF_TAG_{union_ref.mangle}_{ctor_name}"

    def _ensure_eq_helper(self, ref: _TypeRef) -> str:
        mangle = ref.mangle
        if mangle in self.eq_helpers:
            return f"hf_eq_{mangle}"
        c_ty = self._c_type(ref)
        if ref.canonical in self.records:
            fields = self._record_fields(ref)
            conds = [self._eq_expr(ft, f"a.{fn}", f"b.{fn}") for fn, ft in fields] or ["1"]
            body = " && ".join(conds)
            fn_code = f"static inline int hf_eq_{mangle}({c_ty} a, {c_ty} b) {{ return {body}; }}"
        elif ref.canonical in self.unions and self.unions[ref.canonical].has_payload:
            ctors = self._union_ctors(ref)
            arms = ["    if (a.tag != b.tag) return 0;"]
            for ctor in ctors:
                tag = self._tag_const(ref, ctor.name)
                if not ctor.fields:
                    arms.append(f"    if (a.tag == {tag}) return 1;")
                else:
                    conds = [
                        self._eq_expr(ft, f"a.data.{ctor.name}.{fn}", f"b.data.{ctor.name}.{fn}")
                        for fn, ft in ctor.fields
                    ]
                    arms.append(f"    if (a.tag == {tag}) return {' && '.join(conds)};")
            arms.append("    return 0;")
            fn_code = f"static inline int hf_eq_{mangle}({c_ty} a, {c_ty} b) {{\n" + "\n".join(arms) + "\n}"
        elif ref.canonical == "Span":
            fn_code = (
                f"static inline int hf_eq_{mangle}({c_ty} a, {c_ty} b) {{\n"
                "    return a.cursor == b.cursor && a.base == b.base && a.length == b.length "
                "&& a.tag == b.tag && a.perm_read == b.perm_read && a.perm_write == b.perm_write;\n}"
            )
        else:
            fn_code = f"static inline int hf_eq_{mangle}({c_ty} a, {c_ty} b) {{ return a == b; }}"
        self.eq_helpers[mangle] = fn_code
        return f"hf_eq_{mangle}"

    def _eq_expr(self, ref: _TypeRef, lhs: str, rhs: str) -> str:
        if ref.is_scalar(self.unions):
            if ref.canonical == "Unit":
                return "1"
            return f"({lhs} == {rhs})"
        helper = self._ensure_eq_helper(ref)
        return f"{helper}({lhs}, {rhs})"

    def _collect_declarations(self) -> None:
        decls = cast("list[dict[str, object]]", self.ast_root.get("declarations", []))
        # Pass 1: aliases, records, unions
        for decl in decls:
            dkind = str(decl.get("kind", ""))
            if dkind == "alias":
                aname = _node_text(decl["name"])
                generics = [
                    _node_text(g["name"])
                    for g in cast("list[dict[str, object]]", decl.get("generics", []))
                    if g.get("mode") == "type"
                ]
                self.aliases[aname] = _AliasDecl(aname, tuple(generics), cast("dict[str, object]", decl["type"]))
            elif dkind == "distinct":
                self.distinct[_node_text(decl["name"])] = decl
            elif dkind == "record":
                rname = _node_text(decl["name"])
                raw_gens = cast("list[dict[str, object]]", decl.get("generics", []))
                all_gens = [_node_text(g["name"]) for g in raw_gens]
                rt_gens = [_node_text(g["name"]) for g in raw_gens if g.get("mode") == "type"]
                self.records[rname] = _RecordDecl(rname, tuple(all_gens), tuple(rt_gens), (), decl)
            elif dkind == "union":
                uname = _node_text(decl["name"])
                raw_gens = cast("list[dict[str, object]]", decl.get("generics", []))
                all_gens = [_node_text(g["name"]) for g in raw_gens]
                rt_gens = [_node_text(g["name"]) for g in raw_gens if g.get("mode") == "type"]
                self.unions[uname] = _UnionDecl(uname, tuple(all_gens), tuple(rt_gens), (), False, decl)

        # Pass 2: resolve fields, record views/methods, & constructors
        for rname, rec in list(self.records.items()):
            fields: list[_RecordFieldDecl] = []
            for p in cast("list[dict[str, object]]", rec.node.get("parameters", [])):
                mod = self._param_modifier(p.get("type"))
                if mod == "ghost":
                    continue
                fname = _node_text(p["name"])
                ftype = self._parse_type_node(p["type"])
                fields.append(_RecordFieldDecl(fname, ftype, mod))
            self.records[rname] = _RecordDecl(rec.name, rec.generic_names, rec.runtime_generics, tuple(fields), rec.node)
            views: dict[str, tuple[str, ...]] = {}
            for mnode in cast("list[dict[str, object]]", rec.node.get("declarations", [])):
                if mnode.get("kind") == "view":
                    vname = _node_text(mnode["name"])
                    parts = tuple(_node_text(vp["value"]) for vp in cast("list[dict[str, object]]", mnode.get("parts", [])))
                    views[vname] = parts
            if views:
                self.record_views[rname] = views

        for uname, un in list(self.unions.items()):
            ctors: list[_UnionCtorDecl] = []
            has_payload = False
            for idx, cnode in enumerate(cast("list[dict[str, object]]", un.node.get("constructors", [])), start=1):
                cname = _node_text(cnode["name"])
                cfields: list[tuple[str, _TypeRef]] = []
                for f_idx, param in enumerate(cast("list[dict[str, object]]", cnode.get("parameters", []))):
                    if self._param_modifier(param.get("type")) == "ghost":
                        continue
                    pname = _node_text(param["name"]) if param.get("name") is not None else f"f{f_idx}"
                    ptype = self._parse_type_node(param["type"])
                    cfields.append((pname, ptype))
                if cfields:
                    has_payload = True
                ctor_decl = _UnionCtorDecl(cname, idx, tuple(cfields))
                ctors.append(ctor_decl)
                self.union_ctors[cname] = (uname, ctor_decl)
                self.union_ctors[f"{uname}.{cname}"] = (uname, ctor_decl)
            self.unions[uname] = _UnionDecl(un.name, un.generic_names, un.runtime_generics, tuple(ctors), has_payload, un.node)

        # Pass 3: constants, functions, impls, erased proof decls
        for decl in decls:
            dkind = str(decl.get("kind", ""))
            span = cast("list[int]", decl["span"])
            if dkind in {"theorem", "lemma", "definition"}:
                line, col = self.locator.line_col(span[0])
                self.erased_proof_sites.append({
                    "declaration": _node_text(decl["name"]),
                    "kind": dkind,
                    "span": span,
                    "source_line": line,
                    "source_column": col,
                })
                continue
            if dkind == "constant":
                cname = _node_text(decl["name"])
                val_node = cast("dict[str, object]", decl["value"])
                if val_node.get("kind") == "string":
                    self.string_constants[cname] = _decode_string_literal(cast("str", val_node["value"]))
                else:
                    self.constants[cname] = (self._parse_type_node(decl["type"]), val_node)
                continue
            if dkind == "function":
                site = span[0]
                fname = _node_text(decl["name"])
                if site in self.checked.recursive_declarations:
                    raise self._refuse(f"recursive function '{fname}' has no admitted stack bound", decl)
                sig = self.checked.runtime.signatures.get(site)
                if sig is None:
                    raise self._refuse(f"function '{fname}' lacks a checked runtime signature", decl)
                if sig.result == "Nat":
                    raise self._refuse(f"function '{fname}' has unconstrained Nat return type", decl)
                for pname, prep in sig.parameters:
                    if prep == "Nat":
                        raise self._refuse(f"parameter '{pname}' of '{fname}' has unconstrained Nat type", decl)
                self.functions.append((decl, sig))
                self.functions_by_site[site] = (decl, sig)
                self.functions_by_name[fname] = (decl, sig)
            elif dkind == "impl":
                if decl.get("generics"):
                    raise self._refuse("generic impl declarations are outside synchronous C11 lowering", decl)
                iface_name = _node_text(decl["interface"])
                target_ref = self._parse_type_node(decl["target"])
                type_subst = {"This": target_ref}
                for mnode in cast("list[dict[str, object]]", decl.get("declarations", [])):
                    if mnode.get("kind") != "function" or mnode.get("body") is None:
                        continue
                    mname = _node_text(mnode["name"])
                    msite = cast("list[int]", mnode["span"])[0]
                    if msite in self.checked.recursive_declarations:
                        raise self._refuse(f"recursive impl method '{mname}' has no admitted stack bound", mnode)
                    params = cast("list[dict[str, object]]", mnode.get("parameters", []))
                    if iface_name == "IDispose" and mname == "Dispose":
                        if len(params) != 1:
                            raise self._refuse("IDispose.Dispose must take 1 parameter", mnode)
                        p0 = params[0]
                        pname = _node_text(p0["name"])
                        pmod = self._param_modifier(p0.get("type"))
                        fn_name = f"hf_dispose_{target_ref.mangle}"
                        self.dispose_impls[target_ref.mangle] = _DisposeImpl(
                            target_ref.canonical, pname, pmod, fn_name, mnode,
                        )
                        continue
                    param_order: list[tuple[str, _TypeRef, str | None]] = []
                    for p in params:
                        pmod = self._param_modifier(p.get("type"))
                        if pmod == "ghost" or p.get("name") is None:
                            continue
                        pname = _node_text(p["name"])
                        pt = self._parse_type_node(p["type"], type_subst)
                        if pt.canonical == "Nat":
                            raise self._refuse(f"parameter '{pname}' of impl method '{mname}' has unconstrained Nat type", mnode)
                        param_order.append((pname, pt, pmod))
                    if not param_order:
                        continue
                    res_t = self._parse_type_node(mnode["result"], type_subst)
                    if res_t.canonical == "Nat":
                        raise self._refuse(f"impl method '{mname}' has unconstrained Nat return type", mnode)
                    self_name, _, self_mode = param_order[0]
                    iface_mangle = re.sub(r"[^A-Za-z0-9_]", "_", iface_name)
                    fn_name = f"hf_impl_{target_ref.mangle}__{iface_mangle}__{mname}"
                    suffix_idx = 1
                    while fn_name in self.impl_methods_by_name or fn_name in self.functions_by_name:
                        fn_name = f"hf_impl_{target_ref.mangle}__{iface_mangle}__{mname}_{suffix_idx}"
                        suffix_idx += 1
                    sig = RuntimeSignature(fn_name, tuple((pn, pt.canonical) for pn, pt, _ in param_order), res_t.canonical)
                    im = _ImplMethod(
                        target_ref, iface_name, mname, fn_name, self_name, self_mode, (),
                        tuple(param_order), res_t, mnode, sig,
                    )
                    self.impl_methods.setdefault((target_ref.mangle, mname), []).append(im)
                    self.impl_methods_by_name[fn_name] = im
                    self.impl_method_names.add(mname)
                    self.all_impl_list.append(im)

        # Register record methods (e.g., `record Buffer(...) { public Unit Update(ref this.Payload, ...) }`)
        for rname, rec in self.records.items():
            if rec.runtime_generics:
                continue
            target_ref = _TypeRef(rname)
            type_subst = {"This": target_ref}
            for mnode in cast("list[dict[str, object]]", rec.node.get("declarations", [])):
                if mnode.get("kind") != "function" or mnode.get("body") is None:
                    continue
                mname = _node_text(mnode["name"])
                msite = cast("list[int]", mnode["span"])[0]
                if msite in self.checked.recursive_declarations:
                    raise self._refuse(f"recursive record method '{rname}.{mname}' has no admitted stack bound", mnode)
                params = cast("list[dict[str, object]]", mnode.get("parameters", []))
                param_order = []
                view_fields: tuple[str, ...] = ()
                for p_idx, p in enumerate(params):
                    pmod = self._param_modifier(p.get("type"))
                    if pmod == "ghost":
                        continue
                    if p.get("name") is None and p_idx == 0:
                        t_inner = p.get("type")
                        while isinstance(t_inner, dict) and t_inner.get("kind") in {"modified_type", "group_type", "type_argument"}:
                            t_inner = t_inner.get("type")
                        tname = _node_text(t_inner) if isinstance(t_inner, dict) else "this"
                        if tname.startswith("this."):
                            vname = tname.split(".", 1)[1]
                            view_fields = self.record_views.get(rname, {}).get(vname, ())
                        param_order.append(("this", target_ref, pmod))
                    elif p.get("name") is not None:
                        pname = _node_text(p["name"])
                        pt = self._parse_type_node(p["type"], type_subst)
                        if pt.canonical == "Nat":
                            raise self._refuse(f"parameter '{pname}' of method '{rname}.{mname}' has unconstrained Nat type", mnode)
                        param_order.append((pname, pt, pmod))
                if not param_order:
                    continue
                res_t = self._parse_type_node(mnode["result"], type_subst)
                if res_t.canonical == "Nat":
                    raise self._refuse(f"record method '{rname}.{mname}' has unconstrained Nat return type", mnode)
                self_name, _, self_mode = param_order[0]
                fn_name = f"hf_method_{target_ref.mangle}__{mname}"
                suffix_idx = 1
                while fn_name in self.impl_methods_by_name or fn_name in self.functions_by_name:
                    fn_name = f"hf_method_{target_ref.mangle}__{mname}_{suffix_idx}"
                    suffix_idx += 1
                sig = RuntimeSignature(fn_name, tuple((pn, pt.canonical) for pn, pt, _ in param_order), res_t.canonical)
                im = _ImplMethod(
                    target_ref, rname, mname, fn_name, self_name, self_mode, view_fields,
                    tuple(param_order), res_t, mnode, sig,
                )
                self.impl_methods.setdefault((target_ref.mangle, mname), []).append(im)
                self.impl_methods_by_name[fn_name] = im
                self.impl_method_names.add(mname)
                self.all_impl_list.append(im)

    def _type_contains(self, tref: _TypeRef, kind: str, seen: set[str] | None = None) -> bool:
        c = tref.canonical
        if c == kind:
            return True
        if any(self._type_contains(a, kind, seen) for a in tref.args):
            return True
        visited = set() if seen is None else seen
        if c in visited:
            return False
        visited.add(c)
        if c in self.records:
            return any(self._type_contains(ft, kind, visited) for _, ft in self._record_fields(tref))
        if c in self.unions:
            return any(self._type_contains(ft, kind, visited) for ctor in self._union_ctors(tref) for _, ft in ctor.fields)
        return False

    def _type_contains_span(self, tref: _TypeRef) -> bool:
        return self._type_contains(tref, "Span")

    def _compute_backing_needs(self) -> None:
        direct: dict[str, bool] = {}
        edges: dict[str, set[str]] = {}
        for decl, sig in self.functions:
            uses_span = self._type_contains_span(self._parse_type_node(decl["result"])) or any(
                self._type_contains_span(self._parse_type_node(p["type"]))
                for p in cast("list[dict[str, object]]", decl.get("parameters", []))
                if self._param_modifier(p.get("type")) != "ghost"
            )
            callees: set[str] = set()
            self._scan_span_and_calls(decl.get("body"), uses_span_flag := [uses_span], callees)
            direct[sig.name] = uses_span_flag[0]
            edges[sig.name] = callees
        # Also include IDispose bodies and user impl/record methods
        for dimpl in self.dispose_impls.values():
            callees = set()
            p0 = cast("list[dict[str, object]]", dimpl.decl_node["parameters"])[0]
            target_ref = self._parse_type_node(p0["type"])
            flag = [self._type_contains_span(target_ref)]
            self._scan_span_and_calls(dimpl.decl_node.get("body"), flag, callees)
            direct[dimpl.fn_name] = flag[0]
            edges[dimpl.fn_name] = callees
        for im in self.all_impl_list:
            callees = set()
            flag = [
                self._type_contains_span(im.result_type)
                or any(self._type_contains_span(pt) for _, pt, _ in im.param_order)
            ]
            self._scan_span_and_calls(im.decl_node.get("body"), flag, callees)
            direct[im.fn_name] = flag[0]
            edges[im.fn_name] = callees

        changed = True
        while changed:
            changed = False
            for name, callees in edges.items():
                if not direct[name] and any(direct.get(c, False) for c in callees):
                    direct[name] = True
                    changed = True
        self.fn_needs_backing = direct

    def _scan_span_and_calls(self, node: object, flag: list[bool], callees: set[str]) -> None:
        if isinstance(node, list):
            for item in node:
                self._scan_span_and_calls(item, flag, callees)
            return
        if not isinstance(node, dict):
            return
        kind = node.get("kind")
        if kind == "type" and _node_text(node.get("name")) == "Span":
            flag[0] = True
        if kind == "call" and isinstance(node.get("span"), list):
            site = cast("list[int]", node["span"])[0]
            if site in self.functions_by_site:
                callees.add(self.functions_by_site[site][1].name)
            elif site in self.checked.call_declarations:
                target_site = self.checked.call_declarations[site]
                if target_site in self.functions_by_site:
                    callees.add(self.functions_by_site[target_site][1].name)
            callee = _unwrap_group(cast("dict[str, object]", node.get("callee", {})))
            if callee.get("kind") == "name":
                cname = _node_text(callee)
                if cname in self.records and self._type_contains_span(_TypeRef(cname)):
                    flag[0] = True
            elif callee.get("kind") == "member":
                mname = _node_text(callee["name"])
                if mname in self.impl_method_names:
                    for im in self.all_impl_list:
                        if im.method_name == mname:
                            callees.add(im.fn_name)
        if kind == "using" and isinstance(node.get("binding"), dict):
            bnode = cast("dict[str, object]", node["binding"])
            if isinstance(bnode.get("type"), dict):
                tref = self._parse_type_node(bnode["type"])
                if tref.mangle in self.dispose_impls:
                    callees.add(self.dispose_impls[tref.mangle].fn_name)
            else:
                val = _unwrap_group(_unwrap_arg(bnode.get("value")))
                if val.get("kind") == "call":
                    cname = _node_text(val.get("callee"))
                    if cname in self.dispose_impls:
                        callees.add(self.dispose_impls[cname].fn_name)
        for k, v in node.items():
            if k not in {"span", "kind"}:
                self._scan_span_and_calls(v, flag, callees)

    def lower(self) -> LoweredModule:
        self._collect_declarations()
        self._compute_backing_needs()
        for target in self.span_imports.values():
            name = target[1].name
            if name in self.functions_by_name and self.functions_by_name[name] != target:
                raise self._refuse(f"colliding span import {name!r}")
            self.functions_by_name[name] = target
            self.fn_needs_backing[name] = True

        fn_emitters: list[_FunctionLowerer] = []
        # Lower IDispose methods first so they are available before functions
        dispose_blocks: list[tuple[str, _FunctionLowerer]] = []
        for dimpl in self.dispose_impls.values():
            target_ref = _TypeRef(dimpl.target_type_name)
            p0 = cast("list[dict[str, object]]", dimpl.decl_node["parameters"])[0]
            target_ref = self._parse_type_node(p0["type"])
            sig = RuntimeSignature(dimpl.fn_name, ((dimpl.param_name, target_ref.canonical),), "Unit")
            fl = _FunctionLowerer(self, dimpl.decl_node, sig, override_param_types={dimpl.param_name: target_ref}, override_result=_TypeRef("Unit"))
            fl.lower()
            dispose_blocks.append((dimpl.fn_name, fl))

        impl_blocks: list[tuple[str, _FunctionLowerer]] = []
        for im in self.all_impl_list:
            fl = _FunctionLowerer(
                self,
                im.decl_node,
                im.sig,
                override_param_types={pn: pt for pn, pt, _ in im.param_order},
                override_result=im.result_type,
                impl_self_param=im.self_param_name,
                type_subst={"This": im.target_type},
            )
            fl.lower()
            impl_blocks.append((im.fn_name, fl))

        for decl, sig in self.functions:
            fl = _FunctionLowerer(self, decl, sig)
            fl.lower()
            fn_emitters.append(fl)

        # Assemble final C source
        lines: list[str] = [
            # REUSE-IgnoreStart
            "/* SPDX-License-Identifier: Apache-2.0 */",
            # REUSE-IgnoreEnd
            f"/* Lowered from module {self.module_name} */",
            "",
            *runtime_primitives.RUNTIME_PRIMITIVES_C_PREAMBLE.rstrip().splitlines(),
            "",
            *runtime_ownership.RUNTIME_OWNERSHIP_C_PREAMBLE.rstrip().splitlines(),
            "",
            *_extra_c_helpers().rstrip().splitlines(),
            "",
        ]
        if self.type_defs:
            lines.extend(td_line for td in self.type_defs for td_line in (*td.splitlines(), ""))
        if self.eq_helpers:
            lines.extend(h_line for h in self.eq_helpers.values() for h_line in (*h.splitlines(), ""))

        # Prototypes for forward calls
        lines.extend(f"{fl.prototype};" for _, fl in dispose_blocks)
        lines.extend(f"{fl.prototype};" for _, fl in impl_blocks)
        lines.extend(f"{fl.prototype};" for fl in fn_emitters)
        if dispose_blocks or impl_blocks or fn_emitters:
            lines.append("")

        source_map: list[dict[str, object]] = []
        resolved_calls: list[dict[str, object]] = []
        two_phase_calls: list[dict[str, object]] = []
        operation_receipts: list[dict[str, object]] = []

        for _, fl in (*dispose_blocks, *impl_blocks, *((fl.fn_name, fl) for fl in fn_emitters)):
            fn_base_line = len(lines) + 1 + fl.body_start_offset
            lines.extend(fl.rendered_lines)
            lines.append("")
            for pm in fl.pending_maps:
                if pm.rule_family == "erased_proof":
                    source_map.append({
                        "c_start_line": 0,
                        "c_end_line": 0,
                        "source_span": pm.span,
                        "source_line": pm.line,
                        "source_column": pm.column,
                        "declaration": pm.declaration,
                        "rule_family": pm.rule_family,
                    })
                else:
                    source_map.append({
                        "c_start_line": fn_base_line + pm.start_idx,
                        "c_end_line": fn_base_line + pm.end_idx,
                        "source_span": pm.span,
                        "source_line": pm.line,
                        "source_column": pm.column,
                        "declaration": pm.declaration,
                        "rule_family": pm.rule_family,
                    })
            for tp in fl.pending_two_phase:
                c_start = fn_base_line + tp.start_idx
                c_end = fn_base_line + tp.end_idx
                source_map.append({
                    "c_start_line": c_start,
                    "c_end_line": c_end,
                    "source_span": tp.span,
                    "source_line": tp.line,
                    "source_column": tp.column,
                    "declaration": fl.fn_name,
                    "rule_family": "two_phase_receiver",
                })
                two_phase_calls.append({
                    "caller": tp.caller,
                    "span": tp.span,
                    "receiver_expr": tp.receiver_expr,
                    "callee": tp.callee,
                    "method": tp.method,
                    "mode": tp.mode,
                    "field_path": tp.field_path,
                    "c_start_line": c_start,
                    "c_end_line": c_end,
                })
            resolved_calls.extend(
                {
                    "caller": pc.caller,
                    "span": pc.span,
                    "callee": pc.callee,
                    "callee_span": pc.callee_span,
                    "c_start_line": fn_base_line + pc.start_idx,
                    "c_end_line": fn_base_line + pc.end_idx,
                }
                for pc in fl.pending_calls
            )
            operation_receipts.extend(
                {
                    "declaration": po.declaration,
                    "span": po.span,
                    "source_line": po.line,
                    "source_column": po.column,
                    "c_start_line": fn_base_line + po.start_idx,
                    "c_end_line": fn_base_line + po.end_idx,
                    "holdfast_op": po.holdfast_op,
                    "c_symbol": po.c_symbol,
                    "rocq_theorem": po.rocq_theorem,
                }
                for po in fl.pending_ops
            )
            self.erased_proof_sites.extend(fl.erased_proof_sites)

        c_source = "\n".join(lines)
        source_map_tuple = tuple(source_map)

        exec_sigs = [
            {
                "name": sig.name,
                "span": decl["span"],
                "parameters": [[pname, prep] for pname, prep in sig.parameters],
                "result": sig.result,
            }
            for decl, sig in self.functions
        ]

        receipt: dict[str, object] = {
            "schema": 1,
            "module": self.module_name,
            "source_sha256": self.checked.source_sha256,
            "syntax_sha256": sha256_bytes(self.checked.syntax),
            "gallina_sha256": sha256_bytes(self.checked.gallina.encode("utf-8")),
            "lowered_c_sha256": sha256_bytes(c_source.encode("utf-8")),
            "source_map_sha256": sha256_bytes(canonical_bytes(source_map)),
            "executable_signatures": exec_sigs,
            "resolved_calls": resolved_calls,
            "two_phase_calls": two_phase_calls,
            "erased_proof_sites": self.erased_proof_sites,
            "operation_receipts": operation_receipts,
            "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
        }
        return LoweredModule(
            module_name=self.module_name,
            c_source=c_source,
            source_map=source_map_tuple,
            receipt=receipt,
        )


class _FunctionLowerer:
    """Lower one executable HoldFast function (or impl method) to C11/Clight lines."""

    def __init__(
        self,
        owner: _ModuleLowerer,
        decl: dict[str, object],
        sig: RuntimeSignature,
        *,
        override_param_types: Mapping[str, _TypeRef] | None = None,
        override_result: _TypeRef | None = None,
        impl_self_param: str | None = None,
        type_subst: Mapping[str, _TypeRef] | None = None,
    ) -> None:
        self.owner = owner
        self.decl = decl
        self.sig = sig
        self.fn_name = sig.name
        self.ptr_params: set[str] = set()
        self.const_ptr_params: set[str] = set()
        self.ref_locals: set[str] = set()
        self.shared_aliases: dict[str, str] = {}
        self.type_subst: dict[str, _TypeRef] = dict(type_subst or {})
        self.param_types: dict[str, _TypeRef] = {}
        self.local_types: dict[str, _TypeRef] = {}
        self.local_decls: list[tuple[str, str]] = []
        self.builder_temporaries: set[str] = set()
        self.slots_buffers: list[tuple[str, str, int]] = []
        self.binding_names: dict[str, str] = {}
        self.used_c_names: set[str] = {self.fn_name, "out", *_C_KEYWORDS, *owner.functions_by_name}
        self.used_c_names.update(owner.impl_methods_by_name)
        self.used_c_names.update(d.fn_name for d in owner.dispose_impls.values())
        self.temp_counter = 0
        self.recv_temp_counter = 0
        self.body_lines: list[str] = []
        self.pending_maps: list[_PendingMap] = []
        self.pending_ops: list[_PendingOpReceipt] = []
        self.pending_calls: list[_PendingCall] = []
        self.pending_two_phase: list[_PendingTwoPhase] = []
        self.erased_proof_sites: list[dict[str, object]] = []
        self.active_usings: list[_UsingEntry] = []
        self.loop_using_depths: list[int] = []
        self.prototype = ""
        self.rendered_lines: list[str] = []
        self.body_start_offset = 0
        self.needs_backing = owner.fn_needs_backing.get(self.fn_name, False)
        self.backing_name = "backing"

        self.result_type = override_result or owner._parse_type_node(decl["result"], self.type_subst)
        if owner._type_contains(self.result_type, "Slots"):
            raise self._refuse("a Slots result requires caller-owned backing storage", decl)
        self.param_order: list[tuple[str, _TypeRef, str | None]] = []
        for p_idx, p in enumerate(cast("list[dict[str, object]]", decl.get("parameters", []))):
            pmod = owner._param_modifier(p.get("type"))
            if pmod == "ghost":
                continue
            if p.get("name") is None:
                if impl_self_param is not None and p_idx == 0 and override_param_types is not None and impl_self_param in override_param_types:
                    pname = impl_self_param
                    pt = override_param_types[impl_self_param]
                else:
                    continue
            else:
                pname = _node_text(p["name"])
                if override_param_types is not None and pname in override_param_types:
                    pt = override_param_types[pname]
                else:
                    pt = owner._parse_type_node(p["type"], self.type_subst)
            self.param_order.append((pname, pt, pmod))
            self.param_types[pname] = pt
            self._reserve_binding(pname, p)
            if impl_self_param is not None and pname == impl_self_param and pmod in {"in", "ref", "out"}:
                self.ptr_params.add(pname)
                if pmod == "in":
                    self.const_ptr_params.add(pname)
            elif pmod in {"ref", "out"} or pt.canonical in {"Span", "Slots", "TextBuilder"}:
                self.ptr_params.add(pname)
            elif pt.is_composite_return(owner.unions):
                self.ptr_params.add(pname)
                self.const_ptr_params.add(pname)

        if self.needs_backing:
            while self.backing_name in self.used_c_names:
                self.backing_name += "_"
            self.used_c_names.add(self.backing_name)

    def _refuse(self, message: str, node: dict[str, object] | None = None) -> ValueError:
        return self.owner._refuse(f"in '{self.fn_name}': {message}", node)

    def _reserve_binding(self, name: str, node: dict[str, object], *, slots: bool = False) -> str:
        if name in self.binding_names:
            raise self._refuse(f"reuses runtime local binding name '{name}'", node)
        c_name = name
        while c_name in self.used_c_names or (slots and {f"{c_name}_data", f"{c_name}_rep"} & self.used_c_names):
            c_name += "_"
        self.binding_names[name] = c_name
        self.used_c_names.add(c_name)
        if slots:
            self.used_c_names.update((f"{c_name}_data", f"{c_name}_rep"))
        return c_name

    def _claim_local(self, name: str, tref: _TypeRef, node: dict[str, object]) -> None:
        if tref.canonical == "Nat":
            raise self._refuse(f"local '{name}' has unconstrained Nat type", node)
        c_name = self._reserve_binding(name, node, slots=tref.canonical == "Slots")
        self.local_types[name] = tref
        c_ty = self.owner._c_field_type(tref)
        self.local_decls.append((c_ty, c_name))
        if tref.canonical == "Slots":
            cap = tref.capacity if tref.capacity is not None and tref.capacity > 0 else 1
            elem_ref = tref.args[0] if tref.args else _TypeRef("u32")
            c_elem = self.owner._c_field_type(elem_ref)
            self.slots_buffers.append((c_elem, c_name, cap))

    def _claim_ref_local(self, name: str, tref: _TypeRef, node: dict[str, object]) -> None:
        if tref.canonical == "Nat":
            raise self._refuse(f"local '{name}' has unconstrained Nat type", node)
        c_name = self._reserve_binding(name, node)
        self.ptr_params.add(name)
        self.ref_locals.add(name)
        self.local_types[name] = tref
        c_ty = self.owner._c_type(tref)
        self.local_decls.append((f"{c_ty} *", c_name))

    def _new_temp(self, tref: _TypeRef) -> str:
        c_ty = self.owner._c_field_type(tref)
        name = self._new_raw_temp(c_ty)
        if tref.canonical == "TextBuilder":
            self.builder_temporaries.add(name)
        return name

    def _new_raw_temp(self, c_ty: str) -> str:
        while True:
            name = f"hf_tmp_{self.temp_counter}"
            self.temp_counter += 1
            if name not in self.used_c_names:
                self.used_c_names.add(name)
                self.local_decls.append((c_ty, name))
                return name

    def _new_recv_temp(self, c_ptr_ty: str) -> str:
        while True:
            name = f"_hf_recv_{self.recv_temp_counter}"
            self.recv_temp_counter += 1
            if name not in self.used_c_names:
                self.used_c_names.add(name)
                self.local_decls.append((c_ptr_ty, name))
                return name

    def _rebase_two_phase_buf(
        self,
        from_buf: list[str],
        to_buf: list[str],
        offset: int,
        *,
        min_start: int = 0,
    ) -> None:
        from_id = id(from_buf)
        to_id = id(to_buf)
        for tp in self.pending_two_phase:
            if tp.buf_id == from_id and tp.start_idx >= min_start:
                tp.buf_id = to_id
                tp.start_idx += offset
                tp.end_idx += offset

    def _shift_two_phase_buf(
        self,
        buf: list[str],
        delta: int,
        *,
        min_start: int = 0,
    ) -> None:
        if delta == 0:
            return
        buf_id = id(buf)
        for tp in self.pending_two_phase:
            if tp.buf_id == buf_id and tp.start_idx >= min_start:
                tp.start_idx += delta
                tp.end_idx += delta

    def _resolve_impl_method_for_call(
        self,
        recv_t: _TypeRef,
        mname: str,
        arg_count: int,
    ) -> _ImplMethod | None:
        candidates = self.owner.impl_methods.get((recv_t.mangle, mname), [])
        matches = [im for im in candidates if len(im.param_order) - 1 == arg_count]
        if len(matches) == 1:
            return matches[0]
        return None

    def _is_addressable_place(self, node: dict[str, object]) -> bool:
        n = _unwrap_group(_unwrap_arg(node))
        if n.get("kind") == "unary" and _node_text(n.get("operator")) in _PURE_UNARY_MODES:
            n = _unwrap_group(_unwrap_arg(n["value"]))
        kind = str(n.get("kind", ""))
        if kind == "name":
            vname = _node_text(n)
            return vname in self.local_types or vname in self.param_types
        if kind == "member":
            return self._is_addressable_place(_unwrap_arg(n["value"]))
        return False

    def _receiver_field_path(self, recv_node: dict[str, object], im: _ImplMethod) -> list[str]:
        fields: list[str] = []
        cur = _unwrap_group(recv_node)
        while cur.get("kind") == "member":
            fields.append(_node_text(cur["name"]))
            cur = _unwrap_group(_unwrap_arg(cur["value"]))
        fields.reverse()
        if im.view_fields:
            fields.extend(im.view_fields)
        return fields

    def _lookup_type(self, name: str, node: dict[str, object]) -> _TypeRef:
        if name in self.local_types:
            return self.local_types[name]
        if name in self.param_types:
            return self.param_types[name]
        if name in self.owner.constants:
            return self.owner.constants[name][0]
        raise self._refuse(f"unknown runtime binding '{name}'", node)

    def _expr_type(self, node: dict[str, object]) -> _TypeRef:
        node = _unwrap_group(node)
        kind = str(node.get("kind", ""))
        site = runtime_site(node)
        rt = self.owner.checked.runtime.value_types.get(site)
        if kind == "nat":
            suffix = cast("str", node.get("suffix", ""))
            if not suffix:
                suffix = self.owner.checked.contextual_literal_types.get(cast("list[int]", node["span"])[0], "")
            if not suffix:
                raise self._refuse("unconstrained Nat literal requires a suffix or contextual integer type", node)
            return _TypeRef("u8" if suffix == "byte" else suffix)
        if kind == "bool":
            return _TypeRef("bool")
        if kind == "character":
            return _TypeRef("char")
        if kind == "unit":
            return _TypeRef("Unit")
        if kind == "name":
            vname = _node_text(node)
            if site in self.owner.checked.runtime.local_name_sites:
                return self._lookup_type(vname, node)
            if vname in self.owner.union_ctors:
                uname, _ = self.owner.union_ctors[vname]
                if rt is not None and rt in self.owner.unions:
                    return _TypeRef(rt)
                return _TypeRef(uname)
            if vname in {"Overflow", "ZeroDivisor", "InvalidShift"}:
                return _TypeRef("ArithmeticError")
            if vname == "OutOfRange":
                return _TypeRef("ConversionError")
            if vname in self.owner.constants:
                return self.owner.constants[vname][0]
            if vname in self.local_types or vname in self.param_types:
                return self._lookup_type(vname, node)
        if kind == "tuple":
            vals = cast("list[dict[str, object]]", node.get("values", []))
            return _TypeRef("tuple", tuple(self._expr_type(v) for v in vals))
        if kind == "unary":
            op = _node_text(node.get("operator"))
            inner = _unwrap_arg(node["value"])
            if op == "!":
                return _TypeRef("bool")
            if op == "~":
                return self._expr_type(inner)
            if op == "-":
                if inner.get("kind") == "nat":
                    return self._expr_type(inner)
                return self._expr_type(inner)
            if op in _PURE_UNARY_MODES:
                return self._expr_type(inner)
        if kind == "binary":
            op = _node_text(node.get("operator"))
            if op in {"==", "!=", "<", "<=", ">", ">=", "&&", "||"}:
                return _TypeRef("bool")
            op_node = cast("dict[str, object]", node["operator"])
            fact = self.owner.checked.integer_operations.get(cast("list[int]", op_node["span"])[0])
            if fact is not None:
                return _TypeRef(fact[1])
            return self._expr_type(_unwrap_arg(node["left"]))
        if kind in {"comparison_chain", "is"}:
            return _TypeRef("bool")
        if kind == "with_expression":
            return self._expr_type(_unwrap_arg(node["value"]))
        if kind == "if_expression":
            return self._expr_type(_unwrap_arg(node["then"]))
        if kind == "let_expression":
            bnode = cast("dict[str, object]", node["binding"])
            bref = self._binding_type(bnode)
            bname = _node_text(bnode["name"])
            saved = self.local_types.get(bname)
            self.local_types[bname] = bref
            try:
                return self._expr_type(_unwrap_arg(node["body"]))
            finally:
                if saved is None:
                    self.local_types.pop(bname, None)
                else:
                    self.local_types[bname] = saved
        if kind == "match_expression":
            cases = cast("list[dict[str, object]]", node.get("cases", []))
            for arm in cases:
                return self._expr_type(_unwrap_arg(arm["value"]))
        if kind == "propagate":
            inner_t = self._expr_type(_unwrap_arg(node["value"]))
            if inner_t.canonical == "Result" and inner_t.args:
                return inner_t.args[0]
            if inner_t.canonical in self.owner.unions and inner_t.args:
                return inner_t.args[0]
        if kind == "index":
            recv_t = self._expr_type(_unwrap_arg(node["value"]))
            if recv_t.canonical == "Span":
                return _TypeRef("u8")
            if recv_t.canonical == "Slots" and recv_t.args:
                return recv_t.args[0]
        if kind == "member":
            mname = _node_text(node["name"])
            path = _dotted_path(node)
            if path is not None and path in self.owner.union_ctors:
                uname, _ = self.owner.union_ctors[path]
                return _TypeRef(uname)
            recv_node = _unwrap_arg(node["value"])
            if recv_node.get("kind") == "name":
                rtext = _node_text(recv_node)
                rcan = "u8" if rtext == "byte" else rtext
                if rcan in _INT_WIDTH_NAMES and mname in {"Min", "Max"}:
                    return _TypeRef(rcan)
            recv_t = self._expr_type(recv_node)
            rc = recv_t.canonical
            if recv_t.distinct_width is not None and mname == "Value":
                return _TypeRef(recv_t.distinct_width)
            if rc == "Span":
                if mname in {"Length", "Base"}:
                    return _TypeRef("usize")
                return _TypeRef("bool")
            if rc == "Slots":
                if mname in {"Length", "LiveCount", "Capacity", "Base"}:
                    return _TypeRef("usize")
                return _TypeRef("bool")
            if rc == "TextBuilder":
                if mname == "Fits":
                    return _TypeRef("bool")
                if mname == "Written":
                    return _TypeRef("usize")
            if rc == "tuple":
                idx = int(mname[4:]) - 1
                return recv_t.args[idx]
            if rc in self.owner.records:
                for fn, ft in self.owner._record_fields(recv_t):
                    if fn == mname:
                        return ft
        if kind == "call":
            return self._call_result_type(node)
        if rt is not None and rt != "Nat":
            return self.owner._type_from_rep(rt)
        raise self._refuse(f"cannot determine runtime type for expression {kind!r}", node)

    def _call_result_type(self, node: dict[str, object]) -> _TypeRef:
        if mapping := self.owner.checked.runtime.error_maps.get(runtime_site(node)):
            source = self._expr_type(_unwrap_arg(cast("list[object]", node["arguments"])[0]))
            if source.canonical != "Result" or len(source.args) != 2:
                raise self._refuse("error mapping requires a represented Result", node)
            return _TypeRef("Result", (source.args[0], _TypeRef(mapping[0])))
        if imported := self.owner.span_imports.get(runtime_site(node)):
            return self.owner._parse_type_node(imported[0]["result"])
        capacities = self.owner.checked.runtime.text_builder_capacities
        if runtime_site(node) in capacities:
            return _TypeRef("TextBuilder", capacity=capacities[runtime_site(node)])
        callee = _unwrap_group(cast("dict[str, object]", node["callee"]))
        gen_args: list[dict[str, object]] = []
        if callee.get("kind") == "generic_application":
            gen_args = cast("list[dict[str, object]]", callee.get("arguments", []))
            callee = _unwrap_group(cast("dict[str, object]", callee["value"]))
        args = [_unwrap_arg(a) for a in cast("list[object]", node.get("arguments", []))]

        if callee.get("kind") == "member":
            mname = _node_text(callee["name"])
            recv = _unwrap_group(cast("dict[str, object]", callee["value"]))
            rpath = _dotted_path(recv)
            if rpath == "Slots" and mname == "AllocVacant":
                elem = self.owner._parse_type_node(gen_args[0]) if gen_args else _TypeRef("u32")
                cap = self.owner._extract_capacity_arg(gen_args[1]) if len(gen_args) >= 2 else None
                return _TypeRef("Slots", (elem,), capacity=cap)
            if rpath == "Slots" and mname == "Disjoint":
                return _TypeRef("bool")
            if rpath == "Slots" and mname in {"Push", "Write", "Clear", "CopyRepresentation", "TransferType"}:
                return _TypeRef("Unit")
            if rpath == "Slots" and mname == "Read":
                st = self._expr_type(args[0])
                return st.args[0] if st.args else _TypeRef("u32")
            if rpath == "Span" and mname == "AllocZeroed":
                return _TypeRef("Span", (_TypeRef("u8"),))
            if rpath == "char":
                if mname == "From":
                    return _TypeRef("char")
                if mname == "TryFrom":
                    return _TypeRef("Result", (_TypeRef("char"), _TypeRef("ConversionError")))
            if rpath is not None:
                rcan = "u8" if rpath == "byte" else rpath
                if rcan in _INT_WIDTH_NAMES:
                    if mname == "From":
                        return _TypeRef(rcan)
                    if mname == "TryFrom":
                        return _TypeRef("Result", (_TypeRef(rcan), _TypeRef("ConversionError")))
                    if mname.startswith("Checked"):
                        return _TypeRef("Result", (_TypeRef(rcan), _TypeRef("ArithmeticError")))
                    if mname in _NUMERIC_INTRINSICS:
                        return _TypeRef(rcan)
            if rpath == "HoldFast.Numerics" and mname in _NUMERIC_INTRINSICS:
                op_t = self._expr_type(args[0])
                if mname.startswith("Checked"):
                    return _TypeRef("Result", (op_t, _TypeRef("ArithmeticError")))
                return op_t
            if rpath in self.owner.records:
                parsed_gens = tuple(self.owner._parse_type_node(g) for g in gen_args if g.get("kind") != "lifetime")
                return _TypeRef(rpath, parsed_gens)
            # Instance method call
            recv_t = self._expr_type(recv)
            if recv_t.canonical == "TextBuilder" and mname == "Write":
                return recv_t
            if recv_t.canonical == "Span":
                if mname == "Disjoint":
                    return _TypeRef("bool")
                if mname in {"ReadOnly", "Invalidate", "Slice", "Write", "Fill", "CopyPrefix", "Restore"}:
                    return recv_t
            if recv_t.canonical == "Slots":
                if mname == "Read":
                    return recv_t.args[0] if recv_t.args else _TypeRef("u32")
                if mname in {"Push", "Write", "Clear"}:
                    return _TypeRef("Unit")
            if mname in _NUMERIC_INTRINSICS:
                if mname.startswith("Checked"):
                    return _TypeRef("Result", (recv_t, _TypeRef("ArithmeticError")))
                return recv_t
            im = self._resolve_impl_method_for_call(recv_t, mname, len(args))
            if im is not None:
                return im.result_type

        if callee.get("kind") == "name":
            cname = _node_text(callee)
            if cname in self.type_subst:
                cname = self.type_subst[cname].canonical
            if cname in self.owner.distinct:
                return self.owner._distinct_scalar(cname)
            if cname in self.owner.records:
                rec = self.owner.records[cname]
                parsed_gens: list[_TypeRef] = []
                for g in gen_args:
                    if g.get("kind") == "lifetime":
                        continue
                    if g.get("kind") == "type_argument":
                        inner = cast("dict[str, object]", g.get("type"))
                        if inner.get("kind") == "lifetime":
                            continue
                    parsed_gens.append(self.owner._parse_type_node(g))
                return _TypeRef(cname, tuple(parsed_gens[:len(rec.runtime_generics)]))
            if cname == "Ok" and args:
                ok_t = self._expr_type(args[0])
                err_t = self.result_type.args[1] if self.result_type.canonical == "Result" and len(self.result_type.args) == 2 else _TypeRef("Unit")
                return _TypeRef("Result", (ok_t, err_t))
            if cname == "Err" and args:
                err_t = self._expr_type(args[0])
                ok_t = self.result_type.args[0] if self.result_type.canonical == "Result" and len(self.result_type.args) == 2 else _TypeRef("Unit")
                return _TypeRef("Result", (ok_t, err_t))
            if cname in self.owner.union_ctors:
                uname, ctor = self.owner.union_ctors[cname]
                un = self.owner.unions[uname]
                if not un.runtime_generics:
                    return _TypeRef(uname)
                if gen_args:
                    return _TypeRef(uname, tuple(self.owner._parse_type_node(g) for g in gen_args))
                if len(ctor.fields) == 1 and len(args) == 1 and un.runtime_generics:
                    # Infer single generic arg (e.g. Some(val) -> Option<typeof(val)>)
                    arg_t = self._expr_type(args[0])
                    return _TypeRef(uname, (arg_t,))
                if self.result_type.canonical == uname:
                    return self.result_type
                return _TypeRef(uname)
            if cname in {"CopyRepresentation", "TransferType"}:
                return _TypeRef("Unit")
            if cname in _NUMERIC_INTRINSICS and args:
                op_t = self._expr_type(args[0])
                if cname.startswith("Checked"):
                    return _TypeRef("Result", (op_t, _TypeRef("ArithmeticError")))
                return op_t

        site = cast("list[int]", node["span"])[0]
        target_site = self.owner.checked.call_declarations.get(site)
        if target_site is not None and target_site in self.owner.functions_by_site:
            decl, _ = self.owner.functions_by_site[target_site]
            return self.owner._parse_type_node(decl["result"])
        raise self._refuse(f"cannot resolve call result type at byte {site}", node)

    def _binding_type(self, stmt: dict[str, object]) -> _TypeRef:
        if stmt.get("type") is not None:
            tref = self.owner._parse_type_node(stmt["type"], self.type_subst)
            if tref.canonical == "TextBuilder" and tref.capacity is None:
                rhs = _unwrap_arg(stmt["value"])
                rhs_t = self._expr_type(rhs)
                if rhs_t.capacity is not None:
                    return _TypeRef("TextBuilder", capacity=rhs_t.capacity)
            return tref
        return self._expr_type(_unwrap_arg(stmt["value"]))

    def _plain_integer_record(self, tref: _TypeRef) -> bool:
        record = self.owner.records.get(tref.canonical)
        return (record is not None and not record.generic_names and bool(record.fields)
                and all(field.modifier is None and field.type_ref.canonical in _INT_WIDTH_NAMES
                        for field in record.fields))

    def _claim_shared_alias(self, name: str, target: dict[str, object], stmt: dict[str, object]) -> None:
        """Capture a [stable record loan](../../docs/language/core-design.md#borrow-analysis-promotion)."""
        if stmt["kind"] != "let" or target["kind"] != "name":
            raise self._refuse("local shared ref requires a fixed named record binding", stmt)
        parent = _node_text(target)
        if parent not in self.shared_aliases and not any(
            pname == parent and mode == "ref" for pname, _, mode in self.param_order
        ):
            raise self._refuse("local shared ref must descend from a ref parameter", target)
        tref = self._lookup_type(parent, target)
        if not self._plain_integer_record(tref):
            raise self._refuse("local shared ref needs a plain record of fixed-width integers", target)
        if self.owner._param_modifier(self.decl.get("result")) in {"ref", "in", "shared_ref"}:
            raise self._refuse("borrowed results are outside local shared ref lowering", stmt)
        if (self.result_type.canonical not in _INT_WIDTH_NAMES | {"bool", "Unit"}
                and not self._plain_integer_record(self.result_type)):
            raise self._refuse("local shared ref requires a scalar or plain integer record result", stmt)
        self._claim_ref_local(name, tref, stmt)
        self.shared_aliases[name] = parent

    def _check_shared_uses(self, node: object, roots: set[str]) -> None:
        """Keep shared handles local and their original owner out of use during the trial."""
        if isinstance(node, list):
            for item in node:
                self._check_shared_uses(item, roots)
            return
        if not isinstance(node, dict):
            return
        kind = node.get("kind")
        if kind == "let" and _node_text(node["name"]) in self.shared_aliases:
            return
        if kind == "unary" and _node_text(node["operator"]) in _PURE_UNARY_MODES | {"shared_ref"}:
            raise self._refuse("further address passing or moves are outside local shared ref lowering", node)
        if kind == "member":
            base = _unwrap_group(_unwrap_arg(node["value"]))
            if base.get("kind") == "name" and (name := _node_text(base)) in self.shared_aliases:
                record = self.owner.records[self.local_types[name].canonical]
                if any(field.name == _node_text(node["name"]) for field in record.fields):
                    return
        if kind == "name":
            if _node_text(node) in roots:
                raise self._refuse("use the local shared ref instead of the borrowed root", node)
            if _node_text(node) in self.shared_aliases:
                raise self._refuse("local shared ref only supports scalar field access", node)
        for child in node.values():
            self._check_shared_uses(child, roots)

    def _collect_locals(self, stmts: list[dict[str, object]]) -> None:
        for st in stmts:
            skind = str(st.get("kind", ""))
            if skind in {"assert", "proof"}:
                continue
            if skind in {"let", "var", "typed_local"}:
                vname = _node_text(st["name"])
                lmod = self.owner._param_modifier(st.get("type"))
                val_n = _unwrap_group(_unwrap_arg(st["value"])) if st.get("value") is not None else {}
                marker = _node_text(val_n.get("operator")) if val_n.get("kind") == "unary" else None
                if "shared_ref" in {lmod, marker}:
                    target = _unwrap_group(_unwrap_arg(val_n["value"])) if marker == "shared_ref" else val_n
                    self._claim_shared_alias(vname, target, st)
                    continue
                tref = self._binding_type(st)
                if (lmod or marker) == "ref":
                    self._claim_ref_local(vname, tref, st)
                else:
                    self._claim_local(vname, tref, st)
                self._scan_expr_locals(st.get("value"))
            elif skind == "using":
                bnode = cast("dict[str, object]", st["binding"])
                vname = _node_text(bnode["name"])
                tref = self._binding_type(bnode)
                self._claim_local(vname, tref, bnode)
                self._scan_expr_locals(bnode.get("value"))
            elif skind in {"let_pattern", "var_pattern", "let_else", "var_else"}:
                scrut_t = self._expr_type(_unwrap_arg(st["value"]))
                self._scan_expr_locals(st.get("value"))
                self._collect_pattern_locals(cast("dict[str, object]", st["pattern"]), scrut_t)
                if skind in {"let_else", "var_else"}:
                    self._collect_locals(cast("list[dict[str, object]]", cast("dict[str, object]", st["else"]).get("statements", [])))
            elif skind == "foreach":
                rng = cast("dict[str, object]", st["range"])
                start_node = _unwrap_arg(rng["start"])
                end_node = _unwrap_arg(rng["end"])
                try:
                    iter_t = self._expr_type(start_node)
                except ValueError:
                    iter_t = self._expr_type(end_node)
                if iter_t.canonical not in _INT_WIDTH_NAMES:
                    raise self._refuse("foreach range variable must have a fixed-width integer type", st)
                vname = _node_text(st["name"])
                self._claim_local(vname, iter_t, st)
                self._scan_expr_locals(start_node)
                self._scan_expr_locals(end_node)
                self._collect_locals(cast("list[dict[str, object]]", cast("dict[str, object]", st["body"]).get("statements", [])))
            elif skind == "foreach_collection":
                collection = _unwrap_group(_unwrap_arg(st["collection"]))
                if collection.get("kind") != "name" or self._expr_type(collection).canonical != "Span":
                    raise self._refuse("native collection iteration requires a named Span<byte>", st)
                if "index" in st:
                    self._claim_local(_node_text(st["index"]), _TypeRef("usize"), st)
                claim = self._claim_ref_local if st["mode"] == "ref" else self._claim_local
                claim(_node_text(st["name"]), _TypeRef("u8"), st)
                self._collect_locals(cast("list[dict[str, object]]", cast("dict[str, object]", st["body"])["statements"]))
            elif skind == "while":
                self._scan_expr_locals(st.get("condition"))
                self._collect_locals(cast("list[dict[str, object]]", cast("dict[str, object]", st["body"]).get("statements", [])))
            elif skind == "if":
                self._scan_expr_locals(st.get("condition"))
                then_b = cast("dict[str, object]", st["then"])
                self._collect_locals(
                    cast("list[dict[str, object]]", then_b.get("statements", []))
                    if then_b.get("kind") == "block"
                    else [then_b]
                )
                if isinstance(st.get("else"), dict):
                    else_b = cast("dict[str, object]", st["else"])
                    self._collect_locals(
                        cast("list[dict[str, object]]", else_b.get("statements", []))
                        if else_b.get("kind") == "block"
                        else [else_b]
                    )
            elif skind == "match":
                scrut_t = self._expr_type(_unwrap_arg(st["value"]))
                self._scan_expr_locals(st.get("value"))
                for arm in cast("list[dict[str, object]]", st.get("cases", [])):
                    self._collect_pattern_locals(cast("dict[str, object]", arm["pattern"]), scrut_t)
                    if arm.get("guard") is not None:
                        self._scan_expr_locals(arm.get("guard"))
                    self._collect_locals(cast("list[dict[str, object]]", arm.get("statements", [])))
            elif skind in {"open_invariant", "block"}:
                body = st.get("body") if skind == "open_invariant" else st
                if isinstance(body, dict):
                    self._collect_locals(cast("list[dict[str, object]]", body.get("statements", [])))
            elif skind in {"assignment", "expression_statement", "return"}:
                self._scan_expr_locals(st.get("value"))
                if skind == "assignment":
                    self._scan_expr_locals(st.get("target"))
            elif skind in {"break", "continue"}:
                continue
            else:
                raise self._refuse(f"unsupported statement kind {skind!r}", st)

    def _scan_expr_locals(self, node: object) -> None:
        if not isinstance(node, dict):
            return
        kind = str(node.get("kind", ""))
        if kind == "out_variable":
            raise self._refuse("inline 'out' local must be a direct call argument", node)
        if kind == "call":
            if runtime_site(node) in self.owner.checked.runtime.error_maps:
                self._scan_expr_locals(_unwrap_arg(cast("list[object]", node["arguments"])[0]))
                return
            call_site = cast("list[int]", node["span"])[0]
            callee_params: list[dict[str, object]] = []
            if call_site in self.owner.checked.call_declarations:
                tsite = self.owner.checked.call_declarations[call_site]
                if tsite in self.owner.functions_by_site:
                    callee_params = [
                        p for p in cast("list[dict[str, object]]", self.owner.functions_by_site[tsite][0].get("parameters", []))
                        if self.owner._param_modifier(p.get("type")) != "ghost" and p.get("name") is not None
                    ]
            for idx, raw_arg in enumerate(cast("list[object]", node.get("arguments", []))):
                arg = _unwrap_arg(raw_arg)
                if arg.get("kind") == "out_variable":
                    vname = _node_text(arg["name"])
                    rt = self.owner.checked.runtime.value_types.get(runtime_site(arg))
                    if rt is not None:
                        tref = self.owner._type_from_rep(rt)
                    elif idx < len(callee_params):
                        tref = self.owner._parse_type_node(callee_params[idx]["type"])
                    else:
                        raise self._refuse(f"inline out local '{vname}' lacks runtime type", arg)
                    self._claim_local(vname, tref, arg)
                else:
                    self._scan_expr_locals(arg)
            self._scan_expr_locals(node.get("callee"))
            return
        if kind == "let_expression":
            bnode = cast("dict[str, object]", node["binding"])
            bref = self._binding_type(bnode)
            bname = _node_text(bnode["name"])
            self._claim_local(bname, bref, bnode)
            self._scan_expr_locals(bnode.get("value"))
            self._scan_expr_locals(node.get("body"))
            return
        if kind == "is":
            self._scan_expr_locals(node["value"])
            scrut_t = self._expr_type(_unwrap_arg(node["value"]))
            self._collect_pattern_locals(cast("dict[str, object]", node["pattern"]), scrut_t)
            return
        if kind == "match_expression":
            scrut_t = self._expr_type(_unwrap_arg(node["value"]))
            self._scan_expr_locals(node.get("value"))
            for arm in cast("list[dict[str, object]]", node.get("cases", [])):
                self._collect_pattern_locals(cast("dict[str, object]", arm["pattern"]), scrut_t)
                if arm.get("guard") is not None:
                    self._scan_expr_locals(arm.get("guard"))
                self._scan_expr_locals(arm.get("value"))
            return
        if kind in {"lambda", "typed_lambda"}:
            raise self._refuse("higher-order lambda expression is outside synchronous C11 lowering", node)
        for k, v in node.items():
            if k in {"span", "kind"}:
                continue
            if isinstance(v, list):
                for item in v:
                    self._scan_expr_locals(item)
            elif isinstance(v, dict):
                self._scan_expr_locals(v)

    def _collect_pattern_locals(self, pat: dict[str, object], expected: _TypeRef) -> None:
        # The checked alternatives share one set of locals. Each branch
        # projects the corresponding fields only after testing its own tag.
        pat = next(arm_alternatives(pat))
        pk = str(pat.get("kind", ""))
        if pk == "group_pattern":
            self._collect_pattern_locals(cast("dict[str, object]", pat["pattern"]), expected)
        elif pk == "binding_pattern":
            bname = _node_text(pat["name"])
            self._claim_local(bname, expected, pat)
        elif pk == "as_pattern":
            bname = _node_text(pat["name"])
            self._collect_pattern_locals(cast("dict[str, object]", pat["pattern"]), expected)
            self._claim_local(bname, expected, pat)
        elif pk == "tuple_pattern":
            sub_pats = cast("list[dict[str, object]]", pat.get("patterns", []))
            for sp, st in zip(sub_pats, expected.args, strict=True):
                self._collect_pattern_locals(sp, st)
        elif pk == "constructor_pattern":
            cname = _node_text(pat["name"])
            args = cast("list[dict[str, object]]", pat.get("arguments", []))
            field_types = self._ctor_field_types(cname, expected, pat)
            self._match_labeled_pattern_args(args, field_types, pat, collect=True)

    def _ctor_field_types(self, cname: str, expected: _TypeRef, node: dict[str, object]) -> list[tuple[str, _TypeRef]]:
        ec = expected.canonical
        if ec == "Result" and len(expected.args) == 2:
            if cname == "Ok":
                return [("Value", expected.args[0])]
            if cname == "Err":
                return [("Error", expected.args[1])]
        if ec in self.owner.records:
            return self.owner._record_fields(expected)
        short = cname.rsplit(".", 1)[-1]
        if ec in self.owner.unions:
            for ctor in self.owner._union_ctors(expected):
                if ctor.name == short:
                    return list(ctor.fields)
        if ec in {"ArithmeticError", "ConversionError", "CapacityError"}:
            return []
        raise self._refuse(f"unknown constructor pattern '{cname}' for type {expected.canonical}", node)

    def _match_labeled_pattern_args(
        self,
        args: list[dict[str, object]],
        field_types: list[tuple[str, _TypeRef]],
        node: dict[str, object],
        *,
        collect: bool = False,
    ) -> list[tuple[str, _TypeRef, dict[str, object]]]:
        has_labels = any(a.get("kind") == "labeled_pattern" for a in args)
        if not has_labels:
            if len(args) != len(field_types):
                raise self._refuse(f"constructor pattern arity mismatch: expected {len(field_types)}, got {len(args)}", node)
            out: list[tuple[str, _TypeRef, dict[str, object]]] = []
            for (fn, ft), p in zip(field_types, args, strict=True):
                if collect:
                    self._collect_pattern_locals(p, ft)
                out.append((fn, ft, p))
            return out
        fmap = dict(field_types)
        out = []
        for a in args:
            if a.get("kind") != "labeled_pattern":
                raise self._refuse("mixed labeled and positional pattern arguments are unsupported", a)
            lbl = _node_text(a["label"])
            if lbl not in fmap:
                raise self._refuse(f"unknown field label '{lbl}' in pattern", a)
            sub_p = cast("dict[str, object]", a["pattern"])
            ft = fmap[lbl]
            if collect:
                self._collect_pattern_locals(sub_p, ft)
            out.append((lbl, ft, sub_p))
        return out

    def _record_map(self, start_idx: int, end_idx: int, node: dict[str, object], rule_family: str) -> None:
        if not isinstance(node.get("span"), list):
            return
        span = cast("list[int]", node["span"])
        line, col = self.owner.locator.line_col(span[0])
        self.pending_maps.append(_PendingMap(start_idx, end_idx, span, line, col, self.fn_name, rule_family))

    def _record_op_law(
        self,
        start_idx: int,
        end_idx: int,
        node: dict[str, object],
        law_key: str,
        *,
        override_sym: str | None = None,
    ) -> None:
        if not isinstance(node.get("span"), list):
            return
        span = cast("list[int]", node["span"])
        line, col = self.owner.locator.line_col(span[0])
        if law_key in runtime_primitives.PRIMITIVE_REPRESENTATIONS:
            law = runtime_primitives.PRIMITIVE_REPRESENTATIONS[law_key]
            op, sym, thm = law.holdfast_op, override_sym or law.c_symbol, law.rocq_theorem
        elif law_key in runtime_ownership.OWNERSHIP_REPRESENTATIONS:
            olaw = runtime_ownership.OWNERSHIP_REPRESENTATIONS[law_key]
            op, sym, thm = olaw.holdfast_op, override_sym or olaw.c_symbol, olaw.rocq_theorem
        elif law_key.startswith("PacketSpanLayout.") and override_sym is not None:
            op, sym, thm = law_key, override_sym, law_key
        else:
            raise self._refuse(f"missing representation law for '{law_key}'", node)
        self.pending_ops.append(_PendingOpReceipt(start_idx, end_idx, span, line, col, self.fn_name, op, sym, thm))

    def _is_pointer_var(self, name: str) -> bool:
        return name in self.ptr_params

    def _lvalue_expr(self, node: dict[str, object]) -> str:
        node = _unwrap_group(node)
        kind = str(node.get("kind", ""))
        if kind == "name":
            vname = _node_text(node)
            c_name = self.binding_names[vname]
            return f"(*{c_name})" if self._is_pointer_var(vname) else c_name
        if kind == "member":
            recv = _unwrap_group(cast("dict[str, object]", node["value"]))
            mname = _node_text(node["name"])
            if mname == "Value" and self._expr_type(recv).distinct_width is not None:
                return self._lvalue_expr(recv)
            if recv.get("kind") == "name" and self._is_pointer_var(_node_text(recv)):
                return f"{self.binding_names[_node_text(recv)]}->{mname}"
            return f"{self._lvalue_expr(recv)}.{mname}"
        raise self._refuse(f"unsupported lvalue target {kind!r}", node)

    def _ptr_expr(self, node: dict[str, object]) -> str:
        node = _unwrap_arg(node)
        node = _unwrap_group(node)
        if node.get("kind") == "unary" and _node_text(node.get("operator")) in _PURE_UNARY_MODES:
            node = _unwrap_group(_unwrap_arg(node["value"]))
        if node.get("kind") == "name":
            vname = _node_text(node)
            c_name = self.binding_names[vname]
            return c_name if self._is_pointer_var(vname) else f"&{c_name}"
        if node.get("kind") == "member":
            return f"(&({self._lvalue_expr(node)}))"
        raise self._refuse(f"expected addressable place, got {node.get('kind')!r}", node)

    def _member_ptr(self, node: dict[str, object]) -> str:
        ptr = self._ptr_expr(node)
        return f"({ptr})" if ptr.startswith("&") else ptr

    def _check_integer_op(self, node: dict[str, object], expected_op: str) -> tuple[str, str]:
        op_node = cast("dict[str, object]", node["operator"])
        start = cast("list[int]", op_node["span"])[0]
        fact = self.owner.checked.integer_operations.get(start)
        if fact is None or fact[0] != expected_op:
            raise self._refuse(f"missing checked integer_operations entry for '{expected_op}'", node)
        return fact

    def _ordered_call_args(self, arg_nodes: list[dict[str, object]], expected_names: Sequence[str]) -> list[dict[str, object]]:
        # [Labeled calls](../../docs/language/surface-grammar.md) keep their positional prefix.
        for arg, name in zip(arg_nodes, expected_names, strict=True):
            if arg.get("label") is not None and _node_text(arg["label"]) != name:
                raise self._refuse(f"expected argument label '{name}'", arg)
        return [_unwrap_arg(a) for a in arg_nodes]

    def _hoist_eval(self, expr_c: str, tref: _TypeRef, prefix: list[str]) -> str:
        tmp = self._new_temp(tref)
        prefix.append(f"{tmp} = {expr_c};")
        return tmp

    def _lower_prior_value(
        self,
        expr: dict[str, object],
        tref: _TypeRef,
        prefix: list[str],
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None,
        *,
        before_call: bool,
    ) -> str:
        value = self._lower_expr(expr, prefix, pending_ops=pending_ops)
        if _can_defer_value(expr, before_call=before_call):
            return value
        return self._hoist_eval(value, tref, prefix)

    def _short_circuit(self, left: str, op: str, right: str, guarded: list[str], prefix: list[str]) -> str:
        if not guarded:
            return f"({left} {op} {right})"
        result = self._new_raw_temp("int")
        prefix.append(f"{result} = {left};")
        condition = result if op == "&&" else f"!{result}"
        prefix.append(f"if ({condition}) {{")
        self._rebase_two_phase_buf(guarded, prefix, len(prefix))
        prefix.extend(f"    {line}" for line in guarded)
        prefix.extend((f"    {result} = {right};", "}"))
        return result

    def _slot_symbol(
        self, node: dict[str, object], elem: _TypeRef, operation: str,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None,
    ) -> str:
        """Use the same specialized symbol for the call and its operation receipt."""
        suffix = {
            "AllocVacant": "init_out",
            "Read": "read_out" if elem.is_composite_return(self.owner.unions) else "read",
            "Push": "push",
            "Write": "push",
            "Disjoint": "disjoint",
            "CopyRepresentation": "copy_representation",
            "TransferType": "transfer_type",
        }[operation]
        symbol = f"holdfast_slots_{elem.mangle}_{suffix}"
        if pending_ops is not None:
            pending_ops.append((node, f"Slots.{operation}", symbol))
        return symbol

    def _lower_expr(self, expr: object, prefix: list[str], *, pending_ops: list[tuple[dict[str, object], str, str | None]] | None = None) -> str:
        node = _unwrap_group(_unwrap_arg(expr))
        ekind = str(node.get("kind", ""))

        if ekind == "nat":
            tref = self._expr_type(node)
            mag = _parse_numeric_magnitude(cast("str", node["value"]))
            return _c_int_literal(tref.canonical, mag)

        if ekind == "bool":
            return "1" if node.get("value") is True else "0"

        if ekind == "character":
            cp = _decode_char_literal(cast("str", node["value"]))
            return f"{cp}U"

        if ekind == "unit":
            return "0"

        if ekind == "name":
            vname = _node_text(node)
            if runtime_site(node) not in self.owner.checked.runtime.local_name_sites:
                if vname in {"Overflow", "ZeroDivisor", "InvalidShift"}:
                    return self._tag_c(_TypeRef("ArithmeticError"), vname)
                if vname == "OutOfRange":
                    return self._tag_c(_TypeRef("ConversionError"), vname)
                if vname in self.owner.union_ctors:
                    _, ctor = self.owner.union_ctors[vname]
                    if ctor.fields:
                        raise self._refuse(f"payload union constructor '{vname}' requires arguments", node)
                    return self._construct_nullary_union(self._expr_type(node), ctor.name, prefix)
                if vname in self.owner.constants:
                    _, c_val = self.owner.constants[vname]
                    return self._lower_expr(c_val, prefix)
            if self._is_pointer_var(vname) and self._lookup_type(vname, node).canonical in {"Span", "Slots"}:
                return self.binding_names[vname]
            return self._lvalue_expr(node)

        if ekind == "unary":
            op = _node_text(node.get("operator"))
            inner = _unwrap_group(_unwrap_arg(node["value"]))
            if op in _PURE_UNARY_MODES:
                return self._lower_expr(inner, prefix, pending_ops=pending_ops)
            if op == "!":
                return f"!({self._lower_expr(inner, prefix, pending_ops=pending_ops)})"
            if op == "-":
                if inner.get("kind") == "nat":
                    tref = self._expr_type(node)
                    mag = _parse_numeric_magnitude(cast("str", inner["value"]))
                    return _c_int_literal(tref.canonical, -mag)
                tref = self._expr_type(node)
                c_ty = self.owner._c_type(tref)
                val_c = self._lower_expr(inner, prefix, pending_ops=pending_ops)
                return f"({c_ty})(-({val_c}))"
            if op == "~":
                _, width = self._check_integer_op(node, "~")
                c_ty = self.owner._c_type(_TypeRef(width))
                spec = runtime_primitives.WIDTH_BY_NAME[width]
                promoted = "unsigned int" if spec.bits < 32 else spec.unsigned_c_type
                val_c = self._lower_expr(inner, prefix, pending_ops=pending_ops)
                return f"({c_ty})(~({promoted})({val_c}))"
            raise self._refuse(f"unsupported unary operator {op!r}", node)

        if ekind == "binary":
            op = _node_text(node.get("operator"))
            if op in {"&&", "||"}:
                left_c = self._lower_expr(node["left"], prefix, pending_ops=pending_ops)
                guarded: list[str] = []
                right_c = self._lower_expr(node["right"], guarded, pending_ops=pending_ops)
                return self._short_circuit(left_c, op, right_c, guarded, prefix)

            left_n = _unwrap_arg(node["left"])
            right_n = _unwrap_arg(node["right"])
            if op in {"+", "-", "*", "/", "%", "&", "|", "^"}:
                checked_op, width = self._check_integer_op(node, op)
                lhs = self._lower_prior_value(left_n, _TypeRef(width), prefix, pending_ops, before_call=_contains_call(right_n))
                rhs = self._lower_expr(right_n, prefix, pending_ops=pending_ops)
                if pending_ops is not None:
                    pending_ops.append((node, f"type:{width}", None))
                return _c_integer_expression(checked_op, width, lhs, rhs)

            if op in {"<", "<=", ">", ">=", "==", "!="} and (self._is_nat_like(left_n) or self._is_nat_like(right_n)):
                lhs = self._lower_nat_expr(left_n, prefix)
                if not _can_defer_value(left_n, before_call=_contains_call(right_n)):
                    lhs = self._hoist_eval(lhs, _TypeRef("usize"), prefix)
                rhs = self._lower_nat_expr(right_n, prefix)
                return f"(({lhs}) {op} ({rhs}))"

            if op in {"<", "<=", ">", ">="}:
                lt = self._expr_type(left_n)
                rt = self._expr_type(right_n)
                if lt.canonical != "char" or rt.canonical != "char":
                    op, width = self._check_integer_op(node, op)
                    lt = _TypeRef(width)
                lhs = self._lower_prior_value(left_n, lt, prefix, pending_ops, before_call=_contains_call(right_n))
                rhs = self._lower_expr(right_n, prefix, pending_ops=pending_ops)
                return f"(({lhs}) {op} ({rhs}))"

            if op in {"==", "!="}:
                lt = self._expr_type(left_n)
                lhs = self._lower_prior_value(left_n, lt, prefix, pending_ops, before_call=_contains_call(right_n))
                rhs = self._lower_expr(right_n, prefix, pending_ops=pending_ops)
                eq = self.owner._eq_expr(lt, lhs, rhs)
                return eq if op == "==" else f"!({eq})"

            raise self._refuse(f"unsupported binary operator {op!r}", node)

        if ekind == "comparison_chain":
            operands = [_unwrap_arg(o) for o in cast("list[object]", node["operands"])]
            op_nodes = cast("list[dict[str, object]]", node["operators"])
            lt = self._expr_type(operands[0])
            lhs = self._lower_prior_value(operands[0], lt, prefix, pending_ops, before_call=_contains_call(operands[1]))
            result = ""
            for idx, op_node in enumerate(op_nodes):
                op = _node_text(op_node)
                if op in {"<", "<=", ">", ">="} and lt.canonical in _INT_WIDTH_NAMES:
                    fact = self.owner.checked.integer_operations.get(cast("list[int]", op_node["span"])[0])
                    if fact is None or fact[0] != op:
                        raise self._refuse(f"missing integer_operations for chained '{op}'", op_node)
                following = idx + 2 < len(operands) and _contains_call(operands[idx + 2])
                operand = operands[idx + 1]
                rt = self._expr_type(operand)
                branch = [] if idx else prefix
                rhs = self._lower_prior_value(operand, rt, branch, pending_ops, before_call=following)
                link = self.owner._eq_expr(lt, lhs, rhs) if op == "==" else f"(({lhs}) {op} ({rhs}))"
                result = self._short_circuit(result, "&&", link, branch, prefix) if idx else link
                lhs, lt = rhs, rt
            return result

        if ekind == "member":
            mname = _node_text(node["name"])
            path = _dotted_path(node)
            if path is not None and path in self.owner.union_ctors:
                _, ctor = self.owner.union_ctors[path]
                return self._construct_nullary_union(self._expr_type(node), ctor.name, prefix)
            recv_n = _unwrap_group(_unwrap_arg(node["value"]))
            if recv_n.get("kind") == "name":
                rtext = _node_text(recv_n)
                rcan = "u8" if rtext == "byte" else rtext
                if rcan in _INT_WIDTH_NAMES:
                    spec = runtime_primitives.WIDTH_BY_NAME[rcan]
                    if mname == "Min":
                        return _c_int_literal(rcan, spec.min_val)
                    if mname == "Max":
                        return _c_int_literal(rcan, spec.max_val)
                    if mname == "Bits":
                        return f"{spec.bits}UL"
            recv_t = self._expr_type(recv_n)
            rc = recv_t.canonical
            if recv_t.distinct_width is not None and mname == "Value":
                return self._lower_expr(recv_n, prefix, pending_ops=pending_ops)
            if rc == "Span":
                s_ptr = self._member_ptr(recv_n)
                if mname == "Length":
                    return f"{s_ptr}->length"
                if mname == "Base":
                    return f"{s_ptr}->base"
                if mname == "Tag":
                    return f"{s_ptr}->tag"
                if mname == "PermRead":
                    return f"{s_ptr}->perm_read"
                if mname == "PermWrite":
                    return f"{s_ptr}->perm_write"
                if mname == "CanRead":
                    return f"({s_ptr}->tag && {s_ptr}->perm_read)"
                if mname == "CanWrite":
                    return f"({s_ptr}->tag && {s_ptr}->perm_write)"
            if rc == "Slots":
                s_ptr = self._member_ptr(recv_n)
                if mname in {"LiveCount", "Length"}:
                    return f"{s_ptr}->live_count"
                if mname == "Capacity":
                    return f"{s_ptr}->capacity"
                if mname == "Base":
                    return f"{s_ptr}->base"
                if mname == "Tag":
                    return f"{s_ptr}->tag"
                if mname == "PermRead":
                    return f"{s_ptr}->perm_read"
                if mname == "PermWrite":
                    return f"{s_ptr}->perm_write"
                if mname == "CanRead":
                    return f"({s_ptr}->tag && {s_ptr}->perm_read)"
                if mname == "CanWrite":
                    return f"({s_ptr}->tag && {s_ptr}->perm_write)"
            if rc == "TextBuilder":
                tb_ptr = self._member_ptr(recv_n)
                if mname == "Fits":
                    return f"{tb_ptr}->fits"
                if mname == "Written":
                    return f"{tb_ptr}->written"
            if rc == "tuple":
                recv_c = self._lower_expr(recv_n, prefix, pending_ops=pending_ops)
                return f"({recv_c}).{mname}"
            if rc in self.owner.records:
                if recv_n.get("kind") == "name":
                    return self._lvalue_expr(node)
                recv_c = self._lower_expr(recv_n, prefix, pending_ops=pending_ops)
                recv_tmp = self._hoist_eval(recv_c, recv_t, prefix)
                return f"{recv_tmp}.{mname}"
            raise self._refuse(f"unsupported member access '.{mname}' on {rc}", node)

        if ekind == "index":
            recv_n = _unwrap_arg(node["value"])
            recv_t = self._expr_type(recv_n)
            idx_c = self._lower_expr(node["index"], prefix, pending_ops=pending_ops)
            if recv_t.canonical == "Span":
                s_ptr = self._ptr_expr(recv_n)
                if pending_ops is not None:
                    pending_ops.append((node, "PacketSpanLayout.represented_backing_byte", "holdfast_span_read"))
                return f"holdfast_span_read({self.backing_name}, {s_ptr}, {idx_c})"
            if recv_t.canonical == "Slots":
                s_ptr = self._ptr_expr(recv_n)
                elem = recv_t.args[0] if recv_t.args else _TypeRef("u32")
                self.owner._c_type(recv_t)
                symbol = self._slot_symbol(node, elem, "Read", pending_ops)
                if elem.is_composite_return(self.owner.unions):
                    tmp = self._new_temp(elem)
                    prefix.append(f"{symbol}({s_ptr}, {idx_c}, &{tmp});")
                    return tmp
                return f"{symbol}({s_ptr}, {idx_c})"
            raise self._refuse(f"unsupported indexing on {recv_t.canonical}", node)

        if ekind == "tuple":
            tref = self._expr_type(node)
            c_ty = self.owner._c_type(tref)
            tmp = self._new_temp(tref)
            for idx, v in enumerate(cast("list[object]", node["values"]), 1):
                vc = self._lower_expr(v, prefix, pending_ops=pending_ops)
                prefix.append(f"{tmp}.Item{idx} = {vc};")
            _ = c_ty
            return tmp

        if ekind == "with_expression":
            base_n = _unwrap_arg(node["value"])
            base_t = self._expr_type(base_n)
            tmp = self._new_temp(base_t)
            base_c = self._lower_expr(base_n, prefix, pending_ops=pending_ops)
            prefix.append(f"{tmp} = {base_c};")
            for upd in cast("list[dict[str, object]]", node["updates"]):
                fn = _node_text(upd["name"])
                vc = self._lower_expr(upd["value"], prefix, pending_ops=pending_ops)
                prefix.append(f"{tmp}.{fn} = {vc};")
            return tmp

        if ekind == "if_expression":
            tref = self._expr_type(node)
            tmp = self._new_temp(tref)
            cond_n = _unwrap_group(cast("dict[str, object]", node["condition"]))
            if cond_n.get("kind") == "is":
                cond_c, pat_binds = self._lower_is_pattern(cond_n, prefix)
            else:
                cond_c = self._lower_expr(cond_n, prefix, pending_ops=pending_ops)
                pat_binds = []
            prefix.append(f"if ({cond_c}) {{")
            prefix.extend(f"    {bline}" for bline in pat_binds)
            then_p: list[str] = []
            then_c = self._lower_expr(node["then"], then_p, pending_ops=pending_ops)
            then_base = len(prefix)
            prefix.extend(f"    {ln}" for ln in then_p)
            self._rebase_two_phase_buf(then_p, prefix, then_base)
            prefix.append(f"    {tmp} = {then_c};")
            prefix.append("} else {")
            else_p: list[str] = []
            else_c = self._lower_expr(node["else"], else_p, pending_ops=pending_ops)
            else_base = len(prefix)
            prefix.extend(f"    {ln}" for ln in else_p)
            self._rebase_two_phase_buf(else_p, prefix, else_base)
            prefix.append(f"    {tmp} = {else_c};")
            prefix.append("}")
            return tmp

        if ekind == "let_expression":
            bnode = cast("dict[str, object]", node["binding"])
            bname = self.binding_names[_node_text(bnode["name"])]
            val_c = self._lower_expr(bnode["value"], prefix, pending_ops=pending_ops)
            prefix.append(f"{bname} = {val_c};")
            return self._lower_expr(node["body"], prefix, pending_ops=pending_ops)

        if ekind == "is":
            cond_c, binds = self._lower_is_pattern(node, prefix)
            if not binds:
                return cond_c
            matched = self._hoist_eval(cond_c, _TypeRef("bool"), prefix)
            prefix.append(f"if ({matched}) {{")
            prefix.extend(f"    {line}" for line in binds)
            prefix.append("}")
            return matched

        if ekind == "match_expression":
            res_t = self._expr_type(node)
            tmp = self._new_temp(res_t)
            self._emit_match(node, prefix, result_target=tmp, expression_arms=True, pending_ops=pending_ops)
            return tmp

        if ekind == "propagate":
            return self._lower_propagate(node, prefix, pending_ops=pending_ops)

        if ekind == "call":
            return self._lower_call_expr(node, prefix, pending_ops=pending_ops)

        raise self._refuse(f"unsupported expression kind {ekind!r}", node)

    def _tag_c(self, union_ref: _TypeRef, ctor_name: str) -> str:
        return self.owner._tag_const(union_ref, ctor_name)

    def _construct_nullary_union(self, union_ref: _TypeRef, ctor_name: str, prefix: list[str]) -> str:
        c = union_ref.canonical
        if c in self.owner.unions and not self.owner.unions[c].has_payload:
            return self._tag_c(union_ref, ctor_name)
        tmp = self._new_temp(union_ref)
        c_ty = self.owner._c_type(union_ref)
        tag = self._tag_c(union_ref, ctor_name)
        prefix.append(f"{{ {c_ty} _hf_u = {{0}}; _hf_u.tag = {tag}; {tmp} = _hf_u; }}")
        return tmp

    def _is_nat_like(self, node: dict[str, object]) -> bool:
        n = _unwrap_group(node)
        if n.get("kind") == "member":
            mname = _node_text(n["name"])
            if mname == "Bits":
                return True
            recv = _unwrap_group(_unwrap_arg(n["value"]))
            try:
                rt = self._expr_type(recv)
                if rt.canonical == "TextBuilder" and mname == "Written":
                    return True
            except ValueError:
                pass
        return False

    def _lower_nat_expr(self, node: dict[str, object], prefix: list[str]) -> str:
        n = _unwrap_group(node)
        if n.get("kind") == "nat":
            return f"{_parse_numeric_magnitude(cast('str', n['value']))}UL"
        if n.get("kind") == "member":
            mname = _node_text(n["name"])
            recv = _unwrap_group(_unwrap_arg(n["value"]))
            if mname == "Bits" and recv.get("kind") == "name":
                rtext = "u8" if _node_text(recv) == "byte" else _node_text(recv)
                if rtext in _INT_WIDTH_NAMES:
                    return f"{runtime_primitives.WIDTH_BY_NAME[rtext].bits}UL"
            if mname == "Written":
                tb_ptr = self._member_ptr(recv)
                return f"{tb_ptr}->written"
        return self._lower_expr(n, prefix)

    def _lower_propagate(
        self,
        node: dict[str, object],
        prefix: list[str],
        *,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None = None,
    ) -> str:
        inner = _unwrap_arg(node["value"])
        scrut_t = self._expr_type(inner)
        scrut_c = self._lower_expr(inner, prefix, pending_ops=pending_ops)
        scrut_tmp = self._hoist_eval(scrut_c, scrut_t, prefix)
        if scrut_t.canonical == "Result":
            prefix.append(f"if (!{scrut_tmp}.is_ok) {{")
            self._emit_all_using_cleanups(prefix, indent="    ", node=node)
            if self.result_type.is_composite_return(self.owner.unions):
                c_ok = self.owner._c_field_type(self.result_type.args[0])
                prefix.append("    out->is_ok = 0;")
                prefix.append(f"    out->err = {scrut_tmp}.err;")
                prefix.append(f"    {{ {c_ok} _hf_zero = {{0}}; out->ok = _hf_zero; }}")
                prefix.append("    return;")
            else:
                raise self._refuse("'?' propagation requires Result or Option return type", node)
            prefix.append("}")
            return f"{scrut_tmp}.ok"
        if scrut_t.canonical in self.owner.unions:
            un = self.owner.unions[scrut_t.canonical]
            ctors = self.owner._union_ctors(scrut_t)
            # Identify nullary vs payload ctor (Option: None / Some)
            none_ctor = next((c for c in ctors if not c.fields), None)
            some_ctor = next((c for c in ctors if len(c.fields) == 1), None)
            if none_ctor is None or some_ctor is None or not un.has_payload:
                raise self._refuse("'?' requires Option or Result union", node)
            some_tag = self._tag_c(scrut_t, some_ctor.name)
            none_tag = self._tag_c(self.result_type, none_ctor.name)
            c_ret_ty = self.owner._c_type(self.result_type)
            prefix.append(f"if ({scrut_tmp}.tag != {some_tag}) {{")
            self._emit_all_using_cleanups(prefix, indent="    ", node=node)
            prefix.append(f"    {{ {c_ret_ty} _hf_none = {{0}}; _hf_none.tag = {none_tag}; *out = _hf_none; }}")
            prefix.append("    return;")
            prefix.append("}")
            return f"{scrut_tmp}.data.{some_ctor.name}.{some_ctor.fields[0][0]}"
        raise self._refuse(f"cannot propagate '?' on type {scrut_t.canonical}", node)

    def _lower_call_expr(
        self,
        node: dict[str, object],
        prefix: list[str],
        *,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None = None,
    ) -> str:
        if runtime_site(node) in self.owner.checked.runtime.text_builder_capacities:
            tmp = self._new_temp(_TypeRef("TextBuilder"))
            prefix.append(self._text_builder_init(f"&{tmp}", node, pending_ops))
            return tmp
        callee = _unwrap_group(cast("dict[str, object]", node["callee"]))
        gen_args: list[dict[str, object]] = []
        if callee.get("kind") == "generic_application":
            gen_args = cast("list[dict[str, object]]", callee.get("arguments", []))
            callee = _unwrap_group(cast("dict[str, object]", callee["value"]))
        raw_args = cast("list[dict[str, object]]", node.get("arguments", []))
        args = [_unwrap_arg(a) for a in raw_args]

        if mapping := self.owner.checked.runtime.error_maps.get(runtime_site(node)):
            union, case = mapping
            pair = self.owner.union_ctors.get(case)
            if pair is None or pair[0] != union or len(pair[1].fields) != 1:
                raise self._refuse("error mapping requires a local unary case", node)
            field, payload = pair[1].fields[0]
            source = self._expr_type(args[0])
            target = self._call_result_type(node)
            if payload != source.args[1]:
                raise self._refuse("error case and incoming failure representations differ", node)
            value = self._lower_expr(args[0], prefix, pending_ops=pending_ops)
            item = self._hoist_eval(value, source, prefix)
            result = self._new_temp(target)
            tag = self._tag_c(target.args[1], case)
            prefix.extend((
                f"{{ {self.owner._c_type(target)} _hf_map = {{0}};",
                f"    if ({item}.is_ok) {{",
                "        _hf_map.is_ok = 1;",
                f"        _hf_map.ok = {item}.ok;",
                "    } else {",
                f"        _hf_map.err.tag = {tag};",
                f"        _hf_map.err.data.{case}.{field} = {item}.err;",
                "    }",
                f"    {result} = _hf_map; }}",
            ))
            return result

        if imported := self.owner.span_imports.get(runtime_site(node)):
            if not self.needs_backing:
                raise self._refuse("span import requires caller backing", node)
            return self._direct_call(*imported, raw_args, prefix, pending_ops)

        if callee.get("kind") == "member":
            mname = _node_text(callee["name"])
            recv = _unwrap_group(cast("dict[str, object]", callee["value"]))
            rpath = _dotted_path(recv)

            # Slots.AllocVacant<T, cap>([base])
            if rpath == "Slots" and mname == "AllocVacant":
                elem = self.owner._parse_type_node(gen_args[0]) if gen_args else _TypeRef("u32")
                cap = self.owner._extract_capacity_arg(gen_args[1]) if len(gen_args) >= 2 else None
                if cap is None:
                    raise self._refuse("Slots.AllocVacant requires constant capacity", node)
                base_c = self._lower_expr(args[0], prefix) if args else "0UL"
                tref = _TypeRef("Slots", (elem,), capacity=cap)
                self.owner._c_type(tref)
                tmp = self._new_temp(tref)
                c_elem = self.owner._c_field_type(elem)
                self.slots_buffers.append((c_elem, tmp, max(cap, 1)))
                symbol = self._slot_symbol(node, elem, "AllocVacant", pending_ops)
                prefix.append(f"{symbol}(&{tmp}, {base_c}, {cap}UL, {tmp}_data, {tmp}_rep);")
                return tmp

            if rpath == "Slots" and mname == "Disjoint":
                s0 = self._ptr_expr(args[0])
                s1 = self._ptr_expr(args[1])
                st = self._expr_type(args[0])
                elem = st.args[0] if st.args else _TypeRef("u32")
                self.owner._c_type(st)
                symbol = self._slot_symbol(node, elem, "Disjoint", pending_ops)
                return f"{symbol}({s0}, {s1})"

            if rpath == "Slots" and mname == "Read":
                s_ptr = self._ptr_expr(args[0])
                idx_c = self._lower_expr(args[1], prefix)
                st = self._expr_type(args[0])
                elem = st.args[0] if st.args else _TypeRef("u32")
                self.owner._c_type(st)
                symbol = self._slot_symbol(node, elem, "Read", pending_ops)
                if elem.is_composite_return(self.owner.unions):
                    tmp = self._new_temp(elem)
                    prefix.append(f"{symbol}({s_ptr}, {idx_c}, &{tmp});")
                    return tmp
                return f"{symbol}({s_ptr}, {idx_c})"

            # char.From / char.TryFrom
            if rpath == "char":
                src_c = self._lower_expr(args[0], prefix)
                if mname == "From":
                    return f"(unsigned int)({src_c})"
                if mname == "TryFrom":
                    if pending_ops is not None:
                        pending_ops.append((node, "char.TryFrom(u32)", "holdfast_sync_char_try_from_u32"))
                    tmp = self._new_temp(_TypeRef("Result", (_TypeRef("char"), _TypeRef("ConversionError"))))
                    prefix.append(f"holdfast_sync_char_try_from_u32(&{tmp}, {src_c});")
                    return tmp

            # <width>.From / <width>.TryFrom / <width>.<Intrinsic>
            if rpath is not None:
                rcan = "u8" if rpath == "byte" else rpath
                if rcan in _INT_WIDTH_NAMES:
                    return self._lower_width_intrinsic(node, rcan, mname, args, prefix, pending_ops=pending_ops)

            if rpath == "HoldFast.Numerics" and mname in _NUMERIC_INTRINSICS:
                w = self._expr_type(args[0]).canonical
                return self._lower_width_intrinsic(node, w, mname, args, prefix, pending_ops=pending_ops)

            # Record constructor via qualified name
            if rpath in self.owner.records:
                rec_t = _TypeRef(rpath, tuple(self.owner._parse_type_node(g) for g in gen_args))
                return self._lower_record_ctor(rec_t, raw_args, prefix, pending_ops=pending_ops)

            # Instance methods on int / TextBuilder / Span / Slots
            recv_t = self._expr_type(recv)
            rc = recv_t.canonical
            if rc in _INT_WIDTH_NAMES and mname in _NUMERIC_INTRINSICS:
                return self._lower_width_intrinsic(node, rc, mname, [recv, *args], prefix, pending_ops=pending_ops)

            if rc == "TextBuilder" and mname == "Write":
                # Only compiler-owned results are private. Snapshot a named receiver
                # before any hole can change it, including through another argument.
                tb_tmp = self._lower_expr(recv, prefix, pending_ops=pending_ops)
                if tb_tmp not in self.builder_temporaries:
                    tb_tmp = self._hoist_eval(tb_tmp, recv_t, prefix)
                self._emit_tb_write(f"&{tb_tmp}", args[0], prefix, node, pending_ops=pending_ops)
                return tb_tmp

            if rc == "Span":
                if mname == "Disjoint":
                    if pending_ops is not None:
                        pending_ops.append((node, "PacketSpanLayout.logical_disjoint_matches_backing", "holdfast_span_disjoint"))
                    return f"holdfast_span_disjoint({self._ptr_expr(recv)}, {self._ptr_expr(args[0])})"
                if mname in {"ReadOnly", "Invalidate", "Slice", "AllocZeroed"}:
                    tmp = self._new_temp(recv_t)
                    self._emit_span_init(f"&{tmp}", node, prefix, pending_ops=pending_ops)
                    return tmp

            if rc == "Slots":
                s_ptr = self._ptr_expr(recv)
                elem = recv_t.args[0] if recv_t.args else _TypeRef("u32")
                self.owner._c_type(recv_t)
                if mname == "Read":
                    idx_c = self._lower_expr(args[0], prefix)
                    symbol = self._slot_symbol(node, elem, "Read", pending_ops)
                    if elem.is_composite_return(self.owner.unions):
                        tmp = self._new_temp(elem)
                        prefix.append(f"{symbol}({s_ptr}, {idx_c}, &{tmp});")
                        return tmp
                    return f"{symbol}({s_ptr}, {idx_c})"
                if mname == "Disjoint":
                    symbol = self._slot_symbol(node, elem, "Disjoint", pending_ops)
                    return f"{symbol}({s_ptr}, {self._ptr_expr(args[0])})"
            im = self._resolve_impl_method_for_call(recv_t, mname, len(args))
            if im is not None:
                return self._lower_two_phase_receiver_call(
                    node, im, recv, raw_args, prefix, pending_ops, discard_result=False,
                )

        if callee.get("kind") == "name":
            cname = _node_text(callee)
            if cname in self.type_subst:
                cname = self.type_subst[cname].canonical
            if cname in self.owner.distinct:
                self.owner._distinct_scalar(cname)
                return self._lower_expr(args[0], prefix, pending_ops=pending_ops)
            if cname in self.owner.records:
                rec_t = self._expr_type(node)
                return self._lower_record_ctor(rec_t, raw_args, prefix, pending_ops=pending_ops)
            if cname == "Ok":
                res_t = self._expr_type(node)
                tmp = self._new_temp(res_t)
                c_ty = self.owner._c_type(res_t)
                ok_val = self._lower_expr(args[0], prefix, pending_ops=pending_ops)
                prefix.append(f"{{ {c_ty} _hf_ok = {{0}}; _hf_ok.is_ok = 1; _hf_ok.ok = {ok_val}; {tmp} = _hf_ok; }}")
                return tmp
            if cname == "Err":
                res_t = self._expr_type(node)
                tmp = self._new_temp(res_t)
                c_ty = self.owner._c_type(res_t)
                err_val = self._lower_expr(args[0], prefix, pending_ops=pending_ops)
                prefix.append(f"{{ {c_ty} _hf_err = {{0}}; _hf_err.is_ok = 0; _hf_err.err = {err_val}; {tmp} = _hf_err; }}")
                return tmp
            if cname in self.owner.union_ctors:
                union_t = self._expr_type(node)
                _, ctor = self.owner.union_ctors[cname]
                return self._lower_union_ctor(union_t, ctor, raw_args, prefix, pending_ops=pending_ops)
            if cname in _NUMERIC_INTRINSICS and args:
                w = self._expr_type(args[0]).canonical
                return self._lower_width_intrinsic(node, w, cname, args, prefix, pending_ops=pending_ops)

        # Direct resolved function call
        site = cast("list[int]", node["span"])[0]
        target_site = self.owner.checked.call_declarations.get(site)
        if target_site is None or target_site not in self.owner.functions_by_site:
            raise self._refuse(f"unresolved function call at byte {site}", node)
        return self._direct_call(*self.owner.functions_by_site[target_site], raw_args, prefix, pending_ops)

    def _direct_call(
        self,
        target_decl: dict[str, object],
        target_sig: RuntimeSignature,
        raw_args: list[dict[str, object]],
        prefix: list[str],
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None,
    ) -> str:
        callee_fl = _FunctionLowerer(self.owner, target_decl, target_sig)
        ordered = self._ordered_call_args(raw_args, [p[0] for p in callee_fl.param_order])
        c_args: list[str] = []
        if callee_fl.needs_backing:
            c_args.append(self.backing_name)
        ret_t = callee_fl.result_type
        ret_tmp: str | None = None
        if ret_t.is_composite_return(self.owner.unions):
            ret_tmp = self._new_temp(ret_t)
            c_args.append(f"&{ret_tmp}")

        last_call = next((i for i in reversed(range(len(ordered))) if _contains_call(ordered[i])), -1)
        writes = any(mode in {"ref", "out"} for _, _, mode in callee_fl.param_order)
        for idx, (arg_node, (pname, pt, pmod)) in enumerate(zip(ordered, callee_fl.param_order, strict=True)):
            if arg_node.get("kind") == "out_variable":
                c_args.append(f"&{self.binding_names[_node_text(arg_node['name'])]}")
            elif pname in callee_fl.ptr_params:
                if self._is_addressable_place(arg_node):
                    ptr = self._ptr_expr(arg_node)
                    # Composite values use a pointer ABI. Preserve the value even if the
                    # callee itself writes the source through a different parameter.
                    # Immutable input parameters are already stable across callee writes.
                    if pmod not in {"in", "ref", "out"} and (idx < last_call or (writes and ptr not in self.const_ptr_params)):
                        tmp = self._hoist_eval(f"*({ptr})", pt, prefix)
                        ptr = f"&{tmp}"
                    c_args.append(ptr)
                else:
                    val_c = self._lower_expr(arg_node, prefix, pending_ops=pending_ops)
                    tmp = self._hoist_eval(val_c, pt, prefix)
                    c_args.append(f"&{tmp}")
            elif len(ordered) > 1:
                c_args.append(self._lower_prior_value(arg_node, pt, prefix, pending_ops, before_call=idx < last_call))
            else:
                c_args.append(self._lower_expr(arg_node, prefix, pending_ops=pending_ops))

        call_str = f"{target_sig.name}({', '.join(c_args)})"
        if ret_tmp is not None:
            prefix.append(f"{call_str};")
            return ret_tmp
        if ret_t.canonical == "Unit":
            prefix.append(f"{call_str};")
            return "0"
        return call_str

    def _lower_two_phase_receiver_call(
        self,
        node: dict[str, object],
        im: _ImplMethod,
        recv_node: dict[str, object],
        raw_args: list[dict[str, object]],
        prefix: list[str],
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None,
        *,
        discard_result: bool,
    ) -> str:
        """Lower a receiver call using exact two-phase reservation -> arg eval -> activation."""
        start_idx = len(prefix)

        # Step A (Reserve): compute and bind receiver pointer once before evaluating arguments.
        recv_c_ty = self.owner._c_type(im.target_type)
        ptr_c_ty = f"const {recv_c_ty} *" if im.self_mode == "in" else f"{recv_c_ty} *"
        recv_ptr = self._new_recv_temp(ptr_c_ty)
        if self._is_addressable_place(recv_node):
            addr_c = self._ptr_expr(recv_node)
            if im.self_mode not in {"in", "ref", "out"}:
                recv_tmp = self._hoist_eval(f"*({addr_c})", im.target_type, prefix)
                addr_c = f"&{recv_tmp}"
            prefix.append(f"{recv_ptr} = {addr_c};")
        else:
            recv_val_c = self._lower_expr(recv_node, prefix, pending_ops=pending_ops)
            recv_tmp = self._hoist_eval(recv_val_c, im.target_type, prefix)
            prefix.append(f"{recv_ptr} = &{recv_tmp};")

        # Step B (Arguments): evaluate arguments left-to-right into hoisted temporaries.
        rem_params = im.param_order[1:]
        ordered = self._ordered_call_args(raw_args, [p[0] for p in rem_params])
        c_args: list[str] = []
        if self.owner.fn_needs_backing.get(im.fn_name, False):
            c_args.append(self.backing_name)
        ret_t = im.result_type
        ret_tmp: str | None = None
        if ret_t.is_composite_return(self.owner.unions):
            ret_tmp = self._new_temp(ret_t)
            c_args.append(f"&{ret_tmp}")
        c_args.append(
            recv_ptr
            if im.self_mode in {"in", "ref", "out"} or im.target_type.is_composite_return(self.owner.unions)
            else f"(*{recv_ptr})"
        )

        for arg_node, (_pname, pt, pmod) in zip(ordered, rem_params, strict=True):
            if arg_node.get("kind") == "out_variable":
                c_args.append(f"&{self.binding_names[_node_text(arg_node['name'])]}")
            elif pmod in {"ref", "out"} or pt.canonical in {"Span", "Slots", "TextBuilder"}:
                arg_c_ty = self.owner._c_type(pt)
                arg_ptr = self._new_raw_temp(f"{arg_c_ty} *")
                if self._is_addressable_place(arg_node):
                    prefix.append(f"{arg_ptr} = {self._ptr_expr(arg_node)};")
                else:
                    val_c = self._lower_expr(arg_node, prefix, pending_ops=pending_ops)
                    arg_tmp = self._hoist_eval(val_c, pt, prefix)
                    prefix.append(f"{arg_ptr} = &{arg_tmp};")
                c_args.append(arg_ptr)
            elif pt.is_composite_return(self.owner.unions):
                val_c = self._lower_expr(arg_node, prefix, pending_ops=pending_ops)
                arg_tmp = self._hoist_eval(val_c, pt, prefix)
                c_args.append(f"&{arg_tmp}")
            else:
                val_c = self._lower_expr(arg_node, prefix, pending_ops=pending_ops)
                arg_tmp = self._hoist_eval(val_c, pt, prefix)
                c_args.append(arg_tmp)

        # Step C (Activate): invoke the resolved impl method with the reserved receiver pointer.
        call_str = f"{im.fn_name}({', '.join(c_args)})"
        if ret_tmp is not None:
            prefix.append(f"{call_str};")
            if discard_result:
                prefix.append(f"(void){ret_tmp};")
            res_expr = ret_tmp
        elif ret_t.canonical == "Unit":
            prefix.append(f"{call_str};")
            res_expr = "0"
        elif discard_result:
            prefix.append(f"(void){call_str};")
            res_expr = "0"
        else:
            res_tmp = self._new_temp(ret_t)
            prefix.append(f"{res_tmp} = {call_str};")
            res_expr = res_tmp

        end_idx = len(prefix) - 1
        span = cast("list[int]", node["span"])
        line, col = self.owner.locator.line_col(span[0])
        rspan = cast("list[int]", recv_node.get("span", span))
        recv_expr_text = self.owner.source[rspan[0]:rspan[1]].decode("utf-8", errors="replace").strip()
        self.pending_two_phase.append(
            _PendingTwoPhase(
                buf_id=id(prefix),
                start_idx=start_idx,
                end_idx=end_idx,
                caller=self.fn_name,
                span=span,
                line=line,
                column=col,
                receiver_expr=recv_expr_text,
                callee=im.fn_name,
                method=im.method_name,
                mode=im.self_mode or "value",
                field_path=self._receiver_field_path(recv_node, im),
            )
        )
        return res_expr

    def _lower_width_intrinsic(
        self,
        node: dict[str, object],
        width: str,
        method: str,
        args: list[dict[str, object]],
        prefix: list[str],
        *,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None = None,
    ) -> str:
        if method == "From":
            src_c = self._lower_expr(args[0], prefix, pending_ops=pending_ops)
            c_ty = runtime_primitives.WIDTH_BY_NAME[width].c_type
            return f"({c_ty})({src_c})"
        if method == "TryFrom":
            arg0 = args[0]
            if self._is_nat_like(arg0) or arg0.get("kind") == "nat":
                src_w = "usize"
                src_c = self._lower_nat_expr(arg0, prefix)
            else:
                src_w = self._expr_type(arg0).canonical
                src_c = self._lower_expr(arg0, prefix, pending_ops=pending_ops)
            symbol = f"holdfast_sync_try_from_{src_w}_to_{width}"
            if pending_ops is not None:
                pending_ops.append((node, f"{width}.TryFrom({src_w})", symbol))
            tmp = self._new_temp(_TypeRef("Result", (_TypeRef(width), _TypeRef("ConversionError"))))
            prefix.append(f"{symbol}(&{tmp}, {src_c});")
            return tmp
        family = "holdfast" if method.startswith("Wrapping") else "holdfast_sync"
        symbol = f"{family}_{method.lower()}_{width}"
        if method in {"WrappingNeg", "SaturatingNeg", "CheckedNeg"}:
            val = self._lower_expr(args[0], prefix, pending_ops=pending_ops)
            if pending_ops is not None:
                pending_ops.append((node, f"{width}.{method}", symbol))
            if method == "CheckedNeg":
                tmp = self._new_temp(_TypeRef("Result", (_TypeRef(width), _TypeRef("ArithmeticError"))))
                prefix.append(f"{symbol}(&{tmp}, {val});")
                return tmp
            return f"{symbol}({val})"
        # Binary Checked*/Wrapping*/Saturating*
        lhs = self._lower_prior_value(args[0], _TypeRef(width), prefix, pending_ops, before_call=_contains_call(args[1]))
        rhs = self._lower_expr(args[1], prefix, pending_ops=pending_ops)
        law_method = method
        if method == "ShiftLeft":
            symbol = f"holdfast_wrappingshiftleft_{width}"
            law_method = "WrappingShiftLeft"
        elif method == "ShiftRight":
            law_method = "CheckedShiftRight"
        if pending_ops is not None:
            pending_ops.append((node, f"{width}.{law_method}", symbol))
        if method.startswith("Checked"):
            tmp = self._new_temp(_TypeRef("Result", (_TypeRef(width), _TypeRef("ArithmeticError"))))
            prefix.append(f"{symbol}(&{tmp}, {lhs}, {rhs});")
            return tmp
        return f"{symbol}({lhs}, {rhs})"

    def _lower_record_ctor(
        self,
        rec_t: _TypeRef,
        raw_args: list[dict[str, object]],
        prefix: list[str],
        *,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None = None,
    ) -> str:
        fields = self.owner._record_fields(rec_t)
        ordered = self._ordered_call_args(raw_args, [fn for fn, _ in fields])
        tmp = self._new_temp(rec_t)
        for (fn, ft), arg_n in zip(fields, ordered, strict=True):
            if ft.canonical == "Span" and self._is_span_ctor_expr(arg_n):
                self._emit_span_init(f"&{tmp}.{fn}", arg_n, prefix, pending_ops=pending_ops)
            else:
                vc = self._lower_expr(arg_n, prefix, pending_ops=pending_ops)
                if ft.canonical == "Span" and vc.endswith("*"):
                    prefix.append(f"{tmp}.{fn} = *({vc});")
                elif ft.canonical == "Span" and (arg_n.get("kind") == "name" or (arg_n.get("kind") == "unary" and _node_text(arg_n["operator"]) in _PURE_UNARY_MODES)):
                    prefix.append(f"holdfast_span_copy_meta(&{tmp}.{fn}, {self._ptr_expr(arg_n)});")
                else:
                    prefix.append(f"{tmp}.{fn} = {vc};")
        return tmp

    def _lower_union_ctor(
        self,
        union_t: _TypeRef,
        ctor: _UnionCtorDecl,
        raw_args: list[dict[str, object]],
        prefix: list[str],
        *,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None = None,
    ) -> str:
        ctors = self.owner._union_ctors(union_t)
        actual_ctor = next(c for c in ctors if c.name == ctor.name)
        ordered = self._ordered_call_args(raw_args, [fn for fn, _ in actual_ctor.fields])
        c_ty = self.owner._c_type(union_t)
        tmp = self._new_temp(union_t)
        tag = self._tag_c(union_t, ctor.name)
        prefix.append(f"{{ {c_ty} _hf_u = {{0}}; _hf_u.tag = {tag};")
        for (fn, _ft), arg_n in zip(actual_ctor.fields, ordered, strict=True):
            vc = self._lower_expr(arg_n, prefix, pending_ops=pending_ops)
            prefix.append(f"    _hf_u.data.{ctor.name}.{fn} = {vc};")
        prefix.append(f"    {tmp} = _hf_u; }}")
        return tmp

    def _is_span_ctor_expr(self, node: dict[str, object]) -> bool:
        n = _unwrap_group(_unwrap_arg(node))
        if n.get("kind") == "unary" and _node_text(n["operator"]) in _PURE_UNARY_MODES:
            n = _unwrap_group(_unwrap_arg(n["value"]))
        if n.get("kind") != "call":
            return False
        callee = cast("dict[str, object]", n.get("callee", {}))
        if callee.get("kind") != "member":
            return False
        mname = _node_text(callee["name"])
        recv = _unwrap_group(cast("dict[str, object]", callee["value"]))
        if recv.get("kind") == "name" and _node_text(recv) == "Span":
            return mname == "AllocZeroed"
        return mname in {"Slice", "ReadOnly", "Invalidate"}

    def _emit_span_init(
        self,
        dst_ptr: str,
        expr: dict[str, object],
        prefix: list[str],
        *,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None = None,
    ) -> None:
        n = _unwrap_group(_unwrap_arg(expr))
        if n.get("kind") == "unary" and _node_text(n["operator"]) in _PURE_UNARY_MODES:
            n = _unwrap_group(_unwrap_arg(n["value"]))
        if not self._is_span_ctor_expr(n):
            prefix.append(f"holdfast_span_copy_meta({dst_ptr}, {self._ptr_expr(n)});")
            return
        callee = cast("dict[str, object]", n["callee"])
        mname = _node_text(callee["name"])
        recv = _unwrap_group(cast("dict[str, object]", callee["value"]))
        args = [_unwrap_arg(a) for a in cast("list[object]", n.get("arguments", []))]
        if mname in {"AllocZeroed", "Slice"}:
            c0 = self._lower_prior_value(args[0], _TypeRef("usize"), prefix, pending_ops, before_call=_contains_call(args[1]))
            c1 = self._lower_expr(args[1], prefix, pending_ops=pending_ops)
            if mname == "AllocZeroed":
                prefix.append(f"holdfast_span_alloc_zeroed({self.backing_name}, {dst_ptr}, {c0}, {c1});")
                return
            src_ptr = self._ptr_expr(recv)
            if pending_ops is not None:
                pending_ops.append((n, "PacketSpanLayout.represented_slice", "holdfast_span_slice"))
            prefix.append(f"holdfast_span_slice({dst_ptr}, {src_ptr}, {c0}, {c1});")
            return
        if mname in {"ReadOnly", "Invalidate"}:
            fn = "holdfast_span_invalidate" if mname == "Invalidate" else "holdfast_span_readonly"
            if self._is_span_ctor_expr(recv):
                self._emit_span_init(dst_ptr, recv, prefix, pending_ops=pending_ops)
                src_ptr = dst_ptr
            else:
                src_ptr = self._ptr_expr(recv)
            if pending_ops is not None:
                pending_ops.append((n, "PacketSpanLayout.restricted_metadata_authority", fn))
            prefix.append(f"{fn}({dst_ptr}, {src_ptr});")

    def _text_builder_init(
        self, destination: str, node: dict[str, object],
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None,
    ) -> str:
        capacity = self.owner.checked.runtime.text_builder_capacities[runtime_site(node)]
        if capacity is None:
            raise self._refuse("C11 TextBuilder construction requires a fixed capacity", node)
        if capacity > runtime_primitives.TEXT_BUILDER_INLINE_MAX:
            raise self._refuse(f"C11 TextBuilder capacity {capacity} exceeds {runtime_primitives.TEXT_BUILDER_INLINE_MAX} bytes", node)
        if pending_ops is not None:
            pending_ops.append((node, "TextBuilder.Empty", "holdfast_sync_tb_init"))
        return f"holdfast_sync_tb_init({destination}, {capacity}UL);"

    def _emit_tb_write(
        self,
        tb_ptr: str,
        template_arg: dict[str, object],
        prefix: list[str],
        call_node: dict[str, object],
        *,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None = None,
    ) -> None:
        t_node = _unwrap_group(template_arg)
        if t_node.get("kind") != "interpolated_string":
            raise self._refuse('TextBuilder.Write requires an interpolated $"..." template', template_arg)
        if pending_ops is not None:
            pending_ops.append((call_node, "TextBuilder.Write", "holdfast_sync_tb_begin"))
        spelling = cast("str", t_node["value"])
        holes = iter(cast("list[dict[str, object]]", t_node.get("holes", [])))
        body = spelling[2:-1]
        body_start_byte = cast("list[int]", t_node["span"])[0] + 2
        target = f"({tb_ptr})"
        cursor = self._new_raw_temp("struct holdfast_sync_tb_cursor")
        fit_flag = self._new_raw_temp("int")
        formatting: list[_TextChunk] = []

        def emit_bytes_chunk(data: bytes) -> None:
            if not data:
                return
            hex_list = ", ".join(f"0x{b:02x}U" for b in data)
            formatting.append(_TextChunk(
                f"if ({fit_flag}) {{ const unsigned char _hf_lit[{len(data)}] = {{{hex_list}}}; "
                f"{fit_flag} = holdfast_sync_tb_write_bytes(&{cursor}, _hf_lit, {len(data)}UL); }}", len(data),
            ))

        lit_chars: list[str] = []
        index = 0
        while index < len(body):
            ch = body[index]
            if ch == "\\":
                escape_end = body.find("}", index + 3) + 1 if body.startswith("\\u{", index) else index + 2
                lit_chars.append(body[index:escape_end])
                index = escape_end
                continue
            if ch == "{":
                if index + 1 < len(body) and body[index + 1] == "{":
                    lit_chars.append("{")
                    index += 2
                    continue
                if lit_chars:
                    emit_bytes_chunk(_decode_escaped_segment("".join(lit_chars)))
                    lit_chars.clear()
                hole_ast = next(holes)
                expr_end = cast("list[int]", hole_ast["span"])[1]
                delim = trivia_end(self.owner.source, expr_end, block_comments=True)
                if self.owner.source[delim:delim + 1] == b":":
                    closing = self.owner.source.find(b"}", delim + 1, cast("list[int]", t_node["span"])[1])
                    spec = self.owner.source[delim + 1:closing].decode("utf-8")
                else:
                    closing = delim
                    spec = ""
                end = len(self.owner.source[body_start_byte:closing].decode("utf-8"))
                chunk = self._tb_hole(f"&{cursor}", fit_flag, hole_ast, spec, prefix, pending_ops)
                if isinstance(chunk, bytes):
                    emit_bytes_chunk(chunk)
                else:
                    formatting.append(chunk)
                index = end + 1
                continue
            if ch == "}" and index + 1 < len(body) and body[index + 1] == "}":
                lit_chars.append("}")
                index += 2
                continue
            lit_chars.append(ch)
            index += 1
        if lit_chars:
            emit_bytes_chunk(_decode_escaped_segment("".join(lit_chars)))
        # One chunk is already atomic. Unless a proved bound fits, run the same
        # encoders over frozen inputs first without a destination, then with it.
        # [Equivalence and successful replay](../rocq/runtime_primitives.v#tb_write_preflight_equivalent)
        if len(formatting) > 1:
            start_writing = "0"
            bounds = [chunk.bound for chunk in formatting if chunk.bound is not None]
            bound = sum(bounds)
            if len(bounds) == len(formatting) and bound <= runtime_primitives.TEXT_BUILDER_INLINE_MAX:
                start_writing = f"holdfast_tb_has_room({target}, {bound}UL)"
                if pending_ops is not None:
                    pending_ops.append((call_node, "TextBuilder.WriteBound", None))
            writing = self._new_raw_temp("int")
            prefix.append(f"for ({writing} = {start_writing}; {writing} <= 1; ++{writing}) {{")
            prefix.append(f"    {fit_flag} = holdfast_sync_tb_begin(&{cursor}, {target}, {writing});")
            prefix.extend(f"    {chunk.statement}" for chunk in formatting)
            prefix.append(f"    if (!{fit_flag}) break;")
            prefix.append("}")
        else:
            prefix.append(f"{fit_flag} = holdfast_sync_tb_begin(&{cursor}, {target}, 1);")
            prefix.extend(chunk.statement for chunk in formatting)
        prefix.append(f"if ({fit_flag}) {{ {target}->written = {target}->capacity - {cursor}.remaining; }}")
        prefix.append(f"{target}->fits = {fit_flag};")

    def _tb_hole(
        self,
        tb_ptr: str,
        fit_flag: str,
        hole: dict[str, object],
        spec: str,
        evaluation: list[str],
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None,
    ) -> _TextChunk | bytes:
        h = _unwrap_group(hole)
        if h.get("kind") == "string":
            return _decode_string_literal(cast("str", h["value"]))
        if (h.get("kind") == "name" and runtime_site(h) in self.owner.checked.runtime.text_constant_sites
                and _node_text(h) in self.owner.string_constants):
            return self.owner.string_constants[_node_text(h)]
        if self._is_nat_like(h):
            val_c = self._lower_nat_expr(h, evaluation)
            ht = _TypeRef("usize")
        else:
            ht = self._expr_type(h)
            val_c = self._lower_expr(h, evaluation, pending_ops=pending_ops)
        hc = ht.canonical
        val_c = self._hoist_eval(val_c, ht, evaluation)

        def encode(kind: str, args: str, bound: int | None = None) -> _TextChunk:
            symbol = f"holdfast_sync_tb_write_{kind}"
            if pending_ops is not None and kind == hc and hc in {"bool", "u8", "i32", "usize"}:
                pending_ops.append((hole, f"IFormat<{hc}>", symbol))
            return _TextChunk(f"if ({fit_flag}) {{ {fit_flag} = {symbol}({tb_ptr}, {args}); }}", bound)

        if hc == "bool":
            return encode("bool", val_c, 5)
        if hc == "char":
            return encode("char", val_c)
        if hc not in _INT_WIDTH_NAMES:
            raise self._refuse(f"unsupported TextBuilder interpolation hole type {hc}", hole)
        unsigned = f"(unsigned long)({val_c})"
        if spec.lower() in {"x", "x2", "x4", "x8"}:
            min_w = int(spec[1:] or "1")
            upper = 1 if spec.startswith("X") else 0
            return encode("hex", f"{unsigned}, {min_w}UL, {upper}")
        if spec == "b":
            return encode("bin", unsigned)
        if hc == "u8":
            return encode("u8", val_c, 3)
        if hc in {"i32", "usize"}:
            return encode(hc, val_c)
        if runtime_primitives.WIDTH_BY_NAME[hc].signed:
            return encode("i64", f"(long)({val_c})")
        return encode("usize", unsigned)

    def _lower_is_pattern(self, is_node: dict[str, object], prefix: list[str]) -> tuple[str, list[str]]:
        scrut_n = _unwrap_arg(is_node["value"])
        scrut_t = self._expr_type(scrut_n)
        scrut_c = self._lower_expr(scrut_n, prefix)
        if scrut_n.get("kind") != "name":
            scrut_c = self._hoist_eval(scrut_c, scrut_t, prefix)
        conds: list[str] = []
        binds: list[str] = []
        self._compile_pattern(cast("dict[str, object]", is_node["pattern"]), scrut_c, scrut_t, conds, binds)
        return ("(" + " && ".join(conds) + ")" if conds else "1"), binds

    def _compile_pattern(
        self,
        pat: dict[str, object],
        scrut_c: str,
        expected: _TypeRef,
        conds: list[str],
        binds: list[str],
    ) -> None:
        pk = str(pat.get("kind", ""))
        if pk in {"wildcard_pattern", "unit_pattern"}:
            return
        if pk == "not_pattern":
            inner = cast("dict[str, object]", pat["pattern"])
            inner_conds: list[str] = []
            inner_binds: list[str] = []
            self._compile_pattern(inner, scrut_c, expected, inner_conds, inner_binds)
            if inner_binds:
                raise self._refuse("negated pattern introduces a binding", inner)
            conds.append("!((" + (" && ".join(inner_conds) if inner_conds else "1") + "))")
            return
        if pk == "group_pattern":
            self._compile_pattern(cast("dict[str, object]", pat["pattern"]), scrut_c, expected, conds, binds)
            return
        if pk == "binding_pattern":
            bname = self.binding_names[_node_text(pat["name"])]
            binds.append(f"{bname} = {scrut_c};")
            return
        if pk == "as_pattern":
            bname = self.binding_names[_node_text(pat["name"])]
            self._compile_pattern(cast("dict[str, object]", pat["pattern"]), scrut_c, expected, conds, binds)
            binds.append(f"{bname} = {scrut_c};")
            return
        if pk == "bool_pattern":
            v = "1" if pat["value"] is True else "0"
            conds.append(f"({scrut_c} == {v})")
            return
        if pk == "character_pattern":
            cp = _decode_char_literal(cast("str", pat["value"]))
            conds.append(f"({scrut_c} == {cp}U)")
            return
        if pk == "nat_pattern":
            mag = _parse_numeric_magnitude(cast("str", pat["value"]))
            conds.append(f"({scrut_c} == {_c_int_literal(expected.canonical, mag)})")
            return
        if pk == "pin_pattern":
            target_prefix: list[str] = []
            target_c = self._lower_expr(pat["value"], target_prefix)
            if target_prefix:
                raise self._refuse("pinned pattern requires an inline comparison value", pat)
            conds.append(self.owner._eq_expr(expected, scrut_c, target_c))
            return
        if pk == "tuple_pattern":
            for idx, (sp, st) in enumerate(zip(cast("list[dict[str, object]]", pat["patterns"]), expected.args, strict=True), 1):
                self._compile_pattern(sp, f"{scrut_c}.Item{idx}", st, conds, binds)
            return
        if pk == "constructor_pattern":
            cname = _node_text(pat["name"])
            short = cname.rsplit(".", 1)[-1]
            args = cast("list[dict[str, object]]", pat.get("arguments", []))
            ec = expected.canonical
            if ec == "Result":
                if short == "Ok":
                    conds.append(f"({scrut_c}.is_ok)")
                    field_types = [("Value", expected.args[0])]
                    matched = self._match_labeled_pattern_args(args, field_types, pat)
                    self._compile_pattern(matched[0][2], f"{scrut_c}.ok", expected.args[0], conds, binds)
                    return
                if short == "Err":
                    conds.append(f"(!{scrut_c}.is_ok)")
                    field_types = [("Error", expected.args[1])]
                    matched = self._match_labeled_pattern_args(args, field_types, pat)
                    self._compile_pattern(matched[0][2], f"{scrut_c}.err", expected.args[1], conds, binds)
                    return
            if ec in {"ArithmeticError", "ConversionError", "CapacityError"}:
                conds.append(f"({scrut_c} == {self._tag_c(expected, short)})")
                return
            if ec in self.owner.records:
                field_types = self.owner._record_fields(expected)
                matched = self._match_labeled_pattern_args(args, field_types, pat)
                for fn, ft, sub_p in matched:
                    self._compile_pattern(sub_p, f"{scrut_c}.{fn}", ft, conds, binds)
                return
            if ec in self.owner.unions:
                un = self.owner.unions[ec]
                tag = self._tag_c(expected, short)
                if not un.has_payload:
                    conds.append(f"({scrut_c} == {tag})")
                    return
                conds.append(f"({scrut_c}.tag == {tag})")
                ctor = next(c for c in self.owner._union_ctors(expected) if c.name == short)
                matched = self._match_labeled_pattern_args(args, list(ctor.fields), pat)
                for fn, ft, sub_p in matched:
                    self._compile_pattern(sub_p, f"{scrut_c}.data.{short}.{fn}", ft, conds, binds)
                return
        raise self._refuse(f"unsupported pattern kind {pk!r}", pat)

    def _emit_dispose_entry(self, entry: _UsingEntry, out: list[str], indent: str) -> None:
        dimpl = entry.dispose_impl
        c_args: list[str] = []
        if self.owner.fn_needs_backing.get(dimpl.fn_name, False):
            c_args.append(self.backing_name)
        if dimpl.param_mode in {"ref", "out"} or entry.type_ref.canonical in {"Span", "Slots", "TextBuilder"}:
            c_args.append(f"&{entry.var_name}")
        else:
            c_args.append(entry.var_name)
        start_idx = len(out)
        out.append(f"{indent}{dimpl.fn_name}({', '.join(c_args)});")
        end_idx = len(out) - 1
        line, col = self.owner.locator.line_col(entry.span[0])
        self.pending_maps.append(_PendingMap(start_idx, end_idx, entry.span, line, col, self.fn_name, "resource_exit"))

    def _emit_all_using_cleanups(self, out: list[str], *, indent: str, node: dict[str, object], depth: int = 0) -> None:
        _ = node
        for entry in reversed(self.active_usings[depth:]):
            self._emit_dispose_entry(entry, out, indent)

    def _emit_match(
        self,
        node: dict[str, object],
        out: list[str],
        *,
        pending_ops: list[tuple[dict[str, object], str, str | None]] | None,
        indent: str = "",
        result_target: str | None = None,
        expression_arms: bool = False,
    ) -> bool:
        scrut_n = _unwrap_arg(node["value"])
        scrut_t = self._expr_type(scrut_n)
        prefix: list[str] = []
        scrut_c = self._lower_expr(scrut_n, prefix, pending_ops=pending_ops)
        if scrut_n.get("kind") != "name":
            scrut_c = self._hoist_eval(scrut_c, scrut_t, prefix)
        self._emit_control_prefix(out, prefix, indent)
        cases = cast("list[dict[str, object]]", node["cases"])
        all_terminated = bool(cases)
        outer_indents: list[str] = []
        for idx, arm in enumerate(cases):
            branches: list[tuple[str, list[str]]] = []
            for alternative in arm_alternatives(cast("dict[str, object]", arm["pattern"])):
                conds: list[str] = []
                projections: list[str] = []
                self._compile_pattern(alternative, scrut_c, scrut_t, conds, projections)
                branches.append((" && ".join(conds) if conds else "1", projections))
            guard_node = arm.get("guard")
            cond_str, binds = branches[0]
            last = idx == len(cases) - 1
            kw = "if" if idx == 0 else "} else if"
            dispatch = len(branches) > 1 and bool(binds)
            if idx and (dispatch or isinstance(guard_node, dict)):
                out.append(f"{indent}}} else {{")
                outer_indents.append(indent)
                indent += "    "
                kw = "if"
            if dispatch:
                # Project only the selected payload. Emit the authored body and
                # its operation receipts once even for nested grouped matches.
                matched = None if last else self._new_temp(_TypeRef("bool"))
                if matched is not None:
                    out.append(f"{indent}{matched} = 1;")
                for index, (condition, assignments) in enumerate(branches):
                    if last and index == len(branches) - 1:
                        out.append(f"{indent}}} else {{ /* {condition} */")
                    else:
                        test = "if" if index == 0 else "} else if"
                        out.append(f"{indent}{test} ({condition}) {{")
                    out.extend(f"{indent}    {line}" for line in assignments)
                if matched is not None:
                    out.append(f"{indent}}} else {{ {matched} = 0;")
                out.append(f"{indent}}}")
                binds = []
                cond_str = matched or "1"
            elif len(branches) > 1:
                cond_str = "(" + " || ".join(f"({condition})" for condition, _ in branches) + ")"
            if isinstance(guard_node, dict):
                # Guard evaluation belongs to the matched arm, after its payload is bound.
                matched = self._new_temp(_TypeRef("bool"))
                out.append(f"{indent}{matched} = {cond_str};")
                out.append(f"{indent}if ({matched}) {{")
                out.extend(f"{indent}    {line}" for line in binds)
                binds.clear()
                guard_p: list[str] = []
                guard_c = self._lower_expr(guard_node, guard_p, pending_ops=pending_ops)
                self._emit_control_prefix(out, guard_p, indent + "    ")
                out.append(f"{indent}    {matched} = {guard_c};")
                out.append(f"{indent}}}")
                cond_str = matched
            if last and dispatch:
                out.append(f"{indent}{{")
            elif last and idx > 0 and not isinstance(guard_node, dict):
                out.append(f"{indent}}} else {{ /* {cond_str} */")
            else:
                out.append(f"{indent}{kw} ({cond_str}) {{")
            out.extend(f"{indent}    {b}" for b in binds)
            if expression_arms:
                arm_p: list[str] = []
                arm_c = self._lower_expr(arm["value"], arm_p, pending_ops=pending_ops)
                self._emit_control_prefix(out, arm_p, indent + "    ")
                out.append(f"{indent}    {result_target} = {arm_c};")
                all_terminated = False
            else:
                arm_term = self._lower_block_stmts(cast("list[dict[str, object]]", arm.get("statements", [])), out, indent + "    ")
                all_terminated = all_terminated and arm_term
        if cases:
            out.append(f"{indent}}}")
            out.extend(f"{outer}}}" for outer in reversed(outer_indents))
        return all_terminated

    def _lower_block_stmts(self, stmts: list[dict[str, object]], out: list[str], indent: str) -> bool:
        """Lower statements; return True if block ended in an unconditional exit."""
        saved_using_len = len(self.active_usings)
        terminated = False
        try:
            for st in stmts:
                skind = str(st.get("kind", ""))
                if skind in {"assert", "proof"}:
                    span = cast("list[int]", st["span"])
                    line, col = self.owner.locator.line_col(span[0])
                    self.erased_proof_sites.append({
                        "declaration": self.fn_name,
                        "kind": skind,
                        "span": span,
                        "source_line": line,
                        "source_column": col,
                    })
                    self._record_map(0, 0, st, "erased_proof")
                    continue

                prefix: list[str] = []
                pending_ops: list[tuple[dict[str, object], str, str | None]] = []
                first_line = len(out)

                if skind in {"var", "let", "typed_local"}:
                    source_name = _node_text(st["name"])
                    vname = self.binding_names[source_name]
                    vtype = self.local_types[source_name]
                    val = _unwrap_arg(st["value"])
                    if source_name in self.shared_aliases:
                        alias = self.binding_names[self.shared_aliases[source_name]]
                        out.append(f"{indent}{vname} = {alias};")
                    elif source_name in self.ref_locals:
                        out.append(f"{indent}{vname} = {self._ptr_expr(val)};")
                    elif vtype.canonical == "Span":
                        self._emit_span_init(f"&{vname}", val, prefix, pending_ops=pending_ops)
                    elif (vtype.canonical == "TextBuilder"
                          and runtime_site(val) in self.owner.checked.runtime.text_builder_capacities):
                        init = self._text_builder_init(f"&{vname}", val, pending_ops)
                        out.append(f"{indent}{init}")
                    elif vtype.canonical == "Slots":
                        if (
                            val.get("kind") == "call"
                            and _dotted_path(cast("dict[str, object]", _unwrap_group(cast("dict[str, object]", val["callee"]))["value"]) if cast("dict[str, object]", val["callee"]).get("kind") == "generic_application" else cast("dict[str, object]", val["callee"])) == "Slots.AllocVacant"
                        ):
                            alloc_args = [_unwrap_arg(a) for a in cast("list[object]", val.get("arguments", []))]
                            base_c = self._lower_expr(alloc_args[0], prefix) if alloc_args else "0UL"
                            cap = vtype.capacity if vtype.capacity is not None else 1
                            elem = vtype.args[0] if vtype.args else _TypeRef("u32")
                            symbol = self._slot_symbol(val, elem, "AllocVacant", pending_ops)
                            out.append(f"{indent}{symbol}(&{vname}, {base_c}, {cap}UL, {vname}_data, {vname}_rep);")
                        else:
                            vc = self._lower_expr(val, prefix, pending_ops=pending_ops)
                            if vc != vname:
                                out.append(f"{indent}{vname} = {vc};")
                    else:
                        vc = self._lower_expr(val, prefix, pending_ops=pending_ops)
                        out.append(f"{indent}{vname} = {vc};")
                    if vname.startswith("_"):
                        out.append(f"{indent}(void){vname};")
                    self._flush_stmt(out, prefix, first_line, indent, st, "value", pending_ops)

                elif skind == "using":
                    bnode = cast("dict[str, object]", st["binding"])
                    source_name = _node_text(bnode["name"])
                    vname = self.binding_names[source_name]
                    vtype = self.local_types[source_name]
                    dimpl = self.owner.dispose_impls.get(vtype.mangle)
                    if dimpl is None:
                        raise self._refuse(f"using binding '{vname}' of type {vtype.canonical} has no IDispose impl", st)
                    vc = self._lower_expr(bnode["value"], prefix, pending_ops=pending_ops)
                    out.append(f"{indent}{vname} = {vc};")
                    self._flush_stmt(out, prefix, first_line, indent, st, "value", pending_ops)
                    self.active_usings.append(_UsingEntry(vname, vtype, dimpl, cast("list[int]", st["span"])))

                elif skind in {"let_pattern", "var_pattern"}:
                    scrut_n = _unwrap_arg(st["value"])
                    scrut_t = self._expr_type(scrut_n)
                    scrut_c = self._lower_expr(scrut_n, prefix, pending_ops=pending_ops)
                    if scrut_n.get("kind") != "name":
                        scrut_c = self._hoist_eval(scrut_c, scrut_t, prefix)
                    conds: list[str] = []
                    binds: list[str] = []
                    self._compile_pattern(cast("dict[str, object]", st["pattern"]), scrut_c, scrut_t, conds, binds)
                    out.extend(f"{indent}{b}" for b in binds)
                    self._flush_stmt(out, prefix, first_line, indent, st, "value", pending_ops)

                elif skind in {"let_else", "var_else"}:
                    scrut_n = _unwrap_arg(st["value"])
                    scrut_t = self._expr_type(scrut_n)
                    scrut_c = self._lower_expr(scrut_n, prefix, pending_ops=pending_ops)
                    if scrut_n.get("kind") != "name":
                        scrut_c = self._hoist_eval(scrut_c, scrut_t, prefix)
                    conds = []
                    binds = []
                    self._compile_pattern(cast("dict[str, object]", st["pattern"]), scrut_c, scrut_t, conds, binds)
                    cond_str = " && ".join(conds) if conds else "1"
                    out.append(f"{indent}if (!({cond_str})) {{")
                    self._lower_block_stmts(cast("list[dict[str, object]]", cast("dict[str, object]", st["else"]).get("statements", [])), out, indent + "    ")
                    out.append(f"{indent}}}")
                    out.extend(f"{indent}{b}" for b in binds)
                    self._flush_stmt(out, prefix, first_line, indent, st, "branch", pending_ops)

                elif skind == "assignment":
                    target = _unwrap_group(cast("dict[str, object]", st["target"]))
                    val = _unwrap_arg(st["value"])
                    op_text = _node_text(st["operator"])
                    compound = op_text != "="
                    if target.get("kind") == "index":
                        recv_n = _unwrap_arg(target["value"])
                        recv_t = self._expr_type(recv_n)
                        if recv_t.canonical != "Span":
                            raise self._refuse(f"indexed assignment only supported on Span<byte>, got {recv_t.canonical}", st)
                        s_ptr = self._ptr_expr(recv_n)
                        if compound:
                            bin_op, width = self._check_integer_op(st, op_text[:-1])
                            idx_c = self._hoist_eval(self._lower_expr(target["index"], prefix), _TypeRef("usize"), prefix)
                            old_v = self._hoist_eval(f"holdfast_span_read({self.backing_name}, {s_ptr}, {idx_c})", _TypeRef(width), prefix)
                            rhs_c = self._lower_expr(val, prefix, pending_ops=pending_ops)
                            val_c = _c_integer_expression(bin_op, width, old_v, rhs_c)
                        else:
                            idx_c = self._lower_prior_value(
                                _unwrap_arg(target["index"]), _TypeRef("usize"), prefix, pending_ops, before_call=_contains_call(val),
                            )
                            val_c = self._lower_expr(val, prefix, pending_ops=pending_ops)
                        pending_ops.append((st, "PacketSpanLayout.represented_backing_byte", "holdfast_span_write"))
                        out.append(f"{indent}holdfast_span_write({self.backing_name}, {s_ptr}, {idx_c}, {val_c});")
                    else:
                        if self.owner._type_contains(self._expr_type(target), "Slots"):
                            raise self._refuse("assigning a Slots descriptor can escape its backing storage", st)
                        lhs = self._lvalue_expr(target)
                        if compound:
                            bin_op, width = self._check_integer_op(st, op_text[:-1])
                            old_v = self._hoist_eval(lhs, _TypeRef(width), prefix)
                            rhs_c = self._lower_expr(val, prefix, pending_ops=pending_ops)
                            out.append(f"{indent}{lhs} = {_c_integer_expression(bin_op, width, old_v, rhs_c)};")
                        else:
                            rhs_c = self._lower_expr(val, prefix, pending_ops=pending_ops)
                            out.append(f"{indent}{lhs} = {rhs_c};")
                    self._flush_stmt(out, prefix, first_line, indent, st, "write", pending_ops)

                elif skind == "expression_statement":
                    val = _unwrap_group(_unwrap_arg(st["value"]))
                    rule_family = "call"
                    if self._try_lower_mutating_stmt_call(val, out, prefix, indent, pending_ops):
                        rule_family = "write"
                    else:
                        vc = self._lower_expr(val, prefix, pending_ops=pending_ops)
                        if vc and val.get("kind") != "unit":
                            out.append(f"{indent}(void)({vc});")
                    self._flush_stmt(out, prefix, first_line, indent, st, rule_family, pending_ops)
                    if val.get("kind") == "call":
                        csite = cast("list[int]", val["span"])[0]
                        if csite in self.owner.checked.call_declarations:
                            tsite = self.owner.checked.call_declarations[csite]
                            if tsite in self.owner.functions_by_site:
                                tdecl, tsig = self.owner.functions_by_site[tsite]
                                self.pending_calls.append(_PendingCall(
                                    first_line, max(first_line, len(out) - 1), self.fn_name,
                                    cast("list[int]", val["span"]), tsig.name, cast("list[int]", tdecl["span"]),
                                ))

                elif skind == "if":
                    cond_raw = _unwrap_group(cast("dict[str, object]", st["condition"]))
                    if cond_raw.get("kind") == "is":
                        cond_c, pat_binds = self._lower_is_pattern(cond_raw, prefix)
                    else:
                        cond_c = self._lower_expr(cond_raw, prefix, pending_ops=pending_ops)
                        pat_binds = []
                    self._emit_control_prefix(out, prefix, indent)
                    out.append(f"{indent}if ({cond_c}) {{")
                    out.extend(f"{indent}    {b}" for b in pat_binds)
                    then_b = cast("dict[str, object]", st["then"])
                    then_stmts = (
                        cast("list[dict[str, object]]", then_b.get("statements", []))
                        if then_b.get("kind") == "block"
                        else [then_b]
                    )
                    then_term = self._lower_block_stmts(then_stmts, out, indent + "    ")
                    else_term = False
                    if isinstance(st.get("else"), dict):
                        out.append(f"{indent}}} else {{")
                        else_b = cast("dict[str, object]", st["else"])
                        else_stmts = (
                            cast("list[dict[str, object]]", else_b.get("statements", []))
                            if else_b.get("kind") == "block"
                            else [else_b]
                        )
                        else_term = self._lower_block_stmts(else_stmts, out, indent + "    ")
                    out.append(f"{indent}}}")
                    self._flush_stmt(out, prefix, first_line, indent, st, "branch", pending_ops)
                    if then_term and else_term:
                        terminated = True

                elif skind == "match":
                    match_term = self._emit_match(st, out, indent=indent, expression_arms=False, pending_ops=pending_ops)
                    self._flush_stmt(out, prefix, first_line, indent, st, "branch", pending_ops)
                    if match_term:
                        terminated = True

                elif skind in {"foreach", "foreach_collection"}:
                    bind_element = None
                    source_name = _node_text(st["name"])
                    item = self.binding_names[source_name]
                    if skind == "foreach_collection":
                        collection = _unwrap_group(_unwrap_arg(st["collection"]))
                        ptr = self._ptr_expr(collection)
                        iter_t = _TypeRef("usize")
                        iname = self.binding_names[_node_text(st["index"])] if "index" in st else self._new_temp(iter_t)
                        start_c = "0UL"
                        end_c = self._hoist_eval(f"({ptr})->length", iter_t, prefix)
                        if st["mode"] == "ref":
                            # Lending the byte directly preserves writes on every control-flow edge.
                            bind_element = f"{item} = &{self.backing_name}[({ptr})->cursor + {iname}];"
                            symbol = "&"
                        else:
                            bind_element = f"{item} = holdfast_span_read({self.backing_name}, {ptr}, {iname});"
                            symbol = "holdfast_span_read"
                        pending_ops.append((collection, "PacketSpanLayout.represented_backing_byte", symbol))
                    else:
                        iname = item
                        rng = cast("dict[str, object]", st["range"])
                        first = _unwrap_arg(rng["start"])
                        last = _unwrap_arg(rng["end"])
                        iter_t = self.local_types[source_name]
                        start_c = self._lower_expr(first, prefix, pending_ops=pending_ops)
                        if first.get("kind") != "nat":
                            start_c = self._hoist_eval(start_c, iter_t, prefix)
                        end_c = self._lower_expr(last, prefix, pending_ops=pending_ops)
                        if last.get("kind") != "nat":
                            end_c = self._hoist_eval(end_c, iter_t, prefix)
                    self._emit_control_prefix(out, prefix, indent)
                    out.append(f"{indent}for ({iname} = {start_c}; {iname} < {end_c}; {iname} += 1) {{")
                    if bind_element is not None:
                        out.append(f"{indent}    {bind_element}")
                        out.append(f"{indent}    (void){item};")
                    self.loop_using_depths.append(len(self.active_usings))
                    try:
                        self._lower_block_stmts(cast("list[dict[str, object]]", cast("dict[str, object]", st["body"]).get("statements", [])), out, indent + "    ")
                    finally:
                        self.loop_using_depths.pop()
                    out.append(f"{indent}}}")
                    pending_ops.append((st, "IBoundedIterable.Step", "for"))
                    self._flush_stmt(out, prefix, first_line, indent, st, "loop", pending_ops)

                elif skind == "while":
                    cond_p: list[str] = []
                    cond_c = self._lower_expr(st["condition"], cond_p, pending_ops=pending_ops)
                    self.loop_using_depths.append(len(self.active_usings))
                    try:
                        if not cond_p:
                            out.append(f"{indent}while ({cond_c}) {{")
                            self._lower_block_stmts(cast("list[dict[str, object]]", cast("dict[str, object]", st["body"]).get("statements", [])), out, indent + "    ")
                            out.append(f"{indent}}}")
                        else:
                            out.append(f"{indent}while (1) {{")
                            cond_base = len(out)
                            out.extend(f"{indent}    {ln}" for ln in cond_p)
                            self._rebase_two_phase_buf(cond_p, out, cond_base)
                            out.append(f"{indent}    if (!({cond_c})) break;")
                            self._lower_block_stmts(cast("list[dict[str, object]]", cast("dict[str, object]", st["body"]).get("statements", [])), out, indent + "    ")
                            out.append(f"{indent}}}")
                    finally:
                        self.loop_using_depths.pop()
                    self._flush_stmt(out, prefix, first_line, indent, st, "loop", pending_ops)

                elif skind in {"break", "continue"}:
                    if not self.loop_using_depths:
                        raise self._refuse(f"'{skind}' outside loop", st)
                    depth = self.loop_using_depths[-1]
                    self._emit_all_using_cleanups(out, indent=indent, node=st, depth=depth)
                    out.append(f"{indent}{skind};")
                    self._flush_stmt(out, prefix, first_line, indent, st, "loop", pending_ops)
                    terminated = True

                elif skind == "open_invariant":
                    pending_ops.append((st, "open.lifts", None))
                    body = cast("dict[str, object]", st["body"])
                    terminated = self._lower_block_stmts(cast("list[dict[str, object]]", body.get("statements", [])), out, indent)
                    self._flush_stmt(out, prefix, first_line, indent, st, "sequence", pending_ops)

                elif skind == "block":
                    sub_term = self._lower_block_stmts(cast("list[dict[str, object]]", st.get("statements", [])), out, indent)
                    self._flush_stmt(out, prefix, first_line, indent, st, "sequence", pending_ops)
                    if sub_term:
                        terminated = True

                elif skind == "return":
                    raw_val = st.get("value")
                    if raw_val is None or self.result_type.canonical == "Unit":
                        if raw_val is not None and _unwrap_group(_unwrap_arg(raw_val)).get("kind") != "unit":
                            vc = self._lower_expr(raw_val, prefix, pending_ops=pending_ops)
                            prefix.append(f"(void)({vc});")
                        ret_base = len(out)
                        out.extend(f"{indent}{ln}" for ln in prefix)
                        self._rebase_two_phase_buf(prefix, out, ret_base)
                        prefix.clear()
                        self._emit_all_using_cleanups(out, indent=indent, node=st)
                        out.append(f"{indent}return;")
                    elif self.result_type.is_composite_return(self.owner.unions):
                        val_n = _unwrap_group(_unwrap_arg(raw_val))
                        if self.active_usings:
                            # Evaluate return value before running Dispose cleanups!
                            ret_c = self._lower_expr(val_n, prefix, pending_ops=pending_ops)
                            ret_tmp = self._hoist_eval(ret_c, self.result_type, prefix)
                            ret_base = len(out)
                            out.extend(f"{indent}{ln}" for ln in prefix)
                            self._rebase_two_phase_buf(prefix, out, ret_base)
                            prefix.clear()
                            self._emit_all_using_cleanups(out, indent=indent, node=st)
                            out.append(f"{indent}*out = {ret_tmp};")
                            out.append(f"{indent}return;")
                        else:
                            self._emit_composite_return(val_n, out, prefix, indent, pending_ops)
                    else:
                        ret_c = self._lower_expr(raw_val, prefix, pending_ops=pending_ops)
                        if self.active_usings:
                            ret_c = self._hoist_eval(ret_c, self.result_type, prefix)
                            ret_base = len(out)
                            out.extend(f"{indent}{ln}" for ln in prefix)
                            self._rebase_two_phase_buf(prefix, out, ret_base)
                            prefix.clear()
                            self._emit_all_using_cleanups(out, indent=indent, node=st)
                        out.append(f"{indent}return {ret_c};")
                    self._flush_stmt(out, prefix, first_line, indent, st, "value", pending_ops)
                    terminated = True

                else:
                    raise self._refuse(f"unsupported statement kind {skind!r}", st)

            if not terminated and len(self.active_usings) > saved_using_len:
                self._emit_all_using_cleanups(out, indent=indent, node=stmts[-1] if stmts else self.decl, depth=saved_using_len)
        finally:
            del self.active_usings[saved_using_len:]
        return terminated

    def _emit_composite_return(
        self,
        val_n: dict[str, object],
        out: list[str],
        prefix: list[str],
        indent: str,
        pending_ops: list[tuple[dict[str, object], str, str | None]],
    ) -> None:
        if self.result_type.canonical == "Span":
            self._emit_span_init("out", val_n, prefix, pending_ops=pending_ops)
            out.append(f"{indent}return;")
            return
        if self.result_type.canonical == "Result" and val_n.get("kind") == "call":
            callee = _unwrap_group(cast("dict[str, object]", val_n.get("callee", {})))
            if callee.get("kind") == "name":
                cname = _node_text(callee)
                r_args = [_unwrap_arg(a) for a in cast("list[object]", val_n.get("arguments", []))]
                if cname == "Err" and len(r_args) == 1:
                    err_c = self._lower_expr(r_args[0], prefix, pending_ops=pending_ops)
                    c_ok = self.owner._c_field_type(self.result_type.args[0])
                    out.append(f"{indent}out->is_ok = 0;")
                    out.append(f"{indent}out->err = {err_c};")
                    out.append(f"{indent}{{ {c_ok} _hf_zero = {{0}}; out->ok = _hf_zero; }}")
                    out.append(f"{indent}return;")
                    return
                if cname == "Ok" and len(r_args) == 1:
                    ok_t = self.result_type.args[0]
                    ok_inner = _unwrap_group(r_args[0])
                    if ok_t.canonical in self.owner.records and ok_inner.get("kind") == "call" and _node_text(ok_inner.get("callee")) == ok_t.canonical:
                        fields = self.owner._record_fields(ok_t)
                        raw_oargs = cast("list[dict[str, object]]", ok_inner.get("arguments", []))
                        ordered = self._ordered_call_args(raw_oargs, [fn for fn, _ in fields])
                        prefix.extend(("out->is_ok = 1;", "out->err = 0;"))
                        for (fn, ft), arg_n in zip(fields, ordered, strict=True):
                            if ft.canonical == "Span" and self._is_span_ctor_expr(arg_n):
                                self._emit_span_init(f"&out->ok.{fn}", arg_n, prefix, pending_ops=pending_ops)
                            else:
                                vc = self._lower_expr(arg_n, prefix, pending_ops=pending_ops)
                                if ft.canonical == "Span":
                                    prefix.append(f"holdfast_span_copy_meta(&out->ok.{fn}, {self._ptr_expr(arg_n)});")
                                else:
                                    prefix.append(f"out->ok.{fn} = {vc};")
                        out.append(f"{indent}return;")
                        return
                    ok_c = self._lower_expr(ok_inner, prefix, pending_ops=pending_ops)
                    out.append(f"{indent}out->is_ok = 1;")
                    out.append(f"{indent}out->err = 0;")
                    out.append(f"{indent}out->ok = {ok_c};")
                    out.append(f"{indent}return;")
                    return
        vc = self._lower_expr(val_n, prefix, pending_ops=pending_ops)
        out.append(f"{indent}*out = {vc};")
        out.append(f"{indent}return;")

    def _try_lower_mutating_stmt_call(
        self,
        val: dict[str, object],
        out: list[str],
        prefix: list[str],
        indent: str,
        pending_ops: list[tuple[dict[str, object], str, str | None]],
    ) -> bool:
        if val.get("kind") != "call":
            return False
        callee = _unwrap_group(cast("dict[str, object]", val["callee"]))
        if callee.get("kind") == "generic_application":
            callee = _unwrap_group(cast("dict[str, object]", callee["value"]))
        args = [_unwrap_arg(a) for a in cast("list[object]", val.get("arguments", []))]
        if callee.get("kind") == "member":
            mname = _node_text(callee["name"])
            recv = _unwrap_group(cast("dict[str, object]", callee["value"]))
            rpath = _dotted_path(recv)
            if rpath == "Slots":
                if mname == "Push":
                    s_ptr = self._ptr_expr(args[0])
                    st = self._expr_type(args[0])
                    elem = st.args[0] if st.args else _TypeRef("u32")
                    self.owner._c_type(st)
                    vc = self._lower_expr(args[1], prefix, pending_ops=pending_ops)
                    symbol = self._slot_symbol(val, elem, "Push", pending_ops)
                    out.append(f"{indent}(void){symbol}({s_ptr}, {vc});")
                    return True
                if mname == "CopyRepresentation":
                    s_ptr = self._ptr_expr(args[0])
                    d_ptr = self._ptr_expr(args[1])
                    st = self._expr_type(args[0])
                    elem = st.args[0] if st.args else _TypeRef("u32")
                    self.owner._c_type(st)
                    cnt = self._lower_expr(args[2], prefix, pending_ops=pending_ops)
                    symbol = self._slot_symbol(val, elem, "CopyRepresentation", pending_ops)
                    out.append(f"{indent}(void){symbol}({s_ptr}, {d_ptr}, {cnt});")
                    return True
                if mname == "TransferType":
                    s_ptr = self._ptr_expr(args[0])
                    d_ptr = self._ptr_expr(args[1])
                    st = self._expr_type(args[0])
                    elem = st.args[0] if st.args else _TypeRef("u32")
                    self.owner._c_type(st)
                    cnt = self._lower_expr(args[2], prefix, pending_ops=pending_ops)
                    symbol = self._slot_symbol(val, elem, "TransferType", pending_ops)
                    out.append(f"{indent}(void){symbol}({s_ptr}, {d_ptr}, {cnt});")
                    return True
                if mname == "Write":
                    s_ptr = self._ptr_expr(args[0])
                    st = self._expr_type(args[0])
                    elem = st.args[0] if st.args else _TypeRef("u32")
                    self.owner._c_type(st)
                    # Push infers the checked position. Evaluate any calls computing it.
                    pos = self._lower_expr(args[1], prefix, pending_ops=pending_ops)
                    if _contains_call(args[1]):
                        prefix.append(f"(void)({pos});")
                    vc = self._lower_expr(args[2], prefix, pending_ops=pending_ops)
                    symbol = self._slot_symbol(val, elem, "Write", pending_ops)
                    out.append(f"{indent}(void){symbol}({s_ptr}, {vc});")
                    return True
                if mname == "Clear":
                    s_ptr = self._member_ptr(args[0])
                    out.append(f"{indent}{s_ptr}->live_count = 0UL; {s_ptr}->has_rep_copy = 0;")
                    return True
            recv_t = self._expr_type(recv)
            if recv_t.canonical == "Span":
                if mname == "Fill":
                    s_ptr = self._ptr_expr(recv)
                    c0 = self._lower_prior_value(args[0], _TypeRef("usize"), prefix, pending_ops, before_call=_contains_call(args[1:]))
                    c1 = self._lower_prior_value(args[1], _TypeRef("usize"), prefix, pending_ops, before_call=_contains_call(args[2]))
                    c2 = self._lower_expr(args[2], prefix, pending_ops=pending_ops)
                    pending_ops.append((val, "PacketSpanLayout.represented_fill_byte", "holdfast_span_fill"))
                    out.append(f"{indent}holdfast_span_fill({self.backing_name}, {s_ptr}, {c0}, {c1}, {c2});")
                    return True
                if mname == "CopyPrefix":
                    d_ptr = self._ptr_expr(recv)
                    s_ptr = self._ptr_expr(args[0])
                    cnt = self._lower_expr(args[1], prefix, pending_ops=pending_ops)
                    pending_ops.append((val, "PacketSpanLayout.logical_disjoint_matches_backing", "holdfast_span_copy_prefix"))
                    out.append(f"{indent}holdfast_span_copy_prefix({self.backing_name}, {d_ptr}, {s_ptr}, {cnt});")
                    return True
                if mname == "Write":
                    s_ptr = self._ptr_expr(recv)
                    idx_c = self._lower_prior_value(args[0], _TypeRef("usize"), prefix, pending_ops, before_call=_contains_call(args[1]))
                    vc = self._lower_expr(args[1], prefix, pending_ops=pending_ops)
                    pending_ops.append((val, "PacketSpanLayout.represented_backing_byte", "holdfast_span_write"))
                    out.append(f"{indent}holdfast_span_write({self.backing_name}, {s_ptr}, {idx_c}, {vc});")
                    return True
                if mname == "Restore":
                    return True
            if recv_t.canonical == "TextBuilder" and mname == "Write":
                tb_ptr = self._ptr_expr(recv)
                self._emit_tb_write(tb_ptr, args[0], prefix, val, pending_ops=pending_ops)
                return True
            if recv_t.canonical == "Slots":
                s_ptr = self._ptr_expr(recv)
                elem = recv_t.args[0] if recv_t.args else _TypeRef("u32")
                self.owner._c_type(recv_t)
                if mname == "Push":
                    vc = self._lower_expr(args[0], prefix, pending_ops=pending_ops)
                    symbol = self._slot_symbol(val, elem, "Push", pending_ops)
                    out.append(f"{indent}(void){symbol}({s_ptr}, {vc});")
                    return True
                if mname == "Write":
                    pos = self._lower_expr(args[0], prefix, pending_ops=pending_ops)
                    if _contains_call(args[0]):
                        prefix.append(f"(void)({pos});")
                    vc = self._lower_expr(args[1], prefix, pending_ops=pending_ops)
                    symbol = self._slot_symbol(val, elem, "Write", pending_ops)
                    out.append(f"{indent}(void){symbol}({s_ptr}, {vc});")
                    return True
                if mname == "Clear":
                    s_ptr = self._member_ptr(recv)
                    out.append(f"{indent}{s_ptr}->live_count = 0UL; {s_ptr}->has_rep_copy = 0;")
                    return True
            im = self._resolve_impl_method_for_call(recv_t, mname, len(args))
            if im is not None and im.self_mode in {"ref", "out"}:
                self._lower_two_phase_receiver_call(
                    val, im, recv, cast("list[dict[str, object]]", val.get("arguments", [])),
                    prefix, pending_ops, discard_result=True,
                )
                return True
        if callee.get("kind") == "name":
            cname = _node_text(callee)
            if cname == "CopyRepresentation":
                s_ptr = self._ptr_expr(args[0])
                d_ptr = self._ptr_expr(args[1])
                st = self._expr_type(args[0])
                elem = st.args[0] if st.args else _TypeRef("u32")
                self.owner._c_type(st)
                cnt = self._lower_expr(args[2], prefix, pending_ops=pending_ops)
                symbol = self._slot_symbol(val, elem, "CopyRepresentation", pending_ops)
                out.append(f"{indent}(void){symbol}({s_ptr}, {d_ptr}, {cnt});")
                return True
            if cname == "TransferType":
                s_ptr = self._ptr_expr(args[0])
                d_ptr = self._ptr_expr(args[1])
                st = self._expr_type(args[0])
                elem = st.args[0] if st.args else _TypeRef("u32")
                self.owner._c_type(st)
                cnt = self._lower_expr(args[2], prefix, pending_ops=pending_ops)
                symbol = self._slot_symbol(val, elem, "TransferType", pending_ops)
                out.append(f"{indent}(void){symbol}({s_ptr}, {d_ptr}, {cnt});")
                return True
        return False

    def _emit_control_prefix(self, out: list[str], prefix: list[str], indent: str) -> None:
        """Place control expression temporaries before recording nested statement lines."""
        if prefix:
            self._rebase_two_phase_buf(prefix, out, len(out))
            out.extend(f"{indent}{line}" for line in prefix)
            prefix.clear()

    def _flush_stmt(
        self,
        out: list[str],
        prefix: list[str],
        first_line: int,
        indent: str,
        st: dict[str, object],
        rule_family: str,
        pending_ops: list[tuple[dict[str, object], str, str | None]],
    ) -> None:
        if prefix:
            self._shift_two_phase_buf(out, len(prefix), min_start=first_line)
            self._rebase_two_phase_buf(prefix, out, first_line)
            out[first_line:first_line] = [f"{indent}{ln}" for ln in prefix]
        end_line = max(first_line, len(out) - 1)
        if len(out) > first_line:
            self._record_map(first_line, end_line, st, rule_family)
            for op_node, key, sym in pending_ops:
                self._record_op_law(first_line, end_line, op_node, key, override_sym=sym)

    def lower(self) -> None:
        body = cast("dict[str, object] | None", self.decl.get("body"))
        if body is None:
            raise self._refuse("function has no body", self.decl)
        bkind = str(body.get("kind", ""))
        if bkind == "expression_body":
            stmts: list[dict[str, object]] = [{
                "kind": "return",
                "span": body["span"],
                "value": body["value"],
            }]
        elif bkind == "block":
            stmts = cast("list[dict[str, object]]", body.get("statements", []))
        else:
            raise self._refuse(f"unsupported body kind {bkind!r}", body)

        self._collect_locals(stmts)
        if self.shared_aliases:
            self._check_shared_uses(stmts, set(self.shared_aliases.values()) - self.shared_aliases.keys())
        self._lower_block_stmts(stmts, self.body_lines, "    ")

        # Build C signature
        c_params: list[str] = []
        if self.needs_backing:
            c_params.append(f"unsigned char *{self.backing_name}")
        if self.result_type.is_composite_return(self.owner.unions):
            c_ret = "void"
            c_params.append(f"{self.owner._c_type(self.result_type)} *out")
        else:
            c_ret = self.owner._c_type(self.result_type)

        for pname, pt, _pmod in self.param_order:
            c_ty = self.owner._c_field_type(pt)
            c_name = self.binding_names[pname]
            if pname in self.ptr_params:
                const_prefix = "const " if pname in self.const_ptr_params else ""
                c_params.append(f"{const_prefix}{c_ty} *{c_name}")
            else:
                c_params.append(f"{c_ty} {c_name}")

        param_sig = ", ".join(c_params) if c_params else "void"
        self.prototype = f"static inline {c_ret} {self.fn_name}({param_sig})"

        decl_lines: list[str] = []
        for c_elem, sname, cap in self.slots_buffers:
            decl_lines.append(f"    {c_elem} {sname}_data[{cap}];")
            decl_lines.append(f"    {c_elem} {sname}_rep[{cap}];")
        for c_ty, vname in self.local_decls:
            decl_lines.append(f"    {c_ty} {vname};")
        if self.needs_backing:
            decl_lines.append(f"    (void){self.backing_name};")
        all_body = [*decl_lines, *([""] if decl_lines and self.body_lines else []), *self.body_lines]
        self.body_start_offset = 1 + len(decl_lines) + (1 if decl_lines and self.body_lines else 0)
        self.rendered_lines = [f"{self.prototype} {{", *all_body, "}"]


def lower_module(
    source: bytes | SourceIndex,
    parsed: object,
    *,
    checked: CheckedElaboration | None = None,
) -> LoweredModule:
    """Lower a HoldFast surface module to freestanding C11/Clight with source map and schema-1 receipt."""
    source_bytes = source.source if isinstance(source, SourceIndex) else source
    if checked is None:
        checked = holdfast_elaborate.elaborate(source_bytes, parsed)
    elif checked.source_sha256 != sha256_bytes(source_bytes) or checked.syntax != CheckedElaboration.encode_syntax(parsed):
        raise ValueError("CheckedElaboration belongs to different source or syntax")

    envelope = json.loads(checked.syntax)
    ast_root = cast("dict[str, object]", envelope.get("ast", envelope))
    if ast_root.get("kind") != "surface_file":
        raise ValueError(f"expected surface_file AST root, got {ast_root.get('kind')!r}")
    index = source if isinstance(source, SourceIndex) else SourceIndex(source)
    return _ModuleLowerer(index, scoped_using_projection(ast_root), checked).lower()


def lookup_source_for_c_line(
    source_map: Sequence[Mapping[str, object]],
    c_line: int,
) -> dict[str, object] | None:
    """Return the innermost source-map entry covering 1-based C line ``c_line``."""
    best: Mapping[str, object] | None = None
    best_span_len = 10**9
    for entry in source_map:
        start = entry.get("c_start_line")
        end = entry.get("c_end_line")
        if type(start) is not int or type(end) is not int or start < 1 or end < start:
            continue
        if start <= c_line <= end:
            span_len = end - start
            if best is None or span_len <= best_span_len:
                best = entry
                best_span_len = span_len
    return dict(best) if best is not None else None


class NativeExitError(RuntimeError):
    """The compiled harness returned a nonzero status."""


class ObservationError(ValueError):
    """The compiled harness disagreed with its oracle or another optimization."""


mutation_build: ContextVar[bool] = ContextVar("mutation_build", default=False)


def compile_c11(c_path: Path, opt: Literal["-O0", "-O2"], *, providers: Sequence[Path] = ()) -> Path:
    """Compile the driver and any separately translated provider units into one executable."""
    exe_path = c_path.parent / f"test_{opt[1:]}"
    # A mutated expression may remove the only read of a parameter or local.
    warnings = ["-Wno-error=unused-parameter", "-Wno-error=unused-variable"] if mutation_build.get() else []
    comp = subprocess.run(
        ["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror", *warnings, str(c_path), *map(str, providers),
         "-o", str(exe_path)],
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    if comp.returncode != 0:
        raise RuntimeError(f"C11 compilation failed at {opt}:\n{comp.stderr.strip()}")
    return exe_path


def run_c11(
    c_path: Path, opt: Literal["-O0", "-O2"], *, providers: Sequence[Path] = (), timeout_seconds: int = 60,
) -> subprocess.CompletedProcess[str]:
    """Compile and run a C11 driver in its private temporary directory."""
    exe_path = compile_c11(c_path, opt, providers=providers)
    run = subprocess.run([str(exe_path)], cwd=exe_path.parent, capture_output=True, check=False,
                         stdin=subprocess.DEVNULL, timeout=timeout_seconds)
    stderr = run.stderr.decode("utf-8", errors="replace")
    if run.returncode < 0:
        raise RuntimeError(f"C11 execution received signal {-run.returncode} at {opt}:\n{stderr.strip()}")
    if run.returncode:
        raise NativeExitError(f"C11 execution exited {run.returncode} at {opt}:\n{stderr.strip()}")
    return subprocess.CompletedProcess(run.args, run.returncode, run.stdout.decode("utf-8"), stderr)


_NATIVE_EXPECT = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static inline void holdfast_expect(const char *label, _Bool condition)
{
    if (!condition || strpbrk(label, "\r\n")) {
        fprintf(stderr, "failed observation: %s\n", label);
        exit(EXIT_FAILURE);
    }
    fprintf(stderr, "holdfast-observed:%s\n", label);
}
"""


def _observations(
    opt: str, stderr: str, required: tuple[str, ...], expected_trace: tuple[str, ...],
) -> tuple[dict[str, int], str | None]:
    prefix = "holdfast-observed:"
    trace = [line.removeprefix(prefix) for line in stderr.split("\n") if line.startswith(prefix)]
    if expected_trace:
        for step, (want, got) in enumerate(zip_longest(expected_trace, trace), 1):
            if want != got:
                raise ObservationError(f"C11 trace at {opt}, event {step}: expected {want!r}, observed {got!r}")
    counts = Counter(trace)
    missing = [name for name in required if name not in counts]
    unexpected = sorted(counts.keys() - set(required))
    if missing or unexpected:
        raise ObservationError(f"C11 observations at {opt}: missing {missing}, unexpected {unexpected}")
    digest = sha256_bytes(canonical_bytes(trace)) if expected_trace else None
    return {name: counts[name] for name in required}, digest


def verify_lowered_c(
    lowered: LoweredModule,
    driver_c: str,
    *,
    ccomp_path: Path | None = None,
    ccomp_driver_c: str | None = None,
    required_observations: tuple[str, ...] = (),
    expected_trace: tuple[str, ...] = (),
    providers: Sequence[str] = (),
    expected_stdout: str | None = None,
    timeout_seconds: int = 60,
) -> dict[str, object]:
    """Compile and execute ``lowered.c_source + driver_c`` under C11 -O0/-O2 and optional CompCert."""
    if expected_trace and not required_observations:
        required_observations = tuple(dict.fromkeys(expected_trace))
    prelude = _NATIVE_EXPECT if required_observations else ""
    combined_c = f"{lowered.c_source}\n{prelude}{driver_c}\n"
    opt_results: dict[str, dict[str, object]] = {}
    first_stdout: str | None = None
    first_counts: dict[str, int] | None = None

    with tempfile.TemporaryDirectory(prefix="holdfast-sync-c-") as tmp:
        tmp_dir = Path(tmp)
        c_path = tmp_dir / f"{lowered.module_name}.c"
        c_path.write_text(combined_c, encoding="utf-8", newline="")
        units = []
        for i, source in enumerate(providers):
            path = tmp_dir / f"provider-{i}.c"
            path.write_text(source, encoding="utf-8", newline="")
            units.append(path)
        for opt in ("-O0", "-O2"):
            run = run_c11(c_path, opt, providers=units, timeout_seconds=timeout_seconds)
            if expected_stdout is not None and run.stdout != expected_stdout:
                raise ObservationError(f"C11 output at {opt}: expected {expected_stdout!r}, observed {run.stdout!r}")
            if first_stdout is None:
                first_stdout = run.stdout
            elif run.stdout != first_stdout:
                raise ObservationError(f"C11 output differs between -O0 and -O2:\n-O0: {first_stdout!r}\n-O2: {run.stdout!r}")
            opt_results[opt] = {
                "returncode": run.returncode,
                "stdout": run.stdout,
                "stdout_sha256": sha256_bytes(run.stdout.encode("utf-8")),
            }
            if required_observations:
                counts, digest = _observations(opt, run.stderr, required_observations, expected_trace)
                if first_counts is not None and counts != first_counts:
                    raise ObservationError(f"C11 observation counts differ between -O0 and -O2: {first_counts} vs {counts}")
                first_counts = counts
                opt_results[opt]["observation_counts"] = counts
                if digest is not None:
                    opt_results[opt]["observation_trace_sha256"] = digest

        resolved_ccomp = env.resolve_ccomp(ccomp_path)
        if resolved_ccomp is not None:
            ccomp_c = f"{lowered.c_source}\n{ccomp_driver_c}\n" if ccomp_driver_c is not None else f"{lowered.c_source}\n"
            ccomp_c_path = tmp_dir / f"{lowered.module_name}_ccomp.c"
            ccomp_c_path.write_text(ccomp_c, encoding="utf-8", newline="")
            comp_res = compiler_diff.compile_c([str(resolved_ccomp)], ccomp_c_path, tmp_dir / "ccomp")
            compcert_sail: dict[str, object] = {
                "available": True,
                "ccomp": str(resolved_ccomp),
                "exit_code": comp_res.exit_code,
                "assembly_sha256": comp_res.stream_sha256,
                "assembly_line_count": comp_res.assembly_line_count,
                "output": comp_res.output,
            }
            if comp_res.exit_code != 0:
                raise RuntimeError(f"CompCert compilation failed: {comp_res.output}")
        else:
            compcert_sail = {"available": False, "reason": "FreeHold ccomp executable not available"}

    return {
        "module": lowered.module_name,
        "optimizations": opt_results,
        "stdout": first_stdout or "",
        "compcert_sail": compcert_sail,
    }


def lower_file(
    root: Path,
    source_path: Path,
    *,
    output_c: Path | None = None,
    output_receipt: Path | None = None,
    ccomp_path: Path | None = None,
) -> dict[str, object]:
    """Parse, elaborate, audit solver_ledger, lower to C11, optionally write outputs & compile with ccomp."""
    source = holdfast_parser.read_source(source_path)
    with holdfast_parser.cached_build(root) as compiled:
        parsed = holdfast_parser.parse_source(compiled, source, surface=True)
    checked = holdfast_elaborate.elaborate(source, parsed)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"{source_path} relies on solver axioms: {ledger}")

    lowered = lower_module(source, parsed, checked=checked)
    receipt = dict(lowered.receipt)

    if output_c is not None:
        output_c.parent.mkdir(parents=True, exist_ok=True)
        with atomic_path(output_c) as pending:
            pending.write_text(lowered.c_source, encoding="utf-8", newline="")

    if ccomp_path is not None:
        resolved = env.resolve_ccomp(ccomp_path)
        if resolved is None:
            raise FileNotFoundError(f"CompCert compiler not found: {ccomp_path}")
        with tempfile.TemporaryDirectory(prefix="holdfast-sync-ccomp-") as tmp:
            tmp_dir = Path(tmp)
            c_tmp = tmp_dir / f"{lowered.module_name}.c"
            c_tmp.write_text(lowered.c_source, encoding="utf-8", newline="")
            comp_res = compiler_diff.compile_c([str(resolved)], c_tmp, tmp_dir / "out")
            if comp_res.exit_code != 0:
                raise RuntimeError(f"CompCert compilation failed for {source_path}: {comp_res.output}")
            receipt["compcert_compile"] = {
                "ccomp": str(resolved),
                "exit_code": comp_res.exit_code,
                "assembly_sha256": comp_res.stream_sha256,
                "assembly_line_count": comp_res.assembly_line_count,
            }

    if output_receipt is not None:
        output_receipt.parent.mkdir(parents=True, exist_ok=True)
        with atomic_path(output_receipt) as pending:
            write_report(pending, receipt)

    return receipt
