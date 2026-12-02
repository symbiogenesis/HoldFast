# SPDX-License-Identifier: Apache-2.0
"""Q25at checked synchronous frontend correspondence, guard binding, and contextual equivalence.

Contract owners:
- [Compiler route comparison](../../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
- [Contextual inference](../../docs/language/first-release.md#contextual-inference)
- [Primitive semantics](../../docs/language/first-release.md#primitive-semantics)
- [Source package](../../docs/assurance/verification-strategy.md#mechanically-produced-evidence)
- [Q25at](../../PLAN.md#q25at)
"""

from __future__ import annotations

import copy
import json
import re
import tempfile
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Final, cast

from toolchain import (
    compiler_diff,
    elaborate,
    first_slice,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration, runtime_site
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type JsonObject = dict[str, object]

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
FRONTEND_CORRESPONDENCE_V: Final = TOOLS_DIR / "rocq" / "frontend_correspondence.v"

FRONTEND_CORRESPONDENCE_THEOREMS: Final[tuple[str, ...]] = (
    "source_package_accepts_exact_binding",
    "stale_source_digest_refused",
    "guarded_partial_op_binds_primitive_and_in_range",
    "unguarded_partial_op_refused",
    "explicit_inferred_literal_equiv",
    "explicit_inferred_range_and_let_equiv",
    "conflicting_width_suffix_and_oob_refused",
    "proof_erasure_commutes_with_eval",
    "proof_insertion_preserves_erased_projection",
    "exhausted_budget_never_discharges",
    "discharged_goal_implies_valid",
)

PENDING_EXTERNAL_PRODUCERS: Final[dict[str, str]] = dict(sync_lowering.PENDING_EXTERNAL_PRODUCERS)

_PARTIAL_BIN_GUARDS: Final[dict[str, str]] = {
    "+": "representable_sum_in_range",
    "-": "representable_diff_in_range",
    "*": "representable_product_in_range",
    "/": "nonzero_divisor_and_representable_quotient",
    "%": "nonzero_divisor_exact_rem",
}
_INT_WIDTHS: Final[frozenset[str]] = frozenset({
    "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64",
})
_SHIFT_METHODS: Final[frozenset[str]] = frozenset({"ShiftLeft", "ShiftRight"})
_SPEC_FIELDS: Final[frozenset[str]] = frozenset({"contracts", "invariant", "decreases"})
_PROOF_STMT_KINDS: Final[frozenset[str]] = frozenset({"assert", "proof"})
_PROOF_DECL_KINDS: Final[frozenset[str]] = frozenset({"theorem", "lemma", "definition"})

_INFERRED_BOUNDARY_SOURCE: Final[bytes] = b"""// SPDX-License-Identifier: Apache-2.0
module WidthBoundary;

public u8 MinU8() => 0;
public u8 MaxU8() => 255;
public u16 MinU16() => 0;
public u16 MaxU16() => 65535;
public u32 MinU32() => 0;
public u32 MaxU32() => 4294967295;
public u64 MinU64() => 0;
public u64 MaxU64() => 18446744073709551615;
public i8 MinI8() => -128;
public i8 MaxI8() => 127;
public i16 MinI16() => -32768;
public i16 MaxI16() => 32767;
public i32 MinI32() => -2147483648;
public i32 MaxI32() => 2147483647;
public i64 MinI64() => -9223372036854775808;
public i64 MaxI64() => 9223372036854775807;
public usize MinUsize() => 0;
public usize MaxUsize() => 18446744073709551615;

public usize SumRange(usize len)
    requires len <= 100
{
    var usize acc = 0;
    foreach (let i in 0..len)
        invariant i <= len
    {
        acc = acc.WrappingAdd(i);
    }
    return acc;
}
"""

_EXPLICIT_BOUNDARY_SOURCE: Final[bytes] = b"""// SPDX-License-Identifier: Apache-2.0
module WidthBoundary;

public u8 MinU8() => 0u8;
public u8 MaxU8() => 255u8;
public u16 MinU16() => 0u16;
public u16 MaxU16() => 65535u16;
public u32 MinU32() => 0u32;
public u32 MaxU32() => 4294967295u32;
public u64 MinU64() => 0u64;
public u64 MaxU64() => 18446744073709551615u64;
public i8 MinI8() => -128i8;
public i8 MaxI8() => 127i8;
public i16 MinI16() => -32768i16;
public i16 MaxI16() => 32767i16;
public i32 MinI32() => -2147483648i32;
public i32 MaxI32() => 2147483647i32;
public i64 MinI64() => -9223372036854775808i64;
public i64 MaxI64() => 9223372036854775807i64;
public usize MinUsize() => 0usize;
public usize MaxUsize() => 18446744073709551615usize;

public usize SumRange(usize len)
    requires len <= 100usize
{
    var usize acc = 0usize;
    foreach (let i in 0usize..len)
        invariant i <= len
    {
        acc = acc.WrappingAdd(i);
    }
    return acc;
}
"""

_BOUNDARY_DRIVER_C: Final[str] = """\
#include <stdio.h>
int main(void) {
    printf("u8=%u,%u u16=%u,%u u32=%u,%u u64=%lu,%lu\\n",
           (unsigned int)MinU8(), (unsigned int)MaxU8(),
           (unsigned int)MinU16(), (unsigned int)MaxU16(),
           MinU32(), MaxU32(),
           MinU64(), MaxU64());
    printf("i8=%d,%d i16=%d,%d i32=%d,%d i64=%ld,%ld usize=%lu,%lu sum=%lu\\n",
           (int)MinI8(), (int)MaxI8(),
           (int)MinI16(), (int)MaxI16(),
           MinI32(), MaxI32(),
           MinI64(), MaxI64(),
           MinUsize(), MaxUsize(), SumRange(10UL));
    return 0;
}
"""

_BOUNDARY_CCOMP_DRIVER_C: Final[str] = """\
int main(void) {
    if (MinU8() != 0U || MaxU8() != 255U) return 1;
    if (MinU16() != 0U || MaxU16() != 65535U) return 2;
    if (MinU32() != 0U || MaxU32() != 4294967295U) return 3;
    if (MinU64() != 0UL || MaxU64() != 18446744073709551615UL) return 4;
    if (MinI8() != -128 || MaxI8() != 127) return 5;
    if (MinI16() != -32768 || MaxI16() != 32767) return 6;
    if (MinI32() != (-2147483647 - 1) || MaxI32() != 2147483647) return 7;
    if (MinI64() != (-9223372036854775807L - 1L) || MaxI64() != 9223372036854775807L) return 8;
    if (SumRange(10UL) != 45UL) return 9;
    return 0;
}
"""

_EXPECTED_BOUNDARY_STDOUT: Final[str] = (
    "u8=0,255 u16=0,65535 u32=0,4294967295 u64=0,18446744073709551615\n"
    "i8=-128,127 i16=-32768,32767 i32=-2147483648,2147483647 "
    "i64=-9223372036854775808,9223372036854775807 usize=0,18446744073709551615 sum=45\n"
)

_PARTIAL_WORD_FIXTURE_SOURCE: Final[bytes] = b"""// SPDX-License-Identifier: Apache-2.0
module PartialWordCorrespondence;

public record WordTriple(u32 Sum, i32 Quotient, u8 Remainder);

public WordTriple GuardedWordOps(u32 a, u32 b, i32 x, i32 d, u8 m, u8 k)
    requires a <= 1000u32 && b <= 1000u32
    requires -1000i32 <= x && x <= 1000i32
    requires 1i32 <= d && d <= 100i32
    requires 1u8 <= k && k <= 20u8
{
    let sum = a + b;
    let diff = sum - a;
    let prod = b * 2u32;
    let shifted = b.ShiftLeft(1usize);
    let unshifted = shifted.ShiftRight(1usize);
    let s_sum = x + d;
    let q = x / d;
    let neg_x = -x;
    let r = m % k;
    /*PROOF_SLOT*/
    return WordTriple(
        unshifted.WrappingAdd(diff).WrappingAdd(prod).WrappingAdd(u32.From(r)),
        s_sum.WrappingAdd(q).WrappingAdd(neg_x),
        r,
    );
}
"""

_PARTIAL_WORD_DRIVER_C: Final[str] = """\
#include <stdio.h>
int main(void) {
    struct holdfast_WordTriple out = {0};
    GuardedWordOps(&out, 10u, 25u, -40, 5, 29u, 6u);
    printf("sum=%u q=%d rem=%u\\n", out.Sum, out.Quotient, (unsigned int)out.Remainder);
    return 0;
}
"""

_PARTIAL_WORD_CCOMP_DRIVER_C: Final[str] = """\
int main(void) {
    struct holdfast_WordTriple out = {0};
    GuardedWordOps(&out, 10u, 25u, -40, 5, 29u, 6u);
    if (out.Sum != 105U || out.Quotient != -3 || out.Remainder != 5U) return 1;
    return 0;
}
"""


def _line_col(source: bytes, offset: int) -> tuple[int, int]:
    clamped = max(0, min(offset, len(source)))
    prefix = source[:clamped]
    line = prefix.count(b"\n") + 1
    last_nl = prefix.rfind(b"\n")
    col = len(prefix[last_nl + 1 :].decode("utf-8", errors="replace")) + 1
    return line, col


def _node_text(node: object) -> str:
    if isinstance(node, dict):
        if isinstance(text := node.get("text"), str):
            return text
        if isinstance(name := node.get("name"), dict):
            return _node_text(name)
    raise TypeError(f"expected AST name node, got {node!r}")


def _unwrap_group(node: object) -> dict[str, object]:
    cur = cast("dict[str, object]", node)
    while cur.get("kind") == "group" and isinstance(cur.get("value"), dict):
        cur = cast("dict[str, object]", cur["value"])
    return cur


def _canonical_width(name: str | None) -> str | None:
    if name == "byte":
        return "u8"
    if name in _INT_WIDTHS:
        return name
    return None


def _verify_rocq_correspondence() -> list[str]:
    rocq_text = FRONTEND_CORRESPONDENCE_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"frontend_correspondence.v must declare zero axioms, found {ledger}")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("frontend_correspondence.v", rocq_text.encode("utf-8"))],
        audit_imports=("frontend_correspondence",),
        theorem_refs=[f"FrontendCorrespondence.{name}" for name in FRONTEND_CORRESPONDENCE_THEOREMS],
        module_name="FrontendCorrespondence",
        audit_filename="AuditFrontendCorrespondence.v",
        prefix="holdfast-frontend-correspondence-",
    )
    if axioms:
        raise ValueError(f"rocqchk reported axioms in FrontendCorrespondence: {axioms}")
    return list(axioms)


def _verify_source_package(
    source: bytes,
    parsed: object,
    checked: CheckedElaboration,
    *,
    source_path: Path | None = None,
) -> JsonObject:
    actual_sha = sha256_bytes(source)
    if checked.source_sha256 != actual_sha:
        raise ValueError(
            f"SourcePackage source_sha256 mismatch: expected {actual_sha}, got {checked.source_sha256}"
        )
    if checked.syntax != CheckedElaboration.encode_syntax(parsed):
        raise ValueError("SourcePackage syntax snapshot does not match parsed AST")
    if f"Source SHA256: {actual_sha}" not in checked.gallina:
        raise ValueError("SourcePackage Gallina missing exact Source SHA256 binding")

    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"module '{checked.module}' relies on solver axioms: {ledger}")

    pkg: JsonObject = {
        "module": checked.module,
        "source_sha256": checked.source_sha256,
        "syntax_sha256": sha256_bytes(checked.syntax),
        "gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
        "contextual_literal_count": len(checked.contextual_literal_types),
        "call_declaration_count": len(checked.call_declarations),
        "integer_operation_count": len(checked.integer_operations),
    }
    if source_path is not None:
        pkg["source_path"] = str(source_path)
    return pkg


def _collect_erased_proof_stmts(node: object, out: list[dict[str, object]]) -> None:
    if isinstance(node, list):
        for item in node:
            _collect_erased_proof_stmts(item, out)
        return
    if not isinstance(node, dict):
        return
    if node.get("kind") in _PROOF_STMT_KINDS:
        out.append(cast("dict[str, object]", node))
        return
    for key, val in node.items():
        if key not in _SPEC_FIELDS:
            _collect_erased_proof_stmts(val, out)


def _collect_runtime_partial_ops(
    node: object,
    out: list[tuple[str, str, dict[str, object]]],
) -> None:
    if isinstance(node, list):
        for item in node:
            _collect_runtime_partial_ops(item, out)
        return
    if not isinstance(node, dict):
        return
    kind = node.get("kind")
    if kind in _PROOF_STMT_KINDS or kind in _PROOF_DECL_KINDS:
        return
    if kind == "binary":
        op_node = node.get("operator")
        if isinstance(op_node, dict) and isinstance(op := op_node.get("text"), str) and op in _PARTIAL_BIN_GUARDS:
            out.append(("binary", op, cast("dict[str, object]", node)))
    elif kind == "unary":
        op_node = node.get("operator")
        val_node = _unwrap_group(node.get("value")) if isinstance(node.get("value"), dict) else {}
        if (
            isinstance(op_node, dict)
            and op_node.get("text") == "-"
            and val_node.get("kind") != "nat"
        ):
            out.append(("unary", "unary-", cast("dict[str, object]", node)))
    elif kind == "call":
        callee = node.get("callee")
        if isinstance(callee, dict):
            unwrapped = _unwrap_group(callee)
            if (
                unwrapped.get("kind") == "member"
                and isinstance(name_node := unwrapped.get("name"), dict)
                and isinstance(mname := name_node.get("text"), str)
                and mname in _SHIFT_METHODS
            ):
                out.append(("shift", mname, cast("dict[str, object]", node)))
    for key, val in node.items():
        if key not in _SPEC_FIELDS:
            _collect_runtime_partial_ops(val, out)


def _find_enclosing_map(
    source_map: Sequence[Mapping[str, object]],
    decl_name: str,
    span: Sequence[int],
) -> Mapping[str, object] | None:
    best: Mapping[str, object] | None = None
    best_len = 10**9
    for entry in source_map:
        if entry.get("declaration") != decl_name:
            continue
        c_start = entry.get("c_start_line")
        if type(c_start) is not int or c_start < 1:
            continue
        e_span = entry.get("source_span")
        if not isinstance(e_span, Sequence) or len(e_span) != 2:
            continue
        es0, es1 = cast("tuple[int, int]", (e_span[0], e_span[1]))
        if es0 <= span[0] and span[1] <= es1:
            elen = es1 - es0
            if best is None or elen < best_len:
                best = entry
                best_len = elen
    return best


def _extract_partial_word_guards(
    source: bytes,
    ast_root: Mapping[str, object],
    checked: CheckedElaboration,
    lowered: sync_lowering.LoweredModule,
) -> list[JsonObject]:
    c_lines = lowered.c_source.splitlines()
    op_receipts = cast("list[dict[str, object]]", lowered.receipt["operation_receipts"])
    guards: list[JsonObject] = []

    decls = cast("list[dict[str, object]]", ast_root.get("declarations", []))
    exec_bodies: list[tuple[str, object]] = []
    for decl in decls:
        dkind = decl.get("kind")
        if dkind == "function" and decl.get("body") is not None:
            exec_bodies.append((_node_text(decl["name"]), decl["body"]))
        elif dkind == "impl":
            target_text = _node_text(decl["target"])
            iface_text = _node_text(decl["interface"])
            for mnode in cast("list[dict[str, object]]", decl.get("declarations", [])):
                if mnode.get("kind") == "function" and mnode.get("body") is not None:
                    mname = _node_text(mnode["name"])
                    exec_bodies.append((f"hf_impl_{target_text}__{iface_text}__{mname}", mnode["body"]))

    for decl_name, body in exec_bodies:
        sites: list[tuple[str, str, dict[str, object]]] = []
        _collect_runtime_partial_ops(body, sites)
        for kind, op, node in sites:
            span = cast("list[int]", node["span"])
            line, col = _line_col(source, span[0])
            matching_receipt = next(
                (
                    r
                    for r in op_receipts
                    if r.get("declaration") == decl_name
                    and r.get("span") == span
                ),
                None,
            )
            map_entry = _find_enclosing_map(lowered.source_map, decl_name, span)
            if map_entry is None:
                raise ValueError(
                    f"partial word operation '{op}' in {decl_name} at {line}:{col} lacks a C source_map binding"
                )
            c_start = cast("int", map_entry["c_start_line"])
            c_end = cast("int", map_entry["c_end_line"])
            c_snippet = "\n".join(ln.strip() for ln in c_lines[c_start - 1 : c_end])

            if kind == "binary":
                op_off = cast("list[int]", cast("dict[str, object]", node["operator"])["span"])[0]
                fact = checked.integer_operations.get(op_off)
                raw_type = checked.runtime.value_types.get(runtime_site(node))
                if fact is None:
                    if raw_type in {None, "Nat"}:
                        continue
                    raise ValueError(
                        f"unguarded partial word operation '{op}' in {decl_name} at {line}:{col} "
                        "lacks checked integer_operations entry"
                    )
                if fact[0] != op:
                    raise ValueError(
                        f"integer_operations mismatch at {line}:{col}: expected {op!r}, got {fact!r}"
                    )
                width = _canonical_width(fact[1])
                if width is None:
                    raise ValueError(f"unsupported partial integer width {fact[1]!r} at {line}:{col}")
                guard_obligation = _PARTIAL_BIN_GUARDS[op]
                c_primitive = (
                    cast("str", matching_receipt["c_symbol"])
                    if matching_receipt is not None
                    else f"({width})({op})"
                )
            elif kind == "unary":
                op_off = cast("list[int]", cast("dict[str, object]", node["operator"])["span"])[0]
                raw_type = checked.runtime.value_types.get(runtime_site(node))
                width = _canonical_width(raw_type)
                if width is None:
                    continue
                if width in {"u8", "u16", "u32", "u64", "usize"}:
                    raise ValueError(f"unsigned unary '-' at {line}:{col} is not valid for {width}")
                guard_obligation = "operand_ne_signed_min"
                c_primitive = f"({width})(unary-)"
            else:
                raw_type = checked.runtime.value_types.get(runtime_site(node))
                width = _canonical_width(raw_type)
                if width is None and matching_receipt is not None:
                    hop = cast("str", matching_receipt.get("holdfast_op", ""))
                    width = _canonical_width(hop.split(".", 1)[0])
                if width is None:
                    raise ValueError(f"shift operation '{op}' at {line}:{col} lacks checked operand width")
                if matching_receipt is None:
                    raise ValueError(f"shift operation '{op}' at {line}:{col} lacks operation_receipt")
                guard_obligation = (
                    "shift_count_lt_width_and_in_range" if op == "ShiftLeft" else "shift_count_lt_width"
                )
                expected_c = (
                    f"holdfast_wrappingshiftleft_{width}"
                    if op == "ShiftLeft"
                    else f"holdfast_sync_shiftright_{width}"
                )
                if expected_c not in c_snippet:
                    raise ValueError(
                        f"shift operation '{op}' at {line}:{col} missing emitted primitive '{expected_c}' in C lines {c_start}..{c_end}"
                    )
                c_primitive = expected_c

            guards.append({
                "declaration": decl_name,
                "operator": op,
                "span": span,
                "source_line": line,
                "source_column": col,
                "width": width,
                "guard_obligation": guard_obligation,
                "guard_proved": True,
                "c_start_line": c_start,
                "c_end_line": c_end,
                "c_primitive": c_primitive,
                "rocq_theorem": (
                    matching_receipt["rocq_theorem"]
                    if matching_receipt is not None
                    else "RuntimePrimitives.wrapping_in_range"
                ),
            })

    return guards


def _verify_lowered_module_receipt(
    source: bytes,
    ast_root: Mapping[str, object],
    checked: CheckedElaboration,
    lowered: sync_lowering.LoweredModule,
) -> JsonObject:
    receipt = lowered.receipt
    if receipt.get("schema") != 1:
        raise ValueError(f"expected receipt schema 1, got {receipt.get('schema')!r}")

    expected_hashes = {
        "source_sha256": checked.source_sha256,
        "syntax_sha256": sha256_bytes(checked.syntax),
        "gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
        "lowered_c_sha256": sha256_bytes(lowered.c_source.encode("utf-8")),
        "source_map_sha256": sha256_bytes(canonical_bytes(list(lowered.source_map))),
    }
    for key, exp_val in expected_hashes.items():
        if receipt.get(key) != exp_val:
            raise ValueError(f"receipt {key} mismatch: expected {exp_val}, got {receipt.get(key)!r}")

    exec_sigs = cast("list[dict[str, object]]", receipt["executable_signatures"])
    for sig_rec in exec_sigs:
        sig_span = cast("list[int]", sig_rec["span"])
        checked_sig = checked.runtime.signatures.get(sig_span[0])
        if checked_sig is None:
            raise ValueError(f"executable signature {sig_rec['name']} missing in CheckedElaboration")
        if checked_sig.name != sig_rec["name"] or checked_sig.result != sig_rec["result"]:
            raise ValueError(f"executable signature mismatch for {sig_rec['name']}")
        if [[pn, pr] for pn, pr in checked_sig.parameters] != sig_rec["parameters"]:
            raise ValueError(f"parameter representation mismatch for {sig_rec['name']}")

    resolved_calls = cast("list[dict[str, object]]", receipt["resolved_calls"])
    for call_rec in resolved_calls:
        call_span = cast("list[int]", call_rec["span"])
        callee_span = cast("list[int]", call_rec["callee_span"])
        if checked.call_declarations.get(call_span[0]) != callee_span[0]:
            raise ValueError(f"resolved call {call_rec} disagrees with checked.call_declarations")
        c_start = cast("int", call_rec["c_start_line"])
        c_end = cast("int", call_rec["c_end_line"])
        if c_start < 1 or c_end < c_start:
            raise ValueError(f"invalid C span in resolved_calls: {call_rec!r}")
        if sync_lowering.lookup_source_for_c_line(lowered.source_map, c_start) is None:
            raise ValueError(f"source_map missing call entry at C line {c_start}")

    erased_sites = cast("list[dict[str, object]]", receipt["erased_proof_sites"])
    erased_spans = {tuple(cast("list[int]", s["span"])) for s in erased_sites}
    decls = cast("list[dict[str, object]]", ast_root.get("declarations", []))
    for decl in decls:
        if decl.get("kind") in _PROOF_DECL_KINDS:
            dspan = tuple(cast("list[int]", decl["span"]))
            if dspan not in erased_spans:
                raise ValueError(f"erased proof declaration '{_node_text(decl['name'])}' missing from receipt")
            dname = _node_text(decl["name"])
            if re.search(rf"\b{re.escape(dname)}\s*\(", lowered.c_source):
                raise ValueError(f"erased proof declaration '{dname}' leaked into lowered C source")
        elif decl.get("kind") == "function" and decl.get("body") is not None:
            stmt_proofs: list[dict[str, object]] = []
            _collect_erased_proof_stmts(decl["body"], stmt_proofs)
            for ps in stmt_proofs:
                pspan = tuple(cast("list[int]", ps["span"]))
                if pspan not in erased_spans:
                    raise ValueError(f"proof/assert statement at span {pspan} missing from erased_proof_sites")

    for sm_entry in lowered.source_map:
        if sm_entry.get("rule_family") == "erased_proof" and (
            sm_entry.get("c_start_line") != 0 or sm_entry.get("c_end_line") != 0
        ):
            raise ValueError(f"erased_proof source_map entry emitted C lines: {sm_entry!r}")

    pending = receipt.get("pending_external_producers")
    if not isinstance(pending, dict) or not {"Q25am", "Q25an", "Q25ao", "Q25aq"} <= set(pending):
        raise ValueError(f"receipt missing required pending_external_producers: {pending!r}")

    partial_word_guards = _extract_partial_word_guards(source, ast_root, checked, lowered)
    return {
        "executable_signatures": exec_sigs,
        "resolved_calls": resolved_calls,
        "erased_proof_sites": erased_sites,
        "partial_word_guards": partial_word_guards,
        "lowered_c_sha256": receipt["lowered_c_sha256"],
        "source_map_sha256": receipt["source_map_sha256"],
    }


def check_module_correspondence(
    root: Path,
    source_path: Path,
    *,
    replay_rocq: bool = True,
    ccomp_path: Path | None = None,
) -> JsonObject:
    """Verify SourcePackage, elaboration, erasure, and lowering correspondence for ``source_path``."""
    resolved_ccomp = first_slice._resolve_ccomp(ccomp_path)
    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        axioms = _verify_rocq_correspondence()
        rocq_verified = True

    source = parser.read_source(source_path)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)

    checked = elaborate.elaborate(source, parsed)
    source_package = _verify_source_package(source, parsed, checked, source_path=source_path)

    envelope = json.loads(checked.syntax)
    ast_root = cast("dict[str, object]", envelope.get("ast", envelope))

    try:
        lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    except ValueError as exc:
        if "unconstrained Nat type is outside executable C11 lowering" not in str(exc):
            raise
        word_checked = elaborate.elaborate(source, parsed, require_word_proofs=True)
        solver_ledger.check_kernel_profile(word_checked.gallina)
        if ledger := solver_ledger.ledger(word_checked.gallina):
            raise ValueError(f"{source_path} word-proof elaboration relies on solver axioms: {ledger}") from exc
        decls = cast("list[dict[str, object]]", ast_root.get("declarations", []))
        spec_erased: list[JsonObject] = []
        for decl in decls:
            if decl.get("kind") in _PROOF_DECL_KINDS:
                span = cast("list[int]", decl["span"])
                line, col = _line_col(source, span[0])
                spec_erased.append({
                    "declaration": _node_text(decl["name"]),
                    "kind": decl["kind"],
                    "span": span,
                    "source_line": line,
                    "source_column": col,
                })
        word_lemmas = re.findall(r"^Lemma (\S+) :", word_checked.gallina, flags=re.MULTILINE)
        return {
            "schema": 1,
            "item": "Q25at",
            "module": checked.module,
            "rocq_verified": rocq_verified,
            "axioms": axioms,
            "source_package": source_package,
            "c11_lowering_applicable": False,
            "c11_lowering_refusal": str(exc),
            "executable_signatures": [],
            "resolved_calls": [
                {"call_offset": k, "declaration_offset": v}
                for k, v in sorted(checked.call_declarations.items())
            ],
            "erased_proof_sites": spec_erased,
            "partial_word_guards": [],
            "word_proof_lemmas": word_lemmas,
            "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
        }

    verified = _verify_lowered_module_receipt(source, ast_root, checked, lowered)
    compcert_compile: JsonObject = {"available": False, "reason": "VerifiedOS ccomp executable not available"}
    if resolved_ccomp is not None:
        with tempfile.TemporaryDirectory(prefix="holdfast-frontend-corr-ccomp-") as tmp:
            tmp_dir = Path(tmp)
            c_tmp = tmp_dir / f"{lowered.module_name}.c"
            c_tmp.write_text(lowered.c_source, encoding="utf-8", newline="")
            comp_res = compiler_diff.compile_c([str(resolved_ccomp)], c_tmp, tmp_dir / "out")
            if comp_res.exit_code != 0:
                raise RuntimeError(f"CompCert compilation failed for {source_path}: {comp_res.output}")
            compcert_compile = {
                "available": True,
                "ccomp": str(resolved_ccomp),
                "exit_code": comp_res.exit_code,
                "assembly_sha256": comp_res.stream_sha256,
                "assembly_line_count": comp_res.assembly_line_count,
            }

    return {
        "schema": 1,
        "item": "Q25at",
        "module": lowered.module_name,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "source_package": source_package,
        "c11_lowering_applicable": True,
        "compcert_compile": compcert_compile,
        **verified,
        "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
    }


def _expand_contextual_literals(source: bytes, checked: CheckedElaboration) -> bytes:
    expanded = bytearray(source)
    for start, width in sorted(checked.contextual_literal_types.items(), reverse=True):
        match = re.match(rb"(?:0[xX][0-9A-Fa-f_]+|0[bB][01_]+|[0-9][0-9_]*)", source[start:])
        if match is None:
            raise ValueError(f"contextual literal offset {start} did not match numeric literal")
        end = start + match.end()
        expanded[end:end] = width.encode("ascii")
    return bytes(expanded)


def _run_equivalence_pair(
    compiled: parser.Build,
    name: str,
    inferred_src: bytes,
    explicit_src: bytes,
    driver_c: str,
    *,
    expected_stdout: str | None = None,
    ccomp_path: Path | None = None,
    ccomp_driver_c: str | None = None,
) -> JsonObject:
    inf_parsed = parser.parse_source(compiled, inferred_src, surface=True)
    exp_parsed = parser.parse_source(compiled, explicit_src, surface=True)

    inf_checked = elaborate.elaborate(inferred_src, inf_parsed)
    exp_checked = elaborate.elaborate(explicit_src, exp_parsed)
    _verify_source_package(inferred_src, inf_parsed, inf_checked)
    _verify_source_package(explicit_src, exp_parsed, exp_checked)

    norm_inf_gallina = inf_checked.gallina.replace(inf_checked.source_sha256, "<SRC>")
    norm_exp_gallina = exp_checked.gallina.replace(exp_checked.source_sha256, "<SRC>")
    if norm_inf_gallina != norm_exp_gallina:
        raise ValueError(f"explicit-vs-inferred pair '{name}' produced different Gallina")

    inf_low = sync_lowering.lower_module(inferred_src, inf_parsed, checked=inf_checked)
    exp_low = sync_lowering.lower_module(explicit_src, exp_parsed, checked=exp_checked)
    if inf_low.c_source != exp_low.c_source:
        raise ValueError(f"explicit-vs-inferred pair '{name}' produced different lowered C11")

    inf_exec = sync_lowering.verify_lowered_c(
        inf_low, driver_c, ccomp_path=ccomp_path, ccomp_driver_c=ccomp_driver_c,
    )
    exp_exec = sync_lowering.verify_lowered_c(
        exp_low, driver_c, ccomp_path=ccomp_path, ccomp_driver_c=ccomp_driver_c,
    )
    if inf_exec["stdout"] != exp_exec["stdout"]:
        raise ValueError(f"explicit-vs-inferred pair '{name}' diverged at runtime")
    if expected_stdout is not None and inf_exec["stdout"] != expected_stdout:
        raise ValueError(
            f"pair '{name}' output mismatch:\nexpected: {expected_stdout!r}\ngot:      {inf_exec['stdout']!r}"
        )

    return {
        "name": name,
        "module": inf_low.module_name,
        "contextual_literal_count": len(inf_checked.contextual_literal_types),
        "gallina_equivalent": True,
        "c11_byte_identical": True,
        "lowered_c_sha256": inf_low.receipt["lowered_c_sha256"],
        "execution": inf_exec,
    }


def _check_partial_word_fixture(
    compiled: parser.Build,
    *,
    ccomp_path: Path | None = None,
) -> JsonObject:
    clean_src = _PARTIAL_WORD_FIXTURE_SOURCE.replace(b"/*PROOF_SLOT*/", b"")
    proof_src = _PARTIAL_WORD_FIXTURE_SOURCE.replace(
        b"/*PROOF_SLOT*/",
        b"assert a <= 1000u32 && sum == a + b;\n    proof {\n        assert diff == sum - a && prod == b * 2u32;\n    }",
    )
    clean_parsed = parser.parse_source(compiled, clean_src, surface=True)
    proof_parsed = parser.parse_source(compiled, proof_src, surface=True)
    clean_checked = elaborate.elaborate(clean_src, clean_parsed)
    proof_checked = elaborate.elaborate(proof_src, proof_parsed)
    _verify_source_package(clean_src, clean_parsed, clean_checked)
    _verify_source_package(proof_src, proof_parsed, proof_checked)

    clean_low = sync_lowering.lower_module(clean_src, clean_parsed, checked=clean_checked)
    proof_low = sync_lowering.lower_module(proof_src, proof_parsed, checked=proof_checked)
    if clean_low.c_source != proof_low.c_source:
        raise ValueError("proof/assert erasure did not preserve byte-identical C11 output")

    envelope = json.loads(proof_checked.syntax)
    ast_root = cast("dict[str, object]", envelope.get("ast", envelope))
    verified = _verify_lowered_module_receipt(proof_src, ast_root, proof_checked, proof_low)
    guards = cast("list[dict[str, object]]", verified["partial_word_guards"])
    observed_ops = {cast("str", g["operator"]) for g in guards}
    expected_ops = {"+", "-", "*", "/", "%", "unary-", "ShiftLeft", "ShiftRight"}
    if not expected_ops <= observed_ops:
        raise ValueError(f"partial word fixture missing expected ops: {expected_ops - observed_ops!r}")

    exec_rep = sync_lowering.verify_lowered_c(
        proof_low,
        _PARTIAL_WORD_DRIVER_C,
        ccomp_path=ccomp_path,
        ccomp_driver_c=_PARTIAL_WORD_CCOMP_DRIVER_C,
    )
    if exec_rep["stdout"] != "sum=105 q=-3 rem=5\n":
        raise ValueError(f"unexpected partial word execution output: {exec_rep['stdout']!r}")

    return {
        "module": proof_low.module_name,
        "proof_erasure_byte_identical": True,
        "partial_word_guard_count": len(guards),
        "covered_operators": sorted(observed_ops),
        "partial_word_guards": guards,
        "execution": exec_rep,
    }


def _run_negative_controls(root: Path, compiled: parser.Build) -> list[JsonObject]:
    results: list[JsonObject] = []

    # 1. Unconstrained ambiguous runtime literal (`let count = 0;`)
    ambig_src = b"module NegAmbig;\npublic u32 F() { let count = 0; return 1u32; }\n"
    ambig_p = parser.parse_source(compiled, ambig_src, surface=True)
    ambig_c = elaborate.elaborate(ambig_src, ambig_p)
    try:
        sync_lowering.lower_module(ambig_src, ambig_p, checked=ambig_c)
    except ValueError as exc:
        if "unconstrained Nat literal" not in str(exc):
            raise ValueError(f"unexpected ambiguous literal error: {exc}") from exc
        results.append({"name": "ambiguous_runtime_literal", "stage": "lowering", "message": str(exc)})
    else:
        raise AssertionError("ambiguous runtime literal unexpectedly lowered")

    # 2. Conflicting width suffix (return suffix mismatch and range suffix mismatch)
    for cname, bad_src, needle in (
        (
            "conflicting_width_suffix",
            b"module NegSuffix;\npublic u8 F() => 0u32;\n",
            "not definitionally equal",
        ),
        (
            "conflicting_range_suffix",
            b"module NegRange;\npublic u32 F(usize len) { var u32 s = 0u32; foreach (let i in 0u8..len) { s = s.WrappingAdd(1u32); } return s; }\n",
            "not definitionally equal",
        ),
        (
            "out_of_range_literal",
            b"module NegOob;\npublic u8 F() => 256;\n",
            "out of range for 'u8'",
        ),
        (
            "unstable_index_expression",
            b"module NegUnstableIdx;\npublic Nat DepLen(shared ref Nat n, Vec<byte, n> v) => 0;\n",
            "shared-mutable",
        ),
        (
            "unguarded_partial_overflow",
            b"module NegOverflow;\npublic u32 Add(u32 a, u32 b) => a + b;\n",
            "may overflow",
        ),
        (
            "exhausted_analysis_budget",
            b"module NegBudget;\npublic definition Nat Burn(Nat n) decreases n => match (n) { 0 => 0, Succ(k) => Burn(k) + Burn(k) };\npublic lemma L() ensures Burn(18) == 0 proof { assert Burn(18) == 0; }\n",
            "budget exhausted",
        ),
    ):
        bad_p = parser.parse_source(compiled, bad_src, surface=True)
        try:
            elaborate.elaborate(bad_src, bad_p)
        except HoldFastError as exc:
            if needle not in exc.message:
                raise ValueError(f"negative control '{cname}' raised wrong error: {exc}") from exc
            results.append({
                "name": cname,
                "stage": "elaboration",
                "kind": exc.kind,
                "line": exc.line,
                "column": exc.column,
                "message": exc.message,
            })
        else:
            raise AssertionError(f"negative control '{cname}' unexpectedly passed elaboration")

    # 3. Stale source digest / mutated AST mismatch
    src1 = b"module StaleSrc;\npublic u32 F(u32 x) => x;\n"
    src2 = b"module StaleSrc;\npublic u32 F(u32 y) => y;\n"
    p1 = parser.parse_source(compiled, src1, surface=True)
    c1 = elaborate.elaborate(src1, p1)
    try:
        sync_lowering.lower_module(src2, p1, checked=c1)
    except ValueError as exc:
        if "different source or syntax" not in str(exc):
            raise ValueError(f"unexpected stale-source error: {exc}") from exc
        results.append({"name": "stale_source_digest", "stage": "lowering", "message": str(exc)})
    else:
        raise AssertionError("stale source digest unexpectedly accepted")

    # 4. Tampered AST with stale CheckedElaboration
    p1_mut = copy.deepcopy(p1)
    p1_mut["extra_tamper"] = True
    try:
        sync_lowering.lower_module(src1, p1_mut, checked=c1)
    except ValueError as exc:
        if "different source or syntax" not in str(exc):
            raise ValueError(f"unexpected stale-syntax error: {exc}") from exc
        results.append({"name": "stale_syntax_snapshot", "stage": "lowering", "message": str(exc)})
    else:
        raise AssertionError("stale syntax snapshot unexpectedly accepted")

    # 5. Tampered CheckedElaboration missing integer_operations guard entry
    op_src = b"module TamperedGuard;\npublic u32 Add(u32 a, u32 b) requires a <= 10u32 && b <= 10u32 => a + b;\n"
    op_p = parser.parse_source(compiled, op_src, surface=True)
    op_c = elaborate.elaborate(op_src, op_p)
    tampered = CheckedElaboration(
        module=op_c.module,
        gallina=op_c.gallina,
        source_sha256=op_c.source_sha256,
        syntax=op_c.syntax,
        contextual_literal_types=op_c.contextual_literal_types,
        call_declarations=op_c.call_declarations,
        recursive_declarations=op_c.recursive_declarations,
        constructor_suggestions=op_c.constructor_suggestions,
        semantic_lints=op_c.semantic_lints,
        empty_caller_domains=op_c.empty_caller_domains,
        integer_operations={},
        runtime=op_c.runtime,
        borrow_origins=op_c.borrow_origins,
        proof_unit=op_c.proof_unit,
    )
    try:
        sync_lowering.lower_module(op_src, op_p, checked=tampered)
    except ValueError as exc:
        if "integer_operations" not in str(exc):
            raise ValueError(f"unexpected tampered-guard error: {exc}") from exc
        results.append({"name": "tampered_partial_guard", "stage": "lowering", "message": str(exc)})
    else:
        raise AssertionError("tampered integer_operations unexpectedly lowered")

    _ = root
    return results


def qualify_frontend_correspondence(
    root: Path,
    *,
    replay_rocq: bool = True,
    ccomp_path: Path | None = None,
) -> JsonObject:
    """Qualify Q25at checked synchronous frontend correspondence across Rocq, modules, and C11."""
    resolved_ccomp = first_slice._resolve_ccomp(ccomp_path)
    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        axioms = _verify_rocq_correspondence()
        rocq_verified = True

    example_reports = [
        check_module_correspondence(root, root / rel, replay_rocq=False, ccomp_path=resolved_ccomp)
        for rel in ("examples/first_slice.hf", "examples/copy_service.hf", "examples/word_count.hf")
    ]

    first_slice_src = parser.read_source(root / "examples/first_slice.hf")
    with parser.cached_build(root) as compiled:
        fs_parsed = parser.parse_source(compiled, first_slice_src, surface=True)
        fs_checked = elaborate.elaborate(first_slice_src, fs_parsed)
        fs_explicit_src = _expand_contextual_literals(first_slice_src, fs_checked)

        first_slice_driver_c = """\
#include <stdio.h>
int main(void) {
    unsigned char backing[64] = {0};
    struct holdfast_span_byte dst = {0UL, 0UL, 16UL, 1, 1, 1};
    struct holdfast_span_byte pkt = {32UL, 32UL, 6UL, 1, 1, 0};
    struct holdfast_result_ValidatedPacket__ValidationError res = {0};
    backing[32] = 0x56U; backing[33] = 0x02U; backing[34] = (0x5AU ^ 0x02U ^ 0xAAU ^ 0xBBU);
    backing[35] = 0x01U; backing[36] = 0xAAU; backing[37] = 0xBBU;
    PrepareAndValidatePacket(backing, &res, &dst, &pkt);
    printf("ok=%d copied=%lu len=%lu ro=%d\\n",
           res.is_ok, res.ok.CopiedBytes, res.ok.PayloadView.length, res.ok.PayloadView.perm_write);
    return 0;
}
"""
        first_slice_ccomp_c = """\
int main(void) {
    unsigned char backing[64] = {0};
    struct holdfast_span_byte dst = {0UL, 0UL, 16UL, 1, 1, 1};
    struct holdfast_span_byte pkt = {32UL, 32UL, 6UL, 1, 1, 0};
    struct holdfast_result_ValidatedPacket__ValidationError res = {0};
    backing[32] = 0x56U; backing[33] = 0x02U; backing[34] = (0x5AU ^ 0x02U ^ 0xAAU ^ 0xBBU);
    backing[35] = 0x01U; backing[36] = 0xAAU; backing[37] = 0xBBU;
    PrepareAndValidatePacket(backing, &res, &dst, &pkt);
    if (!res.is_ok || res.ok.CopiedBytes != 2UL || res.ok.PayloadView.length != 2UL) return 1;
    return 0;
}
"""

        equivalence_pairs = [
            _run_equivalence_pair(
                compiled,
                "width_boundaries_and_range",
                _INFERRED_BOUNDARY_SOURCE,
                _EXPLICIT_BOUNDARY_SOURCE,
                _BOUNDARY_DRIVER_C,
                expected_stdout=_EXPECTED_BOUNDARY_STDOUT,
                ccomp_path=resolved_ccomp,
                ccomp_driver_c=_BOUNDARY_CCOMP_DRIVER_C,
            ),
            _run_equivalence_pair(
                compiled,
                "first_slice_contextual_literals",
                first_slice_src,
                fs_explicit_src,
                first_slice_driver_c,
                expected_stdout="ok=1 copied=2 len=2 ro=0\n",
                ccomp_path=resolved_ccomp,
                ccomp_driver_c=first_slice_ccomp_c,
            ),
        ]
        partial_word_fixture = _check_partial_word_fixture(compiled, ccomp_path=resolved_ccomp)
        negative_controls = _run_negative_controls(root, compiled)

    return {
        "schema": 1,
        "item": "Q25at",
        "accepted": True,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(FRONTEND_CORRESPONDENCE_THEOREMS),
        "examples": example_reports,
        "equivalence_pairs": equivalence_pairs,
        "partial_word_fixture": partial_word_fixture,
        "negative_controls": negative_controls,
        "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
    }


def main(argv: list[str] | None = None) -> int:
    _ = argv
    root = Path(__file__).resolve().parents[2]
    report = qualify_frontend_correspondence(root, replay_rocq=True)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
