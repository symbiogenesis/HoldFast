# SPDX-License-Identifier: Apache-2.0
"""Q25at authored packet validator core extraction and Rocq correspondence binding.

Contract owners:
- [examples/first_slice.hf](../../examples/first_slice.hf)
- [Source package](../../docs/assurance/verification-strategy.md#mechanically-produced-evidence)
- [Q25at](../../PLAN.md#q25at)
- [Q25ao](../../PLAN.md#q25ao)
"""

from __future__ import annotations

import copy
import json
import re
from collections.abc import Mapping, Sequence
from functools import partial
from pathlib import Path
from typing import Final, TypedDict, cast

from toolchain import (
    first_slice,
    gallina_module_name,
    packet_entry,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.ast import HoldFastError
from toolchain.borrow_origins import ResultOutcome, ReturnPath
from toolchain.diagnostic_session import _alpha_normalize_gallina
from toolchain.elaborate_types import CheckedElaboration, RuntimeTyping, _parse_numeric_magnitude
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest

type JsonObject = dict[str, object]
type AstNode = dict[str, object]
type PacketExpression = str | int | tuple[PacketExpression, ...]


class ReturnedView(TypedDict):
    origin: str
    offset: int
    length_binding: str
    read_only: bool
    slice_span: list[int]
    read_only_span: list[int]


class PacketPipeline(TypedDict):
    steps: list[JsonObject]
    return_paths: list[JsonObject]
    scrub_calls: list[JsonObject]
    copy_sites: list[JsonObject]
    framing_sites: list[JsonObject]
    framing_program: dict[str, int]
    header_sites: list[JsonObject]
    header_program: dict[str, int]
    length_sites: list[JsonObject]
    length_program: dict[str, int]
    expected_checksum_offset: int
    returned_view: ReturnedView


TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
PACKET_AUTHORED_CORE_V: Final = TOOLS_DIR / "rocq" / "packet_authored_core.v"
PACKET_SPAN_LAYOUT_V: Final = TOOLS_DIR / "rocq" / "packet_span_layout.v"
EXAMPLE_RELPATH: Final = Path("examples/first_slice.hf")

PACKET_AUTHORED_CORE_THEOREMS: Final[tuple[str, ...]] = (
    "authored_core_matches_five_exits",
    "authored_core_framing_preserves_dst",
    "authored_core_protocol_error_scrubs_work_area",
    "authored_core_protocol_error_scrub_extent",
    "authored_core_accepted_destination_matches_reference",
    "authored_core_accepted_returns_readonly_view",
    "authored_core_returned_view_reads_payload",
    "authored_core_rejected_returns_no_view",
    "authored_core_proof_erasure_preserves_semantics",
    "authored_core_loans_restored_every_exit",
    "authored_core_guard_provenance_complete",
    "swapped_precedence_breaks_correspondence",
    "writable_view_breaks_authority",
    "authored_framing_matches_reference",
    "authored_framing_accepts_disjoint_backing",
    "authored_framing_case_controls",
    "authored_header_matches_reference",
    "authored_header_reads_present_bytes",
    "authored_header_case_controls",
    "authored_length_matches_reference",
    "authored_length_read_present",
    "authored_length_guards_payload_extents",
    "authored_length_case_controls",
    "authored_checksum_matches_reference",
    "authored_checksum_reads_payload_prefix",
    "authored_checksum_reads_present_bytes",
    "authored_checksum_case_controls",
    "authored_copy_case_controls",
    "authored_returned_view_case_controls",
)

PACKET_AUTHORED_BINDING_THEOREMS: Final[tuple[str, ...]] = (
    "binding_erasure_canonical",
    "binding_matches_five_exits",
    "binding_framing_preserves_dst",
    "binding_protocol_error_scrubs_work_area",
    "binding_protocol_error_scrub_extent",
    "binding_accepted_destination_matches_reference",
    "binding_accepted_returns_readonly_view",
    "binding_returned_view_reads_payload",
    "binding_rejected_returns_no_view",
    "binding_loans_restored_every_exit",
    "binding_guards_all_bound",
    "binding_guard_provenance_complete",
    "binding_framing_sites_present",
    "binding_framing_matches_reference",
    "binding_framing_accepts_disjoint_backing",
    "binding_header_matches_reference",
    "binding_header_reads_present_bytes",
    "binding_length_matches_reference",
    "binding_length_read_present",
    "binding_length_guards_payload_extents",
    "binding_checksum_matches_reference",
    "binding_checksum_reads_present_bytes",
    "binding_copy_sites_present",
    "binding_elaborated_execution",
    "binding_elaborated_classifier",
)

PACKET_PREDICATE_SYNTAX_THEOREMS: Final = ("binding_parses_authored_predicates", "binding_parses_authored_guard_inputs")
PACKET_GUARD_SITE_THEOREMS: Final = (
    "binding_guard_source_sites", "binding_guard_word_equations", "binding_guard_nonoverflow",
)
PACKET_DESTINATION_WRITE_SYNTAX_THEOREMS: Final = ("binding_parses_authored_destination_writes",)
PACKET_RETURN_SYNTAX_THEOREMS: Final = ("binding_parses_authored_returns",)
PACKET_HELPER_SYNTAX_THEOREMS: Final = ("binding_parses_authored_helpers",)
PACKET_VALIDATOR_BODY_SYNTAX_THEOREMS: Final = ("binding_parses_authored_validator_body",)
PACKET_DECLARATION_SYNTAX_THEOREMS: Final = ("binding_parses_packet_declarations",)
PACKET_CONTRACT_SYNTAX_THEOREMS: Final = ("binding_parses_packet_contracts", "binding_guards_supply_helper_requirements")
PACKET_PACKAGE_THEOREMS: Final = (
    "binding_parses_packet_file", "binding_packet_file_coverage", "binding_parses_outcome_definitions",
    "binding_packet_outcome_equality", "binding_elaborated_outcome", "binding_caller_restoration",
    "binding_reduced_limit_counterexample", "binding_theorem_erasure_coverage",
    "binding_resolves_packet", "binding_typed_packet_erasure", "binding_resolved_execution",
    "binding_retained_resolution", "binding_retained_contract",
    "binding_auxiliary_erasure", "binding_packet_laws", "binding_resource_restoration",
    "binding_successive_packets",
    "binding_typed_file_erasure", "binding_erased_execution", "binding_erased_header",
    "binding_erased_scenarios", "binding_erased_resources", "binding_guarded_resources",
    "binding_stored_result", "binding_entry_scenarios", "binding_reconstructed_packet",
)
PACKET_RECONSTRUCTION_THEOREMS: Final = (
    "PacketTyping.resolve_sound", "PacketTyping.typing_controls",
    "PacketTyping.file_erasure_sound",
    "PacketContract.elaborated_guarantees", "PacketContract.execution_contract",
    "PacketAuxiliary.check_sound", "PacketAuxiliary.auxiliary_controls",
    "PacketAuxiliary.Loop.loop_annotations", "PacketAuxiliary.Loop.loop_controls",
    "PacketAuxiliary.header_execution", "PacketAuxiliary.header_control",
    "PacketLaws.fill_loop_witness", "PacketLaws.scenario_execution", "PacketLaws.view_controls",
    "PacketLaws.span_witnesses", "PacketLaws.packet_witnesses", "PacketLaws.check_sound", "PacketLaws.law_controls",
    "PacketResources.arena_preservation", "PacketResources.resource_restoration", "PacketResources.resource_controls",
    "PacketResources.Stream.prefix_independence", "PacketResources.Stream.successive_packets",
    "PacketResources.Stream.stream_controls",
    "PacketResources.span_classifier", "PacketResources.span_resources", "PacketResources.span_controls",
    "PacketGuardedResources.checked_descriptors", "PacketGuardedResources.resource_inputs",
    "PacketGuardedResources.metadata_refusal", "PacketGuardedResources.metadata_frame",
    "PacketGuardedResources.guarded_execution", "PacketGuardedResources.history_controls",
    "PacketResultStorage.published_fields", "PacketResultStorage.publication_frame",
    "PacketResultStorage.read_view_descriptor", "PacketResultStorage.stored_result", "PacketResultStorage.result_controls",
)
PACKET_OUTCOME_THEOREMS: Final = (
    "checked_outcome_classifier", "checked_outcome_equality", "changed_outcome_refused", "reduced_limit_breaks_equality",
)
PACKET_PROOF_UNITS: Final = (
    "packet_source_correspondence.v", "packet_span_layout.v", "packet_authored_core.v",
    "packet_elaborated_execution.v", "packet_package_syntax.v", "packet_outcome_syntax.v",
    "sync_core.v", "packet_caller.v", "packet_contract.v",
    "packet_auxiliary.v", "packet_laws.v", "packet_resources.v",
    "packet_entry_exclusion.v", "packet_entry_bridge.v", "packet_guarded_resources.v", "packet_result_storage.v",
)

_PACKET_INTERFACE: Final = (
    "ValidationError", "ValidatedPacket", "CopyPacketToDst", "ComputePacketChecksum", "PrepareAndValidatePacket",
)
_OUTCOME_DEFINITIONS: Final = ("SpecPacketChecksum", "SpecPacketOutcome", "SpecPacketValid", "PacketOutcome")

_CANONICAL_RUNTIME_STEPS: Final[tuple[str, ...]] = (
    "StepCheckFraming",
    "StepScrubWorkArea",
    "StepCheckHeader",
    "StepCheckLength",
    "StepCheckChecksum",
    "StepCopyPayload",
    "StepReturnReadOnlyView",
)

_EXPECTED_EXIT_ORDER: Final[tuple[str, ...]] = (
    "FramingShort",
    "BadMagicOrFlags",
    "LengthOutOfBounds",
    "ChecksumRejected",
    "ValidatedPacket",
)

# The [independent packet classifier](../rocq/packet_source_correspondence.v)
# fixes the predicates and the inputs they consume.
_EXPECTED_EXIT_PREDICATES: Final[dict[str, PacketExpression]] = {
    "FramingShort": (
        "||",
        ("||", ("<", ("member", "dst", "Length"), 8), ("<", ("member", "pkt", "Length"), 4)),
        ("!", ("call", ("member", "dst", "Disjoint"), "pkt")),
    ),
    "BadMagicOrFlags": ("||", ("!=", "magic", 0x56), ("!=", "flags", 0x01)),
    "LengthOutOfBounds": (
        "||",
        ("||", (">", "payloadLen", 4), (">", ("+", 4, "payloadLen"), ("member", "pkt", "Length"))),
        (">", ("+", 4, "payloadLen"), ("member", "dst", "Length")),
    ),
    "ChecksumRejected": ("!=", "actualChecksum", "expectedChecksum"),
}

_EXPECTED_PREDICATE_INPUTS: Final[dict[str, PacketExpression]] = {
    "magic": ("index", "pkt", 0),
    "rawLen": ("index", "pkt", 1),
    "expectedChecksum": ("index", "pkt", 2),
    "flags": ("index", "pkt", 3),
    "payloadLen": ("call", ("member", "usize", "From"), "rawLen"),
    "actualChecksum": ("call", "ComputePacketChecksum", ("in", "pkt"), "rawLen", "payloadLen"),
}

_EXPECTED_HEADER_VALUES: Final[tuple[str, ...]] = ("magic", "rawLen", "expectedChecksum", "flags")
_EXPECTED_COPY_CALL: Final[PacketExpression] = (
    "call", "CopyPacketToDst", ("ref", "dst"), ("in", "pkt"), "payloadLen",
)

_HELPER_FUNCTIONS: Final[tuple[str, ...]] = (
    "WritePacket8",
    "CopyPacketToDst",
    "ComputePacketChecksum",
    "PrepareAndValidatePacket",
)

_ERASURE_EXPORTS: Final = (
    "holdfast_d10_WritePacket8", "holdfast_d10_WritePacket8_post_pkt",
    "holdfast_d46_CopyPacketToDst", "holdfast_d46_CopyPacketToDst_post_dst",
    "holdfast_d53_ComputePacketChecksum",
    "holdfast_d54_PrepareAndValidatePacket", "holdfast_d54_PrepareAndValidatePacket_post_dst",
)

_PACKET_ADDITIONS: Final = (
    ("ComputePacketChecksum", "i", 4),
    ("PrepareAndValidatePacket", "payloadLen", 1),
    ("PrepareAndValidatePacket", "payloadLen", 1),
)

_MUTATING_METHODS: Final[frozenset[str]] = frozenset({
    "Fill",
    "Write",
    "CopyPrefix",
    "Restore",
    "Invalidate",
})
_MUTATING_CALLEES: Final[frozenset[str]] = frozenset({
    "WritePacket8",
    "CopyPacketToDst",
    "PrepareAndValidatePacket",
    "PrepareSliceHeader",
})
_PROOF_STMT_KINDS: Final[frozenset[str]] = frozenset({"assert", "proof"})
_PROOF_DECL_KINDS: Final[frozenset[str]] = frozenset({"theorem", "lemma", "definition"})


def _unwrap_group(node: object) -> AstNode:
    cur = cast("AstNode", node)
    while cur.get("kind") in {"group", "argument"}:
        inner = cur.get("value")
        if not isinstance(inner, dict):
            break
        cur = cast("AstNode", inner)
    return cur


def _node_text(node: object) -> str:
    if isinstance(node, dict):
        if isinstance(text := node.get("text"), str):
            return text
        if isinstance(name := node.get("name"), dict):
            return _node_text(name)
    raise ValueError(f"expected AST name node, got {node!r}")


def _expression_shape(value: object) -> PacketExpression:
    node = _unwrap_group(value)
    match node.get("kind"):
        case "name":
            return _node_text(node)
        case "nat":
            return _parse_numeric_magnitude(cast("str", node["value"]))
        case "unary":
            return _node_text(node["operator"]), _expression_shape(node["value"])
        case "binary":
            return _node_text(node["operator"]), _expression_shape(node["left"]), _expression_shape(node["right"])
        case "member":
            return "member", _expression_shape(node["value"]), _node_text(node["name"])
        case "index":
            return "index", _expression_shape(node["value"]), _expression_shape(node["index"])
        case "call":
            arguments = cast("list[AstNode]", node["arguments"])
            if any(arg.get("label") is not None for arg in arguments):
                raise ValueError("packet expression must use positional arguments")
            return "call", _expression_shape(node["callee"]), *map(_expression_shape, arguments)
        case _:
            raise ValueError(f"unsupported packet expression kind {node.get('kind')!r}")


def _decl_map(parsed: Mapping[str, object]) -> dict[str, AstNode]:
    ast_root = cast("Mapping[str, object]", parsed.get("ast", parsed))
    out: dict[str, AstNode] = {}
    for raw in cast("list[object]", ast_root.get("declarations", [])):
        if not isinstance(raw, dict):
            continue
        decl = cast("AstNode", raw)
        name_node = decl.get("name")
        if isinstance(name_node, dict) and isinstance(text := name_node.get("text"), str):
            if text in out:
                raise ValueError(f"duplicate packet declaration {text!r}")
            out[text] = decl
    return out


def _verify_source_package(
    source_bytes: bytes,
    parsed: Mapping[str, object],
    checked: CheckedElaboration,
    lowered_c: str,
) -> JsonObject:
    actual_sha = sha256_bytes(source_bytes)
    if checked.source_sha256 != actual_sha:
        raise ValueError(
            f"SourcePackage source_sha256 mismatch: expected {actual_sha}, got {checked.source_sha256}"
        )
    expected_syntax = CheckedElaboration.encode_syntax(parsed)
    if checked.syntax != expected_syntax:
        raise ValueError("SourcePackage syntax snapshot does not match parsed AST")
    if f"Source SHA256: {actual_sha}" not in checked.gallina:
        raise ValueError("SourcePackage elaboration Gallina missing exact Source SHA256 binding")
    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"SourcePackage elaboration relies on solver axioms: {ledger}")
    if f"(SHA256: {actual_sha})" not in lowered_c:
        raise ValueError("SourcePackage lowered C missing exact (SHA256: ...) source binding")
    return {
        "module": checked.module,
        "source_sha256": checked.source_sha256,
        "syntax_sha256": sha256_bytes(checked.syntax),
        "elaboration_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
        "lowered_c_sha256": sha256_bytes(lowered_c.encode("utf-8")),
    }


def _check_inline_proof_purity(node: object) -> None:
    if isinstance(node, list):
        for item in node:
            _check_inline_proof_purity(item)
        return
    if not isinstance(node, dict):
        return
    kind = node.get("kind")
    if kind in {"assignment", "expression_statement"}:
        raise ValueError(f"impure inline proof block contains runtime {kind!r} statement")
    if kind == "call":
        callee = _unwrap_group(node.get("callee"))
        ckind = callee.get("kind")
        if ckind == "member":
            mname = _node_text(callee.get("name"))
            if mname in _MUTATING_METHODS:
                raise ValueError(f"impure inline proof block calls mutating method {mname!r}")
        elif ckind == "name":
            cname = _node_text(callee)
            if cname in _MUTATING_CALLEES:
                raise ValueError(f"impure inline proof block calls mutating function {cname!r}")
    for val in node.values():
        _check_inline_proof_purity(val)


def _erase_proof_ast(node: object) -> object:
    if isinstance(node, list):
        erased: list[object] = []
        for item in node:
            if isinstance(item, dict) and item.get("kind") in _PROOF_STMT_KINDS:
                _check_inline_proof_purity(item)
                continue
            erased.append(_erase_proof_ast(item))
        return erased
    if isinstance(node, dict):
        return {k: _erase_proof_ast(v) for k, v in node.items()}
    return node


def _project_runtime_ast(node: object, *, skip_inline_proofs: bool) -> object:
    """Keep executable syntax, excluding locations and specification clauses.

    The authored projection may omit pure inline proofs; the projection of the
    already erased tree must contain no such statements. In both cases operands,
    guards, calls, types, borrow modes and control flow remain in the projection.
    """
    if isinstance(node, list):
        projected: list[object] = []
        for item in node:
            if skip_inline_proofs and isinstance(item, dict) and item.get("kind") in _PROOF_STMT_KINDS:
                _check_inline_proof_purity(item)
                continue
            projected.append(_project_runtime_ast(item, skip_inline_proofs=skip_inline_proofs))
        return projected
    if isinstance(node, dict):
        if node.get("kind") in _PROOF_STMT_KINDS:
            raise ValueError("unexpected inline proof in executable runtime projection")
        return {
            key: _project_runtime_ast(value, skip_inline_proofs=skip_inline_proofs)
            for key, value in node.items() if key not in {"span", "contracts"}
        }
    return node


def _runtime_projections(decls: Mapping[str, AstNode]) -> dict[str, AstNode]:
    projections: dict[str, AstNode] = {}
    for name in _HELPER_FUNCTIONS:
        decl = decls.get(name)
        if decl is None or decl.get("kind") != "function":
            raise ValueError(f"missing required packet function {name!r}")
        before = _project_runtime_ast(decl, skip_inline_proofs=True)
        after = _project_runtime_ast(_erase_proof_ast(decl), skip_inline_proofs=False)
        if before != after:
            raise ValueError(f"proof erasure changed runtime projection for {name}")
        projections[name] = cast("AstNode", after)
    return projections


def _match_runtime_projections(expected: Mapping[str, object], actual: Mapping[str, object]) -> None:
    for name in _HELPER_FUNCTIONS:
        if name not in expected or name not in actual or expected[name] != actual[name]:
            raise ValueError(f"runtime projection differs for {name}")


def _collect_inline_proofs(stmts: Sequence[object], fn_name: str, out: list[JsonObject]) -> None:
    for raw in stmts:
        if not isinstance(raw, dict):
            continue
        skind = raw.get("kind")
        if skind in _PROOF_STMT_KINDS:
            _check_inline_proof_purity(raw)
            out.append({
                "declaration": fn_name,
                "kind": skind,
                "span": raw.get("span"),
            })
            continue
        if skind == "block":
            _collect_inline_proofs(cast("list[object]", raw["statements"]), fn_name, out)
        for key in ("then", "else", "body"):
            sub = raw.get(key)
            if isinstance(sub, dict) and isinstance(sub_stmts := sub.get("statements"), list):
                _collect_inline_proofs(sub_stmts, fn_name, out)


def _extract_module_proof_blocks(parsed: Mapping[str, object]) -> list[JsonObject]:
    ast_root = cast("Mapping[str, object]", parsed.get("ast", parsed))
    blocks: list[JsonObject] = []
    for raw in cast("list[object]", ast_root.get("declarations", [])):
        if not isinstance(raw, dict):
            continue
        dkind = raw.get("kind")
        if dkind in _PROOF_DECL_KINDS:
            blocks.append({
                "declaration": _node_text(raw.get("name")),
                "kind": dkind,
                "span": raw.get("span"),
            })
    return blocks


def _extract_effects_and_loans(
    decls: Mapping[str, AstNode],
    checked: CheckedElaboration,
    return_paths: Sequence[Mapping[str, object]],
) -> tuple[dict[str, JsonObject], list[JsonObject]]:
    effects_by_fn: dict[str, JsonObject] = {}
    for fn_name in _HELPER_FUNCTIONS:
        decl = decls.get(fn_name)
        if decl is None or decl.get("kind") != "function":
            raise ValueError(f"missing required packet function {fn_name!r}")
        reads: list[str] = []
        writes: list[str] = []
        for contract in cast("list[object]", decl.get("contracts", [])):
            if not isinstance(contract, dict) or contract.get("kind") != "effects":
                continue
            for eff in cast("list[object]", contract.get("values", [])):
                if not isinstance(eff, dict) or eff.get("kind") != "call":
                    continue
                eff_kind = _node_text(eff.get("callee"))
                args = [
                    _node_text(_unwrap_group(arg))
                    for arg in cast("list[object]", eff.get("arguments", []))
                ]
                if eff_kind == "reads":
                    reads.extend(args)
                elif eff_kind == "writes":
                    writes.extend(args)
        calls = _collect_declared_calls(decl, decls, checked)
        params: list[JsonObject] = []
        for param in cast("list[object]", decl.get("parameters", [])):
            if not isinstance(param, dict):
                continue
            ptype = param.get("type")
            modifier = ptype.get("modifier") if isinstance(ptype, dict) else None
            lifetime = (
                _node_text(ptype["lifetime"])
                if isinstance(ptype, dict) and isinstance(ptype.get("lifetime"), dict)
                else None
            )
            params.append({
                "name": _node_text(param.get("name")),
                "modifier": modifier,
                "lifetime": lifetime,
            })
        effects_by_fn[fn_name] = {
            "reads": reads,
            "writes": writes,
            "calls": calls,
            "parameters": params,
        }

    pavp_effects = effects_by_fn["PrepareAndValidatePacket"]
    if pavp_effects["writes"] != ["dst"] or pavp_effects["reads"] != ["pkt"]:
        raise ValueError(f"unexpected PrepareAndValidatePacket effects: {pavp_effects!r}")
    pavp_params = cast("list[JsonObject]", pavp_effects["parameters"])
    if (
        len(pavp_params) != 2
        or pavp_params[0] != {"name": "dst", "modifier": "ref", "lifetime": "'dst"}
        or pavp_params[1] != {"name": "pkt", "modifier": "in", "lifetime": None}
    ):
        raise ValueError(f"unexpected PrepareAndValidatePacket parameter borrows: {pavp_params!r}")

    projected_returns: list[ReturnPath] = []
    for path in return_paths:
        start, end = cast("list[int]", path["span"])
        outcome = cast("ResultOutcome", path["outcome"])
        projected_returns.append(ReturnPath((start, end), outcome, ("dst",) if outcome == "Ok" else ()))
    checked_returns = first_slice._check_packet_return_paths(checked, projected_returns)

    loan_summary: list[JsonObject] = []
    for path, checked_return in zip(return_paths, checked_returns, strict=True):
        outcome = checked_return.outcome
        loan_summary.append({
            "span": list(checked_return.span),
            "exit": path["exit"],
            "outcome": outcome,
            "observed_inputs": list(checked_return.observed_inputs),
            "local_loans_closed": True,
            "dst_restored_on_err": outcome == "Err",
            "returned_view_region": "'dst" if outcome == "Ok" else None,
        })
    return effects_by_fn, loan_summary


def _collect_declared_calls(
    decl: AstNode,
    decls: Mapping[str, AstNode],
    checked: CheckedElaboration,
) -> list[str]:
    decl_span_by_start = {
        cast("list[int]", d["span"])[0]: name
        for name, d in decls.items()
        if isinstance(d.get("span"), list)
    }
    found: list[str] = []

    def walk(node: object) -> None:
        if isinstance(node, list):
            for item in node:
                walk(item)
            return
        if not isinstance(node, dict):
            return
        if node.get("kind") in _PROOF_STMT_KINDS:
            return
        if node.get("kind") == "call" and isinstance(span := node.get("span"), list) and span:
            target_start = checked.call_declarations.get(cast("int", span[0]))
            if (
                target_start is not None
                and (callee := decl_span_by_start.get(target_start)) is not None
                and callee not in found
            ):
                found.append(callee)
        for val in node.values():
            walk(val)

    walk(decl.get("body"))
    return found


def _classify_return_expr(expr: AstNode) -> tuple[str, str, ReturnedView | None]:
    """Extract the exit outcome and any destination view from the authored return."""
    val = _unwrap_group(expr)
    if val.get("kind") != "call":
        raise ValueError(f"unexpected non-call return expression in PrepareAndValidatePacket: {val!r}")
    ctor = _node_text(val.get("callee"))
    args = [_unwrap_group(a) for a in cast("list[object]", val.get("arguments", []))]
    if ctor == "Err" and len(args) == 1 and args[0].get("kind") == "name":
        return "Err", _node_text(args[0]), None
    if ctor == "Ok" and len(args) == 1 and args[0].get("kind") == "call":
        inner = args[0]
        if _node_text(inner.get("callee")) != "ValidatedPacket":
            raise ValueError(f"unexpected Ok constructor {inner!r}")
        vargs = [_unwrap_group(a) for a in cast("list[object]", inner.get("arguments", []))]
        if len(vargs) != 2:
            raise ValueError(f"ValidatedPacket expected 2 arguments, got {len(vargs)}")
        if _expression_shape(vargs[0]) != "payloadLen":
            raise ValueError("ValidatedPacket copied count must be payloadLen")
        view_arg = vargs[1]
        if view_arg.get("kind") == "unary" and _node_text(view_arg.get("operator")) == "in":
            view_arg = _unwrap_group(view_arg.get("value"))
        if view_arg.get("kind") != "call":
            raise ValueError("writable returned view breaks authority: PayloadView is not a ReadOnly slice call")
        view_callee = _unwrap_group(view_arg.get("callee"))
        if view_callee.get("kind") != "member" or _node_text(view_callee.get("name")) != "ReadOnly":
            raise ValueError(
                "writable returned view breaks authority: ValidatedPacket.PayloadView must end with .ReadOnly()"
            )
        if view_arg.get("arguments") != []:
            raise ValueError("PayloadView.ReadOnly() must have no arguments")
        slice_call = _unwrap_group(view_callee.get("value"))
        if slice_call.get("kind") != "call":
            raise ValueError("PayloadView.ReadOnly() must wrap dst.Slice(...)")
        slice_callee = _unwrap_group(slice_call.get("callee"))
        origin = _expression_shape(slice_callee["value"]) if slice_callee.get("kind") == "member" else None
        if origin != "dst" or _node_text(slice_callee.get("name")) != "Slice":
            raise ValueError("PayloadView must originate from dst.Slice(...).ReadOnly()")
        match _expression_shape(slice_call):
            case ("call", ("member", "dst", "Slice"), 4 as offset, "payloadLen" as length):
                return "Ok", "ValidatedPacket", {
                    "origin": origin,
                    "offset": cast("int", offset),
                    "length_binding": cast("str", length),
                    "read_only": True,
                    "slice_span": cast("list[int]", slice_call["span"]),
                    "read_only_span": cast("list[int]", view_arg["span"]),
                }
            case _:
                raise ValueError("PayloadView extent must be dst.Slice(4, payloadLen)")
    raise ValueError(f"unsupported return expression in PrepareAndValidatePacket: {val!r}")


def _extract_work_area_scrub(stmt: AstNode) -> JsonObject | None:
    if stmt.get("kind") != "expression_statement":
        return None
    expr = _unwrap_group(stmt["value"])
    if expr.get("kind") != "call":
        return None
    callee = _unwrap_group(expr.get("callee"))
    if callee.get("kind") == "name" and _node_text(callee) == "WritePacket8":
        raise ValueError("packet work-area scrub must call Span.Fill directly")
    if callee.get("kind") != "member" or _node_text(callee.get("name")) != "Fill":
        return None
    shape = _expression_shape(expr)
    if shape != ("call", ("member", "dst", "Fill"), 0, 8, 0):
        raise ValueError("packet work-area scrub must write eight zero bytes at destination offset zero")
    _, _, offset, length, fill = shape
    return {"span": stmt["span"], "target": "dst", "offset": offset, "length": length, "fill": fill}


def _check_payload_copy_helper(decl: AstNode) -> tuple[list[JsonObject], dict[str, int]]:
    body = cast("AstNode", decl["body"])
    statements = [
        stmt for stmt in cast("list[AstNode]", body["statements"])
        if stmt["kind"] not in _PROOF_STMT_KINDS
    ]
    if [stmt["kind"] for stmt in statements] != ["var", "let", "expression_statement"]:
        raise ValueError("CopyPacketToDst must slice both operands and copy the payload exactly once")
    dst, pkt, _ = statements
    dst_view, pkt_view = _node_text(dst["name"]), _node_text(pkt["name"])
    expected: tuple[tuple[str, PacketExpression], ...] = (
        ("destination slice", ("call", ("member", "dst", "Slice"), 4, "payloadLen")),
        ("packet slice", ("call", ("member", "pkt", "Slice"), 4, "payloadLen")),
        ("payload copy", ("call", ("member", dst_view, "CopyPrefix"), pkt_view, "payloadLen")),
    )
    sites: list[JsonObject] = []
    for stmt, (operation, shape) in zip(statements, expected, strict=True):
        value = _unwrap_group(stmt["value"])
        if _expression_shape(value) != shape:
            raise ValueError(f"CopyPacketToDst {operation} differs from the classifier")
        sites.append({"operation": operation, "span": value["span"]})
    destination_args = cast("list[object]", _unwrap_group(dst["value"])["arguments"])
    packet_args = cast("list[object]", _unwrap_group(pkt["value"])["arguments"])
    return sites, {
        "destination_offset": cast("int", _expression_shape(destination_args[0])),
        "packet_offset": cast("int", _expression_shape(packet_args[0])),
    }


def _check_checksum_helper(decl: AstNode) -> tuple[list[JsonObject], dict[str, int]]:
    # Match the fold in the [independent packet classifier](../rocq/packet_source_correspondence.v).
    body = cast("AstNode", _erase_proof_ast(decl["body"]))
    statements = cast("list[AstNode]", body["statements"])
    if [stmt["kind"] for stmt in statements] != ["var", "foreach", "return"]:
        raise ValueError("ComputePacketChecksum must seed, accumulate, and return the checksum")
    initial, loop, result = statements

    seed = _unwrap_group(initial["value"])
    accumulator_type = cast("AstNode", initial.get("type") or {})
    if (
        _node_text(initial["name"]) != "acc"
        or accumulator_type.get("kind") != "type"
        or _node_text(accumulator_type["name"]) != "u8"
        or _expression_shape(seed) != ("^", 0x5A, "rawLen")
    ):
        raise ValueError("ComputePacketChecksum seed must initialize a u8 with 0x5A ^ rawLen")

    loop_range = cast("AstNode", loop["range"])
    if (
        _node_text(loop["name"]) != "i"
        or _expression_shape(loop_range["start"]) != 0
        or _expression_shape(loop_range["end"]) != 4
        or _unwrap_group(loop_range["end"]).get("suffix") != "usize"
    ):
        raise ValueError("ComputePacketChecksum loop range must be 0..4usize")

    loop_body = cast("AstNode", loop["body"])
    loop_steps = cast("list[AstNode]", loop_body["statements"])
    if [stmt["kind"] for stmt in loop_steps] != ["if"]:
        raise ValueError("ComputePacketChecksum loop must contain only the guarded accumulator update")
    branch = loop_steps[0]
    guard = _unwrap_group(branch["condition"])
    if branch.get("else") is not None or _expression_shape(guard) != ("<", "i", "payloadLen"):
        raise ValueError("ComputePacketChecksum payload guard must be i < payloadLen with no else branch")

    then = cast("AstNode", branch["then"])
    updates = cast("list[AstNode]", then["statements"])
    if [stmt["kind"] for stmt in updates] != ["assignment"]:
        raise ValueError("ComputePacketChecksum must update the accumulator exactly once per selected byte")
    update = updates[0]
    rhs = _unwrap_group(update["value"])
    if (
        _node_text(update["operator"]) != "="
        or _expression_shape(update["target"]) != "acc"
        or _expression_shape(rhs) != ("^", "acc", ("index", "pkt", ("+", 4, "i")))
    ):
        raise ValueError("ComputePacketChecksum accumulator update must XOR acc with pkt[4 + i]")

    returned = _unwrap_group(result["value"])
    if _expression_shape(returned) != "acc":
        raise ValueError("ComputePacketChecksum must return the checksum accumulator")

    payload_read = _unwrap_group(rhs["right"])
    payload_index = _unwrap_group(payload_read["index"])
    sites = [
        {"operation": "seed", "span": seed["span"]},
        {"operation": "loop range", "span": loop_range["span"]},
        {"operation": "payload guard", "span": guard["span"]},
        {"operation": "payload read", "span": payload_read["span"]},
        {"operation": "accumulator update", "span": update["span"]},
        {"operation": "return value", "span": returned["span"]},
    ]
    program = {
        "seed": cast("int", _expression_shape(seed["left"])),
        "start": cast("int", _expression_shape(loop_range["start"])),
        "limit": cast("int", _expression_shape(loop_range["end"])),
        "payload_offset": cast("int", _expression_shape(payload_index["left"])),
    }
    return sites, program


def _extract_framing_check(condition: AstNode) -> tuple[list[JsonObject], dict[str, int]]:
    extents = _unwrap_group(condition["left"])
    destination = _unwrap_group(extents["left"])
    packet = _unwrap_group(extents["right"])
    disjoint = _unwrap_group(_unwrap_group(condition["right"])["value"])
    return [
        {"operation": "destination extent", "span": destination["span"]},
        {"operation": "packet extent", "span": packet["span"]},
        {"operation": "disjoint call", "span": disjoint["span"]},
    ], {
        "destination_minimum": cast("int", _expression_shape(destination["right"])),
        "packet_minimum": cast("int", _expression_shape(packet["right"])),
    }


def _extract_length_check(
    condition: AstNode, predicate_inputs: Mapping[str, AstNode],
) -> tuple[list[JsonObject], dict[str, int]]:
    if "rawLen" not in predicate_inputs or "payloadLen" not in predicate_inputs:
        raise ValueError("packet length check must follow the byte read and widening")
    read = predicate_inputs["rawLen"]
    widening = predicate_inputs["payloadLen"]
    left = _unwrap_group(condition["left"])
    limit = _unwrap_group(left["left"])
    packet_extent = _unwrap_group(left["right"])
    dst_extent = _unwrap_group(condition["right"])
    sites = [
        {"operation": "length byte read", "span": read["span"]},
        {"operation": "length widening", "span": widening["span"]},
        {"operation": "payload limit", "span": limit["span"]},
        {"operation": "packet extent", "span": packet_extent["span"]},
        {"operation": "destination extent", "span": dst_extent["span"]},
    ]
    return sites, {
        "byte_offset": cast("int", _expression_shape(read["index"])),
        "payload_limit": cast("int", _expression_shape(limit["right"])),
        "packet_offset": cast("int", _expression_shape(_unwrap_group(packet_extent["left"])["left"])),
        "destination_offset": cast("int", _expression_shape(_unwrap_group(dst_extent["left"])["left"])),
    }


def _extract_pipeline_and_exits(
    pavp_decl: AstNode, *, runtime: RuntimeTyping | None = None,
) -> tuple[PacketPipeline, list[list[int]]]:
    body = pavp_decl.get("body")
    if not isinstance(body, dict) or body.get("kind") != "block":
        raise ValueError("PrepareAndValidatePacket missing block body")
    stmts = cast("list[object]", body.get("statements", []))

    raw_steps: list[JsonObject] = []
    return_paths: list[JsonObject] = []
    scrub_calls: list[JsonObject] = []
    copy_sites: list[JsonObject] = []
    header_writes: list[list[int]] = []
    predicate_inputs: dict[str, AstNode] = {}
    framing_sites: list[JsonObject] = []
    framing_program: dict[str, int] = {}
    header_sites: list[JsonObject] = []
    header_program: dict[str, int] = {}
    length_sites: list[JsonObject] = []
    length_program: dict[str, int] = {}
    returned_view: ReturnedView | None = None
    copy_seen = False

    exit_to_step = {
        "FramingShort": "StepCheckFraming",
        "BadMagicOrFlags": "StepCheckHeader",
        "LengthOutOfBounds": "StepCheckLength",
        "ChecksumRejected": "StepCheckChecksum",
    }

    for raw in stmts:
        if not isinstance(raw, dict):
            continue
        stmt = cast("AstNode", raw)
        skind = stmt.get("kind")
        if skind == "assert":
            _check_inline_proof_purity(stmt)
            raw_steps.append({"step": "InlineAssert", "span": stmt.get("span")})
        elif skind == "proof":
            _check_inline_proof_purity(stmt)
            raw_steps.append({"step": "InlineProofBlock", "span": stmt.get("span")})
        elif skind in {"let", "var"}:
            name = _node_text(stmt.get("name"))
            if name in _EXPECTED_PREDICATE_INPUTS:
                value = _unwrap_group(stmt["value"])
                if (
                    skind != "let" or name in predicate_inputs
                    or _expression_shape(value) != _EXPECTED_PREDICATE_INPUTS[name]
                ):
                    raise ValueError(f"packet predicate input {name} differs from the classifier")
                if name in _EXPECTED_HEADER_VALUES and (not return_paths or return_paths[-1]["exit"] != "FramingShort"):
                    raise ValueError(f"packet header read {name} must follow framing and precede protocol checks")
                if name == "payloadLen" and "rawLen" not in predicate_inputs:
                    raise ValueError("packet length widening must follow the byte read")
                if runtime is not None and name in {"rawLen", "payloadLen"}:
                    expected = "u8" if name == "rawLen" else "usize"
                    if runtime.representation(stmt) != expected:
                        raise ValueError(f"packet length binding {name} must have checked representation {expected}")
                if name == "actualChecksum" and not length_sites:
                    raise ValueError("packet checksum calculation must follow the length guard")
                predicate_inputs[name] = value
            else:
                raise ValueError(f"unexpected packet runtime binding {name}")
        elif skind == "if":
            then_b = stmt.get("then")
            if not isinstance(then_b, dict):
                raise ValueError("packet conditional must guard a runtime return")
            branch_runtime = [
                item for item in cast("list[AstNode]", then_b.get("statements", []))
                if item["kind"] not in _PROOF_STMT_KINDS
            ]
            if stmt.get("else") is not None or [item["kind"] for item in branch_runtime] != ["return"]:
                raise ValueError("packet conditional must guard a single runtime return")
            branch_return = branch_runtime[0]
            outcome, exit_name, view = _classify_return_expr(cast("AstNode", branch_return["value"]))
            step_name = exit_to_step.get(exit_name)
            if step_name is None:
                raise ValueError(f"unexpected conditional exit {exit_name!r}")
            condition = _unwrap_group(stmt["condition"])
            if _expression_shape(condition) != _EXPECTED_EXIT_PREDICATES[exit_name]:
                raise ValueError(f"packet predicate for {exit_name} differs from the classifier")
            if exit_name == "FramingShort":
                framing_sites, framing_program = _extract_framing_check(condition)
            elif exit_name == "BadMagicOrFlags":
                for name, arm in (("magic", "left"), ("flags", "right")):
                    if name not in predicate_inputs:
                        raise ValueError(f"packet header check must follow the read of {name}")
                    read = predicate_inputs[name]
                    comparison = _unwrap_group(condition[arm])
                    header_sites.extend([
                        {"operation": f"{name} byte read", "span": read["span"]},
                        {"operation": f"{name} comparison", "span": comparison["span"]},
                    ])
                    header_program[f"{name}_offset"] = cast("int", _expression_shape(read["index"]))
                    header_program[f"{name}_byte"] = cast("int", _expression_shape(comparison["right"]))
            elif exit_name == "LengthOutOfBounds":
                length_sites, length_program = _extract_length_check(condition, predicate_inputs)
            elif exit_name == "ChecksumRejected" and "actualChecksum" not in predicate_inputs:
                raise ValueError("packet checksum comparison must follow the checksum calculation")
            raw_steps.append({"step": step_name, "span": stmt.get("span")})
            return_paths.append({
                "outcome": outcome,
                "exit": exit_name,
                "span": branch_return.get("span"),
                "readonly_view": view is not None,
                "predicate_span": condition.get("span"),
            })
        elif (scrub := _extract_work_area_scrub(stmt)) is not None:
            scrub_calls.append(scrub)
            raw_steps.append({"step": "StepScrubWorkArea", "span": stmt.get("span")})
        elif skind == "assignment":
            header_write_count = len(header_writes)
            target = _expression_shape(stmt["target"])
            value = _expression_shape(stmt["value"])
            if (
                not return_paths or return_paths[-1]["exit"] != "ChecksumRejected"
                or header_write_count >= len(_EXPECTED_HEADER_VALUES) or copy_seen
                or _node_text(stmt["operator"]) != "="
                or target != ("index", "dst", header_write_count)
                or value != _EXPECTED_HEADER_VALUES[header_write_count]
                or value not in predicate_inputs
            ):
                raise ValueError("packet header write differs from the ordered success-path copy")
            destination_index = cast("int", _expression_shape(_unwrap_group(stmt["target"])["index"]))
            source_index = cast("int", _expression_shape(predicate_inputs[value]["index"]))
            header_writes.append([destination_index, source_index])
            copy_sites.append({"operation": "header write", "index": destination_index, "span": stmt["span"]})
        elif skind == "expression_statement":
            if (
                copy_seen or len(header_writes) != len(_EXPECTED_HEADER_VALUES)
                or _expression_shape(stmt["value"]) != _EXPECTED_COPY_CALL
            ):
                raise ValueError("packet payload copy call differs from the success-path copy")
            copy_seen = True
            copy_sites.append({"operation": "payload helper call", "span": stmt["span"]})
            raw_steps.append({"step": "StepCopyPayload", "span": stmt.get("span")})
        elif skind == "return":
            outcome, exit_name, returned_view = _classify_return_expr(cast("AstNode", stmt["value"]))
            if returned_view is None:
                raise ValueError("writable returned view breaks authority")
            if not copy_seen:
                raise ValueError("accepted return reached without copying header and payload")
            raw_steps.append({"step": "StepReturnReadOnlyView", "span": stmt.get("span")})
            return_paths.append({
                "outcome": outcome,
                "exit": exit_name,
                "span": stmt.get("span"),
                "readonly_view": True,
            })
        else:
            raise ValueError(f"unexpected packet runtime statement {skind!r}")

    erased_steps = [
        cast("str", item["step"])
        for item in raw_steps
        if item["step"] not in {"InlineAssert", "InlineProofBlock"}
    ]

    if missing := _EXPECTED_PREDICATE_INPUTS.keys() - predicate_inputs.keys():
        raise ValueError(f"missing packet predicate inputs: {sorted(missing)}")

    if "StepScrubWorkArea" not in erased_steps:
        raise ValueError("missing protocol work-area scrub before protocol error returns")
    if (
        "StepCheckFraming" not in erased_steps
        or erased_steps.index("StepScrubWorkArea") < erased_steps.index("StepCheckFraming")
    ):
        raise ValueError("framing check must execute before work-area scrub")
    for proto_step in ("StepCheckHeader", "StepCheckLength", "StepCheckChecksum"):
        if proto_step not in erased_steps:
            raise ValueError(f"missing protocol check step {proto_step!r}")
        if erased_steps.index("StepScrubWorkArea") > erased_steps.index(proto_step):
            raise ValueError(f"missing protocol work-area scrub before {proto_step}")

    if tuple(erased_steps) != _CANONICAL_RUNTIME_STEPS:
        raise ValueError(
            f"swapped error exit precedence or malformed pipeline: expected {_CANONICAL_RUNTIME_STEPS}, "
            f"got {tuple(erased_steps)}"
        )

    actual_exits = tuple(cast("str", p["exit"]) for p in return_paths)
    if actual_exits != _EXPECTED_EXIT_ORDER:
        raise ValueError(
            f"swapped error exit precedence: expected {_EXPECTED_EXIT_ORDER}, got {actual_exits}"
        )
    if returned_view is None:
        raise ValueError("packet success path must return a read-only destination view")

    return {
        "steps": raw_steps,
        "return_paths": return_paths,
        "scrub_calls": scrub_calls,
        "copy_sites": copy_sites,
        "framing_sites": framing_sites,
        "framing_program": framing_program,
        "header_sites": header_sites,
        "header_program": header_program,
        "length_sites": length_sites,
        "length_program": length_program,
        "expected_checksum_offset": cast("int", _expression_shape(predicate_inputs["expectedChecksum"]["index"])),
        "returned_view": returned_view,
    }, header_writes


def _collect_usize_addition_sites(
    source: bytes,
    decls: Mapping[str, AstNode],
    checked: CheckedElaboration,
    observations: Sequence[Mapping[str, object]],
    lowered_c: str,
) -> list[JsonObject]:
    ast_sites: list[tuple[str, AstNode]] = []

    def walk(fn_name: str, node: object) -> None:
        if isinstance(node, list):
            for item in node:
                walk(fn_name, item)
            return
        if not isinstance(node, dict):
            return
        if node.get("kind") in _PROOF_STMT_KINDS or node.get("kind") == "contract":
            return
        if (
            node.get("kind") == "binary"
            and isinstance(op := node.get("operator"), dict)
            and op.get("text") == "+"
        ):
            ast_sites.append((fn_name, node))
        for val in node.values():
            walk(fn_name, val)

    for fn_name in _HELPER_FUNCTIONS:
        walk(fn_name, decls[fn_name].get("body"))

    if len(ast_sites) != 3:
        raise ValueError(f"expected 3 guarded usize addition sites, found {len(ast_sites)}")

    partial_ops = [obs for obs in observations if obs.get("operation") in ("+", "-", "*", "/", "%")]
    if len(partial_ops) != len(ast_sites):
        raise ValueError("diverged lowered C guard site count")
    lowered = lowered_c.encode()
    exports = solver_ledger.word_exports(checked.gallina)
    module = gallina_module_name(checked.module)
    cursor = witness = 0
    sites: list[JsonObject] = []
    for idx, ((fn_name, node), obs, expected) in enumerate(zip(ast_sites, partial_ops, _PACKET_ADDITIONS, strict=True)):
        declaration, right, count = expected
        span = cast("list[int]", node["span"])
        start, end = span
        left_span, right_span = (cast("list[int]", _unwrap_group(node[key])["span"]) for key in ("left", "right"))
        op_start, op_end = cast("list[int]", cast("AstNode", node["operator"])["span"])
        if (fn_name != declaration or _expression_shape(node) != ("+", 4, right)
                or not 0 <= start == left_span[0] < left_span[1] <= op_start < op_end <= right_span[0] < right_span[1]
                or right_span[1] != end or end > len(source)
                or source[start:left_span[1]] != b"4" or source[right_span[0]:end] != right.encode()
                or source[op_start:op_end] != b"+" or source[left_span[1]:right_span[0]].strip() != b"+"):
            raise ValueError(f"diverged authored guard operands at {fn_name} {span}")
        fact = checked.integer_operations.get(op_start)
        if fact != ("+", "usize"):
            raise ValueError(
                f"addition site at {fn_name} {span} lacks checked ('+', 'usize') fact: got {fact!r}"
            )
        c_expr = f"(4UL + {right})"
        c_start = lowered.find(c_expr.encode(), cursor)
        operands = [left_span, right_span]
        if (obs.get("declaration") != fn_name or obs.get("kind") != "binary" or obs.get("operation") != "+"
                or obs.get("width") != "usize" or obs.get("span") != span or obs.get("operand_spans") != operands
                or obs.get("c_expression") != c_expr or c_start < 0):
            raise ValueError(f"diverged lowered C guard site at {fn_name} {span}")
        cursor = c_start + len(c_expr)
        names = [f"holdfast_word_{start}_{end}_{index}" for index in range(witness, witness + count)]
        if exports[witness:witness + count] != names:
            raise ValueError(f"missing or misplaced word equations at {fn_name} {span}")
        witness += count
        sites.append({
            "site_index": idx,
            "declaration": fn_name,
            "span": span,
            "operand_spans": operands,
            "guard_theorems": [f"{module}.{name}" for name in names],
            "operator": "+",
            "width": "usize",
            "operand_width_bits": 64,
            "guard_discharged": True,
            "lowered_c_tag": idx + 1,
            "c_expression": c_expr,
            "c_span": [c_start, cursor],
        })
    if len(exports) != witness:
        raise ValueError("unexpected packet word equations")
    return sites


def _declaration_headers(source: bytes, declarations: Mapping[str, AstNode]) -> dict[str, JsonObject]:
    headers: dict[str, JsonObject] = {}
    previous = 0
    for name in _PACKET_INTERFACE:
        declaration = declarations[name]
        start, declaration_end = cast("list[int]", declaration["span"])
        stop = declaration_end
        if declaration["kind"] == "function":
            contracts = cast("list[AstNode]", declaration["contracts"])
            boundary = next((i for i, clause in enumerate(contracts) if clause["kind"] != "effects"), len(contracts))
            if any(clause["kind"] == "effects" for clause in contracts[boundary:]):
                raise ValueError(f"packet declaration {name} has an effect bound after its obligations")
            following = contracts[boundary] if boundary < len(contracts) else cast("AstNode", declaration["body"])
            stop = cast("list[int]", following["span"])[0]
        if not previous <= start < stop <= declaration_end <= len(source):
            raise ValueError(f"invalid packet declaration header interval for {name}")
        headers[name] = {"span": [start, stop], "header_hex": source[start:stop].hex()}
        previous = stop
    return headers


def _packet_file(source: bytes, declarations: Mapping[str, AstNode]) -> JsonObject:
    rows: list[JsonObject] = []
    previous = 0
    for name, declaration in declarations.items():
        start, stop = cast("list[int]", declaration["span"])
        if not previous <= start < stop <= len(source):
            raise ValueError(f"invalid packet file interval for {name}")
        rows.append({"name": name, "span": [start, stop]})
        previous = stop
    return {"source_hex": source.hex(), "declarations": rows}


def _extract_core_from_artifacts(
    source_bytes: bytes,
    parsed: Mapping[str, object],
    checked: CheckedElaboration,
    lowered_c: str,
    observations: Sequence[Mapping[str, object]],
) -> JsonObject:
    source_package = _verify_source_package(source_bytes, parsed, checked, lowered_c)
    decls = _decl_map(parsed)

    pavp_decl = decls.get("PrepareAndValidatePacket")
    if pavp_decl is None or pavp_decl.get("kind") != "function":
        raise ValueError("missing required packet function 'PrepareAndValidatePacket'")
    inline_proofs: list[JsonObject] = []
    for fn_name in _HELPER_FUNCTIONS:
        fn_decl = decls.get(fn_name)
        if fn_decl is None or fn_decl.get("kind") != "function":
            raise ValueError(f"missing required packet function {fn_name!r}")
        fn_body = fn_decl.get("body")
        if isinstance(fn_body, dict) and isinstance(fn_stmts := fn_body.get("statements"), list):
            _collect_inline_proofs(fn_stmts, fn_name, inline_proofs)

    projections = _runtime_projections(decls)
    runtime_projection_sha256 = {name: json_digest(projection) for name, projection in projections.items()}
    pavp_body = cast("AstNode", projections["PrepareAndValidatePacket"]["body"])
    pavp_stmts = cast("list[object]", pavp_body["statements"])

    pipeline, header_writes = _extract_pipeline_and_exits(pavp_decl, runtime=checked.runtime)
    return_statements: list[JsonObject] = []
    previous_stop = 0
    for path in pipeline["return_paths"]:
        start, stop = cast("list[int]", path["span"])
        if not previous_stop <= start < stop <= len(source_bytes):
            raise ValueError("packet return spans must be distinct, ordered and within the source")
        return_statements.append({"span": [start, stop], "statement_hex": source_bytes[start:stop].hex()})
        previous_stop = stop
    write_sites = [*pipeline["scrub_calls"],
                   *(site for site in pipeline["copy_sites"] if site["operation"] == "header write")]
    if len(write_sites) != 5:
        raise ValueError("expected one packet scrub and four header writes")
    destination_write_statements: list[JsonObject] = []
    previous_stop = 0
    for site in write_sites:
        start, stop = cast("list[int]", site["span"])
        if not previous_stop <= start < stop <= len(source_bytes):
            raise ValueError("packet destination write spans must be distinct, ordered and within the source")
        destination_write_statements.append({"span": [start, stop], "statement_hex": source_bytes[start:stop].hex()})
        previous_stop = stop
    guard_headers: list[JsonObject] = []
    guard_input_bindings: dict[str, JsonObject] = {}
    helper_call_statements: dict[str, JsonObject] = {}
    for stmt in cast("list[AstNode]", cast("AstNode", pavp_decl["body"])["statements"]):
        if stmt["kind"] == "let" and (name := _node_text(stmt["name"])) in (*_EXPECTED_HEADER_VALUES, "payloadLen"):
            start, stop = cast("list[int]", stmt["span"])
            left, right = cast("list[int]", cast("AstNode", stmt["value"])["span"])
            if not 0 <= start < left < right < stop <= len(source_bytes):
                raise ValueError(f"packet initializer span falls outside the authored binding for {name}")
            guard_input_bindings[name] = {
                "statement_span": [start, stop], "value_span": [left, right], "statement_hex": source_bytes[start:stop].hex(),
            }
        helper = None
        if stmt["kind"] == "let" and _node_text(stmt["name"]) == "actualChecksum":
            helper = "ComputePacketChecksum"
        elif stmt["kind"] == "expression_statement" and _expression_shape(stmt["value"]) == _EXPECTED_COPY_CALL:
            helper = "CopyPacketToDst"
        if helper is not None:
            start, stop = cast("list[int]", stmt["span"])
            if not 0 <= start < stop <= len(source_bytes) or helper in helper_call_statements:
                raise ValueError(f"invalid packet helper call interval for {helper}")
            helper_call_statements[helper] = {"span": [start, stop], "statement_hex": source_bytes[start:stop].hex()}
        if stmt["kind"] != "if":
            continue
        start = cast("list[int]", stmt["span"])[0]
        stop = cast("list[int]", cast("AstNode", stmt["then"])["span"])[0]
        condition = cast("AstNode", stmt["condition"])
        left, right = cast("list[int]", condition["span"])
        if not 0 <= start < left < right < stop <= len(source_bytes):
            raise ValueError("packet predicate spans fall outside the authored conditional header")
        guard_headers.append({
            "header_span": [start, stop], "condition_span": [left, right],
            "header_hex": source_bytes[start:stop].hex(), "predicate": json.loads(canonical_bytes(_expression_shape(condition))),
        })
    helper_sites, copy_offsets = _check_payload_copy_helper(decls["CopyPacketToDst"])
    pipeline["copy_sites"].extend(helper_sites)
    checksum_sites, checksum_program = _check_checksum_helper(decls["ComputePacketChecksum"])
    helper_bodies: dict[str, JsonObject] = {}
    for name in ("CopyPacketToDst", "ComputePacketChecksum"):
        start, stop = cast("list[int]", cast("AstNode", decls[name]["body"])["span"])
        if not 0 <= start < stop <= len(source_bytes) or name not in helper_call_statements:
            raise ValueError(f"missing packet helper body or call interval for {name}")
        helper_bodies[name] = {"span": [start, stop], "body_hex": source_bytes[start:stop].hex()}
    start, stop = cast("list[int]", cast("AstNode", pavp_decl["body"])["span"])
    if not 0 <= start < stop <= len(source_bytes):
        raise ValueError("invalid complete validator body interval")
    validator_body = {"span": [start, stop], "body_hex": source_bytes[start:stop].hex()}
    headers = _declaration_headers(source_bytes, decls)
    contract_blocks: dict[str, JsonObject] = {}
    for name, body in {**helper_bodies, "PrepareAndValidatePacket": validator_body}.items():
        left = cast("list[int]", headers[name]["span"])[1]
        right = cast("list[int]", body["span"])[0]
        if left >= right:
            raise ValueError(f"missing contract block between signature and body of {name}")
        contract_blocks[name] = {"span": [left, right], "contract_hex": source_bytes[left:right].hex()}
    effects_by_fn, loan_summary = _extract_effects_and_loans(decls, checked, pipeline["return_paths"])
    guard_sites = _collect_usize_addition_sites(source_bytes, decls, checked, observations, lowered_c)
    if first_slice.lower_to_c(source_bytes, parsed, checked=checked)[0] != lowered_c:
        raise ValueError("packet guard sites require the exact regenerated lowering")
    module_proofs = _extract_module_proof_blocks(parsed)

    write_pkt8_writes = cast("list[str]", effects_by_fn["WritePacket8"]["writes"])
    if write_pkt8_writes != ["pkt"]:
        raise ValueError(f"WritePacket8 expected writes(pkt), got {write_pkt8_writes!r}")

    return {
        "schema": 1,
        "item": "Q25at",
        "module": checked.module,
        "source_package": source_package,
        "packet_file": _packet_file(source_bytes, decls),
        **pipeline,
        "guard_headers": guard_headers,
        "guard_input_bindings": guard_input_bindings,
        "destination_write_statements": destination_write_statements,
        "return_statements": return_statements,
        "helper_bodies": helper_bodies,
        "helper_call_statements": helper_call_statements,
        "validator_body": validator_body,
        "declaration_headers": headers,
        "contract_blocks": contract_blocks,
        "copy_program": {"header_writes": header_writes, **copy_offsets},
        "erased_runtime_steps": [
            s["step"] for s in pipeline["steps"] if s["step"] not in {"InlineAssert", "InlineProofBlock"}
        ],
        "checksum_sites": checksum_sites,
        "checksum_program": checksum_program,
        "inline_proof_statements": inline_proofs,
        "module_proof_blocks": module_proofs,
        "proof_erasure_runtime_projection_identical": True,
        "runtime_projection_sha256": runtime_projection_sha256,
        "runtime_statement_count": len(pavp_stmts),
        "guarded_usize_add_sites": guard_sites,
        "lowered_c_hex": lowered_c.encode().hex(),
        "effects": effects_by_fn,
        "loan_disposal_summary": loan_summary,
        "deployed_claims_closed": False,
        "open_refinement_claims": {
            "Q25ao": "Target Clight-to-Sail compiler refinement remains open",
            "Q35d": "Sail-to-Clight/CompCert refinement producer remains open",
        },
    }


def extract_authored_packet_core(
    root: Path,
    source_bytes: bytes | None = None,
) -> JsonObject:
    """Parse, elaborate, lower, and extract the authored core representation for ``first_slice``."""
    raw = parser.read_source(root / EXAMPLE_RELPATH) if source_bytes is None else source_bytes
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, raw, surface=True)
    checked = first_slice._elaborate_packet(raw, parsed)
    observations: list[dict[str, object]] = []
    lowered_c, _ = first_slice.lower_to_c(raw, parsed, checked=checked, observations=observations)
    return _extract_core_from_artifacts(raw, parsed, checked, lowered_c, observations)


def _predicate_term(shape: object) -> str:
    if isinstance(shape, int):
        return f"(GuardSyntax.Literal {shape})"
    if isinstance(shape, str):
        return f'(GuardSyntax.NameRef "{shape}"%string)'
    match shape:
        case ("member", receiver, str(name)):
            return f'(GuardSyntax.Member {_predicate_term(receiver)} "{name}"%string)'
        case ("call", callee, argument):
            return f"(GuardSyntax.Call {_predicate_term(callee)} {_predicate_term(argument)})"
        case ("!", argument):
            return f"(GuardSyntax.Negate {_predicate_term(argument)})"
        case (str(op), lhs, rhs) if op in {"||", "<", ">", "!=", "+"}:
            return f'(GuardSyntax.Binary "{op}"%string {_predicate_term(lhs)} {_predicate_term(rhs)})'
        case _:
            raise ValueError(f"unexpected packet predicate tree: {shape!r}")


def _predicate_parsing_proof(core_report: JsonObject) -> str:
    headers = cast("list[JsonObject]", core_report["guard_headers"])
    equations: list[str] = []
    for row, exit_name in zip(headers, _EXPECTED_EXIT_ORDER[:-1], strict=True):
        start, stop = cast("list[int]", row["header_span"])
        left, right = cast("list[int]", row["condition_span"])
        raw = bytes.fromhex(cast("str", row["header_hex"]))
        predicate = row["predicate"]
        if len(raw) != stop - start or canonical_bytes(predicate) != canonical_bytes(_EXPECTED_EXIT_PREDICATES[exit_name]):
            raise ValueError(f"packet predicate source extent or projected tree differs for {exit_name}")
        byte_list = "; ".join(str(byte) for byte in raw)
        equations.append(f"GuardSyntax.header {start}%N {left}%N {right}%N {stop}%N [{byte_list}]\n"
                         f"    = Some {_predicate_term(predicate)}")
    return ("Theorem binding_parses_authored_predicates :\n  "
            + " /\\\n  ".join(equations) + ".\nProof. repeat split; reflexivity. Qed.")


def _guard_input_parsing_proof(core_report: JsonObject) -> str:
    bindings = cast("dict[str, JsonObject]", core_report["guard_input_bindings"])
    offsets = {
        "magic": "header_magic_offset extracted_header",
        "rawLen": "length_byte_offset extracted_length",
        "expectedChecksum": "extracted_expected_checksum_offset",
        "flags": "header_flags_offset extracted_header",
    }
    initializers = {
        name: f'GuardSyntax.Index (GuardSyntax.NameRef "pkt"%string) (GuardSyntax.Literal ({offset}))'
        for name, offset in offsets.items()
    }
    initializers["payloadLen"] = _predicate_term(_EXPECTED_PREDICATE_INPUTS["payloadLen"])
    equations = []
    for name, initializer in initializers.items():
        row = bindings[name]
        start, stop = cast("list[int]", row["statement_span"])
        left, right = cast("list[int]", row["value_span"])
        raw = bytes.fromhex(cast("str", row["statement_hex"]))
        byte_list = "; ".join(str(byte) for byte in raw)
        equations.append(f"GuardSyntax.local_binding {start}%N {left}%N {right}%N {stop}%N [{byte_list}]\n"
                         f'    = Some ("{name}"%string, {initializer})')
    return ("Theorem binding_parses_authored_guard_inputs :\n  "
            + " /\\\n  ".join(equations) + ".\nProof. repeat split; reflexivity. Qed.")


def _destination_write_parsing_proof(core_report: JsonObject) -> str:
    rows = cast("list[JsonObject]", core_report["destination_write_statements"])
    if len(rows) != 5:
        raise ValueError("expected source bytes for one packet scrub and four header writes")

    def statement_term(row: JsonObject) -> str:
        start, stop = cast("list[int]", row["span"])
        raw = bytes.fromhex(cast("str", row["statement_hex"]))
        byte_list = "; ".join(str(byte) for byte in raw)
        return f"{start}%N {stop}%N [{byte_list}]"

    scrub = statement_term(rows[0])
    offsets = ("(header_magic_offset extracted_header) (length_byte_offset extracted_length) "
               "extracted_expected_checksum_offset (header_flags_offset extracted_header)")
    writes = ";\n    ".join(f"GuardSyntax.header_write {offsets} {statement_term(row)}" for row in rows[1:])
    return f"""Theorem binding_parses_authored_destination_writes :
  GuardSyntax.scrub_statement {scrub} = Some extracted_scrub /\\
  [{writes}] = map (@Some (nat * nat)) (copy_header_writes extracted_copy).
Proof. split; reflexivity. Qed."""


def _return_parsing_proof(core_report: JsonObject) -> str:
    rows = cast("list[JsonObject]", core_report["return_statements"])
    if len(rows) != len(_EXPECTED_EXIT_ORDER):
        raise ValueError("expected source bytes for the five packet returns")
    statements = []
    for row in rows:
        start, stop = cast("list[int]", row["span"])
        raw = bytes.fromhex(cast("str", row["statement_hex"]))
        byte_list = "; ".join(str(byte) for byte in raw)
        statements.append(f"({start}%N, {stop}%N, [{byte_list}])")
    returns = ";\n    ".join(statements)
    expected = ";\n    ".join(
        f"GuardSyntax.ReturnError Exit{reason}" for reason in _EXPECTED_EXIT_ORDER[:-1]
    )
    return f"""Theorem binding_parses_authored_returns :
  GuardSyntax.return_statements_after 0%N [{returns}] =
  Some [{expected};
    GuardSyntax.ReturnPacket "payloadLen"%string "payloadLen"%string extracted_view].
Proof. reflexivity. Qed."""


def _helper_parsing_proof(core_report: JsonObject) -> str:
    bodies = cast("dict[str, JsonObject]", core_report["helper_bodies"])
    calls = cast("dict[str, JsonObject]", core_report["helper_call_statements"])
    returns = cast("list[JsonObject]", core_report["return_statements"])
    headers = cast("list[JsonObject]", core_report["guard_headers"])
    writes = cast("list[JsonObject]", core_report["destination_write_statements"])

    def term(row: JsonObject, field: str) -> str:
        start, stop = cast("list[int]", row["span"])
        byte_list = "; ".join(str(byte) for byte in bytes.fromhex(cast("str", row[field])))
        return f"{start}%N {stop}%N [{byte_list}]"

    copy = "CopyPacketToDst"
    checksum = "ComputePacketChecksum"
    checksum_start, checksum_stop = cast("list[int]", calls[checksum]["span"])
    copy_start, copy_stop = cast("list[int]", calls[copy]["span"])
    length_return_stop = cast("list[int]", returns[2]["span"])[1]
    checksum_guard_start = cast("list[int]", headers[3]["header_span"])[0]
    last_write_stop = cast("list[int]", writes[-1]["span"])[1]
    success_return_start = cast("list[int]", returns[-1]["span"])[0]
    return f"""Theorem binding_parses_authored_helpers :
  GuardSyntax.checksum_body {term(bodies[checksum], 'body_hex')} = Some extracted_checksum /\\
  GuardSyntax.copy_body {term(bodies[copy], 'body_hex')} =
    Some (copy_destination_offset extracted_copy, copy_packet_offset extracted_copy) /\\
  GuardSyntax.checksum_call {term(calls[checksum], 'statement_hex')} = true /\\
  GuardSyntax.copy_call {term(calls[copy], 'statement_hex')} = true /\\
  ({length_return_stop} <=? {checksum_start})%N = true /\\
  ({checksum_stop} <=? {checksum_guard_start})%N = true /\\
  ({last_write_stop} <=? {copy_start})%N = true /\\
  ({copy_stop} <=? {success_return_start})%N = true.
Proof. repeat split; reflexivity. Qed."""


def _validator_body_parsing_proof(core_report: JsonObject) -> str:
    """Require complete byte coverage by the already parsed executable fragments."""
    frame, header, length, checksum = cast("list[JsonObject]", core_report["guard_headers"])
    frame_return, header_return, length_return, checksum_return, success_return = cast(
        "list[JsonObject]", core_report["return_statements"]
    )
    scrub, write_magic, write_length, write_checksum, write_flags = cast(
        "list[JsonObject]", core_report["destination_write_statements"]
    )
    inputs = cast("dict[str, JsonObject]", core_report["guard_input_bindings"])
    calls = cast("dict[str, JsonObject]", core_report["helper_call_statements"])

    def term(row: JsonObject, span: str, raw: str, *, separator: str = " ") -> str:
        start, stop = cast("list[int]", row[span])
        byte_list = "; ".join(str(byte) for byte in bytes.fromhex(cast("str", row[raw])))
        return separator.join((f"{start}%N", f"{stop}%N", f"[{byte_list}]"))

    def guard(row: JsonObject) -> str:
        return term(row, "header_span", "header_hex", separator=", ")

    def statement(row: JsonObject) -> str:
        return term(row, "span", "statement_hex", separator=", ")

    fragments = [
        guard(frame), statement(frame_return), statement(scrub),
        *(term(inputs[name], "statement_span", "statement_hex", separator=", ")
          for name in (*_EXPECTED_HEADER_VALUES, "payloadLen")),
        guard(header), statement(header_return),
        guard(length), statement(length_return), statement(calls["ComputePacketChecksum"]),
        guard(checksum), statement(checksum_return),
        *(statement(row) for row in (write_magic, write_length, write_checksum, write_flags)),
        statement(calls["CopyPacketToDst"]), statement(success_return),
    ]
    body = term(cast("JsonObject", core_report["validator_body"]), "span", "body_hex")
    parts = ";\n    ".join(f"({fragment})" for fragment in fragments)
    return f"""Theorem binding_parses_authored_validator_body :
  GuardSyntax.validator_body {body}
    [{parts}] = true.
Proof. vm_compute. reflexivity. Qed."""


def _declaration_parsing_proof(core_report: JsonObject) -> str:
    headers = cast("dict[str, JsonObject]", core_report["declaration_headers"])
    if set(headers) != set(_PACKET_INTERFACE):
        raise ValueError("expected headers for the five packet interface declarations")
    rows = []
    for name in _PACKET_INTERFACE:
        row = headers[name]
        start, stop = cast("list[int]", row["span"])
        byte_list = "; ".join(str(byte) for byte in bytes.fromhex(cast("str", row["header_hex"])))
        rows.append(f"({start}%N, {stop}%N, [{byte_list}])")
    terms = ";\n    ".join(rows)
    return f"""Theorem binding_parses_packet_declarations :
  GuardSyntax.declaration_headers_after 0%N [{terms}] = Some GuardSyntax.packet_interface.
Proof. vm_compute. reflexivity. Qed."""


def _contract_parsing_proof(core_report: JsonObject) -> str:
    headers = cast("dict[str, JsonObject]", core_report["declaration_headers"])
    bodies = {**cast("dict[str, JsonObject]", core_report["helper_bodies"]),
              "PrepareAndValidatePacket": cast("JsonObject", core_report["validator_body"])}
    blocks = cast("dict[str, JsonObject]", core_report["contract_blocks"])
    functions = {"CopyPacketToDst": "copy", "ComputePacketChecksum": "checksum", "PrepareAndValidatePacket": "entry"}
    if set(blocks) != set(functions):
        raise ValueError("expected contract blocks for the two helpers and validator")
    definitions = []
    for name, role in functions.items():
        header_stop = cast("list[int]", headers[name]["span"])[1]
        body_start = cast("list[int]", bodies[name]["span"])[0]
        start, stop = cast("list[int]", blocks[name]["span"])
        raw = bytes.fromhex(cast("str", blocks[name]["contract_hex"]))
        byte_list = "; ".join(str(value) for value in raw)
        definitions.append(f"Definition {role}_contract := GuardSyntax.contract_block "
                           f"{header_stop}%N {start}%N {stop}%N {body_start}%N [{byte_list}].")
    return "\n".join(definitions) + """

Theorem binding_parses_packet_contracts :
  copy_contract = Some (GuardSyntax.copy_requirements, []) /\\
  checksum_contract = Some (GuardSyntax.checksum_requirements, []) /\\
  entry_contract = Some (GuardSyntax.entry_requirements, GuardSyntax.validator_guarantees).
Proof. vm_compute. repeat split. Qed."""


def _byte_term(raw: bytes) -> str:
    # Bound the depth of the list notation expanded by Rocq.
    pieces = (raw[i:i + 128] for i in range(0, len(raw), 128))
    chunks = (f"repeat 32 {len(piece)}" if not piece.strip(b" ") else "[" + "; ".join(map(str, piece)) + "]"
              for piece in pieces)
    return "List.concat [" + ";\n    ".join(chunks) + "]"


def _guard_site_proof(core_report: JsonObject) -> str:
    sites = cast("list[JsonObject]", core_report["guarded_usize_add_sites"])
    helper = cast("dict[str, JsonObject]", core_report["helper_bodies"])["ComputePacketChecksum"]
    guard = cast("list[JsonObject]", core_report["guard_headers"])[2]
    loop_start, loop_stop = cast("list[int]", helper["span"])
    guard_start, guard_stop = cast("list[int]", guard["condition_span"])
    lowered = bytes.fromhex(cast("str", core_report["lowered_c_hex"]))
    locations = []
    for site in sites:
        lhs, rhs = cast("list[list[int]]", site["operand_spans"])
        start, end = cast("list[int]", site["c_span"])
        locations.append(f"PacketWords.locate {lhs[0]} {lhs[1]} {rhs[0]} {rhs[1]} {start} {end}")
    return f"""Definition lowered_c : list nat := {_byte_term(lowered)}.

Theorem binding_guard_source_sites :
  PacketWords.check packet_source lowered_c (core_guard_sites extracted_model)
    [{"; ".join(locations)}] {loop_start} {loop_stop} {guard_start} {guard_stop} = true.
Proof. vm_compute. reflexivity. Qed."""


def _guard_word_proof(sites: list[JsonObject]) -> str:
    # Each theorem must have the type of the actual checked operation, including
    # the unrolled index or the widening of an arbitrary represented length byte.
    witnesses = [f"FirstSlice.{name}" for site in sites for name in cast("list[str]", site["guard_theorems"])]
    i0, i1, i2, i3, packet, destination = witnesses
    return f"""Definition checked_offset (offset : nat) (rhs : holdfast_int 4) :=
  let lhs := holdfast_nat_to_usize offset in
  holdfast_int_chk_add 4 lhs rhs =
    holdfast_Result_Ok (holdfast_int 4) holdfast_ArithmeticError (holdfast_int_add 4 lhs rhs).

Theorem binding_guard_word_equations :
  Forall (fun i => checked_offset (checksum_payload_offset extracted_checksum) (holdfast_nat_to_usize i))
    (seq (checksum_start extracted_checksum) (checksum_limit extracted_checksum - checksum_start extracted_checksum)) /\\
  (forall raw, checked_offset (length_packet_offset extracted_length) (holdfast_int_from 0 4 raw)) /\\
  (forall raw, checked_offset (length_destination_offset extracted_length) (holdfast_int_from 0 4 raw)).
Proof.
  split.
  - constructor; [exact {i0} |].
    constructor; [exact {i1} |].
    constructor; [exact {i2} |].
    constructor; [exact {i3} | constructor].
  - split; [exact {packet} | exact {destination}].
Qed.

Theorem binding_guard_nonoverflow inp :
  ((length_payload_limit extracted_length <? pi_raw_len inp) = false ->
    PacketWords.fits (length_packet_offset extracted_length) (pi_raw_len inp) /\\
    PacketWords.fits (length_destination_offset extracted_length) (pi_raw_len inp)) /\\
  (forall i, evaluate_length extracted_length inp = true ->
    (i <? pi_raw_len inp) = true ->
    PacketWords.fits (checksum_payload_offset extracted_checksum) i /\\
    checksum_payload_offset extracted_checksum + i < pi_pkt_len inp).
Proof. exact (PacketWords.guard_nonoverflow inp). Qed."""


def _erase_packet_theorems(core: JsonObject) -> tuple[bytes, list[str]]:
    """Blank just the theorem declarations, keeping all other byte offsets fixed."""
    packet_file = cast("JsonObject", core["packet_file"])
    source = bytearray.fromhex(cast("str", packet_file["source_hex"]))
    proofs = cast("list[JsonObject]", core["module_proof_blocks"])
    erased = []
    for proof in proofs:
        if proof["kind"] != "theorem":
            continue
        start, stop = cast("list[int]", proof["span"])
        name = cast("str", proof["declaration"])
        if not (0 <= start < stop <= len(source) and source[start:stop].startswith(f"public theorem {name}(".encode())):
            raise ValueError(f"packet theorem span differs for {name}")
        source[start:stop] = b" " * (stop - start)
        erased.append(name)
    if erased != [*first_slice.EXPECTED_LAWS, *first_slice.EXPECTED_SCENARIO_THEOREMS]:
        raise ValueError("packet theorem erasure inventory differs")
    return bytes(source), erased


def _package_parsing_proof(core_report: JsonObject) -> str:
    """Join the separately parsed interface fragments to the complete source in Rocq."""
    packet_file = cast("JsonObject", core_report["packet_file"])
    source = bytes.fromhex(cast("str", packet_file["source_hex"]))
    rows = cast("list[JsonObject]", packet_file["declarations"])
    names = [row["name"] for row in rows]
    if (len(rows) != 32 or tuple(names[:2] + names[22:25]) != _PACKET_INTERFACE
            or tuple(names[18:22]) != _OUTCOME_DEFINITIONS):
        raise ValueError("unexpected packet file declaration inventory")
    headers = cast("dict[str, JsonObject]", core_report["declaration_headers"])
    bodies = {**cast("dict[str, JsonObject]", core_report["helper_bodies"]),
              "PrepareAndValidatePacket": cast("JsonObject", core_report["validator_body"])}
    blocks = cast("dict[str, JsonObject]", core_report["contract_blocks"])

    terms = []
    for row in rows:
        name = cast("str", row["name"])
        start, stop = cast("list[int]", row["span"])
        if name not in _PACKET_INTERFACE:
            terms.append(f"declaration_at source {start}%N {stop}%N")
            continue
        parts = [(headers[name], "header_hex")]
        if name in bodies:
            parts.extend(((blocks[name], "contract_hex"), (bodies[name], "body_hex")))
        cursor = start
        raw = bytearray()
        for part, key in parts:
            left, right = cast("list[int]", part["span"])
            fragment = bytes.fromhex(cast("str", part[key]))
            if left != cursor or len(fragment) != right - left:
                raise ValueError(f"disconnected packet file fragment for {name}")
            raw.extend(fragment)
            cursor = right
        if cursor != stop:
            raise ValueError(f"incomplete packet file declaration for {name}")
        terms.append(f"({start}%N, {stop}%N, {_byte_term(bytes(raw))})")
    declarations = ";\n    ".join(terms)
    erased, _ = _erase_packet_theorems(core_report)
    return f"""Definition packet_source : list nat := {_byte_term(source)}.

Definition declaration_at (source : list nat) (start stop : N) : GuardSyntax.source_fragment :=
  (start, stop, firstn (N.to_nat (stop - start)) (skipn (N.to_nat start) source)).

Definition declarations_from (source : list nat) : list GuardSyntax.source_fragment :=
  [{declarations}].

Definition packet_declarations := declarations_from packet_source.
Definition outcome_definitions := firstn 4 (skipn 18 packet_declarations).

Theorem binding_parses_packet_file :
  PacketPackageSyntax.check packet_source packet_declarations = true.
Proof. vm_compute. reflexivity. Qed.

Theorem binding_packet_file_coverage :
  PacketPackageSyntax.covers true 0%N packet_source packet_declarations /\\
  Forall2 (fun row item => PacketPackageSyntax.matches row item = true)
    packet_declarations PacketPackageSyntax.inventory.
Proof. apply PacketPackageSyntax.check_sound. exact binding_parses_packet_file. Qed.

Theorem binding_parses_outcome_definitions :
  PacketOutcomeSyntax.check outcome_definitions = true.
Proof. vm_compute. reflexivity. Qed.

Definition theorem_free_source : list nat := {_byte_term(erased)}.

Local Abbreviation retained_declarations := (PacketPackageSyntax.retained packet_declarations).

Theorem binding_theorem_erasure_coverage :
  List.length retained_declarations = 13 /\\
  PacketPackageSyntax.covers true 0%N theorem_free_source retained_declarations.
Proof.
  split; [vm_compute; reflexivity |].
  apply PacketPackageSyntax.scan_sound. vm_compute. reflexivity.
Qed."""


def _outcome_counterexample(core_report: JsonObject) -> str:
    """Edit only the specification's payload limit, retaining the original validator."""
    packet_file = cast("JsonObject", core_report["packet_file"])
    source = bytes.fromhex(cast("str", packet_file["source_hex"]))
    outcome = next(row for row in cast("list[JsonObject]", packet_file["declarations"])
                   if row["name"] == "SpecPacketOutcome")
    start, stop = cast("list[int]", outcome["span"])
    anchor = b"usize.From(pkt[1]) > 4"
    if source.count(anchor, start, stop) != 1:
        raise ValueError("expected a unique payload limit in SpecPacketOutcome")
    offset = source.index(anchor, start, stop) + len(anchor) - 1
    return f"""Definition stricter_source :=
  (firstn (N.to_nat {offset}%N) packet_source ++
    {ord('3')} :: skipn (N.to_nat {offset + 1}%N) packet_source)%list.
Definition stricter_declarations := declarations_from stricter_source.
Definition stricter_outcomes := firstn 4 (skipn 18 stricter_declarations).

Theorem binding_reduced_limit_counterexample :
  let inp := disjoint_packet_case 8 8 [86; 4; 94; 1; 0; 0; 0; 0] in
  PacketPackageSyntax.check stricter_source stricter_declarations = true /\\
  O.check stricter_outcomes = false /\\
  O.packet_outcome stricter_outcomes (eval_authored_core extracted_model inp) = Some (ExitAccepted 4) /\\
  O.spec_packet_outcome stricter_outcomes inp = Some ExitLengthOutOfBounds.
Proof.
  split; [vm_compute; reflexivity |].
  apply O.reduced_limit_breaks_equality.
  - vm_compute. reflexivity.
  - exact binding_erasure_canonical.
Qed."""


def _entry_scenarios() -> str:
    """Use the [entry observer](packet_entry.py#ActiveCall) as a byte-level oracle."""
    def octets(data: bytes) -> str:
        return "[" + "; ".join(map(str, data)) + "]"

    cases = []
    for case in packet_entry.SCENARIOS:
        before = bytes.fromhex(case.before)
        cases.append(
            f"PacketResultStorage.scenario extracted_model erased_run {octets(before)} "
            f"{octets(bytes.fromhex(case.packet))} {case.packet_offset}%N\n    "
            f"{octets(bytes.fromhex(case.after))} {octets(case.result_bytes())}"
        )
    return " /\\\n  ".join(cases)


def _render_binding_rocq(core_report: JsonObject) -> str:
    steps = cast("list[JsonObject]", core_report["steps"])
    step_terms: list[str] = []
    assert_idx = 0
    proof_idx = 0
    for item in steps:
        sname = cast("str", item["step"])
        if sname == "InlineAssert":
            step_terms.append(f"InlineAssert {assert_idx}")
            assert_idx += 1
        elif sname == "InlineProofBlock":
            step_terms.append(f"InlineProofBlock {proof_idx}")
            proof_idx += 1
        elif sname == "StepCheckFraming":
            step_terms.append("StepCheckFraming extracted_framing")
        elif sname == "StepScrubWorkArea":
            step_terms.append("StepScrubWorkArea extracted_scrub")
        elif sname == "StepCheckHeader":
            step_terms.append("StepCheckHeader extracted_header")
        elif sname == "StepCheckLength":
            step_terms.append("StepCheckLength extracted_length")
        elif sname == "StepCheckChecksum":
            step_terms.append("StepCheckChecksum extracted_checksum")
        elif sname == "StepCopyPayload":
            step_terms.append("StepCopyPayload extracted_copy")
        elif sname == "StepReturnReadOnlyView":
            step_terms.append("StepReturnReadOnlyView extracted_view")
        else:
            step_terms.append(sname)

    proof_terms = [t for t in step_terms if t.startswith(("InlineAssert", "InlineProofBlock"))]
    guards = cast("list[JsonObject]", core_report["guarded_usize_add_sites"])
    guard_terms = [
        f"mkAuthoredGuardSite {g['site_index']} {cast('list[int]', g['span'])[0]} "
        f"{cast('list[int]', g['span'])[1]} {g['operand_width_bits']} "
        f"{'true' if g['guard_discharged'] else 'false'} {g['lowered_c_tag']}"
        for g in guards
    ]

    pkg = cast("Mapping[str, object]", core_report["source_package"])
    source_digest = int(cast("str", pkg["source_sha256"]), 16)
    syntax_digest = int(cast("str", pkg["syntax_sha256"]), 16)
    elaboration_digest = int(cast("str", pkg["elaboration_sha256"]), 16)
    lowered_c_digest = int(cast("str", pkg["lowered_c_sha256"]), 16)
    runtime_digests = cast("dict[str, str]", core_report["runtime_projection_sha256"])
    runtime_definitions = "\n".join(
        f"Definition extracted_{name}_runtime_sha256 : N := {int(runtime_digests[name], 16)}%N."
        for name in _HELPER_FUNCTIONS
    )
    framing = cast("dict[str, int]", core_report["framing_program"])
    framing_spans = [
        cast("list[int]", site["span"]) for site in cast("list[JsonObject]", core_report["framing_sites"])
    ]
    scrub, = cast("list[JsonObject]", core_report["scrub_calls"])
    header = cast("dict[str, int]", core_report["header_program"])
    length = cast("dict[str, int]", core_report["length_program"])
    checksum = cast("dict[str, int]", core_report["checksum_program"])
    copy_program = cast("JsonObject", core_report["copy_program"])
    header_writes = cast("list[list[int]]", copy_program["header_writes"])
    copy_spans = [cast("list[int]", site["span"]) for site in cast("list[JsonObject]", core_report["copy_sites"])]
    view = cast("ReturnedView", core_report["returned_view"])

    steps_list = "[\n  " + ";\n  ".join(step_terms) + "\n]"
    proofs_list = "[]" if not proof_terms else "[" + "; ".join(proof_terms) + "]"
    guards_list = "[\n  " + ";\n  ".join(guard_terms) + "\n]"

    return f"""(* SPDX-License-Identifier: Apache-2.0 *)
(* Generated PacketAuthoredBinding from AST extraction of examples/first_slice.hf. *)

From Stdlib Require Import Strings.String Arith.PeanoNat Bool.Bool Lists.List NArith.NArith.
Import ListNotations.
Require Import packet_authored_core packet_source_correspondence packet_elaborated_execution.
Require Import packet_package_syntax packet_outcome_syntax packet_caller.
Require Import packet_contract packet_auxiliary packet_laws packet_resources packet_guarded_resources.
Require Import packet_result_storage PacketModuleErasure.
Import PacketAuthoredCore FirstSlice.HoldFast_HoldFast_FirstSlice.
Open Scope nat_scope.

Module PacketAuthoredBinding.

Definition extracted_source_sha256 : N := {source_digest}%N.
Definition extracted_syntax_sha256 : N := {syntax_digest}%N.
Definition extracted_elaboration_sha256 : N := {elaboration_digest}%N.
Definition extracted_lowered_c_sha256 : N := {lowered_c_digest}%N.
{runtime_definitions}

{_predicate_parsing_proof(core_report)}

Definition extracted_framing : AuthoredFraming :=
  mkAuthoredFraming {framing['destination_minimum']} {framing['packet_minimum']}.

Definition extracted_framing_sites : list (nat * nat) :=
  [{"; ".join(f"({start}, {end})" for start, end in framing_spans)}].

Definition extracted_scrub : AuthoredScrub :=
  mkAuthoredScrub {scrub['offset']} {scrub['length']} {scrub['fill']}.

Definition extracted_header : AuthoredHeader :=
  mkAuthoredHeader {header['magic_offset']} {header['magic_byte']} {header['flags_offset']} {header['flags_byte']}.

Definition extracted_length : AuthoredLength :=
  mkAuthoredLength {length['byte_offset']} {length['payload_limit']} {length['packet_offset']} {length['destination_offset']}.

Definition extracted_checksum : AuthoredChecksum :=
  mkAuthoredChecksum {checksum['seed']} {checksum['start']} {checksum['limit']} {checksum['payload_offset']}.

Definition extracted_expected_checksum_offset : nat := {core_report['expected_checksum_offset']}.

{_guard_input_parsing_proof(core_report)}

Definition extracted_copy : AuthoredCopy :=
  mkAuthoredCopy [{'; '.join(f'({dst}, {pkt})' for dst, pkt in header_writes)}]
    {copy_program['destination_offset']} {copy_program['packet_offset']}.

{_destination_write_parsing_proof(core_report)}

Definition extracted_copy_sites : list (nat * nat) :=
  [{'; '.join(f'({start}, {end})' for start, end in copy_spans)}].

Definition extracted_view : AuthoredView :=
  mkAuthoredView {'true' if view['origin'] == 'dst' else 'false'}
    {'true' if view['read_only'] else 'false'} {view['offset']}.

{_return_parsing_proof(core_report)}

{_helper_parsing_proof(core_report)}

{_validator_body_parsing_proof(core_report)}

{_declaration_parsing_proof(core_report)}

{_contract_parsing_proof(core_report)}

{_package_parsing_proof(core_report)}

Theorem binding_guards_supply_helper_requirements : forall inp rights,
  GuardSyntax.meets_contract entry_contract inp rights ->
  evaluate_framing extracted_framing inp = true -> evaluate_length extracted_length inp = true ->
  GuardSyntax.meets_contract copy_contract inp rights /\\ GuardSyntax.meets_contract checksum_contract inp rights.
Proof.
  intros inp rights.
  destruct binding_parses_packet_contracts as [copy [checksum entry]].
  rewrite copy, checksum, entry. apply GuardSyntax.helper_requirements_after_guards.
Qed.

Definition extracted_steps : list AuthoredStep := {steps_list}.

Definition extracted_proof_steps : list AuthoredStep := {proofs_list}.

Definition extracted_guard_sites : list AuthoredGuardSite := {guards_list}.

Definition extracted_model : AuthoredCoreModel :=
  mkAuthoredCoreModel
    extracted_steps
    extracted_proof_steps
    [1]
    [0]
    [LoanAcquire LoanRefMutDst 0;
     LoanAcquire LoanInPkt 1;
     LoanReturnReadOnlyView LoanSliceReadOnlyView 0;
     LoanRestore LoanInPkt 1;
     LoanRestore LoanRefMutDst 0]
    extracted_guard_sites.

Theorem binding_erasure_canonical :
  erase_proof_steps (core_steps extracted_model) = canonical_runtime_steps.
Proof. reflexivity. Qed.

Module T := PacketTyping.

Theorem binding_resolves_packet :
  T.resolve packet_declarations = Some (erase_proof_steps (core_steps extracted_model)).
Proof. vm_compute. reflexivity. Qed.

Theorem binding_typed_packet_erasure :
  T.typed_erasure packet_source packet_declarations (erase_proof_steps (core_steps extracted_model)).
Proof. apply T.resolve_sound; [exact binding_parses_packet_file | exact binding_resolves_packet]. Qed.

Theorem binding_retained_resolution :
  T.resolve retained_declarations = T.resolve packet_declarations /\\
  firstn 4 (skipn 6 retained_declarations) = outcome_definitions.
Proof. vm_compute. split; reflexivity. Qed.

Theorem binding_typed_file_erasure :
  T.file_erasure packet_source packet_declarations theorem_free_source
    (erase_proof_steps (core_steps extracted_model)).
Proof.
  refine (T.file_erasure_sound _ _ _ _ binding_typed_packet_erasure binding_resolves_packet
    _ (proj2 binding_theorem_erasure_coverage) _).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem binding_auxiliary_erasure :
  PacketAuxiliary.correspondence packet_declarations /\\
  PacketAuxiliary.parse retained_declarations = PacketAuxiliary.parse packet_declarations /\\
  PacketAuxiliary.correspondence retained_declarations.
Proof.
  split; [apply PacketAuxiliary.check_sound; vm_compute; reflexivity |].
  split; [vm_compute; reflexivity | apply PacketAuxiliary.check_sound; vm_compute; reflexivity].
Qed.

Theorem binding_packet_laws : PacketLaws.reconstructed packet_declarations.
Proof. apply PacketLaws.check_sound. vm_compute. reflexivity. Qed.

Theorem binding_resource_restoration : PacketResources.restores extracted_model.
Proof. apply PacketResources.resource_restoration. exact binding_erasure_canonical. Qed.

Theorem binding_successive_packets : PacketResources.Stream.compositional extracted_model.
Proof. apply PacketResources.Stream.successive_packets. exact binding_erasure_canonical. Qed.

Module O := PacketOutcomeSyntax.

{_outcome_counterexample(core_report)}

Theorem binding_packet_outcome_equality inp :
  O.packet_outcome outcome_definitions (eval_authored_core extracted_model inp) =
    O.spec_packet_outcome outcome_definitions inp /\\
  O.spec_packet_outcome outcome_definitions inp = Some (classifier_exit inp) /\\
  O.spec_packet_valid outcome_definitions inp = Some (O.is_success (classifier_exit inp)).
Proof.
  apply O.checked_outcome_equality.
  - exact binding_parses_outcome_definitions.
  - exact binding_erasure_canonical.
Qed.

Theorem binding_caller_restoration inp before :
  PacketCaller.continuation (eval_authored_core extracted_model inp) inp before.
Proof. apply PacketCaller.authored_caller_restoration. exact binding_erasure_canonical. Qed.

Theorem binding_matches_five_exits : forall inp,
  es_exited (eval_authored_core extracted_model inp) = Some (classifier_exit inp).
Proof.
  intro inp.
  exact (authored_core_matches_five_exits extracted_model inp binding_erasure_canonical).
Qed.

Theorem binding_framing_preserves_dst : forall inp,
  classifier_exit inp = ExitFramingShort ->
  es_dst_untouched (eval_authored_core extracted_model inp) = true /\\
  es_work_scrubbed (eval_authored_core extracted_model inp) = false.
Proof.
  intros inp H.
  exact (authored_core_framing_preserves_dst extracted_model inp binding_erasure_canonical H).
Qed.

Theorem binding_protocol_error_scrubs_work_area : forall inp,
  is_protocol_error (classifier_exit inp) = true ->
  es_work_scrubbed (eval_authored_core extracted_model inp) = true /\\
  es_payload_copied (eval_authored_core extracted_model inp) = false.
Proof.
  intros inp H.
  exact (authored_core_protocol_error_scrubs_work_area extracted_model inp binding_erasure_canonical H).
Qed.

Theorem binding_protocol_error_scrub_extent : forall inp before,
  is_protocol_error (classifier_exit inp) = true ->
  8 <= pi_dst_len inp /\\
  forall i, destination_byte_after_scrub (eval_authored_core extracted_model inp) before i =
    if i <? 8 then 0 else before i.
Proof.
  intros inp before rejected.
  exact (authored_core_protocol_error_scrub_extent extracted_model inp before binding_erasure_canonical rejected).
Qed.

Theorem binding_accepted_destination_matches_reference : forall inp n before,
  classifier_exit inp = ExitAccepted n ->
  8 <= pi_dst_len inp /\\ n <= 4 /\\
  4 + n <= pi_pkt_len inp /\\ 4 + n <= pi_dst_len inp /\\
  forall i, destination_byte_after_execution (eval_authored_core extracted_model inp) inp before i =
    reference_accepted_destination_byte inp n before i.
Proof.
  intros inp n before accepted.
  exact (authored_core_accepted_destination_matches_reference extracted_model inp n before
    binding_erasure_canonical accepted).
Qed.

Theorem binding_accepted_returns_readonly_view : forall inp n,
  classifier_exit inp = ExitAccepted n ->
  es_returned_view (eval_authored_core extracted_model inp) = Some (mkViewCap true true false 4 n) /\\
  view_authority_ok (mkViewCap true true false 4 n) = true.
Proof.
  intros inp n H.
  exact (authored_core_accepted_returns_readonly_view extracted_model inp n binding_erasure_canonical H).
Qed.

Theorem binding_returned_view_reads_payload : forall inp n before,
  classifier_exit inp = ExitAccepted n ->
  4 + n <= pi_dst_len inp /\\ 4 + n <= pi_pkt_len inp /\\
  forall i, read_returned_view (eval_authored_core extracted_model inp) inp before i =
    if i <? n then Some (packet_byte inp (4 + i)) else None.
Proof.
  intros inp n before accepted.
  exact (authored_core_returned_view_reads_payload extracted_model inp n before
    binding_erasure_canonical accepted).
Qed.

Theorem binding_rejected_returns_no_view : forall inp,
  (forall n, classifier_exit inp <> ExitAccepted n) ->
  es_returned_view (eval_authored_core extracted_model inp) = None.
Proof.
  intros inp rejected.
  exact (authored_core_rejected_returns_no_view extracted_model inp binding_erasure_canonical rejected).
Qed.

Theorem binding_loans_restored_every_exit : forall inp,
  loans_restored_on_exit (eval_authored_core extracted_model inp) = true.
Proof.
  intro inp.
  exact (authored_core_loans_restored_every_exit extracted_model inp binding_erasure_canonical).
Qed.

Theorem binding_guards_all_bound :
  guards_all_bound (core_guard_sites extracted_model) = true.
Proof. reflexivity. Qed.

Theorem binding_guard_provenance_complete :
  Forall (fun g =>
    source_start g < source_end g /\\
    operand_width_bits g = 64 /\\
    guard_discharged g = true /\\
    0 < lowered_c_tag g) (core_guard_sites extracted_model).
Proof.
  apply (proj1 (authored_core_guard_provenance_complete (core_guard_sites extracted_model))).
  exact binding_guards_all_bound.
Qed.

{_guard_site_proof(core_report)}

{_guard_word_proof(guards)}

Theorem binding_framing_sites_present :
  length extracted_framing_sites = 3 /\\
  Forall (fun site => fst site < snd site) extracted_framing_sites.
Proof. split; [reflexivity | repeat constructor]. Qed.

Theorem binding_framing_matches_reference : forall inp,
  evaluate_framing extracted_framing inp = framing_ok inp.
Proof. exact authored_framing_matches_reference. Qed.

Theorem binding_framing_accepts_disjoint_backing : forall arena arena_length inp,
  Layout.represents arena_length (pi_destination inp) ->
  Layout.represents arena_length (pi_packet inp) ->
  evaluate_framing extracted_framing inp = true ->
  (N.of_nat (framing_destination_minimum extracted_framing) <= Layout.length (pi_destination inp))%N /\\
  (N.of_nat (framing_packet_minimum extracted_framing) <= Layout.length (pi_packet inp))%N /\\
  forall address, Layout.backing_byte arena (pi_destination inp) address ->
    ~ Layout.backing_byte arena (pi_packet inp) address.
Proof. exact authored_framing_accepts_disjoint_backing. Qed.

Theorem binding_header_matches_reference : forall inp,
  evaluate_header extracted_header inp = header_ok inp.
Proof. exact authored_header_matches_reference. Qed.

Theorem binding_header_reads_present_bytes : forall inp offset,
  framing_ok inp = true ->
  pi_pkt_len inp <= length (pi_packet_bytes inp) ->
  In offset [header_magic_offset extracted_header; header_flags_offset extracted_header] ->
  offset < pi_pkt_len inp /\\ offset < length (pi_packet_bytes inp).
Proof. exact authored_header_reads_present_bytes. Qed.

Theorem binding_length_matches_reference : forall inp,
  evaluate_length extracted_length inp = length_ok inp.
Proof. exact authored_length_matches_reference. Qed.

Theorem binding_length_read_present : forall inp,
  framing_ok inp = true ->
  pi_pkt_len inp <= length (pi_packet_bytes inp) ->
  length_byte_offset extracted_length < pi_pkt_len inp /\\
  length_byte_offset extracted_length < length (pi_packet_bytes inp).
Proof. exact authored_length_read_present. Qed.

Theorem binding_length_guards_payload_extents : forall inp,
  evaluate_length extracted_length inp = true ->
  pi_raw_len inp <= length_payload_limit extracted_length /\\
  length_packet_offset extracted_length + pi_raw_len inp <= pi_pkt_len inp /\\
  length_destination_offset extracted_length + pi_raw_len inp <= pi_dst_len inp.
Proof. exact authored_length_guards_payload_extents. Qed.

Theorem binding_checksum_matches_reference : forall inp,
  evaluate_checksum extracted_checksum inp = reference_checksum inp.
Proof. exact authored_checksum_matches_reference. Qed.

Theorem binding_checksum_reads_present_bytes : forall inp offset,
  length_ok inp = true ->
  pi_pkt_len inp <= length (pi_packet_bytes inp) ->
  In offset (checksum_read_offsets extracted_checksum (pi_raw_len inp)) ->
  offset < length (pi_packet_bytes inp).
Proof. exact authored_checksum_reads_present_bytes. Qed.

Theorem binding_copy_sites_present :
  length extracted_copy_sites = 8 /\\
  Forall (fun site => fst site < snd site) extracted_copy_sites.
Proof. split; [reflexivity | repeat constructor]. Qed.

Module E := PacketElaboratedExecution.
Module C := PacketSourceCorrespondence.

Definition extracted_execution (dst pkt : E.span) :=
  E.run (core_steps extracted_model) dst pkt (C.byte_literal 0) extracted_expected_checksum_offset.

Theorem binding_elaborated_execution dst pkt :
  extracted_execution dst pkt =
  Some (holdfast_d54_PrepareAndValidatePacket dst pkt, holdfast_d54_PrepareAndValidatePacket_post_dst dst pkt).
Proof.
  unfold extracted_execution.
  rewrite <- E.erase_steps_run, binding_erasure_canonical.
  apply E.canonical_execution.
Qed.

Theorem binding_resolved_execution dst pkt :
  match T.resolve packet_declarations with
  | Some steps => E.run steps dst pkt (C.byte_literal 0) extracted_expected_checksum_offset
  | None => None
  end =
  Some (holdfast_d54_PrepareAndValidatePacket dst pkt, holdfast_d54_PrepareAndValidatePacket_post_dst dst pkt).
Proof.
  rewrite binding_resolves_packet. cbn iota. rewrite E.erase_steps_run.
  exact (binding_elaborated_execution dst pkt).
Qed.

Theorem binding_retained_contract :
  PacketContract.satisfies entry_contract (fun dst pkt =>
    match T.resolve retained_declarations with
    | Some steps => E.run steps dst pkt (C.byte_literal 0) extracted_expected_checksum_offset
    | None => None
    end).
Proof.
  apply PacketContract.execution_contract.
  - exact (proj2 (proj2 binding_parses_packet_contracts)).
  - intros dst pkt. rewrite (proj1 binding_retained_resolution). apply binding_resolved_execution.
Qed.

Module A := PacketAuxiliary.
Module L := PacketLaws.

Definition erased_code := L.implements
  Erased.holdfast_d42_PrepareAndValidatePacket Erased.holdfast_d42_PrepareAndValidatePacket_post_dst
  Erased.holdfast_d32_SpecPacketValid.

Definition erased_run dst pkt :=
  Some (L.invoke erased_code dst pkt, L.post_dst erased_code dst pkt).

Theorem binding_erased_execution dst pkt :
  E.run (erase_proof_steps (core_steps extracted_model)) dst pkt
    (C.byte_literal 0) extracted_expected_checksum_offset = erased_run dst pkt.
Proof.
  rewrite E.erase_steps_run.
  unfold erased_run. cbn [erased_code L.invoke L.post_dst].
  rewrite <- retained_PrepareAndValidatePacket, <- retained_PrepareAndValidatePacket_post_dst.
  exact (binding_elaborated_execution dst pkt).
Qed.

Definition erased_header :=
  exists p, A.parse retained_declarations = Some p /\\
    A.header_agrees (A.prepare p)
      Erased.holdfast_d20_PrepareSliceHeader Erased.holdfast_d20_PrepareSliceHeader_post_dst.

Theorem binding_erased_header : erased_header.
Proof.
  destruct (proj2 (proj2 binding_auxiliary_erasure)) as [p [parsed [_ [loop [exports _]]]]].
  exists p. split; [exact parsed |]. apply A.header_execution; [exact loop |].
  rewrite <- retained_PrepareSliceHeader, <- retained_PrepareSliceHeader_post_dst.
  exact (proj2 (proj2 exports)).
Qed.

Theorem binding_erased_scenarios : L.reconstructed_for packet_declarations erased_code.
Proof.
  unfold erased_code.
  rewrite <- retained_PrepareAndValidatePacket, <- retained_PrepareAndValidatePacket_post_dst,
    <- retained_SpecPacketValid.
  exact binding_packet_laws.
Qed.

Theorem binding_erased_resources :
  PacketResources.execution_resources extracted_model erased_run.
Proof.
  apply PacketResources.span_resources; [exact binding_erasure_canonical |].
  intros dst pkt. rewrite <- binding_erased_execution, E.erase_steps_run.
  exact (binding_elaborated_execution dst pkt).
Qed.

Theorem binding_guarded_resources :
  PacketGuardedResources.guarded_resources extracted_model erased_run.
Proof.
  exact (PacketGuardedResources.guarded_execution _ _ binding_erasure_canonical binding_erased_resources).
Qed.

Theorem binding_stored_result :
  PacketResultStorage.stored_execution extracted_model erased_run.
Proof.
  apply PacketResultStorage.stored_result; [exact binding_erasure_canonical | |exact binding_guarded_resources].
  intros dst pkt. rewrite <- binding_erased_execution, E.erase_steps_run.
  exact (binding_elaborated_execution dst pkt).
Qed.

Theorem binding_entry_scenarios :
  {_entry_scenarios()}.
Proof. vm_compute. repeat split. Qed.

Theorem binding_reconstructed_packet :
  L.reconstructed_for packet_declarations erased_code /\\
  erased_header /\\
  PacketAuxiliary.correspondence retained_declarations /\\
  O.check (firstn 4 (skipn 6 retained_declarations)) = true /\\
  exists steps, T.resolve retained_declarations = Some steps /\\
    T.file_erasure packet_source packet_declarations theorem_free_source steps /\\
    (forall dst pkt, E.run steps dst pkt (C.byte_literal 0) extracted_expected_checksum_offset =
       erased_run dst pkt) /\\
    PacketContract.satisfies entry_contract erased_run /\\
    (forall inp, eval_steps inp init_exec_state steps = eval_authored_core extracted_model inp) /\\
    PacketResources.restores extracted_model /\\
    PacketResources.execution_resources extracted_model erased_run /\\
    PacketGuardedResources.guarded_resources extracted_model erased_run /\\
    PacketResultStorage.stored_execution extracted_model erased_run.
Proof.
  split; [exact binding_erased_scenarios |].
  split; [exact binding_erased_header |].
  split; [exact (proj2 (proj2 binding_auxiliary_erasure)) |].
  destruct binding_retained_resolution as [resolved outcomes].
  split; [rewrite outcomes; exact binding_parses_outcome_definitions |].
  rewrite binding_resolves_packet in resolved. eexists. split; [exact resolved |].
  split; [exact binding_typed_file_erasure |].
  split; [exact binding_erased_execution |].
  split.
  - apply PacketContract.execution_contract.
    + exact (proj2 (proj2 binding_parses_packet_contracts)).
    + intros dst pkt. rewrite <- binding_erased_execution, E.erase_steps_run.
      exact (binding_elaborated_execution dst pkt).
  - split; [apply authored_core_proof_erasure_preserves_semantics |].
    exact (conj binding_resource_restoration
      (conj binding_erased_resources (conj binding_guarded_resources binding_stored_result))).
Qed.

Theorem binding_elaborated_classifier dst pkt :
  holdfast_Span_CanRead E.byte dst = true -> holdfast_Span_CanWrite E.byte dst = true ->
  holdfast_Span_CanRead E.byte pkt = true ->
  option_map (fun outcome => C.observe (fst outcome)) (extracted_execution dst pkt) = Some (C.classify dst pkt).
Proof.
  intros dst_read dst_write pkt_read.
  rewrite binding_elaborated_execution. cbn [option_map fst].
  now rewrite (C.validator_exit_matches_classifier dst pkt dst_read dst_write pkt_read).
Qed.

Theorem binding_elaborated_outcome dst pkt :
  holdfast_Span_CanRead E.byte dst = true -> holdfast_Span_CanWrite E.byte dst = true ->
  holdfast_Span_CanRead E.byte pkt = true ->
  holdfast_d42_SpecPacketChecksum pkt (C.read_byte pkt 1) (C.payload_length pkt) =
    C.prefix_checksum pkt (C.payload_length pkt) 4 /\\
  option_map (fun outcome => holdfast_d45_PacketOutcome (fst outcome)) (extracted_execution dst pkt) =
    Some (holdfast_d43_SpecPacketOutcome dst pkt) /\\
  C.observe_count (holdfast_d43_SpecPacketOutcome dst pkt) = C.classify dst pkt /\\
  holdfast_d44_SpecPacketValid dst pkt =
    match C.classify dst pkt with C.Accepted _ => true | _ => false end.
Proof.
  intros rd wr rp. split; [reflexivity |].
  rewrite binding_elaborated_execution. cbn [option_map fst].
  rewrite (holdfast_d54_PrepareAndValidatePacket_ensures_9 dst pkt rd wr rp).
  split; [reflexivity |].
  rewrite <- (C.validator_exit_matches_classifier dst pkt rd wr rp).
  rewrite <- (holdfast_d54_PrepareAndValidatePacket_ensures_9 dst pkt rd wr rp).
  unfold holdfast_d44_SpecPacketValid.
  rewrite <- (holdfast_d54_PrepareAndValidatePacket_ensures_9 dst pkt rd wr rp).
  destruct (holdfast_d54_PrepareAndValidatePacket dst pkt) as [[[] | [[] | [[] | []]]] | [n view]];
    split; reflexivity.
Qed.

End PacketAuthoredBinding.
"""


def _replay_rocq_binding(units: Sequence[tuple[str, bytes]], erasure_refs: Sequence[str]) -> JsonObject:
    for filename, data in units:
        source = data.decode("utf-8")
        solver_ledger.check_kernel_profile(source)
        if ledger := solver_ledger.ledger(source):
            raise ValueError(f"{filename} must declare zero axioms, found {ledger}")
    theorem_refs = [
        *erasure_refs,
        *(f"PacketAuthoredCore.{name}" for name in PACKET_AUTHORED_CORE_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_AUTHORED_BINDING_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_PREDICATE_SYNTAX_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_GUARD_SITE_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_DESTINATION_WRITE_SYNTAX_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_RETURN_SYNTAX_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_HELPER_SYNTAX_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_VALIDATOR_BODY_SYNTAX_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_DECLARATION_SYNTAX_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_CONTRACT_SYNTAX_THEOREMS),
        *(f"PacketAuthoredBinding.{name}" for name in PACKET_PACKAGE_THEOREMS),
        *PACKET_RECONSTRUCTION_THEOREMS,
        *(f"PacketOutcomeSyntax.{name}" for name in PACKET_OUTCOME_THEOREMS),
    ]
    axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
        units,
        audit_imports=(
            "packet_authored_core", "packet_package_syntax", "packet_outcome_syntax", "packet_contract",
            "packet_auxiliary", "packet_laws", "packet_resources", "packet_guarded_resources",
            "packet_result_storage", "PacketModuleErasure", "PacketAuthoredBinding",
        ),
        theorem_refs=theorem_refs,
        module_name="PacketAuthoredBinding",
        audit_filename="AuditPacketAuthoredBinding.v",
        prefix="holdfast-packet-authored-core-",
    )
    if axioms:
        raise ValueError(f"rocqchk reported axioms in PacketAuthoredBinding: {axioms}")

    return {
        "rocq_verified": True,
        "axioms": list(axioms),
        "compile_ms": compile_ns // 1_000_000,
        "rocqchk_ms": chk_ns // 1_000_000,
    }


def _expect_refusal(
    name: str,
    fn: object,
    expected_exc: tuple[type[BaseException], ...],
    needle: str,
) -> JsonObject:
    if not callable(fn):
        raise TypeError(f"expected callable for negative control {name}")
    try:
        fn()
    except expected_exc as exc:
        msg = str(exc)
        if needle not in msg:
            raise ValueError(f"negative control {name!r} refused with unexpected message: {msg}") from exc
        return {
            "name": name,
            "refused": True,
            "exception_type": type(exc).__name__,
            "message": msg,
        }
    raise AssertionError(f"negative control {name!r} unexpectedly succeeded")


def _run_negative_controls(
    root: Path,
    source_bytes: bytes,
    parsed: Mapping[str, object],
    checked: CheckedElaboration,
    lowered_c: str,
    observations: Sequence[Mapping[str, object]],
) -> list[JsonObject]:
    results: list[JsonObject] = []

    # 1. swapped_error_precedence: swap BadMagicOrFlags and LengthOutOfBounds checks in AST
    swapped_parsed = copy.deepcopy(dict(parsed))
    swapped_stmts = cast(
        "list[object]",
        cast("AstNode", _decl_map(swapped_parsed)["PrepareAndValidatePacket"]["body"])["statements"],
    )
    swapped_stmts[7], swapped_stmts[8] = swapped_stmts[8], swapped_stmts[7]
    swapped_checked = CheckedElaboration(
        module=checked.module,
        gallina=checked.gallina,
        source_sha256=checked.source_sha256,
        syntax=CheckedElaboration.encode_syntax(swapped_parsed),
        contextual_literal_types=checked.contextual_literal_types,
        call_declarations=checked.call_declarations,
        recursive_declarations=checked.recursive_declarations,
        constructor_suggestions=checked.constructor_suggestions,
        semantic_lints=checked.semantic_lints,
        empty_caller_domains=checked.empty_caller_domains,
        integer_operations=checked.integer_operations,
        runtime=checked.runtime,
        borrow_origins=checked.borrow_origins,
        proof_unit=checked.proof_unit,
    )
    results.append(
        _expect_refusal(
            "swapped_error_precedence",
            lambda: _extract_core_from_artifacts(
                source_bytes, swapped_parsed, swapped_checked, lowered_c, observations
            ),
            (ValueError,),
            "swapped error exit precedence",
        )
    )

    # 2. missing_protocol_scrub: remove dst.Fill(0, 8, 0x00) before protocol error returns
    noscrub_parsed = copy.deepcopy(dict(parsed))
    noscrub_stmts = cast(
        "list[object]",
        cast("AstNode", _decl_map(noscrub_parsed)["PrepareAndValidatePacket"]["body"])["statements"],
    )
    del noscrub_stmts[1]
    noscrub_checked = CheckedElaboration(
        module=checked.module,
        gallina=checked.gallina,
        source_sha256=checked.source_sha256,
        syntax=CheckedElaboration.encode_syntax(noscrub_parsed),
        contextual_literal_types=checked.contextual_literal_types,
        call_declarations=checked.call_declarations,
        recursive_declarations=checked.recursive_declarations,
        constructor_suggestions=checked.constructor_suggestions,
        semantic_lints=checked.semantic_lints,
        empty_caller_domains=checked.empty_caller_domains,
        integer_operations=checked.integer_operations,
        runtime=checked.runtime,
        borrow_origins=checked.borrow_origins,
        proof_unit=checked.proof_unit,
    )
    results.append(
        _expect_refusal(
            "missing_protocol_scrub",
            lambda: _extract_core_from_artifacts(
                source_bytes, noscrub_parsed, noscrub_checked, lowered_c, observations
            ),
            (ValueError,),
            "missing protocol work-area scrub",
        )
    )

    # 3. writable_returned_view: remove .ReadOnly() from Ok(ValidatedPacket(...))
    writable_parsed = copy.deepcopy(dict(parsed))
    writable_stmts = cast(
        "list[AstNode]",
        cast("AstNode", _decl_map(writable_parsed)["PrepareAndValidatePacket"]["body"])["statements"],
    )
    ok_ret = writable_stmts[-1]
    ok_call = _unwrap_group(ok_ret["value"])
    vp_call = _unwrap_group(cast("list[object]", ok_call["arguments"])[0])
    vp_args = cast("list[AstNode]", vp_call["arguments"])
    view_arg = vp_args[1]
    in_unary = _unwrap_group(view_arg)
    ro_call = _unwrap_group(in_unary["value"])
    slice_call = _unwrap_group(_unwrap_group(ro_call["callee"])["value"])
    in_unary["value"] = slice_call
    writable_checked = CheckedElaboration(
        module=checked.module,
        gallina=checked.gallina,
        source_sha256=checked.source_sha256,
        syntax=CheckedElaboration.encode_syntax(writable_parsed),
        contextual_literal_types=checked.contextual_literal_types,
        call_declarations=checked.call_declarations,
        recursive_declarations=checked.recursive_declarations,
        constructor_suggestions=checked.constructor_suggestions,
        semantic_lints=checked.semantic_lints,
        empty_caller_domains=checked.empty_caller_domains,
        integer_operations=checked.integer_operations,
        runtime=checked.runtime,
        borrow_origins=checked.borrow_origins,
        proof_unit=checked.proof_unit,
    )
    results.append(
        _expect_refusal(
            "writable_returned_view",
            lambda: _extract_core_from_artifacts(
                source_bytes, writable_parsed, writable_checked, lowered_c, observations
            ),
            (ValueError,),
            "writable returned view breaks authority",
        )
    )

    # 4. impure_inline_proof_neighbor: insert a runtime write inside an inline proof block
    impure_source = source_bytes.replace(
        b"    dst.Fill(0, 8, 0x00);",
        b"    dst.Fill(0, 8, 0x00);\n    proof { dst[0] = 0xFF; }",
        1,
    )
    results.append(
        _expect_refusal(
            "impure_inline_proof_neighbor",
            lambda: extract_authored_packet_core(root, impure_source),
            (HoldFastError, ValueError),
            "requires the full frontend",
        )
    )

    # 5. stale_source_package_digest: mismatch source bytes against CheckedElaboration
    stale_source = source_bytes + b"\n// stale-digest-probe\n"
    results.append(
        _expect_refusal(
            "stale_source_package_digest",
            lambda: _extract_core_from_artifacts(
                stale_source, parsed, checked, lowered_c, observations
            ),
            (ValueError,),
            "SourcePackage source_sha256 mismatch",
        )
    )

    # 6. diverged_lowered_c_guard_site: alter lowered C expression for a guarded usize addition
    diverged_obs = [dict(obs) for obs in observations]
    for obs in diverged_obs:
        if obs.get("operation") == "+" and obs.get("declaration") == "PrepareAndValidatePacket":
            obs["c_expression"] = "(4UL ^ payloadLen)"
            break
    results.append(
        _expect_refusal(
            "diverged_lowered_c_guard_site",
            lambda: _extract_core_from_artifacts(
                source_bytes, parsed, checked, lowered_c, diverged_obs
            ),
            (ValueError,),
            "diverged lowered C guard site",
        )
    )

    magic_read = b"    let magic = pkt[0];\n"
    framing_guard = (
        b"    if (dst.Length < 8 || pkt.Length < 4 || !dst.Disjoint(pkt))\n"
        b"    {\n        return Err(FramingShort);\n    }\n"
        b"    dst.Fill(0, 8, 0x00);\n"
    )
    length_guard = (
        b"    if (payloadLen > 4 || 4 + payloadLen > pkt.Length || 4 + payloadLen > dst.Length)\n"
        b"    {\n        return Err(LengthOutOfBounds);\n    }\n"
    )
    checksum_call = b"    let actualChecksum = ComputePacketChecksum(in pkt, rawLen, payloadLen);\n"
    scrub_call = b"dst.Fill(0, 8, 0x00)"
    scrub_extent_diagnostic = "packet work-area scrub must write eight zero bytes at destination offset zero"
    controls = (
        ("changed_framing_predicate", b"if (dst.Length < 8 ||", b"if (dst.Length < 9 ||", "packet predicate for FramingShort"),
        ("changed_framing_packet_extent", b"pkt.Length < 4 || !dst.Disjoint(pkt)", b"pkt.Length < 5 || !dst.Disjoint(pkt)",
         "packet predicate for FramingShort"),
        ("changed_framing_disjoint_call", b"|| !dst.Disjoint(pkt))", b"|| !dst.Disjoint(dst))",
         "packet predicate for FramingShort"),
        ("changed_scrub_offset", scrub_call, b"dst.Fill(1, 8, 0x00)", scrub_extent_diagnostic),
        ("changed_scrub_length", scrub_call, b"dst.Fill(0, 7, 0x00)", scrub_extent_diagnostic),
        ("changed_scrub_value", scrub_call, b"dst.Fill(0, 8, 0x01)", scrub_extent_diagnostic),
        ("changed_scrub_receiver", scrub_call, b"pkt.Fill(0, 8, 0x00)", scrub_extent_diagnostic),
        ("substituted_scrub_helper", scrub_call, b"WritePacket8(ref dst, 0, 0, 0, 0, 0, 0, 0, 0)",
         "packet work-area scrub must call Span.Fill directly"),
        ("changed_header_predicate", b"if (magic != 0x56 ||", b"if (magic != 0x57 ||", "packet predicate for BadMagicOrFlags"),
        ("changed_flags_predicate", b"flags != 0x01)", b"flags != 0x02)", "packet predicate for BadMagicOrFlags"),
        ("changed_magic_read_offset", b"let magic = pkt[0];", b"let magic = pkt[1];", "packet predicate input magic"),
        ("changed_flags_read_offset", b"let flags = pkt[3];", b"let flags = pkt[2];", "packet predicate input flags"),
        ("header_read_before_framing", framing_guard + magic_read, magic_read + framing_guard,
         "packet header read magic must follow framing"),
        ("changed_length_predicate", b"if (payloadLen > 4 ||", b"if (payloadLen > 3 ||", "packet predicate for LengthOutOfBounds"),
        ("changed_length_packet_offset", b"4 + payloadLen > pkt.Length", b"3 + payloadLen > pkt.Length",
         "packet predicate for LengthOutOfBounds"),
        ("changed_length_destination_offset", b"4 + payloadLen > dst.Length", b"3 + payloadLen > dst.Length",
         "packet predicate for LengthOutOfBounds"),
        ("changed_length_widening", b"usize.From(rawLen)", b"usize.From(magic)", "packet predicate input payloadLen"),
        ("checksum_before_length_guard", length_guard + checksum_call, checksum_call + length_guard,
         "packet checksum calculation must follow the length guard"),
        ("changed_checksum_predicate", b"if (actualChecksum !=", b"if (actualChecksum ==", "packet predicate for ChecksumRejected"),
        ("changed_payload_input", b"let rawLen = pkt[1];", b"let rawLen = pkt[0];", "packet predicate input rawLen"),
        ("changed_slice_offset", b"in dst.Slice(4, payloadLen)", b"in dst.Slice(3, payloadLen)", "PayloadView extent"),
        ("changed_slice_length", b"in dst.Slice(4, payloadLen)", b"in dst.Slice(4, 0)", "PayloadView extent"),
        ("changed_slice_origin", b"in dst.Slice(4, payloadLen)", b"in pkt.Slice(4, payloadLen)", "PayloadView must originate"),
        ("changed_copied_count", b"Ok(ValidatedPacket(payloadLen,", b"Ok(ValidatedPacket(0,", "copied count"),
        ("changed_header_write", b"dst[1] = rawLen;", b"dst[1] = magic;", "packet header write"),
        ("changed_header_operator", b"dst[1] = rawLen;", b"dst[1] += rawLen;", "packet header write"),
        ("duplicate_header_write", b"dst[1] = rawLen;", b"dst[1] = rawLen; dst[1] = rawLen;", "packet header write"),
        ("changed_copy_argument", b"CopyPacketToDst(ref dst, in pkt, payloadLen);",
         b"CopyPacketToDst(ref dst, in pkt, 0);", "packet payload copy call"),
    )
    helper_controls = (
        ("changed_destination_slice", b"dst.Slice(4, payloadLen)", b"dst.Slice(3, payloadLen)", "destination slice"),
        ("changed_packet_slice", b"pkt.Slice(4, payloadLen)", b"pkt.Slice(4, 0)", "packet slice"),
        ("changed_packet_slice_offset", b"pkt.Slice(4, payloadLen)", b"pkt.Slice(3, payloadLen)", "packet slice"),
        ("changed_copy_extent", b"CopyPrefix(pktPayload, payloadLen)", b"CopyPrefix(pktPayload, 0)", "payload copy"),
        ("extra_helper_write", b"payloadView.CopyPrefix(pktPayload, payloadLen);",
         b"payloadView.CopyPrefix(pktPayload, payloadLen); dst[0] = 0;", "copy the payload exactly once"),
    )
    checksum_controls = (
        ("changed_checksum_seed", b"0x5A ^ rawLen", b"0x5B ^ rawLen", "seed must initialize"),
        ("changed_checksum_range_start", b"0..4usize", b"1..4usize", "loop range"),
        ("changed_checksum_range_end", b"0..4usize", b"0..3usize", "loop range"),
        ("changed_checksum_payload_guard", b"i < payloadLen", b"i <= payloadLen", "payload guard"),
        ("changed_checksum_accumulation", b"acc ^ pkt[4 + i]", b"acc | pkt[4 + i]", "accumulator update"),
        ("changed_checksum_read_offset", b"pkt[4 + i]", b"pkt[3 + i]", "accumulator update"),
        ("changed_checksum_return", b"return acc;", b"return rawLen;", "return the checksum accumulator"),
        ("extra_checksum_read", b"acc = acc ^ pkt[4 + i];",
         b"acc = acc ^ pkt[4 + i]; acc = acc ^ pkt[4 + i];", "exactly once per selected byte"),
    )
    declarations = _decl_map(parsed)
    runtime_projections = _runtime_projections(declarations)
    with parser.cached_build(root) as compiled:
        for declaration, check, probes in (
            ("PrepareAndValidatePacket", _extract_pipeline_and_exits, controls),
            ("CopyPacketToDst", _check_payload_copy_helper, helper_controls),
            ("ComputePacketChecksum", _check_checksum_helper, checksum_controls),
        ):
            start, end = cast("list[int]", declarations[declaration]["span"])
            original = source_bytes[start:end]
            for name, expected, changed, diagnostic in probes:
                if original.count(expected) != 1:
                    raise ValueError(f"negative control {name!r} needs one editable expression")
                changed_source = source_bytes[:start] + original.replace(expected, changed, 1) + source_bytes[end:]
                candidate = parser.parse_source(compiled, changed_source, surface=True)
                results.append(_expect_refusal(
                    name, partial(check, _decl_map(candidate)[declaration]), (ValueError,), diagnostic,
                ))

        for declaration, expected, changed in (
            ("WritePacket8", b"pkt[0] = b0;", b"pkt[0] = b1;"),
            ("CopyPacketToDst", b"payloadView.CopyPrefix(pktPayload, payloadLen);",
             b"payloadView.CopyPrefix(pktPayload, 0);"),
            ("ComputePacketChecksum", b"if (i < payloadLen)", b"if (i <= payloadLen)"),
            ("PrepareAndValidatePacket", b"if (magic != 0x56 ||", b"if (magic != 0x57 ||"),
        ):
            start, end = cast("list[int]", declarations[declaration]["span"])
            original = source_bytes[start:end]
            if original.count(expected) != 1:
                raise ValueError(f"{declaration} runtime projection control needs one editable expression")
            changed_source = source_bytes[:start] + original.replace(expected, changed, 1) + source_bytes[end:]
            candidate = parser.parse_source(compiled, changed_source, surface=True)
            changed_projections = _runtime_projections(_decl_map(candidate))
            results.append(_expect_refusal(
                f"changed_runtime_projection_{declaration}",
                partial(_match_runtime_projections, runtime_projections, changed_projections),
                (ValueError,), f"runtime projection differs for {declaration}",
            ))

    return results


def _shared_packet_units(clean: str, filename: str, neighbor: str) -> list[tuple[str, bytes]]:
    units = [("HoldFastPrelude.v", rocq_cache.prelude_source())]
    for unit, elaboration in (("FirstSlice.v", clean), (filename, neighbor)):
        shared = rocq_cache.with_shared_prelude(elaboration)
        if shared is None:
            raise ValueError("packet erasure comparison requires the exact generated HoldFast prelude")
        units.append((unit, shared.encode("utf-8")))
    return units


def _module_contract_statements(gallina: str, exports: Mapping[str, str], contracts: Sequence[str]) -> dict[str, str]:
    """Compare the bounded emitter's one-line types modulo declaration and binder numbering."""
    references = {export: name for name, export in exports.items()}
    statements = {}
    for line in gallina.splitlines():
        if not line.startswith("Definition holdfast_d"):
            continue
        header, _, body = line.partition(" : ")
        name = references.get(header.removeprefix("Definition "))
        if name is None or name not in contracts:
            continue
        if not body.endswith(" :=") or name in statements:
            raise ValueError(f"malformed packet contract statement for {name}")

        def resolve(match: re.Match[str]) -> str:
            if (target := references.get(match[0])) is None:
                raise ValueError(f"unresolved packet contract reference {match[0]}")
            return f"declaration#{target}"

        statement = re.sub(r"\bholdfast_d[0-9]+_\w+\b", resolve, body[:-3])
        statements[name] = _alpha_normalize_gallina(statement)
    if list(statements) != list(contracts):
        raise ValueError("incomplete packet contract statement inventory")
    return statements


def _module_erasure_units(
    root: Path, core: JsonObject, clean: CheckedElaboration,
) -> tuple[list[tuple[str, bytes]], list[str], JsonObject]:
    """Re-elaborate the surviving declarations for the same audit as the checked packet file."""
    source, removed = _erase_packet_theorems(core)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    decls = _decl_map(parsed)
    original = _decl_map(json.loads(clean.syntax))
    if list(decls.items()) != [(name, decl) for name, decl in original.items() if name not in removed]:
        raise ValueError("packet theorem erasure changed a retained declaration")
    checked = first_slice._elaborate_packet(source, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    if solver_ledger.ledger(checked.gallina):
        raise ValueError("packet theorem erasure introduced solver assumptions")

    # Removing declarations renumbers Gallina exports. Match by ordered source
    # name, including constructors, accessors, post-states and contract proofs.
    def exports(gallina: str) -> dict[str, str]:
        names = solver_ledger.math_exports(gallina)
        table = {name.split("_", 2)[2]: name for name in names}
        if len(table) != len(names):
            raise ValueError("ambiguous packet declaration export")
        return table

    before = exports(clean.gallina)
    after = exports(checked.gallina)
    if ([name for name in before if name in removed] != removed
            or [name for name in before if name not in removed] != list(after)
            or not set(_ERASURE_EXPORTS) <= set(before.values())):
        raise ValueError("packet theorem erasure changed the export inventory")
    units = _shared_packet_units(clean.gallina, "PacketWithoutTheorems.v", checked.gallina)
    # Compare computations and the propositions inhabited by contract
    # witnesses by conversion. The witnesses themselves may differ.
    contracts = [name for name in after if "_restores_" in name or "_ensures_" in name]
    terms = [name for name in after if name not in contracts]
    if len(contracts) != 35 or len(terms) != 24:
        raise ValueError("incomplete packet erasure comparison")
    statements = _module_contract_statements(clean.gallina, before, contracts)
    if statements != _module_contract_statements(checked.gallina, after, contracts):
        raise ValueError("packet theorem erasure changed a contract statement")
    # Rewrite the two largest applications before conversion so each
    # postcondition can reuse the checked function equalities.
    comparison = [
        "Require FirstSlice PacketWithoutTheorems.",
        "Module Original := FirstSlice.HoldFast_HoldFast_FirstSlice.",
        "Module Erased := PacketWithoutTheorems.HoldFast_HoldFast_FirstSlice.",
        "Definition statement {P : Prop} (_ : P) : Prop := P.",
        *(f"Definition retained_{name} : @Original.{before[name]} = @Erased.{after[name]} := eq_refl."
          for name in terms),
        *(f"Definition contract_{name} : statement (@Original.{before[name]}) = "
          f"statement (@Erased.{after[name]}).\n"
          "Proof. cbv beta delta [statement]. try rewrite retained_PrepareAndValidatePacket.\n"
          "  try rewrite retained_PrepareAndValidatePacket_post_dst. reflexivity. Qed." for name in contracts),
    ]
    units.append(("PacketModuleErasure.v", ("\n".join(comparison) + "\n").encode("utf-8")))
    theorems = [f"retained_{name}" for name in terms]
    contract_equalities = [f"contract_{name}" for name in contracts]
    witnesses = [f"{module}.{table[name]}" for module, table in (("Original", before), ("Erased", after))
                 for name in contracts]
    return units, [*theorems, *contract_equalities, *witnesses], {
        "erased_theorems": removed,
        "original_elaboration_sha256": sha256_bytes(clean.gallina.encode("utf-8")),
        "source_sha256": checked.source_sha256,
        "syntax_sha256": sha256_bytes(checked.syntax),
        "elaboration_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
        "unit_sha256": {name: sha256_bytes(data) for name, data in units},
        "theorems": theorems,
        "contract_equalities": contract_equalities,
        "contract_witnesses": witnesses,
        "contract_statements_sha256": json_digest(statements),
    }


def _packet_erasure_units(clean: str, instrumented: str) -> list[tuple[str, bytes]]:
    units = _shared_packet_units(clean, "PacketInstrumented.v", instrumented)
    comparison = [
        "Require FirstSlice PacketInstrumented.",
        "Module Original := FirstSlice.HoldFast_HoldFast_FirstSlice.",
        "Module Instrumented := PacketInstrumented.HoldFast_HoldFast_FirstSlice.",
        *(f"Definition equal_{name} : @Original.{name} = @Instrumented.{name} := eq_refl."
          for name in _ERASURE_EXPORTS),
        "Definition swapped_destination_claim : Prop := forall dst pkt,",
        "  Original.holdfast_d54_PrepareAndValidatePacket_post_dst dst pkt =",
        "  Instrumented.holdfast_d54_PrepareAndValidatePacket_post_dst pkt dst.",
        "Fail Definition accept_swapped_destination : swapped_destination_claim := fun dst pkt => eq_refl.",
    ]
    units.append(("PacketProofErasure.v", ("\n".join(comparison) + "\n").encode("utf-8")))
    return units


def _verify_pure_inline_proof_neighbor(
    root: Path,
    source_bytes: bytes,
    clean_core: JsonObject,
    clean_checked: CheckedElaboration,
    clean_c: str,
    *,
    replay_rocq: bool,
) -> JsonObject:
    """Check the instrumented source at its executable syntax, C11 and Gallina endpoints."""
    pure_source = source_bytes
    for site, instrumented in (
        (b"    pkt[0] = b0;", b"    pkt[0] = b0;\n    assert pkt[0] == b0;"),
        (b"    var payloadView = dst.Slice(4, payloadLen);",
         b"    assert payloadLen <= 4usize;\n    var payloadView = dst.Slice(4, payloadLen);"),
        (b"    var u8 acc = 0x5A ^ rawLen;",
         b"    assert payloadLen <= 4usize;\n    proof { assert rawLen == rawLen; }\n    var u8 acc = 0x5A ^ rawLen;"),
        (b"    dst.Fill(0, 8, 0x00);",
         b"    dst.Fill(0, 8, 0x00);\n    assert dst[0] == 0x00;\n    proof {\n        assert dst[7] == 0x00;\n    }"),
    ):
        if pure_source.count(site) != 1:
            raise ValueError("pure inline proof neighbor requires a unique insertion site")
        pure_source = pure_source.replace(site, instrumented, 1)
    with parser.cached_build(root) as compiled:
        pure_parsed = parser.parse_source(compiled, pure_source, surface=True)
    pure_checked = first_slice._elaborate_packet(pure_source, pure_parsed)
    observations: list[JsonObject] = []
    pure_c, _ = first_slice.lower_to_c(pure_source, pure_parsed, checked=pure_checked, observations=observations)
    clean_norm = clean_c.replace(clean_checked.source_sha256, "<SRC>")
    pure_norm = pure_c.replace(pure_checked.source_sha256, "<SRC>")
    if clean_norm != pure_norm:
        raise ValueError("pure inline assert/proof insertion changed lowered C11")

    pure_core = _extract_core_from_artifacts(pure_source, pure_parsed, pure_checked, pure_c, observations)
    if pure_core["erased_runtime_steps"] != clean_core["erased_runtime_steps"]:
        raise ValueError("pure inline assert/proof insertion changed erased runtime steps")
    _match_runtime_projections(
        cast("Mapping[str, object]", clean_core["runtime_projection_sha256"]),
        cast("Mapping[str, object]", pure_core["runtime_projection_sha256"]),
    )
    inline_proofs = cast("list[JsonObject]", pure_core["inline_proof_statements"])
    declarations = [name for name in _HELPER_FUNCTIONS if any(proof["declaration"] == name for proof in inline_proofs)]
    if len(inline_proofs) != 6 or tuple(declarations) != _HELPER_FUNCTIONS:
        raise ValueError("expected six extracted inline proof statements across all four packet functions")
    units = _packet_erasure_units(clean_checked.gallina, pure_checked.gallina)
    theorems = [f"equal_{name}" for name in _ERASURE_EXPORTS]
    if replay_rocq:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=("PacketProofErasure",), theorem_refs=theorems,
            module_name="PacketProofErasure", prefix="holdfast-packet-proof-erasure-",
        )
        if axioms:
            raise ValueError(f"packet proof erasure equality has unexpected axioms: {axioms}")
    return {
        "inline_proof_count": len(inline_proofs),
        "inline_proof_declarations": declarations,
        "erased_steps_identical": True,
        "normalized_c11_identical": True,
        "runtime_projection_identical": True,
        "rocq_verified": replay_rocq,
        "source_package": pure_core["source_package"],
        "theorems": theorems,
        "refusal_control": "swapped_destination_arguments",
        "unit_sha256": {name: sha256_bytes(data) for name, data in units},
    }


def qualify_packet_source_core(root: Path, *, replay_rocq: bool = True) -> JsonObject:
    """Qualify the authored core and identify the generated binding by its digest.

    ``rocq_verified`` records whether Rocq checked that binding.
    """
    source_bytes = parser.read_source(root / EXAMPLE_RELPATH)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source_bytes, surface=True)
    checked = first_slice._elaborate_packet(source_bytes, parsed)
    observations: list[dict[str, object]] = []
    lowered_c, _ = first_slice.lower_to_c(
        source_bytes, parsed, checked=checked, observations=observations
    )
    core_report = _extract_core_from_artifacts(
        source_bytes, parsed, checked, lowered_c, observations
    )

    pure_neighbor = _verify_pure_inline_proof_neighbor(
        root, source_bytes, core_report, checked, lowered_c, replay_rocq=replay_rocq,
    )
    erasure_units, erasure_refs, module_erasure = _module_erasure_units(root, core_report, checked)
    negative_controls = _run_negative_controls(
        root, source_bytes, parsed, checked, lowered_c, observations
    )

    binding_text = _render_binding_rocq(core_report)
    proof_dir = root / "tools" / "rocq"
    units = [
        *erasure_units,
        *((name, (proof_dir / name).read_bytes()) for name in PACKET_PROOF_UNITS),
        ("PacketAuthoredBinding.v", binding_text.encode("utf-8")),
    ]
    unit_sha256 = {name: sha256_bytes(data) for name, data in units}
    rocq_report: JsonObject = {
        **(_replay_rocq_binding(units, erasure_refs) if replay_rocq else {"rocq_verified": False, "axioms": []}),
        "core_theorems": list(PACKET_AUTHORED_CORE_THEOREMS),
        "binding_theorems": list(PACKET_AUTHORED_BINDING_THEOREMS),
        "predicate_syntax_theorems": list(PACKET_PREDICATE_SYNTAX_THEOREMS),
        "guard_site_theorems": list(PACKET_GUARD_SITE_THEOREMS),
        "destination_write_syntax_theorems": list(PACKET_DESTINATION_WRITE_SYNTAX_THEOREMS),
        "return_syntax_theorems": list(PACKET_RETURN_SYNTAX_THEOREMS),
        "helper_syntax_theorems": list(PACKET_HELPER_SYNTAX_THEOREMS),
        "validator_body_syntax_theorems": list(PACKET_VALIDATOR_BODY_SYNTAX_THEOREMS),
        "declaration_syntax_theorems": list(PACKET_DECLARATION_SYNTAX_THEOREMS),
        "contract_syntax_theorems": list(PACKET_CONTRACT_SYNTAX_THEOREMS),
        "package_theorems": list(PACKET_PACKAGE_THEOREMS),
        "reconstruction_theorems": list(PACKET_RECONSTRUCTION_THEOREMS),
        "outcome_theorems": list(PACKET_OUTCOME_THEOREMS),
    }

    return {
        "schema": 1,
        "item": "Q25at",
        "accepted": True,
        "deployed_claims_closed": False,
        "open_refinement_claims": core_report["open_refinement_claims"],
        "core": core_report,
        "pure_inline_proof_neighbor": pure_neighbor,
        "module_erasure": {**module_erasure, "rocq_verified": rocq_report["rocq_verified"]},
        "negative_controls": negative_controls,
        "rocq": {**rocq_report, "binding_sha256": unit_sha256["PacketAuthoredBinding.v"], "unit_sha256": unit_sha256},
    }


def main(argv: list[str] | None = None) -> int:
    _ = argv
    root = Path(__file__).resolve().parents[2]
    report = qualify_packet_source_core(root, replay_rocq=True)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
