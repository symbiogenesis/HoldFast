# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25at authored packet validator core extraction, Rocq binding, and negative controls."""

from __future__ import annotations

import copy
import re
import tempfile
from collections.abc import Mapping
from dataclasses import replace
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    first_slice,
    packet_source_core,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _rocq_core_proofs_case() -> None:
    rocq_text = packet_source_core.PACKET_AUTHORED_CORE_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    ensure(
        not solver_ledger.ledger(rocq_text),
        "packet_authored_core.v must declare zero axioms",
    )
    ensure(
        len(packet_source_core.PACKET_AUTHORED_CORE_THEOREMS) == 29,
        f"expected 29 theorems, got {len(packet_source_core.PACKET_AUTHORED_CORE_THEOREMS)}",
    )
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", rocq_text.encode("utf-8")),
        ],
        audit_imports=("packet_authored_core",),
        theorem_refs=[
            f"PacketAuthoredCore.{name}"
            for name in packet_source_core.PACKET_AUTHORED_CORE_THEOREMS
        ],
        module_name="PacketAuthoredCore",
        audit_filename="AuditPacketAuthoredCoreTest.v",
        prefix="holdfast-packet-core-test-",
    )
    ensure(axioms == [], f"expected 0 axioms under rocqchk, got {axioms!r}")


def _extract_authored_core_case() -> None:
    report = packet_source_core.extract_authored_packet_core(ROOT)
    ensure(report.get("schema") == 1, f"unexpected schema: {report.get('schema')!r}")
    ensure(report.get("item") == "Q25at", f"unexpected item: {report.get('item')!r}")
    ensure(report.get("deployed_claims_closed") is False, "deployed_claims_closed must stay False")
    open_claims = cast("dict[str, object]", report.get("open_refinement_claims", {}))
    ensure({"Q25ao", "Q35d"} <= set(open_claims), f"missing open refinement claims: {open_claims!r}")

    pkg = cast("dict[str, object]", report["source_package"])
    for key in ("source_sha256", "syntax_sha256", "elaboration_sha256", "lowered_c_sha256"):
        val = pkg.get(key)
        ensure(isinstance(val, str) and len(val) == 64, f"invalid {key}: {val!r}")

    exits = cast("list[dict[str, object]]", report["return_paths"])
    ensure(
        [e["exit"] for e in exits]
        == ["FramingShort", "BadMagicOrFlags", "LengthOutOfBounds", "ChecksumRejected", "ValidatedPacket"],
        f"unexpected exit order: {exits!r}",
    )
    ensure(exits[-1]["readonly_view"] is True, "ValidatedPacket exit must return a read-only view")
    source = parser.read_source(ROOT / packet_source_core.EXAMPLE_RELPATH)
    predicates = []
    for exit_ in exits[:-1]:
        start, end = cast("list[int]", exit_["predicate_span"])
        predicates.append(source[start:end].decode("utf-8"))
    ensure(
        predicates == [
            "dst.Length < 8 || pkt.Length < 4 || !dst.Disjoint(pkt)",
            "magic != 0x56 || flags != 0x01",
            "payloadLen > 4 || 4 + payloadLen > pkt.Length || 4 + payloadLen > dst.Length",
            "actualChecksum != expectedChecksum",
        ],
        f"unexpected packet predicate spans: {predicates!r}",
    )
    for header, path in zip(cast("list[dict[str, object]]", report["guard_headers"]), exits[:-1], strict=True):
        start, stop = cast("list[int]", header["header_span"])
        ensure(header["header_hex"] == source[start:stop].hex() and header["condition_span"] == path["predicate_span"],
               "Rocq predicate input must retain the exact authored header bytes and condition span")

    bindings = cast("dict[str, dict[str, object]]", report["guard_input_bindings"])
    for name, expression in (("magic", "pkt[0]"), ("rawLen", "pkt[1]"), ("expectedChecksum", "pkt[2]"),
                             ("flags", "pkt[3]"), ("payloadLen", "usize.From(rawLen)")):
        row = bindings[name]
        start, stop = cast("list[int]", row["statement_span"])
        left, right = cast("list[int]", row["value_span"])
        statement = f"let {name} = {expression};".encode()
        ensure(source[start:stop] == statement == bytes.fromhex(cast("str", row["statement_hex"]))
               and source[left:right] == expression.encode(), f"wrong authored bytes for {name}: {row}")

    framing_sites = cast("list[dict[str, object]]", report["framing_sites"])
    framing_source = []
    for site in framing_sites:
        start, end = cast("list[int]", site["span"])
        framing_source.append((site["operation"], source[start:end].decode("utf-8")))
    ensure(
        framing_source == [
            ("destination extent", "dst.Length < 8"),
            ("packet extent", "pkt.Length < 4"),
            ("disjoint call", "dst.Disjoint(pkt)"),
        ],
        f"unexpected framing spans: {framing_source!r}",
    )
    framing_program = report["framing_program"]
    ensure(
        framing_program == {"destination_minimum": 8, "packet_minimum": 4},
        f"unexpected framing program: {framing_program!r}",
    )

    header_sites = cast("list[dict[str, object]]", report["header_sites"])
    header_source = []
    for site in header_sites:
        start, end = cast("list[int]", site["span"])
        header_source.append((site["operation"], source[start:end].decode("utf-8")))
    ensure(
        header_source == [
            ("magic byte read", "pkt[0]"),
            ("magic comparison", "magic != 0x56"),
            ("flags byte read", "pkt[3]"),
            ("flags comparison", "flags != 0x01"),
        ],
        f"unexpected header spans: {header_source!r}",
    )
    header_program = report["header_program"]
    ensure(
        header_program == {"magic_offset": 0, "magic_byte": 0x56, "flags_offset": 3, "flags_byte": 0x01},
        f"unexpected header program: {header_program!r}",
    )

    length_sites = cast("list[dict[str, object]]", report["length_sites"])
    length_source = []
    for site in length_sites:
        start, end = cast("list[int]", site["span"])
        length_source.append((site["operation"], source[start:end].decode("utf-8")))
    ensure(
        length_source == [
            ("length byte read", "pkt[1]"),
            ("length widening", "usize.From(rawLen)"),
            ("payload limit", "payloadLen > 4"),
            ("packet extent", "4 + payloadLen > pkt.Length"),
            ("destination extent", "4 + payloadLen > dst.Length"),
        ],
        f"unexpected length spans: {length_source!r}",
    )
    length_program = report["length_program"]
    ensure(
        length_program == {"byte_offset": 1, "payload_limit": 4, "packet_offset": 4, "destination_offset": 4},
        f"unexpected length program: {length_program!r}",
    )

    scrubs = cast("list[dict[str, object]]", report["scrub_calls"])
    ensure(len(scrubs) == 1, f"unexpected scrub calls: {scrubs!r}")
    scrub = scrubs[0]
    start, end = cast("list[int]", scrub["span"])
    ensure(source[start:end] == b"dst.Fill(0, 8, 0x00);", f"unexpected scrub source span: {scrub!r}")
    ensure(
        scrub == {"span": [start, end], "target": "dst", "offset": 0, "length": 8, "fill": 0},
        f"unexpected scrub parameters: {scrub!r}",
    )

    copy_sites = cast("list[dict[str, object]]", report["copy_sites"])
    copy_source = [
        source[start:end].decode("utf-8")
        for start, end in (cast("list[int]", site["span"]) for site in copy_sites)
    ]
    ensure(
        copy_source == [
            "dst[0] = magic;",
            "dst[1] = rawLen;",
            "dst[2] = expectedChecksum;",
            "dst[3] = flags;",
            "CopyPacketToDst(ref dst, in pkt, payloadLen);",
            "dst.Slice(4, payloadLen)",
            "pkt.Slice(4, payloadLen)",
            "payloadView.CopyPrefix(pktPayload, payloadLen)",
        ],
        f"unexpected header and payload copy spans: {copy_source!r}",
    )
    destination_writes = cast("list[dict[str, object]]", report["destination_write_statements"])
    write_spans = [scrub["span"], *(site["span"] for site in copy_sites[:4])]
    ensure([row["span"] for row in destination_writes] == write_spans,
           "source statement evidence must cover the scrub and all four ordered header writes")
    ensure(
        [bytes.fromhex(cast("str", row["statement_hex"])) for row in destination_writes]
        == [b"dst.Fill(0, 8, 0x00);", *(statement.encode() for statement in copy_source[:4])],
        "source statement evidence must preserve the complete authored writes",
    )
    copy_program = report["copy_program"]
    ensure(
        copy_program == {
            "header_writes": [[0, 0], [1, 1], [2, 2], [3, 3]], "destination_offset": 4, "packet_offset": 4,
        },
        f"unexpected copy program: {copy_program!r}",
    )

    view = cast("dict[str, object]", report["returned_view"])
    return_statements = cast("list[dict[str, object]]", report["return_statements"])
    return_paths = cast("list[dict[str, object]]", report["return_paths"])
    ensure([row["span"] for row in return_statements] == [path["span"] for path in return_paths],
           "return statement evidence must cover all five projected paths")
    ensure(
        [bytes.fromhex(cast("str", row["statement_hex"])) for row in return_statements]
        == [
            b"return Err(FramingShort);",
            b"return Err(BadMagicOrFlags);",
            b"return Err(LengthOutOfBounds);",
            b"return Err(ChecksumRejected);",
            b"return Ok(ValidatedPacket(payloadLen, in dst.Slice(4, payloadLen).ReadOnly()));",
        ],
        "source statement evidence must preserve the complete authored returns",
    )
    slice_start, slice_end = cast("list[int]", view["slice_span"])
    readonly_start, readonly_end = cast("list[int]", view["read_only_span"])
    ensure(
        {key: value for key, value in view.items() if key not in {"slice_span", "read_only_span"}}
        == {"origin": "dst", "offset": 4, "length_binding": "payloadLen", "read_only": True},
        f"unexpected returned view program: {view!r}",
    )
    ensure(
        source[slice_start:slice_end] == b"dst.Slice(4, payloadLen)"
        and source[readonly_start:readonly_end] == b"dst.Slice(4, payloadLen).ReadOnly()"
        and slice_start == readonly_start
        and slice_end < readonly_end,
        f"unexpected returned view source spans: {view!r}",
    )

    checksum_sites = cast("list[dict[str, object]]", report["checksum_sites"])
    checksum_source = []
    for site in checksum_sites:
        start, end = cast("list[int]", site["span"])
        checksum_source.append((site["operation"], source[start:end].decode("utf-8")))
    ensure(
        checksum_source == [
            ("seed", "0x5A ^ rawLen"),
            ("loop range", "0..4usize"),
            ("payload guard", "i < payloadLen"),
            ("payload read", "pkt[4 + i]"),
            ("accumulator update", "acc = acc ^ pkt[4 + i];"),
            ("return value", "acc"),
        ],
        f"unexpected checksum spans: {checksum_source!r}",
    )
    checksum_program = report["checksum_program"]
    ensure(
        checksum_program == {"seed": 0x5A, "start": 0, "limit": 4, "payload_offset": 4},
        f"unexpected checksum program: {checksum_program!r}",
    )
    declarations = cast("dict[str, dict[str, object]]", report["declaration_headers"])
    ensure(set(declarations) == {"ValidationError", "ValidatedPacket", "CopyPacketToDst", "ComputePacketChecksum",
                                  "PrepareAndValidatePacket"}, "packet ABI evidence requires five declarations")
    for name, row in declarations.items():
        start, stop = cast("list[int]", row["span"])
        raw = bytes.fromhex(cast("str", row["header_hex"]))
        ensure(source[start:stop] == raw and name.encode() in raw, f"incorrect source bytes for {name}")
        if name not in {"ValidationError", "ValidatedPacket"}:
            ensure(source[stop:].startswith(b"requires "), f"header must end at the first obligation of {name}")
    bodies = cast("dict[str, dict[str, object]]", report["helper_bodies"])
    calls = cast("dict[str, dict[str, object]]", report["helper_call_statements"])
    body = cast("dict[str, object]", report["validator_body"])
    contract_blocks = cast("dict[str, dict[str, object]]", report["contract_blocks"])
    for name, counts in {"CopyPacketToDst": (9, 0), "ComputePacketChecksum": (3, 0),
                         "PrepareAndValidatePacket": (3, 10)}.items():
        left, right = cast("list[int]", contract_blocks[name]["span"])
        function_body = bodies.get(name, body)
        ensure(left == cast("list[int]", declarations[name]["span"])[1]
               and right == cast("list[int]", function_body["span"])[0], f"{name} contract coverage must be contiguous")
        raw = bytes.fromhex(cast("str", contract_blocks[name]["contract_hex"]))
        ensure(raw == source[left:right] and (raw.count(b"requires "), raw.count(b"ensures ")) == counts,
               f"{name} must retain every clause from the source bytes")
    start, stop = cast("list[int]", body["span"])
    raw_body = source[start:stop]
    ensure(raw_body == bytes.fromhex(cast("str", body["body_hex"])),
           "validator body must retain its exact source bytes")
    ensure(raw_body.startswith(b"{") and raw_body.endswith(b"}")
           and raw_body.count(b"return ") == 5,
           "validator span must include the complete authored block and all five returns")
    ensure(set(bodies) == set(calls) == {"ComputePacketChecksum", "CopyPacketToDst"},
           "both helper bodies and invocation statements must be present")
    for rows, field in ((bodies, "body_hex"), (calls, "statement_hex")):
        for name, row in rows.items():
            start, stop = cast("list[int]", row["span"])
            ensure(source[start:stop] == bytes.fromhex(cast("str", row[field])), f"{name} source bytes differ")
            if field == "body_hex":
                ensure(source[start:start + 1] == b"{" and source[stop - 1:stop] == b"}",
                       f"{name} must retain its complete block body")
    ensure(bytes.fromhex(cast("str", calls["ComputePacketChecksum"]["statement_hex"])) ==
           b"let actualChecksum = ComputePacketChecksum(in pkt, rawLen, payloadLen);",
           "checksum call must retain the entire authored binding")
    ensure(bytes.fromhex(cast("str", calls["CopyPacketToDst"]["statement_hex"])) ==
           b"CopyPacketToDst(ref dst, in pkt, payloadLen);", "copy call must retain borrow modes and arguments")

    ensure(
        report.get("proof_erasure_runtime_projection_identical") is True,
        "proof-erased runtime AST projection must match original",
    )
    runtime_digests = cast("dict[str, str]", report["runtime_projection_sha256"])
    ensure(
        set(runtime_digests) == {"WritePacket8", "CopyPacketToDst", "ComputePacketChecksum", "PrepareAndValidatePacket"}
        and all(re.fullmatch(r"[0-9a-f]{64}", digest) for digest in runtime_digests.values())
        and len(set(runtime_digests.values())) == 4,
        f"expected full runtime projections for all four packet functions: {runtime_digests!r}",
    )

    guards = cast("list[dict[str, object]]", report["guarded_usize_add_sites"])
    ensure(len(guards) == 3, f"expected 3 guarded usize addition sites, got {len(guards)}")
    ensure(
        all(
            g["width"] == "usize"
            and g["operand_width_bits"] == 64
            and g["guard_discharged"] is True
            and cast("list[int]", g["span"])[0] < cast("list[int]", g["span"])[1]
            for g in guards
        ),
        f"invalid guard site metadata: {guards!r}",
    )
    ensure(
        [g["c_expression"] for g in guards] == ["(4UL + i)", "(4UL + payloadLen)", "(4UL + payloadLen)"],
        f"unexpected lowered C guard expressions: {guards!r}",
    )
    lowered = bytes.fromhex(cast("str", report["lowered_c_hex"]))
    ensure(sha256_bytes(lowered) == cast("dict[str, str]", report["source_package"])["lowered_c_sha256"],
           "the guard reader must see the same C unit as the packet source package")
    cursor = 0
    for site, rhs, indices in zip(guards, (b"i", b"payloadLen", b"payloadLen"), (range(4), [4], [5]), strict=True):
        start, end = cast("list[int]", site["span"])
        left, right = cast("list[list[int]]", site["operand_spans"])
        ensure(source[start:end] == b"4 + " + rhs and source[slice(*left)] == b"4" and source[slice(*right)] == rhs,
               "addition must preserve both operand spans")
        c_start, c_end = cast("list[int]", site["c_span"])
        ensure(cursor <= c_start and lowered[c_start:c_end] == b"(4UL + " + rhs + b")",
               "each addition must have its own ordered C expression")
        ensure(site["guard_theorems"] == [
            f"HoldFast_HoldFast_FirstSlice.holdfast_word_{start}_{end}_{i}" for i in indices
        ], "each site must consume its own guard equations")
        cursor = c_end

    effects = cast("dict[str, dict[str, object]]", report["effects"])
    pavp_eff = effects["PrepareAndValidatePacket"]
    ensure(
        pavp_eff["writes"] == ["dst"]
        and pavp_eff["reads"] == ["pkt"]
        and pavp_eff["calls"] == ["ComputePacketChecksum", "CopyPacketToDst"],
        f"unexpected PrepareAndValidatePacket effects: {pavp_eff!r}",
    )
    ensure(effects["WritePacket8"]["writes"] == ["pkt"], f"unexpected WritePacket8 effects: {effects['WritePacket8']!r}")

    loans = cast("list[dict[str, object]]", report["loan_disposal_summary"])
    ensure(
        [(loan["span"], loan["outcome"]) for loan in loans] == [(exit_["span"], exit_["outcome"]) for exit_ in exits],
        f"loan observations differ from source exits: {loans!r}",
    )
    ensure(all(entry["local_loans_closed"] is True for entry in loans), f"unclosed loans: {loans!r}")
    ensure(
        all(entry["observed_inputs"] == [] for entry in loans if entry["outcome"] == "Err"),
        f"error exit leaked borrowed input: {loans!r}",
    )
    ensure(
        loans[-1]["outcome"] == "Ok"
        and loans[-1]["observed_inputs"] == ["dst"]
        and loans[-1]["returned_view_region"] == "'dst",
        f"unexpected Ok exit loan summary: {loans[-1]!r}",
    )


def _qualify_packet_source_core_case() -> None:
    report = packet_source_core.qualify_packet_source_core(ROOT, replay_rocq=True)
    ensure(report.get("accepted") is True, f"qualification failed: {report!r}")
    ensure(report.get("deployed_claims_closed") is False, "deployed_claims_closed must remain False")

    rocq = cast("dict[str, object]", report["rocq"])
    ensure(rocq.get("rocq_verified") is True, f"expected rocq_verified=True: {rocq!r}")
    ensure(rocq.get("axioms") == [], f"expected 0 axioms in PacketAuthoredBinding, got {rocq.get('axioms')!r}")
    ensure(rocq["predicate_syntax_theorems"] == ["binding_parses_authored_predicates", "binding_parses_authored_guard_inputs"],
           "Rocq must audit the authored guard headers and their input binding equalities")
    ensure(rocq["guard_site_theorems"] == [
        "binding_guard_source_sites", "binding_guard_word_equations", "binding_guard_nonoverflow",
    ], "Rocq must audit the three additions and all six word equations")
    ensure(rocq["destination_write_syntax_theorems"] == ["binding_parses_authored_destination_writes"],
           "Rocq must audit the authored scrub and header-write equations")
    ensure(rocq["return_syntax_theorems"] == ["binding_parses_authored_returns"],
           "Rocq must audit all authored return statements")
    ensure(rocq["helper_syntax_theorems"] == ["binding_parses_authored_helpers"],
           "Rocq must audit helper bodies and borrowed call statements")
    ensure(rocq["validator_body_syntax_theorems"] == ["binding_parses_authored_validator_body"],
           "Rocq must audit complete coverage and source order of the validator body")
    ensure(rocq["declaration_syntax_theorems"] == ["binding_parses_packet_declarations"],
           "Rocq must audit the ordered packet types, entry point and helper signatures")
    ensure(rocq["contract_syntax_theorems"] == ["binding_parses_packet_contracts", "binding_guards_supply_helper_requirements"],
           "Rocq must audit the authored contracts and guard-derived helper premises")
    ensure(rocq["package_theorems"] == [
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
    ], "packet file audit must connect the exact source, classifier, caller and changed-specification control")
    ensure(rocq["reconstruction_theorems"] == [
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
    ], "the reconstruction audit must include both proofs and controls")
    ensure(rocq["outcome_theorems"] == [
        "checked_outcome_classifier", "checked_outcome_equality", "changed_outcome_refused", "reduced_limit_breaks_equality",
    ], "outcome audit must cover both agreement and refusal")
    ensure(
        rocq.get("core_theorems") == list(packet_source_core.PACKET_AUTHORED_CORE_THEOREMS),
        f"unexpected core theorem list: {rocq.get('core_theorems')!r}",
    )
    ensure(
        rocq.get("binding_theorems") == list(packet_source_core.PACKET_AUTHORED_BINDING_THEOREMS),
        f"unexpected binding theorem list: {rocq.get('binding_theorems')!r}",
    )
    generated_report = packet_source_core.qualify_packet_source_core(ROOT, replay_rocq=False)
    generated = cast("dict[str, object]", generated_report["rocq"])
    binding_digest = rocq["binding_sha256"]
    ensure(isinstance(binding_digest, str) and len(binding_digest) == 64, f"invalid binding digest: {binding_digest!r}")
    ensure(
        generated["rocq_verified"] is False and generated["binding_sha256"] == binding_digest,
        f"binding digest or replay status differs in generation mode: {generated!r}",
    )

    core = cast("dict[str, object]", report["core"])
    package = cast("dict[str, str]", core["source_package"])
    proof_units = ("packet_span_layout.v", "packet_authored_core.v", "packet_source_correspondence.v",
                   "packet_elaborated_execution.v", "packet_package_syntax.v", "packet_outcome_syntax.v",
                   "sync_core.v", "packet_caller.v", "packet_contract.v",
                   "packet_auxiliary.v", "packet_laws.v", "packet_resources.v",
                   "packet_entry_exclusion.v", "packet_entry_bridge.v", "packet_guarded_resources.v", "packet_result_storage.v")
    module_erasure = cast("dict[str, object]", report["module_erasure"])
    module_units = cast("dict[str, str]", module_erasure["unit_sha256"])
    original = first_slice.packet_gallina(ROOT)
    shared = rocq_cache.with_shared_prelude(original.decode("utf-8"))
    ensure(module_erasure["original_elaboration_sha256"] == package["elaboration_sha256"] == sha256_bytes(original)
           and shared is not None and module_units["FirstSlice.v"] == sha256_bytes(shared.encode("utf-8")),
           "the packet proofs must use the same elaboration under the exact shared prelude")
    expected_units = {
        **module_units,
        **{name: sha256_bytes((TOOLS / "rocq" / name).read_bytes()) for name in proof_units},
        "PacketAuthoredBinding.v": binding_digest,
    }
    ensure(rocq["unit_sha256"] == expected_units == generated["unit_sha256"],
           "packet execution evidence must bind the exact elaboration, proof dependencies and generated binding")
    ensure(core["expected_checksum_offset"] == 2, "checksum comparison must use the authored declaration byte")
    binding = packet_source_core._render_binding_rocq(core)
    ensure(binding.count("PacketResultStorage.scenario extracted_model erased_run ") == 9,
           "the erased validator must replay every entry observer scenario")
    for key in ("source_sha256", "syntax_sha256", "elaboration_sha256", "lowered_c_sha256"):
        digest = package[key]
        ensure(f"Definition extracted_{key} : N := {int(digest, 16)}%N." in binding, f"binding omits full {key}")
        last_digit = "1" if digest.endswith("0") else "0"
        changed = {**core, "source_package": {**package, key: digest[:-1] + last_digit}}
        ensure(packet_source_core._render_binding_rocq(changed) != binding, f"same-prefix {key} reused the binding")
    runtime_digests = cast("dict[str, str]", core["runtime_projection_sha256"])
    for name, digest in runtime_digests.items():
        ensure(f"Definition extracted_{name}_runtime_sha256 : N := {int(digest, 16)}%N." in binding,
               f"binding omits full runtime projection digest for {name}")
        last_digit = "1" if digest.endswith("0") else "0"
        changed = {**core, "runtime_projection_sha256": {**runtime_digests, name: digest[:-1] + last_digit}}
        ensure(packet_source_core._render_binding_rocq(changed) != binding,
               f"same-prefix runtime digest for {name} reused the binding")

    generated_erasure = cast("dict[str, object]", generated_report["module_erasure"])
    ensure(module_erasure["rocq_verified"] is True and generated_erasure["rocq_verified"] is False
           and {**generated_erasure, "rocq_verified": True} == module_erasure,
           "offline reconstruction must recover the exact module erasure inputs")
    retained = cast("list[str]", module_erasure["theorems"])
    ensure(len(retained) == len(set(retained)) == 24 and {
        "retained_ValidationError", "retained_ValidatedPacket_PayloadView", "retained_MakePacket8",
        "retained_WritePacket8_post_pkt", "retained_PrepareSliceHeader_post_dst", "retained_SpecPacketOutcome",
        "retained_PacketOutcome", "retained_CopyPacketToDst_post_dst", "retained_ComputePacketChecksum",
        "retained_PrepareAndValidatePacket", "retained_PrepareAndValidatePacket_post_dst",
    } <= set(retained), "module erasure must cover every remaining computational definition")
    witnesses = cast("list[str]", module_erasure["contract_witnesses"])
    equalities = cast("list[str]", module_erasure["contract_equalities"])
    ensure(len(equalities) == 35 and equalities == [
        "contract_" + name.split("_", 2)[2] for name in witnesses if name.startswith("Original.")
    ], "each retained contract needs a kernel-checked proposition equality")
    ensure(len(witnesses) == len(set(witnesses)) == 70 and {
        "Original.holdfast_d54_PrepareAndValidatePacket_ensures_9",
        "Erased.holdfast_d42_PrepareAndValidatePacket_ensures_9",
    } <= set(witnesses), "audit the 35 retained contract proofs in both elaborations")
    pure_neighbor = cast("dict[str, object]", report["pure_inline_proof_neighbor"])
    generated_neighbor = cast("dict[str, object]", generated_report["pure_inline_proof_neighbor"])
    ensure(pure_neighbor["rocq_verified"] is True and generated_neighbor["rocq_verified"] is False
           and {**generated_neighbor, "rocq_verified": True} == pure_neighbor,
           "generation must identify exactly the same erasure proof inputs as kernel replay")
    neighbor_package = cast("dict[str, str]", pure_neighbor["source_package"])
    ensure(neighbor_package["source_sha256"] != package["source_sha256"]
           and neighbor_package["elaboration_sha256"] != package["elaboration_sha256"],
           "the erasure proof must bind a separately elaborated instrumented source")
    erasure_units = cast("dict[str, str]", pure_neighbor["unit_sha256"])
    ensure(set(module_units) == {"HoldFastPrelude.v", "FirstSlice.v", "PacketWithoutTheorems.v", "PacketModuleErasure.v"}
           and module_units["FirstSlice.v"] == erasure_units["FirstSlice.v"]
           and module_units["PacketWithoutTheorems.v"] != erasure_units["FirstSlice.v"],
           "module and inline erasure proofs must compare against the same original elaboration")
    ensure(set(erasure_units) == {"HoldFastPrelude.v", "FirstSlice.v", "PacketInstrumented.v", "PacketProofErasure.v"}
           and erasure_units["HoldFastPrelude.v"] == sha256_bytes(rocq_cache.prelude_source())
           and erasure_units["FirstSlice.v"] != erasure_units["PacketInstrumented.v"],
           "the erasure theorem must compare distinct elaborations under the shared prelude")
    exports = cast("list[str]", pure_neighbor["theorems"])
    ensure(len(exports) == 7 and any(name.endswith("WritePacket8_post_pkt") for name in exports)
           and any(name.endswith("CopyPacketToDst_post_dst") for name in exports)
           and any(name.endswith("PrepareAndValidatePacket_post_dst") for name in exports),
           "the kernel comparison must cover all four return values and all three mutable post-states")
    ensure(
        pure_neighbor.get("erased_steps_identical") is True
        and pure_neighbor.get("normalized_c11_identical") is True
        and pure_neighbor.get("runtime_projection_identical") is True
        and pure_neighbor.get("inline_proof_count") == 6
        and pure_neighbor.get("inline_proof_declarations")
        == ["WritePacket8", "CopyPacketToDst", "ComputePacketChecksum", "PrepareAndValidatePacket"],
        f"pure inline proof neighbor check failed: {pure_neighbor!r}",
    )

    neg = cast("list[dict[str, object]]", report["negative_controls"])
    expected_controls = {
        "swapped_error_precedence",
        "missing_protocol_scrub",
        "writable_returned_view",
        "impure_inline_proof_neighbor",
        "stale_source_package_digest",
        "diverged_lowered_c_guard_site",
        "changed_framing_predicate",
        "changed_framing_packet_extent",
        "changed_framing_disjoint_call",
        "changed_scrub_offset",
        "changed_scrub_length",
        "changed_scrub_value",
        "changed_scrub_receiver",
        "substituted_scrub_helper",
        "changed_header_predicate",
        "changed_flags_predicate",
        "changed_magic_read_offset",
        "changed_flags_read_offset",
        "header_read_before_framing",
        "changed_length_predicate",
        "changed_length_packet_offset",
        "changed_length_destination_offset",
        "changed_length_widening",
        "checksum_before_length_guard",
        "changed_checksum_predicate",
        "changed_payload_input",
        "changed_slice_offset",
        "changed_slice_length",
        "changed_slice_origin",
        "changed_copied_count",
        "changed_header_write",
        "changed_header_operator",
        "duplicate_header_write",
        "changed_copy_argument",
        "changed_destination_slice",
        "changed_packet_slice",
        "changed_packet_slice_offset",
        "changed_copy_extent",
        "extra_helper_write",
        "changed_checksum_seed",
        "changed_checksum_range_start",
        "changed_checksum_range_end",
        "changed_checksum_payload_guard",
        "changed_checksum_accumulation",
        "changed_checksum_read_offset",
        "changed_checksum_return",
        "extra_checksum_read",
        "changed_runtime_projection_WritePacket8",
        "changed_runtime_projection_CopyPacketToDst",
        "changed_runtime_projection_ComputePacketChecksum",
        "changed_runtime_projection_PrepareAndValidatePacket",
    }
    ensure(
        {cast("str", c["name"]) for c in neg} == expected_controls
        and all(c.get("refused") is True for c in neg),
        f"negative controls mismatch: {neg!r}",
    )


def _module_contract_erasure_case() -> None:
    def statement(index: int, binder: int, other: str) -> dict[str, str]:
        export = f"holdfast_d{index}_Check_ensures_0"
        source = f"Definition {export} : (forall holdfast_v{binder} : nat, holdfast_v{binder} = {other}) :=\n"
        return packet_source_core._module_contract_statements(
            source, {"Check_ensures_0": export, "Count": f"holdfast_d{index - 1}_Count"}, ["Check_ensures_0"],
        )

    expected = statement(5, 10, "holdfast_d4_Count")
    ensure(expected == statement(2, 7, "holdfast_d1_Count"), "erasure may renumber declarations and locals")
    ensure(expected != statement(2, 7, "holdfast_v7"), "a reflexive substitute must change the contract")
    with raises(ValueError, msg="a stale export number must refuse even with the same suffix"):
        statement(2, 7, "holdfast_d4_Count")


def _runtime_projection_erasure_case() -> None:
    source = parser.read_source(ROOT / packet_source_core.EXAMPLE_RELPATH)
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    declarations = packet_source_core._decl_map(parsed)
    original = packet_source_core._runtime_projections(declarations)
    writer = original["WritePacket8"]
    statements = cast("list[dict[str, object]]", cast("dict[str, object]", writer["body"])["statements"])
    first = statements[0]
    ensure(first["kind"] == "assignment" and packet_source_core._expression_shape(first["target"]) == ("index", "pkt", 0)
           and packet_source_core._expression_shape(first["value"]) == "b0"
           and packet_source_core._node_text(first["operator"]) == "=",
           f"runtime projection lost assignment operands: {first!r}")
    ensure("span" not in first and "contracts" not in writer, "runtime projection retains location or contract metadata")

    # Changing only a store operand in the eraser must fail even though the
    # enclosing statement and function structure are identical.
    erased = cast("dict[str, object]", packet_source_core._erase_proof_ast(declarations["WritePacket8"]))
    erased_statements = cast("list[dict[str, object]]", cast("dict[str, object]", erased["body"])["statements"])
    erased_statements[0]["value"] = erased_statements[1]["value"]
    with patch.object(packet_source_core, "_erase_proof_ast", return_value=erased), raises(
        ValueError, msg="erasure changed a runtime operand without changing the statement skeleton",
    ) as failure:
        packet_source_core._runtime_projections(declarations)
    ensure("proof erasure changed runtime projection for WritePacket8" in str(failure.exception),
           f"unexpected erasure refusal: {failure.exception}")


def _negative_controls_direct_case() -> None:
    raw = parser.read_source(ROOT / packet_source_core.EXAMPLE_RELPATH)
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, raw, surface=True)
    checked = first_slice._elaborate_packet(raw, parsed)
    observations: list[dict[str, object]] = []
    lowered_c, _ = first_slice.lower_to_c(raw, parsed, checked=checked, observations=observations)

    def with_syntax(mutated_parsed: Mapping[str, object]) -> CheckedElaboration:
        return replace(checked, syntax=CheckedElaboration.encode_syntax(mutated_parsed))

    # 1. swapped_error_precedence
    swapped = copy.deepcopy(dict(parsed))
    stmts = cast(
        "list[object]",
        cast("dict[str, object]", packet_source_core._decl_map(swapped)["PrepareAndValidatePacket"]["body"])["statements"],
    )
    stmts[7], stmts[8] = stmts[8], stmts[7]
    with raises(ValueError, msg="swapped error precedence must be refused") as exc1:
        packet_source_core._extract_core_from_artifacts(raw, swapped, with_syntax(swapped), lowered_c, observations)
    ensure("swapped error exit precedence" in str(exc1.exception), f"unexpected message: {exc1.exception}")

    # 2. missing_protocol_scrub
    noscrub = copy.deepcopy(dict(parsed))
    ns_stmts = cast(
        "list[object]",
        cast("dict[str, object]", packet_source_core._decl_map(noscrub)["PrepareAndValidatePacket"]["body"])["statements"],
    )
    del ns_stmts[1]
    with raises(ValueError, msg="missing protocol scrub must be refused") as exc2:
        packet_source_core._extract_core_from_artifacts(raw, noscrub, with_syntax(noscrub), lowered_c, observations)
    ensure("missing protocol work-area scrub" in str(exc2.exception), f"unexpected message: {exc2.exception}")

    # 3. writable_returned_view
    writable = copy.deepcopy(dict(parsed))
    w_stmts = cast(
        "list[dict[str, object]]",
        cast("dict[str, object]", packet_source_core._decl_map(writable)["PrepareAndValidatePacket"]["body"])["statements"],
    )
    ok_call = packet_source_core._unwrap_group(w_stmts[-1]["value"])
    vp_call = packet_source_core._unwrap_group(cast("list[object]", ok_call["arguments"])[0])
    in_unary = packet_source_core._unwrap_group(cast("list[dict[str, object]]", vp_call["arguments"])[1])
    ro_call = packet_source_core._unwrap_group(in_unary["value"])
    slice_call = packet_source_core._unwrap_group(packet_source_core._unwrap_group(ro_call["callee"])["value"])
    in_unary["value"] = slice_call
    with raises(ValueError, msg="writable returned view must be refused") as exc3:
        packet_source_core._extract_core_from_artifacts(raw, writable, with_syntax(writable), lowered_c, observations)
    ensure("writable returned view breaks authority" in str(exc3.exception), f"unexpected message: {exc3.exception}")

    # 4. impure_inline_proof_neighbor
    impure = raw.replace(
        b"    dst.Fill(0, 8, 0x00);",
        b"    dst.Fill(0, 8, 0x00);\n    proof { dst[0] = 0xFF; }",
        1,
    )
    with raises(HoldFastError, msg="impure inline proof block must be refused"):
        packet_source_core.extract_authored_packet_core(ROOT, impure)

    # 5. stale_source_package_digest
    with raises(ValueError, msg="stale source digest must be refused") as exc5:
        packet_source_core._extract_core_from_artifacts(raw + b"// stale\n", parsed, checked, lowered_c, observations)
    ensure("SourcePackage source_sha256 mismatch" in str(exc5.exception), f"unexpected message: {exc5.exception}")

    # 6. diverged_lowered_c_guard_site
    div_obs = copy.deepcopy(observations)
    for obs in div_obs:
        if obs.get("operation") == "+" and obs.get("declaration") == "ComputePacketChecksum":
            obs["width"] = "u32"
            break
    with raises(ValueError, msg="diverged lowered C guard site must be refused") as exc6:
        packet_source_core._extract_core_from_artifacts(raw, parsed, checked, lowered_c, div_obs)
    ensure("diverged lowered C guard site" in str(exc6.exception), f"unexpected message: {exc6.exception}")

    additions = [item for item in observations if item.get("operation") == "+"]
    operand_swap = [{**item, "operand_spans": additions[2]["operand_spans"]} if item is additions[1] else item
                    for item in observations]
    for changed in (operand_swap, [*observations, additions[0]]):
        with raises(ValueError, msg="reused guard operands or observations must refuse") as error:
            packet_source_core._extract_core_from_artifacts(raw, parsed, checked, lowered_c, changed)
        ensure("diverged lowered C guard site" in str(error.exception), str(error.exception))
    changed_c = lowered_c.replace("(4UL + payloadLen)", "(3UL + payloadLen)", 1)
    ensure(changed_c.count("(4UL + payloadLen)") == 1, "one intact copy must remain to challenge the guard check")
    for candidate_c, reason in ((changed_c, "diverged lowered C guard site"),
                                (changed_c + "/* (4UL + payloadLen) */", "exact regenerated lowering")):
        with raises(ValueError, msg="a different C occurrence cannot justify the changed addition") as error:
            packet_source_core._extract_core_from_artifacts(raw, parsed, checked, candidate_c, observations)
        ensure(reason in str(error.exception), str(error.exception))
    witness = solver_ledger.word_exports(checked.gallina)[0]
    missing_witness = replace(checked, gallina=checked.gallina.replace(witness, "changed_name"))
    with raises(ValueError, msg="a missing loop-index witness must refuse") as error:
        packet_source_core._extract_core_from_artifacts(raw, parsed, missing_witness, lowered_c, observations)
    ensure("missing or misplaced word equations" in str(error.exception), str(error.exception))

    origins = next(item for item in checked.borrow_origins if item.callable == "PrepareAndValidatePacket")
    *errors, success = origins.paths
    start, end = success.span
    variants = (
        ("missing return observations", ()),
        ("changed return span", (replace(origins, paths=(*errors, replace(success, span=(start + 1, end)))),)),
        ("changed return outcome", (replace(origins, paths=(*errors, replace(success, outcome="Err"))),)),
        ("changed return root", (replace(origins, paths=(*errors, replace(success, observed_inputs=("pkt",)))),)),
    )
    for name, changed_origins in variants:
        candidate = replace(checked, borrow_origins=changed_origins)
        with raises(ValueError, msg=f"{name} must be refused") as exc:
            packet_source_core._extract_core_from_artifacts(raw, parsed, candidate, lowered_c, observations)
        ensure("differ from the checked return origins" in str(exc.exception), f"unexpected {name} message: {exc.exception}")


def _predicate_source_replay() -> None:
    core = packet_source_core.extract_authored_packet_core(ROOT)
    headers = cast("list[dict[str, object]]", core["guard_headers"])
    prelude = ("From Stdlib Require Import Strings.String Lists.List NArith.NArith.\n"
               "Require Import packet_authored_core.\nImport ListNotations PacketAuthoredCore.\n")
    variants = (
        (1, b"0x56", b"86", 0, True),
        (1, b"0x56", b"0x57", 0, False),
        (0, b"pkt.Length < 4 || !dst.Disjoint(pkt)", b"(pkt.Length < 4 || !dst.Disjoint(pkt))", 0, False),
        (3, b"expectedChecksum", b"expectedChecksum pkt", 0, False),
        (3, b"expectedChecksum", b"expectedChecksum || pkt", len(b" || pkt"), False),
    )
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", packet_source_core.PACKET_AUTHORED_CORE_V.read_bytes()),
        ])
        for index, old, new, omitted, accepted in variants:
            row = headers[index]
            raw = bytes.fromhex(cast("str", row["header_hex"]))
            ensure(raw.count(old) == 1, f"missing unique predicate control {old!r}")
            start, stop = cast("list[int]", row["header_span"])
            left, right = cast("list[int]", row["condition_span"])
            delta = len(new) - len(old)
            replacement = {**row, "header_hex": raw.replace(old, new).hex(),
                           "header_span": [start, stop + delta], "condition_span": [left, right + delta - omitted]}
            changed = [*headers[:index], replacement, *headers[index + 1:]]
            proof = prelude + packet_source_core._predicate_parsing_proof({**core, "guard_headers": changed})
            result = rocq_cache.compile_cached_unit(directory, "Guards.v", proof.encode("utf-8"))
            ensure((result.returncode == 0) == accepted, f"unexpected predicate verdict for {new!r}: {result.stderr}")
            if not accepted:
                ensure(f'File "./Guards.v", line {len(proof.splitlines())},' in result.stderr,
                       f"changed header must fail at the parser equation: {result.stderr}")


def _guard_input_source_replay() -> None:
    core = packet_source_core.extract_authored_packet_core(ROOT)
    bindings = cast("dict[str, dict[str, object]]", core["guard_input_bindings"])
    prelude = ("From Stdlib Require Import Strings.String Lists.List NArith.NArith.\n"
               "Require Import packet_authored_core.\nImport ListNotations PacketAuthoredCore.\n"
               "Definition extracted_header := canonical_header.\nDefinition extracted_length := canonical_length.\n"
               "Definition extracted_expected_checksum_offset := 2.\n")
    variants = (
        ("magic", b"pkt[0]", b"pkt[0x00]", 0, True),
        ("rawLen", b"pkt[1]", b"pkt[2]", 0, False),
        ("expectedChecksum", b"let", b"var", 0, False),
        ("flags", b"flags", b"magic", 0, False),
        ("payloadLen", b"rawLen", b"magic", 0, False),
        ("payloadLen", b"usize.From(rawLen)", b"usize.From(rawLen) + 1", len(b" + 1"), False),
    )
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", packet_source_core.PACKET_AUTHORED_CORE_V.read_bytes()),
        ])
        for name, old, new, omitted, accepted in variants:
            row = bindings[name]
            start, stop = cast("list[int]", row["statement_span"])
            left, right = cast("list[int]", row["value_span"])
            raw = bytes.fromhex(cast("str", row["statement_hex"]))
            ensure(raw.count(old) == 1, f"missing unique guard input control {old!r}")
            delta = len(new) - len(old)
            replacement = {**row, "statement_hex": raw.replace(old, new).hex(), "statement_span": [start, stop + delta],
                           "value_span": [left, right + delta - omitted]}
            candidate = {**core, "guard_input_bindings": {**bindings, name: replacement}}
            proof = prelude + packet_source_core._guard_input_parsing_proof(candidate)
            result = rocq_cache.compile_cached_unit(directory, "GuardInputs.v", proof.encode())
            ensure((result.returncode == 0) == accepted, f"unexpected binding verdict for {new!r}: {result.stderr}")
            if not accepted:
                ensure(f'File "./GuardInputs.v", line {len(proof.splitlines())},' in result.stderr,
                       f"changed binding must fail at the parser equation: {result.stderr}")
        proof = (prelude.replace("extracted_expected_checksum_offset := 2", "extracted_expected_checksum_offset := 3")
                 + packet_source_core._guard_input_parsing_proof(core))
        result = rocq_cache.compile_cached_unit(directory, "GuardInputs.v", proof.encode())
        ensure(result.returncode != 0 and f'File "./GuardInputs.v", line {len(proof.splitlines())},' in result.stderr,
               f"unchanged source bytes admitted a different execution offset: {result.stderr}")


def _destination_write_source_replay() -> None:
    core = packet_source_core.extract_authored_packet_core(ROOT)
    rows = cast("list[dict[str, object]]", core["destination_write_statements"])
    prelude = ("From Stdlib Require Import Strings.String Lists.List NArith.NArith.\n"
               "Require Import packet_authored_core.\nImport ListNotations PacketAuthoredCore.\n"
               "Definition extracted_header := canonical_header.\nDefinition extracted_length := canonical_length.\n"
               "Definition extracted_expected_checksum_offset := 2.\n"
               "Definition extracted_scrub := canonical_scrub.\nDefinition extracted_copy := canonical_copy.\n")
    variants = (
        (0, b"8", b"0x08", True),
        (1, b"[0]", b"[ 0x00 ]", True),
        (0, b"dst", b"pkt", False),
        (0, b"Fill", b"Write", False),
        (0, b"(0,", b"(1,", False),
        (0, b"8", b"7", False),
        (0, b"0x00", b"0x01", False),
        (0, b";", b"; dst[0] = magic;", False),
        (2, b"[1]", b"[2]", False),
        (3, b"expectedChecksum", b"magic", False),
        (4, b"=", b"+=", False),
        (4, b";", b"", False),
    )
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", packet_source_core.PACKET_AUTHORED_CORE_V.read_bytes()),
        ])
        for index, old, new, accepted in variants:
            row = rows[index]
            start, stop = cast("list[int]", row["span"])
            raw = bytes.fromhex(cast("str", row["statement_hex"]))
            ensure(raw.count(old) == 1, f"missing unique destination write control {old!r}")
            replacement = {**row, "statement_hex": raw.replace(old, new).hex(),
                           "span": [start, stop + len(new) - len(old)]}
            candidate = {**core, "destination_write_statements": [*rows[:index], replacement, *rows[index + 1:]]}
            proof = prelude + packet_source_core._destination_write_parsing_proof(candidate)
            result = rocq_cache.compile_cached_unit(directory, "Writes.v", proof.encode())
            ensure((result.returncode == 0) == accepted, f"unexpected source write verdict for {new!r}: {result.stderr}")
            if not accepted:
                ensure(f'File "./Writes.v", line {len(proof.splitlines())},' in result.stderr,
                       f"changed write must fail at the parser equation: {result.stderr}")
        controls = (
            (prelude.replace("extracted_scrub := canonical_scrub", "extracted_scrub := mkAuthoredScrub 0 7 0"), rows),
            (prelude.replace("extracted_copy := canonical_copy", "extracted_copy := mkAuthoredCopy [(0, 1); (1, 1); (2, 2); (3, 3)] 4 4"), rows),
            (prelude, [rows[0], rows[2], rows[1], *rows[3:]]),
            (prelude, [*rows[:-1], rows[-2]]),
            (prelude, [{**rows[0], "span": [0, 1]}, *rows[1:]]),
        )
        for prefix, writes in controls:
            proof = prefix + packet_source_core._destination_write_parsing_proof(
                {**core, "destination_write_statements": writes},
            )
            result = rocq_cache.compile_cached_unit(directory, "Writes.v", proof.encode())
            ensure(result.returncode != 0 and f'File "./Writes.v", line {len(proof.splitlines())},' in result.stderr,
                   f"source write evidence admitted a changed projection or interval: {result.stderr}")
    with raises(ValueError, msg="incomplete destination write evidence must refuse"):
        packet_source_core._destination_write_parsing_proof({**core, "destination_write_statements": rows[:-1]})


def _return_source_replay() -> None:
    core = packet_source_core.extract_authored_packet_core(ROOT)
    rows = cast("list[dict[str, object]]", core["return_statements"])
    prelude = ("From Stdlib Require Import Strings.String Lists.List NArith.NArith.\n"
               "Require Import packet_authored_core.\nImport ListNotations PacketAuthoredCore.\n"
               "Definition extracted_view := canonical_view.\n")
    variants = (
        (0, b"Err(", b"Err ( ", True),
        (4, b"Slice(4,", b"Slice(0x04,", True),
        (0, b"FramingShort", b"BadMagicOrFlags", False),
        (2, b"Err", b"Ok", False),
        (4, b"ValidatedPacket(payloadLen,", b"ValidatedPacket(rawLen,", False),
        (4, b"4, payloadLen", b"4, rawLen", False),
        (4, b"Slice(4,", b"Slice(3,", False),
        (4, b" in ", b" ref ", False),
        (4, b"dst.", b"pkt.", False),
        (4, b".ReadOnly()", b"", False),
        (3, b";", b"; return Err(ChecksumRejected);", False),
        (3, b";", b"", False),
    )
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", packet_source_core.PACKET_AUTHORED_CORE_V.read_bytes()),
        ])
        for index, old, new, accepted in variants:
            row = rows[index]
            start, stop = cast("list[int]", row["span"])
            raw = bytes.fromhex(cast("str", row["statement_hex"]))
            ensure(raw.count(old) == 1, f"missing unique return statement control {old!r}")
            replacement = {**row, "statement_hex": raw.replace(old, new).hex(),
                           "span": [start, stop + len(new) - len(old)]}
            candidate = {**core, "return_statements": [*rows[:index], replacement, *rows[index + 1:]]}
            proof = prelude + packet_source_core._return_parsing_proof(candidate)
            result = rocq_cache.compile_cached_unit(directory, "Returns.v", proof.encode())
            ensure((result.returncode == 0) == accepted, f"unexpected source return verdict for {new!r}: {result.stderr}")
            if not accepted:
                ensure(f'File "./Returns.v", line {len(proof.splitlines())},' in result.stderr,
                       f"changed return must fail at the parser equation: {result.stderr}")
        controls = (
            (prelude.replace("extracted_view := canonical_view", "extracted_view := mkAuthoredView true true 5"), rows),
            (prelude, [rows[1], rows[0], *rows[2:]]),
            (prelude, [rows[0], rows[0], *rows[2:]]),
            (prelude, [{**rows[0], "span": [0, 1]}, *rows[1:]]),
        )
        for prefix, statements in controls:
            proof = prefix + packet_source_core._return_parsing_proof({**core, "return_statements": statements})
            result = rocq_cache.compile_cached_unit(directory, "Returns.v", proof.encode())
            ensure(result.returncode != 0 and f'File "./Returns.v", line {len(proof.splitlines())},' in result.stderr,
                   f"return evidence admitted a changed projection or interval: {result.stderr}")
        first_stop = cast("list[int]", rows[0]["span"])[1]
        second_start, second_stop = cast("list[int]", rows[1]["span"])
        overlap = {**rows[1], "span": [first_stop - 1, first_stop - 1 + second_stop - second_start]}
        proof = prelude + packet_source_core._return_parsing_proof({**core, "return_statements": [rows[0], overlap, *rows[2:]]})
        result = rocq_cache.compile_cached_unit(directory, "Returns.v", proof.encode())
        ensure(result.returncode != 0 and f'File "./Returns.v", line {len(proof.splitlines())},' in result.stderr,
               f"return source intervals must be ordered and non-overlapping: {result.stderr}")
    with raises(ValueError, msg="incomplete return evidence must refuse"):
        packet_source_core._return_parsing_proof({**core, "return_statements": rows[:-1]})


def _helper_source_replay() -> None:
    core = packet_source_core.extract_authored_packet_core(ROOT)
    prelude = ("From Stdlib Require Import Strings.String Lists.List NArith.NArith.\n"
               "Require Import packet_authored_core.\nImport ListNotations PacketAuthoredCore.\n"
               "Definition extracted_copy := canonical_copy.\nDefinition extracted_checksum := canonical_checksum.\n")
    copy, checksum = "CopyPacketToDst", "ComputePacketChecksum"
    variants = (
        ("helper_bodies", checksum, b"0x5A", b"90", True),
        ("helper_bodies", checksum, b"4usize", b"0x04usize", True),
        ("helper_bodies", checksum, b"0x5A", b"0x5B", False),
        ("helper_bodies", checksum, b"u8 acc", b"u16 acc", False),
        ("helper_bodies", checksum, b"4usize", b"4", False),
        ("helper_bodies", checksum, b"0..4usize", b"0. .4usize", False),
        ("helper_bodies", checksum, b"i < payloadLen", b"i <= payloadLen", False),
        ("helper_bodies", checksum, b"pkt[4 + i]", b"pkt[5 + i]", False),
        ("helper_bodies", checksum, b"return acc;", b"return acc; return acc;", False),
        ("helper_bodies", copy, b"dst.Slice(4", b"dst.Slice(0x04", True),
        ("helper_bodies", copy, b"pktPayload", b"sourceView", True),
        ("helper_bodies", copy, b"pkt.Slice(4", b"pkt.Slice(5", False),
        ("helper_bodies", copy, b"CopyPrefix(pktPayload", b"CopyPrefix(payloadView", False),
        ("helper_bodies", copy, b"let pktPayload", b"var pktPayload", False),
        ("helper_call_statements", checksum, b"in pkt", b"ref pkt", False),
        ("helper_call_statements", checksum, b"rawLen, payloadLen", b"payloadLen, rawLen", False),
        ("helper_call_statements", copy, b"ref dst, in pkt", b"in dst, ref pkt", False),
        ("helper_call_statements", copy, b"payloadLen)", b"rawLen)", False),
    )
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", packet_source_core.PACKET_AUTHORED_CORE_V.read_bytes()),
        ])

        def check(candidate: dict[str, object], *, prefix: str = prelude, accepted: bool) -> None:
            proof = prefix + packet_source_core._helper_parsing_proof(candidate)
            result = rocq_cache.compile_cached_unit(directory, "Helpers.v", proof.encode())
            ensure((result.returncode == 0) == accepted, f"unexpected helper parsing verdict: {result.stderr}")
            if not accepted:
                ensure(f'File "./Helpers.v", line {len(proof.splitlines())},' in result.stderr,
                       f"changed helper must fail at the source/projection equation: {result.stderr}")

        for section, name, old, new, accepted in variants:
            rows = cast("dict[str, dict[str, object]]", core[section])
            row = rows[name]
            field = "body_hex" if section == "helper_bodies" else "statement_hex"
            raw = bytes.fromhex(cast("str", row[field]))
            ensure(old in raw, f"missing helper control {old!r}")
            changed = raw.replace(old, new)
            start, _ = cast("list[int]", row["span"])
            replacement = {**row, field: changed.hex(), "span": [start, start + len(changed)]}
            check({**core, section: {**rows, name: replacement}}, accepted=accepted)
        check(core, prefix=prelude.replace("extracted_checksum := canonical_checksum",
                                          "extracted_checksum := mkAuthoredChecksum 90 0 4 5"), accepted=False)
        check(core, prefix=prelude.replace("extracted_copy := canonical_copy",
                                          "extracted_copy := mkAuthoredCopy [] 5 4"), accepted=False)
        calls = cast("dict[str, dict[str, object]]", core["helper_call_statements"])
        row = calls[copy]
        start, stop = cast("list[int]", row["span"])
        shifted = {**row, "span": [0, stop - start]}
        check({**core, "helper_call_statements": {**calls, copy: shifted}}, accepted=False)


def _validator_body_source_replay() -> None:
    core = packet_source_core.extract_authored_packet_core(ROOT)
    body = cast("dict[str, object]", core["validator_body"])
    start, stop = cast("list[int]", body["span"])
    raw = bytes.fromhex(cast("str", body["body_hex"]))
    prelude = ("From Stdlib Require Import Strings.String Lists.List NArith.NArith.\n"
               "Require Import packet_authored_core.\nImport ListNotations PacketAuthoredCore.\n")

    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", packet_source_core.PACKET_AUTHORED_CORE_V.read_bytes()),
        ])

        def check(candidate: dict[str, object], *, accepted: bool) -> None:
            proof = prelude + packet_source_core._validator_body_parsing_proof(candidate)
            result = rocq_cache.compile_cached_unit(directory, "Body.v", proof.encode())
            ensure((result.returncode == 0) == accepted, f"unexpected validator body coverage: {result.stderr}")
            if not accepted:
                ensure(f'File "./Body.v", line {len(proof.splitlines())},' in result.stderr,
                       f"changed body coverage must fail at the checked equality: {result.stderr}")

        check(core, accepted=True)
        for old, new, accepted in (
            (b"{\n    if", b"{\n\t\t\t\tif", True),
            (b"{\n    if", b"{;\n   if", False),
            (b"{\n        return", b" \n        return", False),
            (b"let magic = pkt[0];", b"let magic = pkt[1];", False),
        ):
            changed = raw.replace(old, new, 1)
            ensure(changed != raw and len(changed) == len(raw), "body control must preserve all source intervals")
            check({**core, "validator_body": {**body, "body_hex": changed.hex()}}, accepted=accepted)

        check({**core, "validator_body": {**body, "span": [start + 1, stop]}}, accepted=False)
        writes = cast("list[dict[str, object]]", core["destination_write_statements"])
        check({**core, "destination_write_statements": [writes[0], writes[2], writes[1], *writes[3:]]},
              accepted=False)
        with raises(ValueError, msg="incomplete body fragments must refuse"):
            packet_source_core._validator_body_parsing_proof({**core, "destination_write_statements": writes[:-1]})


def _declaration_source_replay() -> None:
    core = packet_source_core.extract_authored_packet_core(ROOT)
    headers = cast("dict[str, dict[str, object]]", core["declaration_headers"])
    entry = "PrepareAndValidatePacket"
    prelude = ("From Stdlib Require Import Lists.List NArith.NArith.\n"
               "Require Import packet_authored_core.\nImport ListNotations PacketAuthoredCore.\n")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", packet_source_core.PACKET_AUTHORED_CORE_V.read_bytes()),
        ])

        def check(rows: dict[str, dict[str, object]], *, accepted: bool) -> None:
            proof = prelude + packet_source_core._declaration_parsing_proof({"declaration_headers": rows})
            result = rocq_cache.compile_cached_unit(directory, "Declarations.v", proof.encode())
            ensure((result.returncode == 0) == accepted, f"unexpected declaration parse: {result.stderr}")
            if not accepted:
                ensure(f'File "./Declarations.v", line {len(proof.splitlines())},' in result.stderr,
                       f"changed declaration must fail at the interface equality: {result.stderr}")

        check(headers, accepted=True)
        for name, old, new, accepted in (
            ("ValidatedPacket", b"usize CopiedBytes", b"usize\tCopiedBytes", True),
            ("ComputePacketChecksum", b"u8 rawLen", b"byte rawLen", True),
            ("ValidationError", b"FramingShort;\n    BadMagicOrFlags;", b"BadMagicOrFlags;\n    FramingShort;", False),
            ("ValidatedPacket", b"in<'dst>", b"ref<'dst>", False),
            ("CopyPacketToDst", b"private", b"public", False),
            ("ComputePacketChecksum", b"u8 rawLen", b"usize rawLen", False),
            (entry, b"ValidatedPacket<'dst>", b"ValidatedPacket<'pkt>", False),
            (entry, b"ref<'dst>", b"ref<' dst>", False),
            (entry, b"~>", b"~ >", False),
            (entry, b"writes(dst)", b"writes(pkt)", False),
            (entry, b"reads(pkt)", b"reads(pkt), reads(dst)", False),
        ):
            row = headers[name]
            raw = bytes.fromhex(cast("str", row["header_hex"]))
            ensure(raw.count(old) == 1, f"ambiguous packet declaration control {old!r}")
            changed = raw.replace(old, new)
            start = cast("list[int]", row["span"])[0]
            check({**headers, name: {"header_hex": changed.hex(), "span": [start, start + len(changed)]}},
                  accepted=accepted)
        record = headers["ValidatedPacket"]
        start, stop = cast("list[int]", record["span"])
        check({**headers, "ValidatedPacket": {**record, "span": [start, stop - 1]}}, accepted=False)
        check({**headers, "ValidatedPacket": {**record, "span": [0, stop - start]}}, accepted=False)
        with raises(ValueError, msg="incomplete packet interface must refuse"):
            packet_source_core._declaration_parsing_proof({
                "declaration_headers": {name: row for name, row in headers.items() if name != entry},
            })


def _contract_source_replay() -> None:
    core = packet_source_core.extract_authored_packet_core(ROOT)
    blocks = cast("dict[str, dict[str, object]]", core["contract_blocks"])
    entry, checksum, copy = "PrepareAndValidatePacket", "ComputePacketChecksum", "CopyPacketToDst"
    prelude = ("From Stdlib Require Import Lists.List NArith.NArith.\n"
               "Require Import packet_authored_core.\nImport ListNotations PacketAuthoredCore.\n")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("packet_span_layout.v", packet_source_core.PACKET_SPAN_LAYOUT_V.read_bytes()),
            ("packet_authored_core.v", packet_source_core.PACKET_AUTHORED_CORE_V.read_bytes()),
        ])

        def check(name: str, row: dict[str, object], *, accepted: bool) -> None:
            proof = prelude + packet_source_core._contract_parsing_proof({**core, "contract_blocks": {**blocks, name: row}})
            result = rocq_cache.compile_cached_unit(directory, "Contracts.v", proof.encode())
            ensure((result.returncode == 0) == accepted, f"unexpected contract replay: {result.stderr}")
            if not accepted:
                ensure(f'File "./Contracts.v", line {len(proof.splitlines())},' in result.stderr,
                       f"mutated contract must fail at the checked equality: {result.stderr}")

        for name, old, new, accepted in (
            (entry, b"&& !payloadView.CanWrite", b"&&\t!payloadView.CanWrite", True),
            (copy, b"dst.Length >= 8", b"dst.Length >= 9", False),
            (checksum, b"pkt.CanRead", b"pkt.CanLoad", False),
            (checksum, b"payloadLen <= 4", b"payloadLen < =4", False),
            (entry, b"&& !payloadView.CanWrite", b"&&  payloadView.CanWrite", False),
            (entry, b"<==> (result", b"< ==>(result", False),
            (entry, b"dst[i] == old(dst)[i]", b"dst[i] == old(pkt)[i]", False),
            (entry, b"SpecPacketOutcome(in old(dst), in pkt)", b"SpecPacketOutcome(in old(pkt), in dst)", False),
        ):
            row = blocks[name]
            raw = bytes.fromhex(cast("str", row["contract_hex"]))
            ensure(raw.count(old) == 1 and len(old) == len(new), f"contract control must preserve intervals: {old}")
            check(name, {**row, "contract_hex": raw.replace(old, new).hex()}, accepted=accepted)
        row = blocks[entry]
        start, stop = cast("list[int]", row["span"])
        check(entry, {**row, "span": [start + 1, stop + 1]}, accepted=False)
        with raises(ValueError, msg="missing helper contracts must refuse"):
            packet_source_core._contract_parsing_proof({**core, "contract_blocks": {entry: blocks[entry]}})


def _packet_file_source_replay() -> None:
    source = parser.read_source(ROOT / packet_source_core.EXAMPLE_RELPATH)
    core = packet_source_core.extract_authored_packet_core(ROOT)
    packet_file = cast("dict[str, object]", core["packet_file"])
    rows = cast("list[dict[str, object]]", packet_file["declarations"])
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    declarations = cast("list[dict[str, object]]", cast("Mapping[str, object]", parsed["ast"])["declarations"])
    expected = [{"name": cast("dict[str, object]", decl["name"])["text"], "span": decl["span"]} for decl in declarations]
    ensure(len(expected) == 32 and packet_file == {"source_hex": source.hex(), "declarations": expected},
           "all file bytes and every parsed declaration interval must reach the proof")
    blanked, removed = packet_source_core._erase_packet_theorems(core)
    ensure(len(blanked) == len(source) and len(removed) == 19, "theorem erasure changed source coordinates")
    for decl in declarations:
        left, right = cast("list[int]", decl["span"])
        expected_bytes = b" " * (right - left) if decl["kind"] == "theorem" else source[left:right]
        ensure(blanked[left:right] == expected_bytes, "theorem erasure selected the wrong declaration")
    proofs = cast("list[dict[str, object]]", core["module_proof_blocks"])
    with raises(ValueError, msg="a retained definition cannot be erased as a theorem"):
        packet_source_core._erase_packet_theorems({**core, "module_proof_blocks": [
            {**proofs[0], "kind": "theorem"}, *proofs[1:],
        ]})
    with raises(ValueError, msg="omitting a theorem declaration must refuse"):
        packet_source_core._package_parsing_proof({**core, "packet_file": {**packet_file, "declarations": rows[:-1]}})
    with raises(ValueError, msg="detaching the checksum body from its contract must refuse"):
        bodies = cast("dict[str, dict[str, object]]", core["helper_bodies"])
        body = bodies["ComputePacketChecksum"]
        start, stop = cast("list[int]", body["span"])
        packet_source_core._package_parsing_proof({**core, "helper_bodies": {
            **bodies, "ComputePacketChecksum": {**body, "span": [start + 1, stop + 1]},
        }})

    goals = [
        "From Stdlib Require Import Lists.List NArith.NArith Strings.String.",
        "Require Import packet_authored_core packet_package_syntax packet_outcome_syntax packet_auxiliary packet_laws.",
        "Import ListNotations PacketAuthoredCore.",
        packet_source_core._package_parsing_proof(core),
        "Definition checks_file source := PacketPackageSyntax.check source (declarations_from source).",
        "Definition checks_outcomes source := PacketOutcomeSyntax.check (firstn 4 (skipn 18 (declarations_from source))).",
        "Goal checks_file (packet_source ++ [32; 10]) = true. Proof. vm_compute. reflexivity. Qed.",
        "Goal checks_file (packet_source ++ [59]) = false. Proof. vm_compute. reflexivity. Qed.",
        "Goal PacketPackageSyntax.check packet_source (tl packet_declarations) = false.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Goal PacketPackageSyntax.scan true 0%N theorem_free_source (tl retained_declarations) = false.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Definition exact_erasure source := PacketPackageSyntax.check_blanks 0%N",
        "  packet_source source packet_declarations.",
        "Goal exact_erasure theorem_free_source = true. Proof. vm_compute. reflexivity. Qed.",
        "Definition rows_at (src : list nat) := map (fun row =>",
        "  declaration_at src (fst (fst row)) (snd (fst row))) packet_declarations.",
        "Goal PacketTyping.resolve (rows_at packet_source) = Some canonical_runtime_steps.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Goal PacketTyping.resolve retained_declarations = Some canonical_runtime_steps.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Goal PacketAuxiliary.check (rows_at packet_source) = true /\\ PacketLaws.check (rows_at packet_source) = true.",
        "Proof. vm_compute. split; reflexivity. Qed.",
    ]
    # The second scan accepts either whitespace. The erasure relation must
    # still reject changing one byte inside a theorem or in the following gap.
    first, end = next(cast("list[int]", row["span"]) for row in declarations if row["kind"] == "theorem")
    for index in (first, end):
        ensure(blanked[index] in b" \r\n", "the alteration must affect whitespace only")
        goals.extend((
            f"Goal let changed := (firstn (N.to_nat {index}%N) theorem_free_source ++",
            f"  9 :: skipn (N.to_nat {index + 1}%N) theorem_free_source)%list in",
            "  PacketPackageSyntax.scan true 0%N changed retained_declarations = true /\\",
            "  exact_erasure changed = false.",
            "Proof. vm_compute. split; reflexivity. Qed.",
        ))
    for needle, old, new, expected in (
        (b"s7.Write(7, b7)", b"b7", b"b6",
         "PacketAuxiliary.parse changed = Some PacketAuxiliary.changed_last_argument /\\ "
         "PacketAuxiliary.check changed = false"),
        (b"let roView = dst.Slice(0, 4)", b"4", b"3", "PacketAuxiliary.check changed = false"),
        (b"decreases dst.Length - i", b"-", b"+", "PacketAuxiliary.check changed = false"),
        (b"invariant i <= bound", b"<=", b"< ", "PacketLaws.check changed = false"),
        (b"decreases bound - i", b"-", b"+", "PacketLaws.check changed = false"),
        (b"payloadView[3] == b3", b"b3", b"b2", "PacketLaws.check changed = false"),
        (b"copied == 0\n                    && payloadView.Base == dst.Base + 4",
         b"+ 4", b"+ 3", "PacketLaws.check changed = false"),
        (b"copied == 2\n                    && payloadView.Length == 2",
         b"Length == 2", b"Length == 4", "PacketLaws.check changed = false"),
        (b"s[writeIdx] = val;", b"writeIdx", b"readIdx ", "PacketLaws.check changed = false"),
        (b"pkt[2] == ((0x5A ^ 0x02)", b"==", b"!=", "PacketLaws.check changed = false"),
    ):
        ensure(source.count(needle) == 1 and len(old) == len(new), f"ambiguous reconstruction control {needle!r}")
        index = source.index(needle) + needle.index(old)
        values = "; ".join(map(str, new))
        goals.extend((
            f"Goal let changed := rows_at (firstn (N.to_nat {index}%N) packet_source ++ [{values}] ++",
            f"  skipn (N.to_nat {index + len(new)}%N) packet_source)%list in",
            f"  PacketTyping.resolve changed = Some canonical_runtime_steps /\\ {expected}.",
            "Proof. vm_compute. repeat split; reflexivity. Qed.",
        ))
    for needle, old, new in (
        (b"dst[0] = magic;", b"magic", b"flags"),
        (b"CopyPacketToDst(ref dst, in pkt", b"ref dst", b"ref pkt"),
        (b"var u8 acc = 0x5A ^ rawLen;", b"rawLen", b"absent"),
    ):
        ensure(source.count(needle) == 1 and len(old) == len(new), f"ambiguous packet typing control {needle!r}")
        index = source.index(needle) + needle.index(old)
        values = "; ".join(map(str, new))
        goals.extend((
            f"Goal let changed := (firstn (N.to_nat {index}%N) packet_source ++ [{values}] ++",
            f"  skipn (N.to_nat {index + len(new)}%N) packet_source)%list in",
            "  PacketPackageSyntax.check changed (rows_at changed) = true /\\",
            "  PacketTyping.resolve (rows_at changed) = None.",
            "Proof. vm_compute. split; reflexivity. Qed.",
        ))
    for anchor, replacement, check in (
        (b"module HoldFast.FirstSlice", b"X", "checks_file"),
        (b"public union ValidationError\n", b";", "checks_file"),
        (b"0x1000, 8).Write(0, 0x56", b"7", "checks_file"),
        (b"assert s.Length == 8\n", b"!", "checks_file"),
        (b"dst.Fill(0, 8, 0x00", b"1", "checks_file"),
        (b"0x5A ^ rawLen in", b"X", "checks_outcomes"),
        (b"usize.From(pkt[1]) > 4", b"3", "checks_outcomes"),
        (b"SpecPacketOutcome(in dst, in pkt) is Ok(_", b"n", "checks_outcomes"),
        (b"Err(reason) => Err(reason", b"s", "checks_outcomes"),
    ):
        ensure(source.count(anchor) == 1 and anchor[-1:] != replacement, f"ambiguous packet control {anchor!r}")
        offset = source.index(anchor) + len(anchor) - 1
        goals.append(f"Goal {check} (firstn (N.to_nat {offset}%N) packet_source ++ "
                      f"{replacement[0]} :: skipn (N.to_nat {offset + 1}%N) packet_source) = false.\n"
                      "Proof. vm_compute. reflexivity. Qed.")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("FirstSlice.v", first_slice.packet_gallina(ROOT)),
            *((name, (TOOLS / "rocq" / name).read_bytes()) for name in (
                "packet_span_layout.v", "packet_authored_core.v", "packet_package_syntax.v", "packet_outcome_syntax.v",
                "packet_source_correspondence.v", "packet_auxiliary.v", "packet_laws.v",
            )),
        ])
        result = rocq_cache.compile_cached_unit(directory, "PacketFile.v", "\n".join(goals).encode())
        ensure(result.returncode == 0, f"packet file syntax and refusal controls failed: {result.stderr[-1500:]}")


def _contract_interpretation_refusals() -> None:
    unit = "packet_contract.v"
    proof = (TOOLS / "rocq" / unit).read_text(encoding="utf-8")
    start = proof.count("\n", 0, proof.index("Theorem elaborated_guarantees")) + 1
    end = proof.count("\n", 0, proof.index("Qed.", proof.index("Theorem elaborated_guarantees"))) + 1
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("FirstSlice.v", first_slice.packet_gallina(ROOT)),
            *((name, (TOOLS / "rocq" / name).read_bytes()) for name in (
                "packet_span_layout.v", "packet_authored_core.v", "packet_source_correspondence.v",
                "packet_elaborated_execution.v", unit,
            )),
        ])
        for old, new in (
            ("holdfast_Span_Slice E.byte dst", "holdfast_Span_Slice E.byte pkt"),
            ("read dst i = read before i", "read dst i = read pkt i"),
            ("C.prefix_model dst 8", "C.prefix_model dst 7"),
        ):
            ensure(proof.count(old) == 1, f"ambiguous contract interpretation control: {old}")
            failed = rocq_cache.compile_cached_unit(directory, "Changed.v", proof.replace(old, new).encode())
            site = re.search(r'File "(?:\./)?Changed\.v", line (\d+)', failed.stderr)
            ensure(failed.returncode > 0 and site is not None and start <= int(site[1]) <= end,
                   f"{new} must fail at the contract witness: {failed.stderr[-1200:]}")


def _elaborated_execution_refusals() -> None:
    unit = "packet_elaborated_execution.v"
    proof = (TOOLS / "rocq" / unit).read_text(encoding="utf-8")
    start = proof.count("\n", 0, proof.index("Theorem canonical_execution")) + 1
    end = proof.count("\n", 0, proof.index("Qed.", proof.index("Theorem canonical_execution"))) + 1
    controls = (
        ("view_from_dst p then dst else pkt", "view_from_dst p then pkt else dst"),
        ("size (copy_packet_offset p)", "size (S (copy_packet_offset p))"),
        ("if bad_header p pkt then Some (inl (holdfast_d2_ValidationError_BadMagicOrFlags tt), dst)",
         "if bad_header p pkt then Some (inl (holdfast_d3_ValidationError_LengthOutOfBounds tt), dst)"),
    )
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, [
            ("FirstSlice.v", first_slice.packet_gallina(ROOT)),
            *((name, (TOOLS / "rocq" / name).read_bytes()) for name in
              ("packet_span_layout.v", "packet_authored_core.v", "packet_source_correspondence.v")),
            (unit, proof.encode("utf-8")),
        ])
        for old, new in controls:
            ensure(proof.count(old) == 1, f"expected exactly one operation to perturb: {old}")
            mutated = proof.replace(old, new)
            failed = rocq_cache.compile_cached_unit(directory, "Changed.v", mutated.encode("utf-8"))
            site = re.search(r'File "(?:\./)?Changed\.v", line (\d+)', failed.stderr)
            ensure(failed.returncode > 0 and site is not None and start <= int(site[1]) <= end,
                   f"{new} must fail at the elaborated execution equality: {failed.stderr[-1200:]}")


def cases() -> list[Case]:
    return [
        Case("Q25at PacketAuthoredCore Rocq proofs (0 axioms under rocqchk)", _rocq_core_proofs_case, lane="toolchain"),
        Case("Q25at extract_authored_packet_core on examples/first_slice.hf", _extract_authored_core_case, lane="toolchain"),
        Case("Q25at qualify_packet_source_core end-to-end with PacketAuthoredBinding", _qualify_packet_source_core_case, lane="toolchain"),
        Case("Q25at theorem erasure preserves contract statements across renumbering", _module_contract_erasure_case),
        Case("Q25at runtime syntax projection detects changes during erasure", _runtime_projection_erasure_case, lane="toolchain"),
        Case("Q25at packet source core negative refusal controls", _negative_controls_direct_case, lane="toolchain"),
        Case("Q25at authored predicate bytes, precedence, literal spelling and complete consumption",
             _predicate_source_replay, lane="toolchain"),
        Case("Q25at authored guard input bytes, binding identity, byte offsets and length widening",
             _guard_input_source_replay, lane="toolchain"),
        Case("Q25at authored destination write bytes, scrub extent, header order and source offsets",
             _destination_write_source_replay, lane="toolchain"),
        Case("Q25at authored return bytes, error order, copied count, returned view and complete consumption",
             _return_source_replay, lane="toolchain"),
        Case("Q25at full helper body syntax, projected offsets, borrowed invocation and source order",
             _helper_source_replay, lane="toolchain"),
        Case("Q25at validator body coverage, exact child intervals, control blocks and source order",
             _validator_body_source_replay, lane="toolchain"),
        Case("Q25at packet declaration bytes, error order, borrow regions, helper signatures and effects",
             _declaration_source_replay, lane="toolchain"),
        Case("Q25at packet contracts, helper premises, bound references and operator adjacency",
             _contract_source_replay, lane="toolchain"),
        Case("Q25at packet file consumption, declaration coverage and outcome resolution",
             _packet_file_source_replay, lane="toolchain"),
        Case("Q25at validator contract witnesses refuse wrong view owner, old state and scrub length",
             _contract_interpretation_refusals, lane="toolchain"),
        Case("Q25at elaborated execution refuses changed view owner, copy source and error result",
             _elaborated_execution_refusals, lane="toolchain"),
    ]
