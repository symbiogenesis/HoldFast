# SPDX-License-Identifier: Apache-2.0
"""Check the [operation inventory](../toolchain/packet_clight_coverage.py) across all execution fragments."""

import tempfile
from copy import deepcopy
from pathlib import Path
from typing import cast
from unittest.mock import patch

import tests.test_holdfast_packet_clight_caller as caller
import tests.test_holdfast_packet_clight_copy as copy
import tests.test_holdfast_packet_clight_decision as decision
import tests.test_holdfast_packet_clight_disjoint as disjoint
import tests.test_holdfast_packet_clight_fill as fill
import tests.test_holdfast_packet_clight_guards as guards
import tests.test_holdfast_packet_clight_header as header
import tests.test_holdfast_packet_clight_publish as publish
import tests.test_holdfast_packet_clight_reject as reject
import tests.test_holdfast_packet_clight_write as write
import toolchain.packet_clight_representation as representation
from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    packet_clight,
    packet_clight_caller,
    packet_clight_copy,
    packet_clight_coverage,
    packet_clight_decision,
    packet_clight_disjoint,
    packet_clight_dump,
    packet_clight_fill,
    packet_clight_guards,
    packet_clight_header,
    packet_clight_instance,
    packet_clight_loop,
    packet_clight_program,
    packet_clight_publish,
    packet_clight_reader,
    packet_clight_reject,
    packet_clight_write,
)
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

type Record = dict[str, object]


def _fixture() -> tuple[Record, Record, dict[str, Record]]:
    """Exercise the real fragment binders, substituting only the separate kernel subprocesses."""
    _, checksum = caller._fixture()
    rows = packet_clight_dump._records(checksum, "operations")[:19]
    for module in (decision, disjoint, fill, guards, header, reject, write, copy, publish):
        rows.extend(packet_clight_dump._records(module._manifest(), "operations"))
    for row in rows:
        row["label"] = f"{row['token']}_site"
    manifest: Record = {"operations": rows}
    internal: Record = {"reader": {"nodes": list(packet_clight_reader.NODES)}}
    reports = {}

    def unit(_work: Path, _name: str, _source: bytes, expected: dict[str, tuple[str, ...]], *_controls: object) -> Record:
        return {"statement_sha256": dict.fromkeys(expected, "a" * 64), "theorem_assumptions": expected}

    with patch.object(representation, "_unit", side_effect=unit):
        for group, run, nodes in (
            ("caller", representation._caller, packet_clight_caller.NODES),
            ("loop", representation._loop, packet_clight_loop.NODES),
            ("decision", representation._decision, packet_clight_decision.NODES),
            ("header", representation._header, packet_clight_header.NODES),
            ("guards", representation._guards, packet_clight_guards.NODES),
            ("disjoint", representation._disjoint, packet_clight_disjoint.NODES),
            ("fill", representation._fill, packet_clight_fill.NODES),
            ("rejections", representation._rejections, packet_clight_reject.NODES),
            ("writer", representation._writer, packet_clight_write.NODES),
            ("copy", representation._copy, packet_clight_copy.NODES),
        ):
            observation: Record = {"nodes": list(nodes), "nodes_sha256": sha256_bytes(("\n".join(nodes) + "\n").encode())}
            internal[group] = observation
            reports[group] = run(Path(), b"proof", observation, manifest)
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "observed").mkdir()
            (work / "observed/packet-publish.txt").write_bytes(("\n".join(publish.NODES) + "\n").encode("ascii"))
            published = packet_clight_publish.qualify(work, b"proof", manifest)
            internal["publication"] = {"nodes": published["nodes"]}
            reports["publication"] = published
    return manifest, internal, reports


def _coverage() -> None:
    manifest, internal, reports = _fixture()
    sources = packet_clight_dump._records(manifest, "operations")
    sources.append({**sources[0], "token": "__vos_typed_94_155", "label": "__vos_typed_94_155_site",
                    "function_id": 94, "operation_id": 155})
    coverage, binding = packet_clight_coverage.observed_coverage(manifest, internal, reports)
    rows = packet_clight_dump._records(coverage, "rows")
    by_token = {row["token"]: row for row in rows}
    ensure(len(by_token) == len(rows) == coverage["assumed"] == 314 and coverage["discharged"] == 0
           and coverage["rows_sha256"] == json_digest(rows) and coverage["silent_stores"] == 31
           and coverage["silent_preserving"] == 283 and coverage["outside_fragment"] == ["__vos_typed_94_155"],
           "the obligation inventory must cover each observed token once and distinguish unproved code")
    ensure(all(row["trace"] == "E0" and row["law_status"] == "assumed" and row["implementation_theorem"] is None
               and row["type_theorem"] in cast("Record", reports[str(row["group"])]["statement_sha256"])
               for row in rows), "type checks do not prove the required semantic laws")
    ensure(by_token["__vos_typed_94_45"]["clight_signature"] == "u8(u8)"
           and by_token["__vos_typed_94_47"]["clight_signature"] == "i32(i32)"
           and by_token["__vos_typed_52_8"]["type_theorem"] == "writer_store_types"
           and by_token["__vos_typed_94_128"]["premise"] == "implements_writer"
           and by_token["__vos_typed_55_11"]["type_theorem"] == "fill_store_types"
           and by_token["__vos_typed_94_28"]["primitive"] == "FieldAddr"
           and by_token["__vos_typed_63_16"]["type_theorem"] == "copy_store_types"
           and by_token["__vos_typed_77_1"]["type_theorem"] == "local_address_types"
           and by_token["__vos_typed_77_7"]["premise"] == "implements_payload"
           and by_token["__vos_typed_56_36"]["primitive"] == "StoreFlag"
           and by_token["__vos_typed_94_154"]["premise"] == "implements_publication"
           and by_token["__vos_typed_94_29"]["primitive"] == "CopyPtr",
           "lost the operation kind, width or Clight signature")
    ensure(binding.count('(op "__vos_typed_') == 314, "missing generated obligations")
    proof = (TOOLS / "toolchain/PacketClightCoverage.v").read_bytes()
    with patch.object(representation, "_unit", return_value={}) as replay:
        report = representation._coverage(Path(), proof, manifest, internal, reports)
    _, name, unit, assumptions, scrub, address = replay.call_args.args
    ensure(name == "PacketClightCoverage.v" and unit == proof + binding.encode()
           and report["binding_sha256"] == sha256_bytes(binding.encode()), "wrong coverage replay")
    ensure({key: len(value) for key, value in assumptions.items()} == {
        "observed_coverage": 0, "distinct_operations": 0, "required_laws": 6, "covered_rejection": 7, "covered_payload": 7,
        "covered_success": 7, "covered_validator": 7,
    }, "unexpected coverage theorem inventory")
    for (original, replacement, token), role in ((scrub, "WriteInt"), (address, "CopyPtr")):
        ensure(binding.count(original) == 1 and replacement not in binding and role in replacement
               and token in original and token in replacement, "operation mutation must keep its token and signature")


def _refusals() -> None:
    manifest, internal, reports = _fixture()
    for mutation in ("duplicate", "omission", "same_signature", "wrong_width", "wrong_effect",
                     "lost_statement", "lost_assumptions", "promoted", "duplicate_source", "extra_node"):
        sources, nodes, proofs = deepcopy((manifest, internal, reports))
        operations = packet_clight_dump._records(sources, "operations")
        selected = packet_clight_dump._records(proofs["rejections"], "additional_operations")
        if mutation == "duplicate":
            selected[-1] = selected[-2]
        elif mutation == "omission":
            selected.pop()
        elif mutation == "same_signature":
            selected[-2]["primitive"] = "CopyPtr"
        elif mutation == "wrong_width":
            store, = (op for op in operations if op["function_id"] == 55 and not op["result_kind"])
            cast("Record", store["operation"])["width"] = 4
        elif mutation == "wrong_effect":
            operations[0]["ordered_effects"] = ["memory_write"]
        elif mutation in ("lost_statement", "lost_assumptions"):
            field = "statement_sha256" if mutation == "lost_statement" else "theorem_assumptions"
            del cast("Record", proofs["fill"][field])["fill_store_types"]
        elif mutation == "promoted":
            proofs["rejections"]["external_call_laws_proved"] = True
        elif mutation == "duplicate_source":
            operations.append(operations[0])
        else:
            cast("list[str]", cast("Record", nodes["loop"])["nodes"]).append("move 501 __vos_typed_81_13 i#45:u64")
        with raises(ValueError, msg=f"accepted packet coverage mutation {mutation}"):
            packet_clight_coverage.observed_coverage(sources, nodes, proofs)


def _dispatch() -> None:
    coverage, _ = packet_clight_coverage.observed_coverage(*_fixture())
    source = (TOOLS / "toolchain/PacketClightOperations.v").read_bytes()
    with patch.object(representation, "_unit", return_value={}) as replay:
        report = packet_clight_program.operations(Path(), source, coverage)
    _, name, text, assumptions, address, store = replay.call_args.args
    ensure(name == "PacketClightOperations.v" and text.startswith(source)
           and report["binding_sha256"] == sha256_bytes(text[len(source):])
           and report["rows_sha256"] == coverage["rows_sha256"]
           and report["modeled"] == 314 and report["external_call_laws_proved"] is False,
           "modeled operations must not acquire a machine verdict")
    model = cast("Record", report["instructions"])
    ensure(len(model) == 314 and {key: model[key] for key in (
        "__vos_typed_50_1", "__vos_typed_50_3", "__vos_typed_50_4", "__vos_typed_50_7", "__vos_typed_77_1",
        "__vos_typed_94_45", "__vos_typed_94_47", "__vos_typed_55_11", "__vos_typed_94_154", "__vos_typed_56_7",
    )} == {
        "__vos_typed_50_1": "Pointer false", "__vos_typed_50_3": "Adjust", "__vos_typed_50_4": "Read Mint64",
        "__vos_typed_50_7": "Read Mint8unsigned", "__vos_typed_77_1": "Pointer true",
        "__vos_typed_94_45": "Word32 true", "__vos_typed_94_47": "Word32 false",
        "__vos_typed_55_11": "Write Mint8unsigned", "__vos_typed_94_154": "Write Mint32",
        "__vos_typed_56_7": "Write Mint64",
    }, "lost an address operation, signature or memory width")
    ensure({key: len(value) for key, value in assumptions.items()} == {
        "typed": 5, "operation_properties": 5, "exact_signatures": 0, "dispatch_properties": 5,
        "dispatch_site": 5, "dispatch_domain": 5, "dispatch_execution": 5, "operation_controls": 5,
        "observed_instructions": 0, "modeled_operations": 5, "installed_operations": 6,
    }, "the model must be checked independently of the external function parameter")
    for original, replacement, token in (address, store):
        ensure(text.count(original.encode()) == 1 and replacement.encode() not in text
               and token in original and token in replacement, "mutation must keep the token")
    with raises(ValueError, msg="stale operations"):
        packet_clight_program.operations(Path(), source, {**coverage, "rows_sha256": "0" * 64})
    with raises(ValueError, msg="empty projection"):
        packet_clight_program.observed_program(b"", coverage)


def _program() -> None:
    # Small independent trees cover value returns, nested arithmetic and both call forms.
    statements = iter([
        "seq", "invoke 128 #81 u8(*u8,*struct#1,u8,u64) #454:*u8 #455:*struct#1 #456:u8 #457:u64",
        "seq", "invoke - #57 void(*struct#1,*struct#1) #393:*struct#1 #394:*struct#1",
        "return cast:u8(xor:u32(cast:u32(90:u32),cast:u32(#357:u8)))",
    ])
    body = packet_clight_fill.statement(statements)
    ensure("(Scall (Some 128%positive) (Evar 81%positive" in body
           and "(Scall None (Evar 57%positive" in body
           and "(Sreturn (Some (Ecast (Ebinop Oxor" in body and next(statements, None) is None,
           "lost a call result, statement boundary or nested operator")
    with raises(ValueError, msg="unexpected node treated as a builtin"):
        packet_clight_fill.statement(iter(["other 357 __vos_typed_81_1 u8(u8) #78:u8"]))


def _instance() -> None:
    manifest, internal, reports = _fixture()
    coverage, _ = packet_clight_coverage.observed_coverage(manifest, internal, reports)
    rows = packet_clight_dump._records(coverage, "rows")
    raw = "".join(f"builtin - {row['token']} {row['clight_signature']}\n" for row in reversed(rows)).encode()
    source = (TOOLS / "toolchain/PacketClightInstance.v").read_bytes()
    model = (TOOLS / "toolchain/PacketClightOperations.v").read_bytes()
    with tempfile.TemporaryDirectory() as temp, patch.object(packet_clight_program, "_PROGRAM", sha256_bytes(raw)):
        work = Path(temp)
        (work / "observed").mkdir()
        (work / "observed/packet-program.txt").write_bytes(raw)
        instance = packet_clight_instance.prepare(work, source, model, manifest)
        ensure(len(instance.instructions) == 314 and instance.instructions["__vos_typed_55_11"] == "Write Mint8unsigned"
               and instance.instructions["__vos_typed_94_45"] == "Word32 true"
               and instance.instructions["__vos_typed_94_47"] == "Word32 false"
               and b"Module PacketPrimitive." not in instance.model and b"Export PacketPrimitive." in instance.model,
               "instance lost a signature or duplicated the modeled instruction semantics")
        with raises(ValueError, msg="stale projection"):
            packet_clight_instance._instructions(raw + b"skip\n", manifest)
        with raises(ValueError, msg="omitted site"):
            packet_clight_instance._instructions(raw, {"operations": packet_clight_dump._records(manifest, "operations")[1:]})
        with raises(ValueError, msg="substituted instruction table"):
            packet_clight_instance.realize(work, b"", instance, {"instructions": {}})
    stub = (b"Parameter external_functions_sem: ext.\nAxiom external_functions_properties:\n  call_laws.\n"
            b"Parameter inline_assembly_sem: ext.\nAxiom inline_assembly_properties: inline_laws.\n")
    with patch.object(packet_clight_instance, "_EVENTS", sha256_bytes(stub)):
        staged = instance.stage(stub)
        ensure(staged.startswith(instance.definitions) and b"Parameter " not in staged and b"Axiom " not in staged
               and b"Theorem external_functions_properties:\n  call_laws." in staged
               and b"Theorem inline_assembly_properties: inline_laws." in staged,
               "instance must preserve both compiler property statements")
        with raises(ValueError, msg="changed semantics input"):
            instance.stage(stub + b"extra")
    with packet_clight_instance.active.set(instance):
        ensure(packet_clight_instance.assumptions(representation._CALL_ASSUMPTIONS) == packet_clight._USED
               and len(packet_clight_instance.assumptions(packet_clight._LOADED)) == 11,
               "specialized replay must discharge both semantic parameters and property axioms")
        header: Record = {}
        with patch.object(packet_clight, "_context", return_value=[]) as audit:
            representation._audit(Path(), {}, {}, {}, header)
            ensure(audit.call_args.args[1][-1] == "PacketClightRealization", "realization missing from kernel check")
    ensure(packet_clight_instance.assumptions(packet_clight._LOADED) == packet_clight._LOADED,
           "specialized audit policy leaked into the unmodified compiler replay")


def cases() -> list[Case]:
    return [
        Case("Clight packet operation laws cover the exact observed fragment", _coverage),
        Case("Clight operation model binds every token without claiming installation", _dispatch),
        Case("Clight complete program binding preserves calls and returns", _program),
        Case("Clight packet instance specializes only the sealed interfaces and reduces the exact audit", _instance),
        Case("Clight packet cross-unit coverage fails closed on missing, stale and promoted laws", _refusals),
    ]
