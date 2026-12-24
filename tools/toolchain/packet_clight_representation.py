# SPDX-License-Identifier: Apache-2.0
"""Supplement the [packet replay](packet_clight.py) with internal node and CompCert memory checks."""

import tempfile
from contextlib import ExitStack
from pathlib import Path
from typing import Final, cast

from toolchain import (
    corpus,
    first_slice,
    packet_bundle,
    packet_clight,
    packet_clight_binding,
    packet_clight_dump,
    packet_clight_instance,
    packet_clight_nodes,
    packet_clight_sites,
    packet_source_core,
    proofenv,
    solver_ledger,
)
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import json_digest

type Record = dict[str, object]

_MEMORY: Final = "PacketClightMemory.v"
_READ: Final = "PacketClightRead.v"
_LINK: Final = "PacketClightLink.v"
_CALLER: Final = "PacketClightCaller.v"
_POINTER: Final = ("compcert.riscV.Archi.ptr64",)
_CALL_ASSUMPTIONS: Final = (
    *packet_clight._USED,
    "compcert.common.Events.external_functions_sem",
    "compcert.common.Events.inline_assembly_sem",
)
_OBSERVER: Final = "PacketObserver.ml"
_THEOREMS: Final = ("packet_memory", "checksum_memory", "memory_controls")


def _committed(root: Path, closure: dict[str, str], name: str) -> bytes:
    relative = f"tools/toolchain/{name}"
    data = (root / relative).read_bytes()
    if closure.get(relative) != sha256_bytes(data):
        raise ValueError(f"packet representation input {name} differs from the committed source")
    return data


def _unit(work: Path, name: str, source: bytes, expected: dict[str, tuple[str, ...]],
          control: tuple[str, str, str], *additional: tuple[str, str, str]) -> Record:
    """Compile one unit, run each mutation independently and audit each exact assumption set."""
    text = source.decode("utf-8")
    if solver_ledger.ledger(text):
        raise ValueError(f"{name} declares solver assumptions")
    rocq = [*proofenv.rocq_command(), "-q", *packet_clight._ROOTS]
    (work / name).write_bytes(source)
    packet_clight._run(work, [*rocq, name])
    for original, replacement, refusal in (control, *additional):
        if text.count(original) != 1:
            raise ValueError(f"{name} control needs a unique site")
        (work / "ChangedUnit.v").write_bytes(text.replace(original, replacement).encode())
        packet_clight._run(work, [*rocq, "ChangedUnit.v"], refusal=refusal)
    module = Path(name).stem
    # Load the linked compiler context once per unit. Keep a separate assumption
    # policy and the identical printed statement bytes for each theorem.
    audits = []
    if expected:
        script = f"Require Import {module}.\nSet Printing All.\n" + "".join(
            f'Goal True. Proof. idtac "HoldFastAudit {theorem}". exact I. Qed.\n'
            f"Print Assumptions {theorem}.\nCheck @{theorem}.\n" for theorem in expected
        )
        (work / "UnitAudit.v").write_bytes(script.encode())
        prefix, *audits = packet_clight._run(work, [*rocq, "UnitAudit.v"]).split("HoldFastAudit ")
        if prefix or len(audits) != len(expected):
            raise ValueError(f"incomplete {module} assumption audit")
    assumptions = {}
    statements = {}
    for (theorem, axioms), block in zip(expected.items(), audits, strict=True):
        label, _, audit = block.partition("\n")
        reading, sep, statement = audit.partition(f"\n{theorem}\n")
        if label != theorem or not sep or not statement.strip().startswith(":"):
            raise ValueError(f"missing {module} statement for {theorem}")
        assumptions[theorem] = solver_ledger.audit_linked([(reading, 1)], packet_clight_instance.assumptions(axioms))
        statements[theorem] = sha256_bytes(statement.encode())
    return {
        "unit_sha256": {name: sha256_bytes(source)}, "statement_sha256": statements,
        "theorem_assumptions": assumptions,
    }


def _memory(work: Path, source: bytes) -> Record:
    audit = _unit(work, _MEMORY, source, dict.fromkeys(_THEOREMS, packet_clight._USED), (
        "store_byte m (R.at_offset base i) (value i)", "store_byte m (R.at_offset base (S i)) (value i)",
        "R.at_offset base (S n)",
    ))
    return {**audit, "shifted_store_refused": True}


def _read(work: Path, source: bytes, observation: Record) -> Record:
    nodes = cast("list[str]", observation["nodes"])
    binding = packet_clight_binding.observed_equality(nodes).encode()
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("packet reader digest differs from the checked nodes")
    audit = _unit(work, _READ, source + binding, {
        "observed_read": (), "checksum_operations": packet_clight._USED, "reader_controls": packet_clight._USED,
        "checksum_call": _CALL_ASSUMPTIONS, "checksum_site": _CALL_ASSUMPTIONS,
    }, ("read_site = Scall (Some 121%positive)", "read_site = Scall (Some 120%positive)", "Scall (Some 120%positive)"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "changed_call_result_refused": True,
        "external_call_laws_proved": False,
    }


def _link(work: Path, source: bytes) -> Record:
    audit = _unit(work, _LINK, source, {
        "reader_symbol": _POINTER, "reader_unshadowed": _POINTER,
        "descriptor_reads": packet_clight._USED, "descriptor_fresh": packet_clight._USED,
        "descriptor_cursor": packet_clight._USED, "descriptor_frame": packet_clight._USED,
    }, ("Layout.CursorField => Vlong (word (N.to_nat (Layout.cursor span)))",
        "Layout.CursorField => Vlong (word (N.to_nat (Layout.length span)))", "Layout.length span"))
    return {**audit, "length_as_cursor_refused": True}


def _caller(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_caller

    nodes = cast("list[str]", observation["nodes"])
    branch = packet_clight_caller.observed_equality(nodes)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("checksum caller digest differs from the checked nodes")
    operations, dispatch = packet_clight_caller.observed_operations(manifest)
    binding = (branch + dispatch).encode()
    audit = _unit(work, _CALLER, source + binding, {
        "observed_caller": (), "observed_operations": (), "checksum_entry": _POINTER,
        "operation_types": packet_clight._USED, "reader_operations": _CALL_ASSUMPTIONS,
        "checksum_caller": _CALL_ASSUMPTIONS,
    }, ("Etempvar 45%positive (Tlong Unsigned noattr)", "Etempvar 74%positive (Tlong Unsigned noattr)",
        "Etempvar 74%positive"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "operations": operations, "length_as_index_refused": True,
        "external_call_laws_proved": False, "whole_loop_proved": False,
    }


def _loop(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_loop

    nodes = cast("list[str]", observation["nodes"])
    tree = packet_clight_loop.observed_equality(nodes)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("checksum loop digest differs from the checked nodes")
    moves, dispatch = packet_clight_loop.observed_moves(manifest)
    binding = (tree + dispatch).encode()
    audit = _unit(work, "PacketClightLoop.v", source + binding, {
        "observed_loop": (), "observed_moves": (), "loop_operation_types": packet_clight._USED,
        "checksum_loop": _CALL_ASSUMPTIONS,
    }, ("Int.repr 90%Z", "Int.repr 91%Z", "Int.repr 91"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_moves": moves, "changed_seed_refused": True,
        "external_call_laws_proved": False, "whole_loop_proved": True,
    }


def _decision(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_decision

    nodes = cast("list[str]", observation["nodes"])
    moves, text = packet_clight_decision.observed_equality(nodes, manifest)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("validator decision digest differs from the checked nodes")
    binding = text.encode()
    audit = _unit(work, "PacketClightDecision.v", source + binding, {
        "observed_decision": (), "observed_validator_moves": (), "checksum_symbol": _POINTER,
        "decision_operation_types": packet_clight._USED, "guard_arguments": _CALL_ASSUMPTIONS,
        "checksum_decision": _CALL_ASSUMPTIONS, "checksum_rejection": _CALL_ASSUMPTIONS,
    }, ("Ebinop One (Etempvar 459%positive (Tint", "Ebinop Oeq (Etempvar 459%positive (Tint", "Ebinop Oeq"),
        ("if i <? 8 then 0 else before i", "if i <? 7 then 0 else before i", "if i <? 7 then 0 else before i"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_moves": moves,
        "reversed_comparison_refused": True, "source_decision_proved": True,
        "shortened_scrub_refused": True, "rejection_entry_memory_proved": True,
        "guard_execution_proved": False, "exit_blocks_proved": False, "external_call_laws_proved": False,
    }


def _guards(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_guards

    nodes = cast("list[str]", observation["nodes"])
    operations, text = packet_clight_guards.observed_equality(nodes, manifest)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("validator guard digest differs from the checked nodes")
    binding = text.encode()
    audit = _unit(work, "PacketClightGuards.v", source + binding, {
        "observed_framing": (), "observed_guards": (), "observed_guard_operations": (),
        "guard_operation_types": packet_clight._USED, "length_after_scrub": packet_clight._USED,
        "framing_execution": _CALL_ASSUMPTIONS, "guard_execution": _CALL_ASSUMPTIONS,
    }, ("Econst_int (Int.repr 86%Z)", "Econst_int (Int.repr 85%Z)", "Int.repr 85"),
        ("Evar 60%positive (Tfunction", "Evar 61%positive (Tfunction", "Evar 61%positive"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_operations": operations,
        "changed_magic_refused": True, "changed_disjoint_call_refused": True, "guard_execution_proved": True,
        "framing_branch_proved": True, "disjoint_helper_proved": False, "scrub_execution_proved": False,
        "exit_blocks_proved": False, "external_call_laws_proved": False,
    }


def _header(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_header

    nodes = cast("list[str]", observation["nodes"])
    moves, text = packet_clight_header.observed_equality(nodes, manifest)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("validator header digest differs from the checked nodes")
    binding = text.encode()
    audit = _unit(work, "PacketClightHeader.v", source + binding, {
        "observed_header": (), "observed_header_moves": (),
        "header_operation_types": packet_clight._USED, "header_memory": packet_clight._USED,
        "header_execution": _CALL_ASSUMPTIONS, "header_to_decision": _CALL_ASSUMPTIONS,
    }, ("Econst_long (Int64.repr 2%Z) (Tlong Unsigned noattr)",
        "Econst_long (Int64.repr 3%Z) (Tlong Unsigned noattr)", "Int64.repr 3"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_moves": moves,
        "checksum_as_flags_index_refused": True, "header_reads_proved": True, "length_widening_proved": True,
        "guard_execution_proved": True, "exit_blocks_proved": False, "external_call_laws_proved": False,
    }


def _disjoint(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_disjoint

    nodes = cast("list[str]", observation["nodes"])
    operations, text = packet_clight_disjoint.observed_equality(nodes, manifest)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("disjointness digest differs from the checked nodes")
    binding = text.encode()
    audit = _unit(work, "PacketClightDisjoint.v", source + binding, {
        "observed_disjoint": (), "observed_disjoint_operations": (),
        "disjoint_operation_types": packet_clight._USED, "disjoint_execution": _CALL_ASSUMPTIONS,
    }, ("Ebinop Ole (Etempvar 291%positive", "Ebinop Olt (Etempvar 291%positive", "Olt"),
        ("Ebinop Osub (Etempvar 303%positive", "Ebinop Oadd (Etempvar 303%positive", "Oadd"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_operations": operations,
        "touching_refused_mutant": True, "changed_gap_refused": True, "nonempty_spans_proved": True,
        "external_call_laws_proved": False,
    }


def _fill(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_fill

    nodes = cast("list[str]", observation["nodes"])
    operations, text = packet_clight_fill.observed_equality(nodes, manifest)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("validator fill digest differs from the checked nodes")
    binding = text.encode()
    audit = _unit(work, "PacketClightFill.v", source + binding, {
        "observed_fill": (), "observed_scrub": (), "observed_fill_operations": (),
        "fill_operation_types": packet_clight._USED, "fill_store_types": _POINTER,
        "fill_execution": _CALL_ASSUMPTIONS, "scrub_execution": _CALL_ASSUMPTIONS,
        "framing_to_decision": _CALL_ASSUMPTIONS,
    }, ("Econst_long (Int64.repr 8%Z)", "Econst_long (Int64.repr 7%Z)", "Int64.repr 7"),
        ("Econst_long (Int64.repr 1%Z)", "Econst_long (Int64.repr 2%Z)", "Int64.repr 2"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_operations": operations,
        "shortened_fill_refused": True, "doubled_stride_refused": True, "scrub_execution_proved": True,
        "framing_to_decision_proved": True, "disjoint_helper_proved": True, "exit_blocks_proved": False,
        "external_call_laws_proved": False,
    }


def _rejections(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_reject

    nodes = cast("list[str]", observation["nodes"])
    operations, text = packet_clight_reject.observed_equality(nodes, manifest)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("validator rejection digest differs from the checked nodes")
    binding = text.encode()
    audit = _unit(work, "PacketClightReject.v", source + binding, {
        "observed_invalidate": (), "observed_validator_params": (), "observed_rejections": (),
        "observed_rejection_operations": (), "reject_operation_types": packet_clight._USED,
        "fresh_result": packet_clight._USED, "rejection_result": packet_clight._USED,
        "invalidation_execution": _CALL_ASSUMPTIONS,
        "rejection_execution": _CALL_ASSUMPTIONS, "validator_entry": _POINTER,
        "framing_to_rejection": _CALL_ASSUMPTIONS,
    }, ("Econst_int (Int.repr 4%Z)", "Econst_int (Int.repr 5%Z)", "Int.repr 5"),
        ("Econst_long (Int64.repr 32%Z)", "Econst_long (Int64.repr 31%Z)", "Int64.repr 31"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_operations": operations,
        "changed_checksum_error_refused": True, "shifted_permission_refused": True,
        "framing_to_rejection_proved": True, "success_exit_proved": False, "external_call_laws_proved": False,
    }


def _writer(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_write

    nodes = cast("list[str]", observation["nodes"])
    operations, text = packet_clight_write.observed_equality(nodes, manifest)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("packet writer digest differs from the checked nodes")
    binding = text.encode()
    audit = _unit(work, "PacketClightWrite.v", source + binding, {
        "observed_writer": (), "observed_header_writes": (), "observed_writer_operations": (),
        "writer_operation_types": packet_clight._USED, "writer_store_types": _POINTER,
        "writer_execution": _CALL_ASSUMPTIONS, "header_writes": _CALL_ASSUMPTIONS,
        "framing_to_payload": _CALL_ASSUMPTIONS,
    }, ("Econst_long (Int64.repr 2%Z)", "Econst_long (Int64.repr 3%Z)", "Int64.repr 3"),
        ("Etempvar 83%positive (Tint", "Etempvar 84%positive (Tint", "Etempvar 84%positive"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_operations": operations,
        "duplicated_index_refused": True, "flags_as_checksum_refused": True,
        "framing_to_payload_proved": True, "payload_execution_proved": False,
        "success_exit_proved": False, "external_call_laws_proved": False,
    }


def _copy(work: Path, source: bytes, observation: Record, manifest: Record) -> Record:
    from toolchain import packet_clight_copy

    nodes = cast("list[str]", observation["nodes"])
    operations, text = packet_clight_copy.observed_equality(nodes, manifest)
    if sha256_bytes(("\n".join(nodes) + "\n").encode("ascii")) != observation["nodes_sha256"]:
        raise ValueError("packet copy digest differs from the checked nodes")
    binding = text.encode()
    audit = _unit(work, "PacketClightCopy.v", source + binding, {
        "observed_prefix": (), "observed_payload": (), "observed_payload_call": (), "observed_copy_operations": (),
        "copy_operation_types": packet_clight._USED, "copy_store_types": _POINTER,
        "payload_operation_types": packet_clight._USED, "local_address_types": packet_clight._USED,
        "prefix_execution": _CALL_ASSUMPTIONS, "prefix_call": _CALL_ASSUMPTIONS,
        "payload_steps": _CALL_ASSUMPTIONS, "payload_execution": _CALL_ASSUMPTIONS,
        "framing_to_publication": _CALL_ASSUMPTIONS,
    }, ("Etempvar 62%positive (Tpointer", "Etempvar 61%positive (Tpointer", "Etempvar 61%positive"),
        ("Etempvar 355%positive (Tpointer", "Etempvar 354%positive (Tpointer", "Etempvar 354%positive"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes_sha256": observation["nodes_sha256"], "additional_operations": operations,
        "read_from_destination_refused": True, "aliased_slice_refused": True,
        "prefix_loop_proved": True, "temporary_descriptors_released": True,
        "framing_to_publication_proved": True, "slice_execution_required": True, "external_call_laws_proved": False,
    }


def _coverage(work: Path, source: bytes, manifest: Record, internal: Record, reports: dict[str, Record]) -> Record:
    from toolchain import packet_clight_coverage as coverage

    inventory, text = coverage.observed_coverage(manifest, internal, reports)
    binding = text.encode()

    def substitute(token: str, primitive: str) -> tuple[str, str, str]:
        row, = (r for r in cast("list[Record]", inventory["rows"]) if r["token"] == token)
        changed = {**row, "group": "rejections", "primitive": primitive}
        return coverage._requirement(row), coverage._requirement(changed), token

    audit = _unit(work, "PacketClightCoverage.v", source + binding, {
        "observed_coverage": (), "distinct_operations": (),
        "required_laws": (*packet_clight._USED, "compcert.common.Events.external_functions_sem"),
        "covered_rejection": _CALL_ASSUMPTIONS, "covered_payload": _CALL_ASSUMPTIONS,
        "covered_success": _CALL_ASSUMPTIONS, "covered_validator": _CALL_ASSUMPTIONS,
    }, substitute("__vos_typed_55_11", "WriteInt"), substitute("__vos_typed_94_28", "CopyPtr"))
    return {
        **inventory, **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "widened_scrub_refused": True, "address_as_move_refused": True, "conditional_execution_replayed": True,
        "all_five_returns_proved": True,
    }


def _audit(work: Path, reports: dict[str, Record], whole: Record | None, decision: Record | None = None,
           header: Record | None = None) -> None:
    """Preserve standalone context reports for the earlier consumers."""
    if whole is None:
        for module, report in reports.items():
            report["context_axioms"] = packet_clight._context(work, [module])
        return
    roots = [*reports, "PacketClightLoop"]
    if decision is not None:
        roots.append("PacketClightDecision")
        whole = decision
    if header is not None:
        roots.extend(("PacketClightGuards", "PacketClightHeader", "PacketClightDisjoint", "PacketClightFill",
                      "PacketClightReject", "PacketClightWrite", "PacketClightCopy", "PacketClightPublish",
                      "PacketClightCoverage", "PacketClightOperations", "PacketClightEntry", "PacketClightProgram"))
        if packet_clight_instance.active.get() is not None:
            roots.append("PacketClightRealization")
        whole = header
    whole["checked_modules"] = roots
    whole["context_axioms"] = packet_clight._context(work, roots)


def qualify(root: Path, receipt: Path, ccomp: Path, *, read: bool = False,
            caller: bool = False, loop: bool = False, decision: bool = False, header: bool = False,
            instantiate: bool = False) -> Record:
    """Keep the existing observer and report formats for each earlier consumer."""
    compiler = ccomp.resolve(strict=True)
    if file_sha256(compiler) != packet_clight._CCOMP:
        raise ValueError("packet representation requires the reviewed Q39 compiler")
    portable = receipt.is_dir()
    binding = first_slice.verify_bindings(root, receipt, ccomp_path=compiler if portable else None)
    path = Path(cast("str", binding["receipt"]))
    digest = cast("str", binding["receipt_sha256"])
    _, report = packet_bundle.read_report(path, first_slice.RECEIPT_BYTES, digest)
    target = cast("Record", report["compcert_sail"])
    if target.get("available") is not True or target.get("ccomp_sha256") != packet_clight._CCOMP:
        raise ValueError("packet representation needs a Q39 receipt")
    revision = cast("str", report["producer_revision"])
    closure = corpus.committed_source_closure(root, revision)
    inputs = cast("dict[str, str]", binding["inputs"])
    if any(closure.get(name) != sha for name, sha in inputs.items()):
        raise ValueError("packet representation receipt has uncommitted inputs")
    observer = _committed(root, closure, _OBSERVER)
    memory = _committed(root, closure, _MEMORY)
    header = header or instantiate
    decision = decision or header
    loop = loop or decision
    caller = caller or loop
    if read or caller:
        observer += b"\n" + _committed(root, closure, "PacketReader.ml")
    if caller:
        observer += b"\n" + _committed(root, closure, "PacketCaller.ml")
    if loop:
        observer += b"\n" + _committed(root, closure, "PacketLoop.ml")
    if decision:
        observer += b"\n" + _committed(root, closure, "PacketDecision.ml")
    if header:
        observer += b"\n" + _committed(root, closure, "PacketHeader.ml")
        observer += b"\n" + _committed(root, closure, "PacketFill.ml")
        observer += b"\n" + _committed(root, closure, "PacketDisjoint.ml")
        observer += b"\n" + _committed(root, closure, "PacketReject.ml")
        observer += b"\n" + _committed(root, closure, "PacketProgram.ml")
    realization = None
    model = None
    entry = None
    program = None
    coverage = None
    publication = None
    copy = None
    writer = None
    rejections = None
    disjoint = None
    fill = None
    guards = None
    prefix = None
    validator = None
    whole = None
    execution = None
    branch = None
    linkage = None
    directory = path.parent / "artifacts" if portable else Path(cast("str", report["directory"]))
    dump = packet_clight._retained_dump(directory, target)
    sites = packet_clight_dump.addition_sites(dump)
    core, units = packet_clight._proof_inputs(root)
    for name, data in units:
        if name in packet_source_core.PACKET_PROOF_UNITS and closure.get(f"tools/rocq/{name}") != sha256_bytes(data):
            raise ValueError(f"packet proof {name} differs from the committed source")
    with (tempfile.TemporaryDirectory(dir=first_slice._work_root(root), prefix="representation-") as tmp,
          ExitStack() as scope):
        work = Path(tmp)
        preprocessed = packet_clight._recompile(work, compiler, core, target, dump)
        manifest, evidence = packet_clight_sites.replay(
            work, compiler, packet_clight._CCOMP, preprocessed, dump, cast("str", target["asm_sha256"]))
        temps = packet_clight_dump.typed_temporaries(dump, manifest)
        joined, proof = packet_clight._bind_sites(core, cast("Record", report["lowering_provenance"]), sites, dump, temps)
        if caller:
            from toolchain import packet_clight_caller

            internal = packet_clight_caller.observe(work, compiler, observer, sites, dump, temps, evidence,
                                                     manifest=manifest)
        elif read:
            from toolchain import packet_clight_reader

            internal = packet_clight_reader.observe(work, compiler, observer, sites, dump, temps, evidence,
                                                     manifest=manifest)
        else:
            internal = packet_clight_nodes.observe(work, compiler, observer, sites, dump, temps, evidence)
        instance = None
        if instantiate:
            instance = packet_clight_instance.prepare(work, _committed(root, closure, "PacketClightInstance.v"),
                                                       _committed(root, closure, "PacketClightOperations.v"), manifest)
        scope.enter_context(packet_clight_instance.active.set(instance))
        replay = packet_clight._compile(work, compiler.parent, units, proof)
        memory_replay = _memory(work, memory)
        reports = {"PacketClight": replay, "PacketClightMemory": memory_replay}
        if read or caller:
            execution = _read(work, _committed(root, closure, _READ), cast("Record", internal["reader"]))
            reports["PacketClightRead"] = execution
        if caller:
            linkage = _link(work, _committed(root, closure, _LINK))
            branch = _caller(work, _committed(root, closure, _CALLER), cast("Record", internal["caller"]), manifest)
            reports["PacketClightLink"] = linkage
            reports["PacketClightCaller"] = branch
        if loop:
            from toolchain import packet_clight_loop

            observation = packet_clight_loop.observe(work)
            internal["loop"] = observation
            whole = _loop(work, _committed(root, closure, "PacketClightLoop.v"), observation, manifest)
        if decision:
            from toolchain import packet_clight_decision

            observation = packet_clight_decision.observe(work)
            internal["decision"] = observation
            validator = _decision(work, _committed(root, closure, "PacketClightDecision.v"), observation, manifest)
        if header:
            from toolchain import (
                packet_clight_copy,
                packet_clight_disjoint,
                packet_clight_fill,
                packet_clight_guards,
                packet_clight_header,
                packet_clight_program,
                packet_clight_publish,
                packet_clight_reject,
                packet_clight_write,
            )

            observation = packet_clight_guards.observe(work)
            internal["guards"] = observation
            guards = _guards(work, _committed(root, closure, "PacketClightGuards.v"), observation, manifest)
            observation = packet_clight_header.observe(work)
            internal["header"] = observation
            prefix = _header(work, _committed(root, closure, "PacketClightHeader.v"), observation, manifest)
            observation = packet_clight_disjoint.observe(work)
            internal["disjoint"] = observation
            disjoint = _disjoint(work, _committed(root, closure, "PacketClightDisjoint.v"), observation, manifest)
            observation = packet_clight_fill.observe(work)
            internal["fill"] = observation
            fill = _fill(work, _committed(root, closure, "PacketClightFill.v"), observation, manifest)
            observation = packet_clight_reject.observe(work)
            internal["rejections"] = observation
            rejections = _rejections(work, _committed(root, closure, "PacketClightReject.v"), observation, manifest)
            observation = packet_clight_write.observe(work)
            internal["writer"] = observation
            writer = _writer(work, _committed(root, closure, "PacketClightWrite.v"), observation, manifest)
            observation = packet_clight_copy.observe(work)
            internal["copy"] = observation
            copy = _copy(work, _committed(root, closure, "PacketClightCopy.v"), observation, manifest)
            publication = packet_clight_publish.qualify(work, _committed(root, closure, "PacketClightPublish.v"), manifest)
            internal["publication"] = {"nodes": publication["nodes"], "nodes_sha256": publication["nodes_sha256"]}
            if branch is None or whole is None or validator is None:
                raise ValueError("packet operation coverage requires the complete decision replay")
            coverage = _coverage(work, _committed(root, closure, "PacketClightCoverage.v"), manifest, internal, {
                "caller": branch, "loop": whole, "decision": validator, "header": prefix, "guards": guards,
                "disjoint": disjoint, "fill": fill, "rejections": rejections, "writer": writer,
                "copy": copy, "publication": publication,
            })
            operations = _committed(root, closure, "PacketClightOperations.v") if instance is None else instance.model
            model = packet_clight_program.operations(work, operations, coverage)
            entry = packet_clight_program.entry(work, _committed(root, closure, "PacketClightEntry.v"))
            program = packet_clight_program.program(work, _committed(root, closure, "PacketClightProgram.v"), coverage)
            if instance is not None:
                realization = packet_clight_instance.realize(
                    work, _committed(root, closure, "PacketClightRealization.v"), instance, model)
        _audit(work, reports, whole, validator, prefix)
    if (file_sha256(compiler) != packet_clight._CCOMP or file_sha256(path) != digest
            or packet_clight._retained_dump(directory, target) != dump
            or first_slice._revision(root) != revision or corpus.committed_source_closure(root, revision) != closure):
        raise ValueError("packet representation inputs changed during replay")
    result: Record = {
        "schema": 1, "scope": "holdfast-packet-clight-representation", "producer_revision": revision,
        "source_closure_sha256": json_digest(closure), "receipt_sha256": digest, "source_package": core["source_package"],
        "ccomp_sha256": packet_clight._CCOMP, "clight_sha256": target["clight_sha256"],
        "assembly_sha256": target["asm_sha256"], "typed_record": evidence, "typed_temporaries": temps,
        "sites": joined, "internal_clight": internal, "rocq": replay, "memory": memory_replay,
        "premises": [
            "The instrumented rebuild faithfully observes the selected nodes of the reviewed compiler.",
            "Typed builtins supply represented operands and implement the corresponding CompCert memory operations.",
            "The length is a byte, span extents and the loop counter fit unsigned 64-bit words.",
            "The caller supplies initialized, represented spans, byte permissions and the bounded arena mapping.",
        ],
        "compiler_replayed": True, "proof_replayed": True, "production_admission": False,
        "full_machine_refinement_closed": False, "missing_deployed_evidence": binding["missing_deployed_evidence"],
    }
    if prefix is not None:
        result.update(scope="holdfast-packet-clight-header", execution=execution, linkage=linkage, caller=branch,
                      loop=whole, decision=validator, guards=guards, header=prefix, disjoint=disjoint, fill=fill,
                      rejections=rejections, writer=writer, copy=copy, publication=publication,
                      operation_coverage=coverage, operation_model=model, entry=entry, program=program, premises=[
            "The 64-bit program has the ten complete definitions and span declaration observed by the private rebuild.",
            "The installed caller supplies the checked argument and byte history, and realizes the fresh CompCert "
            "blocks for the backing, both descriptors and the result.",
            "Q39 external functions realize the proved operation model for all 314 typed sites in compartment 48.",
        ])
        if realization is not None:
            result.update(scope="holdfast-packet-clight-instance", instance=realization, premises=[
                *cast("list[str]", result["premises"])[:2],
                "The selected machine implements the specialized Clight operations and memory effects.",
            ])
    elif validator is not None:
        result.update(scope="holdfast-packet-clight-decision", execution=execution, linkage=linkage, caller=branch,
                      loop=whole, decision=validator, premises=[
            "The private rebuild faithfully observes the Q39 validator and both helpers.",
            "The 64-bit program resolves the reader and checksum definitions in the validator compartment.",
            "The initialized spans fit the bounded arena and all six packet descriptor stores succeed separately.",
            "Framing, header and length checks pass. The complete packet prefix covers the declared extent.",
            "The guards reach this fragment with the scrubbed memory, both pointers, raw and widened length "
            "and expected checksum byte in their source registers.",
            "On checksum mismatch, the erased source spans represent the same packet and original destination bytes.",
            "Q39 external functions implement the twenty-seven recorded operations silently without changing memory.",
        ])
    elif whole is not None:
        result.update(scope="holdfast-packet-clight-loop", execution=execution, linkage=linkage, caller=branch,
                      loop=whole, premises=[
            "The private rebuild faithfully observes both Q39 functions.",
            "The 64-bit program defines the reader in the checksum compartment without a later redefinition.",
            "The initialized spans fit the bounded arena and all six packet descriptor stores succeed separately.",
            "Framing and length checks pass and the initialized packet prefix covers its declared extent.",
            "The validator enters the checksum function with the represented length and pointers after the scrub.",
            "Q39 external functions implement the nineteen operations silently without changing memory.",
        ])
    elif branch is not None:
        result.update(scope="holdfast-packet-clight-caller", execution=execution, linkage=linkage, caller=branch,
                      premises=[
            "The private rebuild faithfully observes the Q39 functions and the guarded checksum fragment.",
            "The 64-bit program defines the reader in the caller compartment without a later redefinition.",
            "The initialized spans fit the bounded arena and all six packet descriptor stores succeed separately.",
            "Framing and length checks pass and the initialized packet prefix covers its declared extent.",
            "The loop preserves its pointer parameters and supplies the counter below four and both guard operands.",
            "Q39 external functions implement the eleven recorded operations silently without changing memory.",
        ])
    elif execution is not None:
        result.update(scope="holdfast-packet-clight-read", execution=execution, premises=[
            "The private rebuild faithfully observes the Q39 helper and checksum call.",
            "The 64-bit caller and reader share a compartment and the global symbol resolves to this reader.",
            "The call receives the arena, descriptor and loop index in the observed temporaries.",
            "Initialized spans fit the 36-bit arena. A separate block holds the readable packet cursor.",
            "Framing and length tests pass and the loop index selects a byte of the complete packet prefix.",
            "Q39 external calls implement the seven specified operations silently without changing memory.",
        ])
    return result
