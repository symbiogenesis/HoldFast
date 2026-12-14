# SPDX-License-Identifier: Apache-2.0
"""Supplement the [packet replay](packet_clight.py) with internal node and CompCert memory checks."""

import tempfile
from pathlib import Path
from typing import Final, cast

from toolchain import (
    corpus,
    first_slice,
    packet_bundle,
    packet_clight,
    packet_clight_binding,
    packet_clight_dump,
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
          control: tuple[str, str, str]) -> Record:
    """Compile one unit with a localized negative control and audit each exact assumption set."""
    text = source.decode("utf-8")
    if solver_ledger.ledger(text):
        raise ValueError(f"{name} declares solver assumptions")
    rocq = [*proofenv.rocq_command(), "-q", *packet_clight._ROOTS]
    (work / name).write_bytes(source)
    packet_clight._run(work, [*rocq, name])
    original, replacement, refusal = control
    if text.count(original) != 1:
        raise ValueError(f"{name} control needs a unique site")
    (work / "ChangedUnit.v").write_bytes(text.replace(original, replacement).encode())
    packet_clight._run(work, [*rocq, "ChangedUnit.v"], refusal=refusal)
    module = Path(name).stem
    assumptions = {}
    statements = {}
    for theorem, axioms in expected.items():
        script = (f"Require Import {module}.\nSet Printing All.\n"
                  f"Print Assumptions {theorem}.\nCheck @{theorem}.\n")
        (work / "UnitAudit.v").write_bytes(script.encode())
        audit = packet_clight._run(work, [*rocq, "UnitAudit.v"])
        reading, sep, statement = audit.partition(f"\n{theorem}\n")
        if not sep or not statement.strip().startswith(":"):
            raise ValueError(f"missing {module} statement for {theorem}")
        assumptions[theorem] = solver_ledger.audit_linked([(reading, 1)], axioms)
        statements[theorem] = sha256_bytes(statement.encode())
    context = packet_clight._run(work, [*proofenv.rocqchk_command(), "-silent", "-o",
                                       *packet_clight._ROOTS, module])
    return {
        "unit_sha256": {name: sha256_bytes(source)}, "statement_sha256": statements,
        "theorem_assumptions": assumptions,
        "context_axioms": solver_ledger.audit_rocqchk_context(context, allowed_axioms=packet_clight._LOADED),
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


def qualify(root: Path, receipt: Path, ccomp: Path, *, read: bool = False) -> Record:
    """Keep the original representation report stable for consumers that have not reviewed the call proof."""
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
    if read:
        observer += b"\n" + _committed(root, closure, "PacketReader.ml")
    execution = None
    directory = path.parent / "artifacts" if portable else Path(cast("str", report["directory"]))
    dump = packet_clight._retained_dump(directory, target)
    sites = packet_clight_dump.addition_sites(dump)
    core, units = packet_clight._proof_inputs(root)
    for name, data in units:
        if name in packet_source_core.PACKET_PROOF_UNITS and closure.get(f"tools/rocq/{name}") != sha256_bytes(data):
            raise ValueError(f"packet proof {name} differs from the committed source")
    with tempfile.TemporaryDirectory(dir=first_slice._work_root(root), prefix="representation-") as tmp:
        work = Path(tmp)
        preprocessed = packet_clight._recompile(work, compiler, core, target, dump)
        manifest, evidence = packet_clight_sites.replay(
            work, compiler, packet_clight._CCOMP, preprocessed, dump, cast("str", target["asm_sha256"]))
        temps = packet_clight_dump.typed_temporaries(dump, manifest)
        joined, proof = packet_clight._bind_sites(core, cast("Record", report["lowering_provenance"]), sites, dump, temps)
        if read:
            from toolchain import packet_clight_reader

            internal = packet_clight_reader.observe(work, compiler, observer, sites, dump, temps, evidence,
                                                     manifest=manifest)
        else:
            internal = packet_clight_nodes.observe(work, compiler, observer, sites, dump, temps, evidence)
        replay = packet_clight._replay(work, compiler.parent, units, proof)
        memory_replay = _memory(work, memory)
        if read:
            execution = _read(work, _committed(root, closure, _READ), cast("Record", internal["reader"]))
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
    if execution is not None:
        result.update(scope="holdfast-packet-clight-read", execution=execution, premises=[
            "The private rebuild faithfully observes the Q39 helper and checksum call.",
            "The 64-bit caller and reader share a compartment and the global symbol resolves to this reader.",
            "The call receives the arena, descriptor and loop index in the observed temporaries.",
            "Initialized spans fit the 36-bit arena. A separate block holds the readable packet cursor.",
            "Framing and length tests pass and the loop index selects a byte of the complete packet prefix.",
            "Q39 external calls implement the seven specified operations silently without changing memory.",
        ])
    return result
