# SPDX-License-Identifier: Apache-2.0
"""Match all [conditional refusal sites](../rocq/packet_guard_matrix.v#sites) to executed callers."""

import tempfile
from collections.abc import Iterator
from itertools import batched
from pathlib import Path

from toolchain import (
    asm,
    commit_trace,
    first_slice,
    packet_entry,
    packet_entry_audit,
    packet_execution,
    packet_flow,
    packet_machine,
    packet_protected,
    rocq_cache,
    solver_ledger,
)
from toolchain.atomic import publish_report
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.packet_protected import GuardFault


def probes() -> Iterator[tuple[str, GuardFault]]:
    """Violate one check per argument in guard order, with valid preceding arguments."""
    for name, reg, _, size, permission in packet_protected.ARGUMENTS:
        yield f"{name}_tag", GuardFault(reg, tag=0)
        yield f"{name}_sealed", GuardFault(reg, sealed=1)
        yield f"{name}_cursor", GuardFault(reg, cursor_delta=1)
        yield f"{name}_alignment", GuardFault(reg, base_delta=4)
        yield f"{name}_length", GuardFault(reg, length=size - 8)
        yield f"{name}_permission", GuardFault(reg, permission=permission ^ packet_protected.STORE)
        if reg != 10:
            yield f"{name}_overlap", GuardFault(reg, base_delta=-8)


def _sites(image: packet_flow.Projection) -> list[int]:
    start = (image.guard - asm.TEXT_BASE) // 4
    length = (image.body - image.guard) // 4
    return [index for index, w in enumerate(image.words[start:start + length]) if w & 0x7F == 0x63]


def _proof_input(name: str, slot: int, image: packet_flow.Projection, records: list[str]) -> list[str]:
    samples = [packet_execution._sample(*step) for step in packet_entry._instructions(records)]
    chunks = ["[" + ";\n    ".join(group) + "]" for group in batched(samples, 64, strict=False)]
    return [
        f"Definition layout_{name} := {packet_flow._layout(image)}.",
        f"Example linked_{name} : PacketImageFlow.linked layout_{name} = {packet_flow._vector(image.words)}.",
        "Proof. vm_compute. reflexivity. Qed.",
        f"Definition rows_{name} : list Sample := " + " ++\n    ".join(chunks) + ".",
        f"Definition probe_{name} := (layout_{name}, rows_{name}).",
        f"Lemma denied_{name} : denied {slot}%nat probe_{name}.",
        f"Proof. apply (refusal_path layout_{name} {slot}%nat rows_{name}). vm_compute. reflexivity. Qed.",
    ]


def _audit(root: Path, directory: Path, lines: list[str], names: list[str], *, replay_rocq: bool) -> dict[str, object]:
    lines.extend((
        "Definition callers := [" + "; ".join(f"probe_{name}" for name in names) + "].",
        "Lemma inventory : Forall2 denied sites callers.",
        "Proof.",
        *(f"  apply Forall2_cons; [exact denied_{name}|]." for name in names),
        "  constructor.",
        "Qed.",
        "Definition coverage := PacketGuardMatrix.complete _ inventory.",
    ))
    generated = ("\n".join(lines) + "\n").encode()
    filename = "GuardBranches.v"
    (directory / filename).write_bytes(generated)
    units = [(name, (root / "tools/rocq" / name).read_bytes()) for name in (
        "packet_span_layout.v", "packet_entry_exclusion.v", "packet_entry_bridge.v", "packet_guard_words.v",
        "packet_image_flow.v", "packet_caller_words.v", "packet_steps.v", "packet_guard_matrix.v",
    )]
    units.append((filename, generated))
    for name, data in units:
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"unexpected assumptions in guard branch proof {name}")
    refs = ["PacketGuardMatrix.refusal_path", "PacketGuardMatrix.complete",
            "GuardBranches.inventory", "GuardBranches.coverage",
            *(f"GuardBranches.{kind}_{name}" for name in names for kind in ("linked", "denied"))]
    if replay_rocq:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=("packet_guard_matrix", "GuardBranches"), theorem_refs=refs,
            module_name="GuardBranches", prefix="holdfast-guard-branches-", timeout=300,
        )
        if axioms:
            raise ValueError(f"unexpected guard branch axioms: {axioms}")
    return {"rocq_verified": replay_rocq, "theorems": refs,
            "unit_sha256": {name: sha256_bytes(data) for name, data in units}}


def qualify(root: Path, component: str, simulator: Path, profile: Path, *, replay_rocq: bool) -> dict[str, object]:
    directory = Path(tempfile.mkdtemp(prefix="guard-branches-", dir=first_slice._work_root(root)))
    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_steps packet_image_flow packet_guard_matrix.",
        "Import ListNotations PacketSteps PacketImageFlow PacketGuardMatrix.",
        "Local Open Scope N_scope.",
    ]
    cases: dict[str, object] = {}
    positions: list[int] = []
    expected: list[int] | None = None
    for name, fault in probes():
        stream = (f".globl {packet_protected.GUARD}\n" + packet_protected.assembly("short", fault=fault)
                  + component)
        elf, labels = packet_entry_audit.assemble_protected_bytes(stream, name)
        packet_protected.verify_guard_elf(elf, labels)
        packet_entry_audit.audit_raw_entry_exclusion(elf)
        packet_entry_audit.check_scalar_profile(elf, allowed_rows=packet_entry_audit.SCALAR_COMPILER_ROWS)
        image = packet_flow.project(elf)
        if expected is None:
            expected = _sites(image)
        elif expected != _sites(image):
            raise ValueError(f"{name}: conditional guard layout changed")
        target = directory / f"{name}.elf"
        target.write_bytes(elf)
        records, process = packet_entry_audit._run_sail_case(simulator, profile, target, directory, elf)
        if target.read_bytes() != elf:
            raise ValueError(f"{name}: linked image changed during guard replay")
        try:
            replay = packet_protected._execution_audit(first_slice._linked_text(elf), records, labels)
        except packet_machine.Disagreement as error:
            path = directory / f"{name}.disagreement.json"
            publish_report(path, {"case": name, "elf_sha256": sha256_bytes(elf), "mismatch": error.report})
            raise ValueError(f"{name}: {error}. See {path}") from error
        observed = packet_entry_audit.verify_guard_fault(name, fault, records, labels)
        count = observed["guard_steps_executed"]
        if not isinstance(count, int) or count < 1:
            raise ValueError(f"{name}: empty refusal path")
        positions.append(count - 1)
        lines.extend(_proof_input(name, count - 1, image, records))
        cases[name] = {
            "word_index": count - 1, "branch_pc": image.guard + 4 * (count - 1), "observed": observed,
            "elf_sha256": sha256_bytes(elf), "log_sha256": file_sha256(directory / f"{name}.sail.log"),
            "trace_digest": commit_trace.digest(records), "process": process, **replay,
        }
    if positions != expected or len(cases) != len(positions):
        raise ValueError(f"incomplete coverage of guard branches: {positions} vs {expected}")
    return {"cases": cases, "directory": str(directory), "sites": positions,
            **_audit(root, directory, lines, list(cases), replay_rocq=replay_rocq)}
