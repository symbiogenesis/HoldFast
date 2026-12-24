# SPDX-License-Identifier: Apache-2.0
"""Instantiate the Q39 external interface privately with the [packet model](PacketClightInstance.v)."""

import re
from contextvars import ContextVar
from dataclasses import dataclass
from pathlib import Path
from typing import Final

from toolchain import (
    packet_bundle,
    packet_clight,
    packet_clight_coverage,
    packet_clight_program,
    packet_clight_sites,
    solver_ledger,
)
from toolchain.hashing import read_bounded, sha256_bytes
from toolchain.jsonutil import json_digest

type Record = dict[str, object]

_EVENTS: Final = "be7ded72bb623a153bf8b25cb6eb998c3c159fe8e5da79c8c6c1441fd3d36650"
_REPLACED: Final = frozenset(
    f"compcert.common.Events.{family}_{field}"
    for family in ("external_functions", "inline_assembly") for field in ("sem", "properties")
)


@dataclass(frozen=True)
class Instance:
    model: bytes
    definitions: bytes
    instructions: dict[str, str]

    def stage(self, original: bytes) -> bytes:
        """Change just the two semantic parameters and their proof obligations in the sealed source."""
        if sha256_bytes(original) != _EVENTS:
            raise ValueError("packet instance requires the reviewed Q39 Events unit")
        source = original
        for family, body, proof in (
            (b"external_functions", b"PacketInstance.call", b"PacketInstance.call_properties"),
            (b"inline_assembly", b"(fun _ _ => PacketInstance.refused)", b"PacketInstance.refused_properties"),
        ):
            name = family + b"_sem"
            parameter = _declaration(source, b"Parameter", name)
            axiom = _declaration(source, b"Axiom", family + b"_properties")
            definition = parameter.replace(b"Parameter", b"Definition", 1)[:-1] + b" := " + body + b"."
            if family == b"external_functions":
                definition = self.definitions + b"\n" + definition
            theorem = (axiom.replace(b"Axiom", b"Theorem", 1)
                       + b"\nProof. intros. apply " + proof + b". Qed.\nGlobal Opaque " + name + b".")
            source = source.replace(parameter, definition, 1).replace(axiom, theorem, 1)
        return source


active: Final[ContextVar[Instance | None]] = ContextVar("packet_instance", default=None)


def assumptions(original: tuple[str, ...]) -> tuple[str, ...]:
    """Each theorem and the recursive kernel check must lose exactly the instantiated assumptions."""
    if active.get() is None:
        return original
    return tuple(name for name in original if name not in _REPLACED)


def _declaration(source: bytes, keyword: bytes, name: bytes) -> bytes:
    declarations = list(re.finditer(rb"^" + keyword + b" " + name + rb":[^;]+?\.$", source, re.MULTILINE))
    if len(declarations) != 1:
        raise ValueError(f"expected one Q39 declaration of {name!r}")
    return declarations[0].group()


def _instructions(raw: bytes, manifest: Record) -> dict[str, str]:
    if sha256_bytes(raw) != packet_clight_program._PROGRAM:
        raise ValueError("packet instance needs the reviewed program")
    sources = packet_clight_coverage._sources(manifest)
    table = {}
    for line in raw.decode("ascii").splitlines():
        if line.startswith("builtin "):
            _, _, name, signature, *_ = line.split()
            if (row := sources.pop(name, None)) is None:
                raise ValueError(f"missing or repeated packet instruction {name}")
            packet_clight_sites.instruction(row)
            table[name] = packet_clight_program._instruction({**row, "clight_signature": signature})
    if len(table) != 314:
        raise ValueError("incomplete packet instance")
    return table


def prepare(work: Path, source: bytes, model: bytes, manifest: Record) -> Instance:
    """Move the same primitive definitions and proof earlier in the dependency order."""
    with packet_bundle.subject(work / "observed", "packet-program.txt").open("rb") as stream:
        table = _instructions(read_bounded(stream, 32768), manifest)
    for unit in (source, model):
        text = unit.decode("utf-8")
        solver_ledger.check_kernel_profile(text)
        if solver_ledger.ledger(text):
            raise ValueError("packet instance declares solver assumptions")
    start = model.index(b"Module PacketPrimitive.")
    end = model.index(b"End PacketPrimitive.") + len(b"End PacketPrimitive.")
    terms = ";\n  ".join(f'("{name}", {code})' for name, code in table.items())
    marker = b"list (string * instruction) := []."
    if source.count(marker) != 1:
        raise ValueError("expected an empty packet instance table")
    definitions = (b"From Stdlib Require Import ZArith Lia Lists.List.\n"
                   + model[start:end] + b"\n" + source.replace(marker, marker[:-2] + terms.encode() + b"]."))
    return Instance(model[:start] + model[end:], definitions, table)


def realize(work: Path, source: bytes, instance: Instance, model: Record) -> Record:
    from toolchain import packet_clight_representation as replay

    if instance.instructions != model["instructions"]:
        raise ValueError("packet instance differs from the independently checked execution inventory")
    audit = replay._unit(work, "PacketClightRealization.v", source, {
        "exact_lookup": (), "exact_dispatch": packet_clight._USED, "exact_execution": packet_clight._USED,
        "realized_sites": (), "realized_dispatch": packet_clight._USED, "realized_operations": packet_clight._USED,
        "recorded_store": (), "instance_controls": packet_clight._USED, "instance_validator": packet_clight._USED,
    }, ("Some (Write Mint8unsigned)", "Some (Write Mint32)", "Some (Write Mint32)"))
    return {
        **audit, "original_events_sha256": _EVENTS,
        "specialized_events_sha256": sha256_bytes((work / "common/Events.v").read_bytes()),
        "definitions_sha256": sha256_bytes(instance.definitions),
        "instructions_sha256": json_digest(instance.instructions), "rows_sha256": model["rows_sha256"],
        "discharged": len(instance.instructions), "replaced_assumptions": sorted(_REPLACED),
        "inline_assembly_refused": True, "unknown_token_refused": True, "wrong_width_refused": True,
        "machine_effects_proved": False,
    }
