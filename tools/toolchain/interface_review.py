# SPDX-License-Identifier: Apache-2.0
"""Compare mapped inputs with the [copy source](../../examples/copy_service.hf)
and the independent [copy laws](../rocq/copy_service_laws.v).
"""

import json
import subprocess
from pathlib import Path

from toolchain import (
    copy_live_id_binding,
    elaborate,
    packages,
    parser,
    rocq_cache,
    verification_site,
)
from toolchain.content_mapping import MappedModule
from toolchain.elaborate_types import CheckedElaboration, Node
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.package_navigation import Navigation
from toolchain.source import SourceIndex
from toolchain.source_file import ensure_unchanged, read_source

_PROJECTIONS = {
    "FreeHold.Ring": ("ring-reference.json", "freehold-ring-v1"),
    "FreeHold.Registers": ("device-registers.json", "freehold-registers-v1"),
    "FreeHold.Packet": ("holdfast-packet-call.json", "freehold-packet-v1"),
}
_BOUNDS = {"CAPACITY": "Capacity", "INDEX_SPAN": "IndexSpan", "MAX_BATCH": "MaxBatch",
           "OPERATION_COUNT": "OperationCount", "MAX_PAYLOAD": "MaxPayload"}
_OPERATIONS = ("READ_EXTENT", "WRITE_EXTENT", "FLUSH", "QUERY_GEOMETRY", "POLL_STATUS")
_CLAIMS = ("copy_bounds", "slot_modulo", "block_direction", "packet_extent")


def _profile(closure: packages.Closure) -> None:
    if closure.lock["root"] != ["freehold", "v1"] or closure.sources.keys() != _PROJECTIONS.keys():
        raise ValueError("expected the standalone freehold@v1 export")
    entry = packages._object(packages._object(closure.lock["packages"], "packages")["freehold"], "freehold")
    receipts = packages._object(entry.get("mappings", {}), "mappings")
    if (entry["dependencies"] or entry["modules"] or receipts.keys() != _PROJECTIONS.keys()
            or packages._object(entry["files"], "files").keys() != {path for path, _ in _PROJECTIONS.values()}):
        raise ValueError("expected the exact FreeHold input and mapping inventory")
    for module, (path, decoder) in _PROJECTIONS.items():
        receipt = packages._object(receipts[module], "mapping")
        if receipt["input"] != path or receipt["decoder"] != decoder:
            raise ValueError(f"wrong input or decoder for {module}")


def _binding(parsed: dict[str, parser.Json], checked: CheckedElaboration,
             outputs: dict[str, CheckedElaboration], nav: Navigation, mapped: MappedModule) -> tuple[str, Node]:
    site = verification_site._site(parsed, checked)
    if site.capacity != 64 or site.mask != site.capacity - 1:
        raise ValueError("SlotIndex must implement the reviewed 64-slot mask")
    constants = {d["name"]["text"]: d["value"] for d in json.loads(checked.syntax)["ast"]["declarations"]
                 if d["kind"] == "constant"}
    links: Node = {"SlotIndex": {"copy_span": site.mask_expression, "ring_span": mapped.origins["Capacity"]}}
    units = {module: output.proof_unit for module, output in outputs.items()}
    imports = " ".join(unit.name for unit in units.values() if unit is not None)
    refs: dict[str, str] = {}
    for origin, declaration in nav.declarations.items():
        unit = units[origin.module]
        if unit is None or declaration.emitted is None or declaration.kind != "definition":
            raise ValueError("expected a linked scalar definition for each mapping")
        refs[f"{origin.module}.{declaration.name}"] = f"({unit.name}.{unit.module}.{declaration.emitted} tt)"

    def ring(key: str, expected: int) -> str:
        if mapped.values[key] != expected:
            line, column = SourceIndex(mapped.raw).line_col(mapped.origins[key][0])
            detail = f"{key} is {mapped.values[key]}, copy service expects {expected}"
            if key == "Capacity":
                index = min(expected, mapped.values[key])
                detail += f", SlotIndex({index}) returns {site.observation(index)['result']} instead of {index % mapped.values[key]}"
            raise ValueError(f"{mapped.path}:{line}:{column}: {detail}")
        return "N.of_nat " + refs["FreeHold.Ring." + key]

    def literal(name: str, key: str) -> tuple[int, str]:
        match constants.get(name):
            case {"kind": "nat", "value": str(number), "suffix": "u32" | "usize", "span": span}:
                value = int(number)
                links[name] = {"copy_span": span, "ring_span": mapped.origins[key]}
                return value, ring(key, value)
            case _:
                raise ValueError(f"expected a literal copy-service bound for {name}")

    equalities = []
    for name, key in _BOUNDS.items():
        value, bound = literal(name, key)
        equalities.extend((f"{bound} = {name}", f"{name} = {value}"))
    for opcode, operation in enumerate(_OPERATIONS):
        suffix = operation.title().replace("_", "")
        limit, bound = literal("LIMIT_" + operation, "Limit" + suffix)
        equalities.extend((f"{ring('Opcode' + suffix, opcode)} = {opcode}",
                           f"{bound} = payload_limit {opcode}", f"{bound} = {limit}"))
    conjunction = " /\\\n  ".join(equalities)
    binding = copy_live_id_binding.render_binding(parsed) + rf"""
Require {imports}.

Theorem copy_bounds :
  {conjunction}.
Proof. repeat split; reflexivity. Qed.

Theorem slot_modulo (idx : N) :
  authored_slot_index idx = idx mod {ring("Capacity", site.capacity)}.
Proof.
  change (scan_slot_index idx = idx mod 64).
  unfold scan_slot_index, CAPACITY.
  change 63 with (N.ones 6). rewrite N.land_ones. change (2^6) with 64.
  now rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt idx 64 ltac:(discriminate))).
Qed.

Theorem block_direction :
  {refs["FreeHold.Registers.StatusReadable"]} = true /\
  {refs["FreeHold.Registers.StatusWritable"]} = false /\
  {refs["FreeHold.Registers.CommandReadable"]} = false /\
  {refs["FreeHold.Registers.CommandWritable"]} = true.
Proof. repeat split; reflexivity. Qed.

Theorem packet_extent :
  {refs["FreeHold.Packet.PacketDescriptorReadable"]} = true /\
  {refs["FreeHold.Packet.PacketDescriptorWritable"]} = false /\
  N.of_nat {refs["FreeHold.Packet.PacketDescriptorBytes"]} = 40 /\
  (32 <? N.of_nat {refs["FreeHold.Packet.DescriptorWritePermissionOffset"]} +
         N.of_nat {refs["FreeHold.Packet.DescriptorWritePermissionBytes"]}) = true.
Proof. repeat split; reflexivity. Qed.
"""
    return binding, links


def check(root: Path, workspace: Path, lock: Path) -> Node:
    """Check the development export independently of trial acceptance or target execution."""
    source = read_source(root / "examples/copy_service.hf")
    laws = read_source(root / "tools/rocq/copy_service_laws.v")
    readers = [Path(path) for path in (__file__, copy_live_id_binding.__file__, verification_site.__file__)]
    identities = {path.name: file_sha256(path) for path in readers}
    nav = Navigation()
    with parser.cached_build(root) as compiled:
        raw, closure, outputs = packages.checked_modules(
            root, workspace, lock, navigation=nav, linked_proofs=True, compiled=compiled,
        )
        _profile(closure)
        parsed = parser.parse_source(compiled, source.data, surface=True)
        checked = elaborate.elaborate(source.data, parsed)
        binding, links = _binding(parsed, checked, outputs, nav, closure.mappings["FreeHold.Ring"])
    units = [(name, text.encode()) for name, text in packages.proof_sources(outputs).items()]
    units.extend([("copy_service_laws.v", laws.data), ("InterfaceReview.v", binding.encode())])
    try:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=["InterfaceReview"], theorem_refs=_CLAIMS, module_name="InterfaceReview",
        )
    except subprocess.CalledProcessError as error:
        detail = (error.stderr or error.stdout or "")[-1000:]
        raise ValueError(f"interface agreement failed for {lock}: {detail}") from error
    packages.recheck_locked_inputs(root, workspace, lock, raw)
    ensure_unchanged(source)
    ensure_unchanged(laws)
    if identities != {path.name: file_sha256(path) for path in readers}:
        raise ValueError("interface reader changed during review")
    return {"status": "kernel-checked", "scope": "development interface comparison", "claims": list(_CLAIMS),
            "reviewer_sha256": identities, "utf8_byte_links": links,
            "assumptions": axioms, "lock_sha256": sha256_bytes(raw), "copy_source_sha256": checked.source_sha256,
            "units_sha256": {name: sha256_bytes(data) for name, data in units},
            "inputs_sha256": {module: sha256_bytes(mapped.raw) for module, mapped in closure.mappings.items()}}
