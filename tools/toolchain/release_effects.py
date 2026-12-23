# SPDX-License-Identifier: Apache-2.0
"""Mandatory release effect checking, correspondence binding, and Q25em/Q25ey qualification.

Contract owners:
- [Package effect contracts](../../docs/language/first-release.md#package-effect-contracts)
- [Public API evolution](../../docs/language/first-release.md#public-api-evolution)
- [Package effect evidence](../../docs/assurance/completion-log.md#q25em-qualify-closed-effect-inference-within-release-packages)
"""

from __future__ import annotations

import json
import re
import tempfile
from collections import Counter
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import TYPE_CHECKING, Final, cast

from toolchain import (
    frontend_correspondence,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import runtime_site
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, exceeds_nesting, unique_object
from toolchain.surface_syntax import nodes

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator
    from toolchain.elaborate_types import CheckedElaboration, Node

type JsonObject = dict[str, object]

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
RELEASE_EFFECTS_V: Final = TOOLS_DIR / "rocq" / "release_effects.v"
MAX_RECEIPT_BYTES: Final = 64 * 1024 * 1024

RELEASE_EFFECTS_THEOREMS: Final[tuple[str, ...]] = (
    "footprint_compose_sound",
    "footprint_subset_trans",
    "export_bound_discharged_by_helpers",
    "opaque_client_preserved_under_helper_refactor",
    "write_and_restore_violates_reads_only",
    "widened_bound_refuses_unchanged_client",
    "release_policy_covers_all_exports",
    "aliased_call_identity_distinct",
)

PENDING_EXTERNAL_PRODUCERS: Final[dict[str, str]] = {
    **sync_lowering.PENDING_EXTERNAL_PRODUCERS,
    "Q25ba": "accepted packet validator receipt for production release",
}

_MODULE_HEADER_RE = re.compile(r"^Module ([^\s.]+)\.$", re.MULTILINE)


def _line_col(source: bytes, offset: int) -> tuple[int, int]:
    clamped = max(0, min(offset, len(source)))
    prefix = source[:clamped]
    line = prefix.count(b"\n") + 1
    last_nl = prefix.rfind(b"\n")
    col = len(prefix[last_nl + 1 :].decode("utf-8", errors="replace")) + 1
    return line, col


def _module_owners(closure: packages.Closure) -> dict[str, str]:
    owners: dict[str, str] = {}
    pkg_table = cast("dict[str, JsonObject]", closure.lock["packages"])
    for pkg_name, entry in pkg_table.items():
        mods = entry.get("modules")
        if isinstance(mods, dict):
            for mod_name in cast("dict[str, object]", mods):
                owners[mod_name] = pkg_name
    return owners


def _visibility(modifiers: object) -> str:
    if isinstance(modifiers, Sequence):
        mods = {m for m in modifiers if isinstance(m, str)}
        if "public" in mods:
            return "public"
        if "internal" in mods:
            return "internal"
    return "private"


def _has_explicit_effects_clause(decl: Mapping[str, object]) -> bool:
    contracts = decl.get("contracts")
    if not isinstance(contracts, Sequence):
        return False
    return any(isinstance(item, dict) and item.get("kind") == "effects" for item in contracts)


def _param_names(decl: Mapping[str, object]) -> list[str]:
    params = decl.get("parameters")
    if not isinstance(params, Sequence):
        return []
    names: list[str] = []
    for idx, param in enumerate(params):
        if isinstance(param, dict):
            name_node = param.get("name")
            if isinstance(name_node, dict) and isinstance(name_text := name_node.get("text"), str):
                names.append(name_text)
                continue
        names.append(f"arg{idx}")
    return names


def _resolve_emitted_identities(
    closure: packages.Closure,
    owners: Mapping[str, str],
    contexts: Mapping[str, _Elaborator],
) -> dict[str, JsonObject]:
    identities: dict[str, JsonObject] = {}
    for mod_name in closure.sources:
        elab = contexts[mod_name]
        pkg_name = owners.get(mod_name, "<unknown>")
        pkg_instance = closure.scopes[mod_name].instance
        prefix = f"{elab.emission_prefix}_"
        for emitted, source_name in elab.callable_source_names.items():
            if emitted.startswith(prefix):
                identities[emitted] = {
                    "package": pkg_name,
                    "package_instance": pkg_instance,
                    "module": mod_name,
                    "declaration": source_name,
                    "emitted": emitted,
                }
    return identities


def _resolve_body_call_targets(
    decl: Mapping[str, object],
    caller_emitted: str,
    elab: _Elaborator,
    source: bytes,
    mod_name: str,
    pkg_name: str,
    emitted_identities: Mapping[str, JsonObject],
) -> list[JsonObject]:
    checked_targets = elab.runtime_call_targets
    if checked_targets is None:
        raise ValueError("missing checked runtime call targets")
    targets: list[JsonObject] = []
    seen: set[tuple[str, str]] = set()
    for node in nodes(cast("parser.Json", decl["body"])):
        if node.get("kind") not in {"call", "using", "using_block"}:
            continue
        call = cast("Node", cast("object", node))
        cleanup_site = {**call, "kind": "using"} if call["kind"] == "using_block" else call
        resolved = checked_targets.get(runtime_site(cleanup_site))
        if resolved is None:
            continue
        if call["kind"] in {"using", "using_block"}:
            visible = "using"
        else:
            callee = elab._unwrap_group(cast("Node", call["callee"]))
            if callee["kind"] == "generic_application":
                callee = elab._unwrap_group(cast("Node", callee["value"]))
            start, end = cast("list[int]", callee["span"])
            visible = elab._dotted_member_path(callee) or source[start:end].decode("utf-8")
        for target in resolved:
            emitted = caller_emitted if target is None else target
            ident = emitted_identities.get(emitted)
            key = (visible, emitted)
            if ident is None or key in seen:
                continue
            seen.add(key)
            targets.append({
                "authored_callee": visible,
                "package": ident["package"],
                "package_instance": ident["package_instance"],
                "module": ident["module"],
                "declaration": ident["declaration"],
                "emitted": emitted,
                "cross_module": ident["module"] != mod_name,
                "cross_package": ident["package"] != pkg_name,
            })
    targets.sort(key=lambda item: (str(item["authored_callee"]), str(item["emitted"])))
    return targets


def _resolve_effect_calls(
    emitted: str,
    elab: _Elaborator,
    mod_name: str,
    pkg_name: str,
    emitted_identities: Mapping[str, JsonObject],
) -> list[JsonObject]:
    entries: list[JsonObject] = []
    for term in sorted(
        elab.callable_effect_calls.get(emitted, set()),
        key=lambda t: (elab.effect_call_path(t), str(elab.spine(t)[0].value)),
    ):
        target, _ = elab.spine(term)
        if target.kind == "const":
            target_emitted = str(target.value)
            if (ident := emitted_identities.get(target_emitted)) is not None:
                entries.append({
                    "kind": "declaration",
                    "name": elab.effect_call_path(term),
                    "package": ident["package"],
                    "package_instance": ident["package_instance"],
                    "module": ident["module"],
                    "declaration": ident["declaration"],
                    "emitted": target_emitted,
                    "cross_module": ident["module"] != mod_name,
                    "cross_package": ident["package"] != pkg_name,
                })
            else:
                entries.append({
                    "kind": "projection_or_builtin",
                    "name": elab.effect_call_path(term),
                    "emitted": target_emitted,
                })
        else:
            entries.append({
                "kind": "parameter",
                "name": elab._effect_call_name(term),
            })
    return entries


def _callable_entry(
    *,
    decl: Mapping[str, object],
    decl_name: str,
    decl_kind: str,
    visibility: str,
    emitted: str,
    elab: _Elaborator,
    mod_name: str,
    pkg_name: str,
    pkg_instance: str,
    source: bytes,
    source_sha256: str,
    lock_sha256: str,
    gallina_sha256: str,
    emitted_identities: Mapping[str, JsonObject],
) -> tuple[JsonObject, list[JsonObject]]:
    has_explicit = _has_explicit_effects_clause(decl)
    reads, writes, callback_effects = elab.effect_parameter_names(emitted, _param_names(decl))
    effect_calls = _resolve_effect_calls(emitted, elab, mod_name, pkg_name, emitted_identities)
    body_calls = _resolve_body_call_targets(decl, emitted, elab, source, mod_name, pkg_name, emitted_identities)

    cross_edges: list[JsonObject] = []
    seen_targets: set[tuple[str, str]] = set()
    for call_item in (*effect_calls, *body_calls):
        if call_item.get("cross_module") is not True:
            continue
        target_emitted = str(call_item["emitted"])
        via = "effect_bound" if "kind" in call_item else "body_call"
        key = (target_emitted, via)
        if key in seen_targets:
            continue
        seen_targets.add(key)
        cross_edges.append({
            "caller_package": pkg_name,
            "caller_package_instance": pkg_instance,
            "caller_module": mod_name,
            "caller_declaration": decl_name,
            "caller_emitted": emitted,
            "target_package": call_item["package"],
            "target_package_instance": call_item["package_instance"],
            "target_module": call_item["module"],
            "target_declaration": call_item["declaration"],
            "target_emitted": target_emitted,
            "via": via,
            "source_sha256": source_sha256,
            "lock_sha256": lock_sha256,
            "gallina_sha256": gallina_sha256,
        })

    entry: JsonObject = {
        "name": decl_name,
        "kind": decl_kind,
        "visibility": visibility,
        "emitted": emitted,
        "source_span": list(cast("Sequence[int]", decl["span"])),
        "effect_mode": "explicit" if has_explicit else "inferred",
        "explicit_effects": has_explicit,
        "inferred_effects": not has_explicit,
        "tracked": emitted in elab.callable_has_effects,
        "reads": reads,
        "writes": writes,
        "calls": effect_calls,
        "callback_effects": callback_effects,
        "body_call_targets": body_calls,
        "canonical_identity": {
            "package": pkg_name,
            "package_instance": pkg_instance,
            "module": mod_name,
            "declaration": decl_name,
            "emitted": emitted,
        },
        "source_sha256": source_sha256,
        "lock_sha256": lock_sha256,
        "gallina_sha256": gallina_sha256,
    }
    return entry, cross_edges


def _replay_closure_in_rocq(outputs: Mapping[str, CheckedElaboration]) -> list[str]:
    batch = rocq_cache.BatchChecker(prefix="holdfast-release-effects-")
    try:
        for mod_name, checked in outputs.items():
            gallina = checked.gallina
            solver_ledger.check_kernel_profile(gallina)
            if ledger := solver_ledger.ledger(gallina):
                raise HoldFastError(
                    "type",
                    1,
                    1,
                    f"module '{mod_name}': release closure relies on solver axioms: {[e.axiom for e in ledger]}",
                )
            mod_match = _MODULE_HEADER_RE.search(gallina)
            if mod_match is None:
                raise HoldFastError("type", 1, 1, f"module '{mod_name}': missing generated Rocq module header")
            rocq_mod = mod_match.group(1)
            exports = solver_ledger.math_exports(gallina)
            audit_body = "\n".join(f"Print Assumptions {rocq_mod}.{exp}." for exp in exports)
            if audit_body:
                audit_body += "\n"
            rocq_cache.replay_gallina(
                mod_name.replace(".", "_"),
                gallina,
                audit_body,
                expected_reports=len(exports),
                entries=(),
                batch=batch,
            )
        batch.verify_all()
    finally:
        batch.close()
    return []


def check_locked_release_effects(
    root: Path,
    workspace: Path,
    lock_path: Path,
    *,
    lower_modules: bool = True,
    replay_rocq: bool = True,
    receipt_path: Path | None = None,
    bundle_path: Path | None = None,
) -> dict[str, object]:
    """Check release effect bounds, replay correspondence, and optionally publish the checked Gallina."""
    if bundle_path is not None and not replay_rocq:
        raise ValueError("publishing a release effect bundle requires Rocq replay")
    inspection = packages.Inspection(module=None)
    raw_lock, closure, outputs = packages.checked_modules(
        root,
        workspace,
        lock_path,
        inspection=inspection,
    )
    lock_sha256 = sha256_bytes(raw_lock)
    owners = _module_owners(closure)
    emitted_identities = _resolve_emitted_identities(closure, owners, inspection.contexts)
    exported_interfaces = {
        context.interfaces[symbol].name
        for context in inspection.contexts.values()
        for symbol in context.public_symbols
        if symbol in context.interfaces
    }

    modules_table: dict[str, JsonObject] = {}
    cross_module_call_targets: list[JsonObject] = []

    for mod_name, checked in outputs.items():
        elab = inspection.contexts[mod_name]
        ast = inspection.asts[mod_name]
        pkg_name = owners.get(mod_name, "<unknown>")
        pkg_instance = closure.scopes[mod_name].instance
        source_bytes = closure.sources[mod_name]
        gallina_sha256 = sha256_bytes(checked.gallina.encode("utf-8"))

        solver_ledger.check_kernel_profile(checked.gallina)
        if ledger := solver_ledger.ledger(checked.gallina):
            raise HoldFastError(
                "type",
                1,
                1,
                f"module '{mod_name}': release closure relies on solver axioms: {[e.axiom for e in ledger]}",
            )

        decls = cast("Sequence[dict[str, object]]", ast.get("declarations", ()))
        has_imports = any(d.get("kind") == "import" for d in decls)
        decl_entries: list[JsonObject] = []

        for decl in decls:
            dkind = str(decl.get("kind", ""))
            if dkind == "impl":
                interface = elab.interfaces[elab.name(elab.node(decl["interface"])["name"])]
                if interface.name in exported_interfaces:
                    # Clients select instance members through the exported interface, including imported aliases.
                    for member in elab.nodes(decl["declarations"]):
                        if member["kind"] == "function":
                            name = elab.name(member["name"])
                            raise elab.fail(
                                "unsupported",
                                f"module '{mod_name}': runtime implementation of public interface method "
                                f"'{interface.name}.{name}' has no publishable explicit effect bound",
                                member,
                            )
            elif dkind == "function":
                name_node = cast("dict[str, object]", decl["name"])
                decl_name = cast("str", name_node["text"])
                span = [int(x) for x in cast("Sequence[int]", decl["span"])]
                line, col = _line_col(source_bytes, span[0])
                visibility = _visibility(decl.get("modifiers"))
                has_explicit = _has_explicit_effects_clause(decl)
                binding = elab.globals.get(decl_name)
                if binding is None or binding.term.kind != "const":
                    raise HoldFastError("name", line, col, f"module '{mod_name}': missing elaborated callable '{decl_name}'")
                emitted = str(binding.term.value)
                if visibility == "public" and (
                    not has_explicit
                    or emitted in elab.untracked_effect_functions
                    or emitted not in elab.callable_has_effects
                ):
                    raise HoldFastError(
                        "type",
                        line,
                        col,
                        f"module '{mod_name}': release policy requires an explicit effects clause on public callable '{decl_name}'",
                    )
                if visibility != "public" and (
                    emitted in elab.untracked_effect_functions
                    or emitted not in elab.callable_has_effects
                ):
                    raise HoldFastError(
                        "type",
                        line,
                        col,
                        f"module '{mod_name}': helper '{decl_name}' requires a closed effect footprint",
                    )
                entry, cross_edges = _callable_entry(
                    decl=decl,
                    decl_name=decl_name,
                    decl_kind="function",
                    visibility=visibility,
                    emitted=emitted,
                    elab=elab,
                    mod_name=mod_name,
                    pkg_name=pkg_name,
                    pkg_instance=pkg_instance,
                    source=source_bytes,
                    source_sha256=checked.source_sha256,
                    lock_sha256=lock_sha256,
                    gallina_sha256=gallina_sha256,
                    emitted_identities=emitted_identities,
                )
                decl_entries.append(entry)
                cross_module_call_targets.extend(cross_edges)
            elif dkind == "record":
                rec_name = cast("str", cast("dict[str, object]", decl["name"])["text"])
                rec_info = elab.records.get(rec_name)
                if rec_info is None:
                    continue
                for member in cast("Sequence[dict[str, object]]", decl.get("declarations", ())):
                    if member.get("kind") != "function":
                        continue
                    mname = cast("str", cast("dict[str, object]", member["name"])["text"])
                    method_obj = rec_info.methods.get(mname)
                    if method_obj is None:
                        continue
                    m_span = [int(x) for x in cast("Sequence[int]", member["span"])]
                    line, col = _line_col(source_bytes, m_span[0])
                    m_vis = _visibility(member.get("modifiers"))
                    m_has_explicit = _has_explicit_effects_clause(member)
                    m_emitted = method_obj.method_const
                    inherited = method_obj.record_default_span
                    if m_vis == "public" and (
                        (not m_has_explicit and inherited is None)
                        or m_emitted in elab.untracked_effect_functions
                        or m_emitted not in elab.callable_has_effects
                    ):
                        raise HoldFastError(
                            "type",
                            line,
                            col,
                            f"module '{mod_name}': release policy requires an explicit effects clause on public callable '{rec_name}.{mname}'",
                        )
                    if m_emitted not in elab.callable_has_effects:
                        raise HoldFastError(
                            "type",
                            line,
                            col,
                            f"module '{mod_name}': helper '{rec_name}.{mname}' requires a closed effect footprint",
                        )
                    entry, cross_edges = _callable_entry(
                        decl=member,
                        decl_name=f"{rec_name}.{mname}",
                        decl_kind="method",
                        visibility=m_vis,
                        emitted=m_emitted,
                        elab=elab,
                        mod_name=mod_name,
                        pkg_name=pkg_name,
                        pkg_instance=pkg_instance,
                        source=source_bytes,
                        source_sha256=checked.source_sha256,
                        lock_sha256=lock_sha256,
                        gallina_sha256=gallina_sha256,
                        emitted_identities=emitted_identities,
                    )
                    if inherited is not None:
                        entry["record_default_span"] = list(inherited)
                        if m_vis == "public":
                            entry["effect_mode"] = "inherited"
                            entry["inferred_effects"] = False
                    decl_entries.append(entry)
                    cross_module_call_targets.extend(cross_edges)

        module_entry: JsonObject = {
            "package": pkg_name,
            "package_instance": pkg_instance,
            "source_sha256": checked.source_sha256,
            "syntax_sha256": sha256_bytes(checked.syntax),
            "gallina_sha256": gallina_sha256,
            "opaque_sealed_bodies": sorted(elab.sealed_bodies),
            "declarations": decl_entries,
        }
        if lower_modules:
            parsed = json.loads(checked.syntax)
            try:
                lowered = sync_lowering.lower_module(source_bytes, parsed, checked=checked)
            except ValueError as err:
                module_entry["lowering_scope"] = (
                    "cross-module-refused" if has_imports else "sync-lowering-refused"
                )
                module_entry["lowering_reason"] = str(err)
            else:
                module_entry["lowering_scope"] = "standalone-sync-c11"
                module_entry["lowered_c_sha256"] = lowered.receipt["lowered_c_sha256"]
                module_entry["source_map_sha256"] = lowered.receipt["source_map_sha256"]
                module_entry["resolved_calls"] = lowered.receipt["resolved_calls"]
                module_entry["lowering_receipt"] = lowered.receipt
        else:
            module_entry["lowering_scope"] = "disabled"

        modules_table[mod_name] = module_entry

    rocq_axioms = _replay_closure_in_rocq(outputs) if replay_rocq else []

    correspondence: JsonObject = {
        "schema": 1,
        "lock_sha256": lock_sha256,
        "modules": modules_table,
        "cross_module_call_targets": cross_module_call_targets,
    }
    receipt: JsonObject = {
        "schema": 1,
        "root": list(cast("Sequence[object]", closure.lock["root"])),
        "lock_sha256": lock_sha256,
        "build_order": list(outputs),
        "rocq_replayed": replay_rocq,
        "rocq_axioms": rocq_axioms,
        "effect_correspondence": correspondence,
        "correspondence_sha256": sha256_bytes(canonical_bytes(correspondence)),
        "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
    }
    if receipt_path is not None:
        with receipt_path.open("rb") as receipt_file:
            retained_bytes = receipt_file.read(MAX_RECEIPT_BYTES + 1)
        if len(retained_bytes) > MAX_RECEIPT_BYTES or exceeds_nesting(retained_bytes, 32):
            raise ValueError("release effect receipt exceeds the size or nesting limit")
        retained = json.loads(retained_bytes, object_pairs_hook=unique_object)
        if isinstance(retained, dict) and retained.get("lock_sha256") != lock_sha256:
            raise ValueError("stale release effect receipt: package lock digest changed")
        if canonical_bytes(retained) != canonical_bytes(receipt):
            raise ValueError("release effect receipt does not match the checked correspondence")
    current_inputs = packages.recheck_locked_inputs(root, workspace, lock_path, raw_lock)
    if bundle_path is not None:
        protected = closure.files | current_inputs | {lock_path.resolve()}
        if receipt_path is not None:
            protected.add(receipt_path.resolve())
        packages.publish_gallina_bundle(bundle_path, lock_sha256, outputs, protected, release_receipt=receipt)
    return receipt


def verify_release_effects_rocq(proof_path: Path = RELEASE_EFFECTS_V) -> dict[str, object]:
    """Compile and kernel-audit `tools/rocq/release_effects.v` under Rocq 9.3.0 + `rocqchk`."""
    rocq_text = proof_path.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"release_effects.v must declare zero axioms, found {ledger}")
    axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
        [("release_effects.v", rocq_text.encode("utf-8"))],
        audit_imports=("release_effects",),
        theorem_refs=[f"ReleaseEffects.{name}" for name in RELEASE_EFFECTS_THEOREMS],
        module_name="ReleaseEffects",
        audit_filename="AuditReleaseEffects.v",
        prefix="holdfast-release-effects-rocq-",
    )
    if axioms:
        raise ValueError(f"rocqchk reported unexpected axioms in ReleaseEffects: {axioms}")
    return {
        "module": "ReleaseEffects",
        "theorems": list(RELEASE_EFFECTS_THEOREMS),
        "theorem_count": len(RELEASE_EFFECTS_THEOREMS),
        "axioms": axioms,
        "compile_ns": compile_ns,
        "rocqchk_ns": chk_ns,
        "source_sha256": sha256_bytes(rocq_text.encode("utf-8")),
    }


def _write_package(
    workspace: Path,
    name: str,
    revision: str,
    deps: Mapping[str, str],
    modules: Mapping[str, tuple[str, str | bytes]],
    *,
    extra_inputs: Mapping[str, bytes] | None = None,
) -> Path:
    directory = workspace / name / revision
    directory.mkdir(parents=True, exist_ok=True)
    for rel, source in modules.values():
        (directory / rel).write_bytes(source.encode("utf-8") if isinstance(source, str) else source)
    (directory / "target.cfg").write_bytes(b"release-effects-target")
    for filename, data in (extra_inputs or {}).items():
        packages._path(directory, filename).write_bytes(data)
    manifest_lines = [
        f'name = "{name}"',
        f'revision = "{revision}"',
        'edition = "math-2"',
        'target = "rocq-gallina"',
        f'inputs = {json.dumps(["target.cfg", *sorted(extra_inputs or {})])}',
        "[modules]",
        *(f'"{mod}" = "{rel}"' for mod, (rel, _) in modules.items()),
        "[dependencies]",
        *(f'{dep} = "{rev}"' for dep, rev in deps.items()),
    ]
    (directory / packages.MANIFEST).write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")
    return directory


def _copy_call_witness(
    checked: Mapping[str, CheckedElaboration], take: JsonObject, client_decls: Mapping[str, JsonObject],
    correspondence_sha256: str, *, replay_rocq: bool,
) -> JsonObject:
    """Substitute the checked arguments into each opaque callee footprint and replay both inclusions."""
    records = {"Take": take, **client_decls}
    syntax: dict[str, JsonObject] = {}
    for name, record in records.items():
        identity = cast("JsonObject", record["canonical_identity"])
        module = checked[str(identity["module"])]
        matches = [d for d in json.loads(module.syntax)["ast"]["declarations"]
                   if d["kind"] == "function" and d["name"]["text"] == name and d["span"] == record["source_span"]]
        if len(matches) != 1 or module.source_sha256 != record["source_sha256"]:
            raise ValueError(f"copy-service effect declaration {name} has no matching checked source")
        syntax[name] = matches[0]
    lines = [
        "From Stdlib Require Import Lists.List.",
        "Require Import release_effects.",
        "Import ListNotations ReleaseEffects.",
        f"(* Locked effect correspondence SHA256: {correspondence_sha256} *)",
        "Definition rename (args : list nat) (f : Footprint) : Footprint :=",
        "  mkFootprint (map (fun i => nth i args (length args)) (fp_reads f))",
        "    (map (fun i => nth i args (length args)) (fp_writes f)) (fp_calls f).",
    ]
    for name, record in records.items():
        params = _param_names(syntax[name])
        reads, writes = (
            "; ".join(str(params.index(p)) for p in cast("list[str]", record[field]))
            for field in ("reads", "writes")
        )
        lines.append(f"Definition {name}_fp := mkFootprint [{reads}] [{writes}] [].")
    theorems = []
    for caller, callee in (("Forward", "Take"), ("Receive", "Forward")):
        params = _param_names(syntax[caller])
        calls = [n for n in nodes(cast("parser.Json", syntax[caller]["body"])) if n["kind"] == "call"]
        if len(calls) != 1:
            raise ValueError(f"{caller} must directly forward one runtime call")
        actuals = []
        for arg in cast("Sequence[Mapping[str, object]]", calls[0]["arguments"]):
            value = cast("JsonObject", arg["value"])
            if value["kind"] == "unary" and cast("JsonObject", value["operator"])["text"] in {"in", "ref"}:
                value = cast("JsonObject", value["value"])
            if arg["label"] is not None or value["kind"] != "name":
                raise ValueError(f"{caller} must forward positional arguments from named parameters")
            actuals.append(params.index(str(cast("JsonObject", value["name"])["text"])))
        if len(actuals) != len(_param_names(syntax[callee])):
            raise ValueError(f"{caller} argument count differs from {callee}")
        remapped = f"rename [{'; '.join(map(str, actuals))}] {callee}_fp"
        theorem = f"{caller}_effect_correspondence"
        lines.extend((
            f"Lemma {theorem} : fp_subset ({remapped}) {caller}_fp /\\ fp_subset {caller}_fp ({remapped}).",
            "Proof. unfold fp_subset; simpl; tauto. Qed.",
        ))
        theorems.append(theorem)
    unit = ("\n".join(lines) + "\n").encode("utf-8")
    if replay_rocq:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("release_effects.v", RELEASE_EFFECTS_V.read_bytes()), ("CopyClientEffects.v", unit)],
            audit_imports=("CopyClientEffects",), theorem_refs=theorems, module_name="CopyClientEffects",
            audit_filename="AuditCopyClient.v", prefix="holdfast-copy-client-effects-",
        )
        if axioms:
            raise ValueError(f"copy-client effect substitution relies on axioms: {axioms}")
    return {"proof_sha256": sha256_bytes(unit), "theorems": theorems, "rocq_replayed": replay_rocq}


def _qualify_copy_service_client(root: Path, workspace: Path, *, replay_rocq: bool) -> JsonObject:
    """Check the independent service's export bounds and an opaque caller of its Take operation."""
    source = parser.read_source(root / "examples" / "copy_service.hf")
    service_module = "Examples.CopyService"
    _write_package(workspace, "copy-service", "v1", {}, {service_module: ("service.hf", source)})
    client_source = """module CopyClient;
import Examples.CopyService as Service;

private bool Forward(ref Span<byte> buffer, in Span<byte> data, ref Service.RingHeader header,
    ref Span<byte> slots, ref u32 id, usize capacity, ref usize length)
    => Service.Take(ref header, ref slots, in data, ref buffer, capacity, ref length, ref id);

public bool Receive(ref Service.RingHeader header, ref Span<byte> slots, in Span<byte> data,
    ref Span<byte> buffer, usize capacity, ref usize length, ref u32 id)
    ~> reads(data), writes(header, slots, buffer, length, id)
    => Forward(ref buffer, in data, ref header, ref slots, ref id, capacity, ref length);
"""
    client = _write_package(workspace, "copy-client", "v1", {"copy-service": "v1"},
                            {"CopyClient": ("client.hf", client_source)})
    lock = workspace / "lock.json"
    packages.lock_package(root, workspace, "copy-client", "v1", lock)
    receipt = check_locked_release_effects(root, workspace, lock, replay_rocq=replay_rocq)
    correspondence = cast("JsonObject", receipt["effect_correspondence"])
    modules = cast("dict[str, JsonObject]", correspondence["modules"])
    provider = modules[service_module]
    consumer = modules["CopyClient"]
    exports = {str(d["name"]): d for d in cast("list[JsonObject]", provider["declarations"])
               if d["visibility"] == "public"}
    expected = {
        "RingOccupancy": ([], []), "ViewValid": ([], []), "SlotIndex": ([], []),
        "PayloadLimit": ([], []), "CanTransitionSlot": ([], []), "StepSlotTransition": ([], []),
        "InitGeneration": ([], ["ring"]),
        "HasLiveRequestId": (["meta", "ring"], []), "CanSubmit": (["meta", "ring"], []),
        "Submit": (["src"], ["meta", "ring", "signal", "staging"]),
        "CanTake": (["meta", "ring"], []), "CopyStagedPrefix": (["staging"], ["dst"]),
        "Take": (["staging"], ["dst", "meta", "outLength", "outRequestId", "ring"]),
    }
    if {name: (d["reads"], d["writes"]) for name, d in exports.items()} != expected:
        raise ValueError("copy-service exports differ from the independent effect inventory")
    if any(d["effect_mode"] != "explicit" or d["calls"] or d["callback_effects"] for d in exports.values()):
        raise ValueError("copy-service export has an implicit bound or an unexpected call effect")
    client_decls = {str(d["name"]): d for d in cast("list[JsonObject]", consumer["declarations"])}
    forwarded_calls = (("Forward", "inferred", exports["Take"]), ("Receive", "explicit", client_decls["Forward"]))
    for name, mode, target in forwarded_calls:
        decl = client_decls[name]
        reads = ["buffer", "data", "header", "id", "length", "slots"] if mode == "inferred" else ["data"]
        targets = [edge["emitted"] for edge in cast("list[JsonObject]", decl["body_call_targets"])]
        if (decl["effect_mode"] != mode or decl["reads"] != reads
                or decl["writes"] != ["buffer", "header", "id", "length", "slots"] or decl["calls"]
                or decl["callback_effects"] or targets != [target["emitted"]]):
            raise ValueError(f"copy-service client footprint or resolved call in {name} differs")

    _, _, checked = packages.checked_modules(root, workspace, lock)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    frontend = frontend_correspondence._verify_source_package(source, parsed, checked[service_module])
    lowered = sync_lowering.lower_module(source, parsed, checked=checked[service_module])
    ast = cast("Mapping[str, object]", parsed["ast"])
    verified = frontend_correspondence._verify_lowered_module_receipt(source, ast, checked[service_module], lowered)
    for key in ("source_sha256", "syntax_sha256", "gallina_sha256"):
        if frontend[key] != provider[key]:
            raise ValueError(f"copy-service release receipt differs from the checked frontend {key}")
    for key in ("lowered_c_sha256", "source_map_sha256", "resolved_calls"):
        if verified[key] != provider.get(key):
            raise ValueError(f"copy-service release receipt differs from the checked lowering {key}")
    declarations = {str(d["name"]): d for d in cast("list[JsonObject]", provider["declarations"])}
    calls = cast("list[JsonObject]", verified["resolved_calls"])
    expected_calls = {
        ("Submit", "WriteSlotStateBytes"): 2, ("Submit", "WriteU32"): 3,
        ("Take", "CopyStagedPrefix"): 1, ("Take", "WriteSlotStateBytes"): 1, ("Take", "WriteU32"): 3,
    }
    if Counter((str(c["caller"]), str(c["callee"])) for c in calls) != expected_calls:
        raise ValueError("copy-service checked statement calls differ from the independent inventory")
    for call in calls:
        caller = declarations[str(call["caller"])]
        edges = cast("list[JsonObject]", caller["body_call_targets"])
        if str(call["callee"]) not in {target["declaration"] for target in edges}:
            raise ValueError(f"lowered copy-service call {call['caller']} to {call['callee']} has no checked effect edge")
    if f"Opaque {exports['Take']['emitted']}." not in checked["CopyClient"].gallina:
        raise ValueError("copy-service client replay exposes Take's implementation")
    witness = _copy_call_witness(checked, exports["Take"], client_decls, str(receipt["correspondence_sha256"]),
                                 replay_rocq=replay_rocq)

    refusals: dict[str, str] = {}
    bound = "~> reads(data), writes(header, slots, buffer, length, id)"
    for name, replacement, error in (
        ("omitted", "", "requires an explicit effects clause on public callable 'Receive'"),
        ("narrowed", bound.replace(", buffer", ""), "mutates parameter 'buffer'"),
    ):
        (client / "client.hf").write_text(client_source.replace(bound, replacement), encoding="utf-8")
        packages.lock_package(root, workspace, "copy-client", "v1", lock)
        try:
            check_locked_release_effects(root, workspace, lock, replay_rocq=False, lower_modules=False)
        except HoldFastError as exc:
            if error not in exc.message:
                raise ValueError(f"unexpected {name} copy-client refusal: {exc}") from exc
            refusals[name] = exc.message
        else:
            raise ValueError(f"copy-client {name} effect bound unexpectedly passed")
    return {
        "lock_sha256": receipt["lock_sha256"],
        "correspondence_sha256": receipt["correspondence_sha256"],
        "source_package": frontend,
        "lowered_c_sha256": verified["lowered_c_sha256"],
        "source_map_sha256": verified["source_map_sha256"],
        "resolved_call_count": len(cast("list[JsonObject]", verified["resolved_calls"])),
        "export_footprints": {name: {"reads": d["reads"], "writes": d["writes"]} for name, d in exports.items()},
        "client_declarations": client_decls,
        "call_witness": witness,
        "rocq_replayed": receipt["rocq_replayed"],
        "refusals": refusals,
    }


def _replay_opaque_client(
    root: Path,
    workspace: Path,
    lock_path: Path,
    *,
    client_module: str,
    provider_def_suffix: str,
    client_def_suffix: str,
    post_suffix: str,
    span_post_suffix: str,
) -> None:
    _, _, outputs = packages.checked_modules(root, workspace, lock_path)
    gallina = outputs[client_module].gallina
    provider_matches = re.findall(rf"^Definition (\w+_{re.escape(provider_def_suffix)}) :", gallina, re.MULTILINE)
    client_matches = re.findall(rf"^Definition (\w+_{re.escape(client_def_suffix)}) :", gallina, re.MULTILINE)
    post_matches = re.findall(rf"^Definition (\w+_{re.escape(post_suffix)})\b", gallina, re.MULTILINE)
    span_matches = re.findall(rf"^Definition (\w+_{re.escape(span_post_suffix)}) :", gallina, re.MULTILINE)
    mod_matches = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
    if not (provider_matches and client_matches and post_matches and span_matches and mod_matches):
        raise AssertionError("missing expected Gallina symbols for opaque client replay")
    provider_sym = provider_matches[0]
    if f"Opaque {provider_sym}." not in gallina:
        raise AssertionError(f"provider body '{provider_sym}' was not opaque to importing client")
    rocq_cache.replay_gallina(
        "OpaqueReleaseClient",
        gallina,
        f"""
Example release_copied input output : {mod_matches[0]}.{client_matches[0]} input output = true :=
  {mod_matches[0]}.{post_matches[0]} input output.
Print Assumptions release_copied.
Example release_span_preserved input : {mod_matches[0]}.{span_matches[0]} input = input := eq_refl.
""",
        expected_reports=1,
        separator="",
        prefix="holdfast-release-opaque-",
    )


def qualify_release_effects(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Run the complete Q25em/Q25ey release effects qualification suite."""
    rocq_report: dict[str, object]
    if replay_rocq:
        rocq_report = verify_release_effects_rocq()
    else:
        rocq_text = RELEASE_EFFECTS_V.read_text(encoding="utf-8")
        solver_ledger.check_kernel_profile(rocq_text)
        if ledger := solver_ledger.ledger(rocq_text):
            raise ValueError(f"release_effects.v must declare zero axioms, found {ledger}")
        rocq_report = {
            "module": "ReleaseEffects",
            "theorems": list(RELEASE_EFFECTS_THEOREMS),
            "theorem_count": len(RELEASE_EFFECTS_THEOREMS),
            "axioms": [],
            "rocq_verified": False,
        }

    direct_api = """module Transfer.API;
public bool Copy(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    destination = input;
    return true;
}
public bool ReadSpan(ref Span<byte> input) ~> reads(input) => input.CanRead;
"""
    helpers_src = """module Transfer.Helpers;
internal u32 Inspect(ref u32 value) => value;
internal Unit Store(ref u32 destination, u32 value) {
    destination = value;
    return;
}
internal bool InspectSpan(ref Span<byte> input) => input.CanRead;
"""
    refactored_api = """module Transfer.API;
import Transfer.Helpers as Local;
public bool Copy(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    let observed = Local.Inspect(ref input);
    Local.Store(ref destination, observed);
    return true;
}
public bool ReadSpan(ref Span<byte> input) ~> reads(input) => Local.InspectSpan(ref input);
"""
    client_src = """module Client;
import Transfer.API as API;
public bool Observe(ref u32 input, ref u32 output)
    ~> reads(input), writes(output)
    => API.Copy(ref input, ref output);
public bool ObserveSpan(ref Span<byte> input) ~> reads(input) => API.ReadSpan(ref input);
"""

    with tempfile.TemporaryDirectory(prefix="holdfast-release-effects-qual-") as tmp:
        workspace = Path(tmp)
        provider_dir = _write_package(
            workspace,
            "transfer",
            "v1",
            {},
            {"Transfer.API": ("module.hf", direct_api), "Transfer.Helpers": ("Helpers.hf", helpers_src)},
        )
        consumer_dir = _write_package(
            workspace,
            "client",
            "v1",
            {"transfer": "v1"},
            {"Client": ("module.hf", client_src)},
        )
        api_path = provider_dir / "module.hf"
        helpers_path = provider_dir / "Helpers.hf"
        client_path = consumer_dir / "module.hf"
        lock_path = workspace / "lock.json"
        receipt_path = workspace / "effects.json"

        # 1. Direct provider + opaque client
        packages.lock_package(root, workspace, "client", "v1", lock_path)
        initial_report = check_locked_release_effects(
            root, workspace, lock_path, lower_modules=False, replay_rocq=replay_rocq,
        )
        receipt_path.write_bytes(canonical_bytes(initial_report))
        if replay_rocq:
            _replay_opaque_client(
                root,
                workspace,
                lock_path,
                client_module="Client",
                provider_def_suffix="Copy",
                client_def_suffix="Observe",
                post_suffix="Copy_ensures_0",
                span_post_suffix="ObserveSpan_post_input",
            )

        # 2. Helper refactor preserves export bound, invalidates stale lock, replays after relock
        api_path.write_text(refactored_api, encoding="utf-8")
        try:
            check_locked_release_effects(
                root, workspace, lock_path, lower_modules=False, replay_rocq=False,
            )
        except ValueError as err:
            if "stale package lock" not in str(err):
                raise AssertionError(f"expected stale package lock refusal, got: {err}") from err
            stale_refusal = str(err)
        else:
            raise AssertionError("stale lock unexpectedly succeeded after helper refactor")

        packages.lock_package(root, workspace, "client", "v1", lock_path)
        try:
            check_locked_release_effects(
                root, workspace, lock_path, lower_modules=False, replay_rocq=False, receipt_path=receipt_path,
            )
        except ValueError as err:
            if "stale release effect receipt" not in str(err):
                raise AssertionError(f"expected stale release effect receipt refusal, got: {err}") from err
            stale_receipt_refusal = str(err)
        else:
            raise AssertionError("stale release effect receipt unexpectedly matched the revised lock")
        refactored_report = check_locked_release_effects(
            root, workspace, lock_path, lower_modules=False, replay_rocq=replay_rocq,
        )
        if refactored_report["lock_sha256"] == initial_report["lock_sha256"]:
            raise AssertionError("refactored package lock digest did not change")
        if replay_rocq:
            _replay_opaque_client(
                root,
                workspace,
                lock_path,
                client_module="Client",
                provider_def_suffix="Copy",
                client_def_suffix="Observe",
                post_suffix="Copy_ensures_0",
                span_post_suffix="ObserveSpan_post_input",
            )

        # 3. Write-and-restore on reads-only parameter refuses under old bound
        helpers_path.write_text(
            helpers_src.replace(
                "=> value;",
                "{\n    let saved = value;\n    value = 0u32;\n    value = saved;\n    return saved;\n}",
            ),
            encoding="utf-8",
        )
        packages.lock_package(root, workspace, "client", "v1", lock_path)
        try:
            check_locked_release_effects(
                root, workspace, lock_path, lower_modules=False, replay_rocq=False,
            )
        except HoldFastError as err:
            if "mutates parameter 'input'" not in err.message:
                raise AssertionError(f"unexpected write-and-restore error: {err}") from err
            write_restore_refusal = err.message
        else:
            raise AssertionError("write-and-restore on reads-only parameter unexpectedly passed")
        # 4. Widening export bound refuses unchanged client; updated client passes and replays
        api_path.write_text(
            refactored_api.replace("reads(input), writes(destination)", "writes(input, destination)"),
            encoding="utf-8",
        )
        packages.lock_package(root, workspace, "client", "v1", lock_path)
        try:
            check_locked_release_effects(
                root, workspace, lock_path, lower_modules=False, replay_rocq=False,
            )
        except HoldFastError as err:
            if "mutates parameter 'input'" not in err.message:
                raise AssertionError(f"unexpected widened bound error: {err}") from err
            widened_refusal = err.message
        else:
            raise AssertionError("widened provider bound unexpectedly passed unchanged client")

        client_path.write_text(
            client_src.replace("reads(input), writes(output)", "writes(input, output)"),
            encoding="utf-8",
        )
        packages.lock_package(root, workspace, "client", "v1", lock_path)
        widened_updated_report = check_locked_release_effects(
            root, workspace, lock_path, lower_modules=False, replay_rocq=replay_rocq,
        )
        if replay_rocq:
            _replay_opaque_client(
                root,
                workspace,
                lock_path,
                client_module="Client",
                provider_def_suffix="Copy",
                client_def_suffix="Observe",
                post_suffix="Copy_ensures_0",
                span_post_suffix="ObserveSpan_post_input",
            )

        # 5a. Omitted export bound refuses under mandatory release policy (even without policy table)
        helpers_path.write_text(helpers_src, encoding="utf-8")
        api_path.write_text(refactored_api, encoding="utf-8")
        client_path.write_text(
            """module Client;
import Transfer.API as API;
public bool Observe(ref u32 input, ref u32 output)
    => API.Copy(ref input, ref output);
""",
            encoding="utf-8",
        )
        packages.lock_package(root, workspace, "client", "v1", lock_path)
        try:
            check_locked_release_effects(
                root, workspace, lock_path, lower_modules=False, replay_rocq=False,
            )
        except HoldFastError as err:
            if "explicit effects clause on public callable 'Observe'" not in err.message:
                raise AssertionError(f"unexpected omitted bound error: {err}") from err
            omitted_bound_refusal = err.message
        else:
            raise AssertionError("omitted export bound unexpectedly passed mandatory release policy")

        # 5b. Out-of-package access to internal helper refuses
        client_path.write_text(
            """module Client;
import Transfer.Helpers as Local;
public u32 Observe(ref u32 input) ~> reads(input) => Local.Inspect(ref input);
""",
            encoding="utf-8",
        )
        packages.lock_package(root, workspace, "client", "v1", lock_path)
        try:
            check_locked_release_effects(
                root, workspace, lock_path, lower_modules=False, replay_rocq=False,
            )
        except HoldFastError as err:
            if "cannot access private declaration 'Local.Inspect'" not in err.message:
                raise AssertionError(f"unexpected internal access error: {err}") from err
            internal_access_refusal = err.message
        else:
            raise AssertionError("out-of-package access to internal helper unexpectedly passed")

        # 5c. Check canonical aliases and the boundaries of recursive and indirect inference.
        alias_ws = workspace / "alias_ws"
        alias_provider = _write_package(
            alias_ws,
            "transfer",
            "v1",
            {},
            {
                "Transfer.Left": ("Left.hf", "module Transfer.Left;\npublic u32 Step() ~> none => 1u32;\n"),
                "Transfer.Right": ("Right.hf", "module Transfer.Right;\npublic u32 Step() ~> none => 2u32;\n"),
                "Transfer.Helpers": (
                    "Helpers.hf",
                    "module Transfer.Helpers;\n"
                    "import Transfer.Left as Source;\n"
                    "internal u32 Leaf() ~> calls(Source.Step) => Source.Step();\n"
                    "internal u32 Forward() => Leaf();\n",
                ),
                "Transfer.API": (
                    "API.hf",
                    "module Transfer.API;\n"
                    "import Transfer.Left { Step as Allowed };\n"
                    "import Transfer.Helpers as Helpers;\n"
                    "public u32 Run() ~> calls(Allowed) => Helpers.Forward();\n",
                ),
            },
        )
        alias_client_dir = _write_package(
            alias_ws,
            "client",
            "v1",
            {"transfer": "v1"},
            {
                "Client": (
                    "module.hf",
                    "module Client;\n"
                    "import Transfer.Left as Chosen;\n"
                    "import Transfer.API as API;\n"
                    "public u32 Run() ~> calls(Chosen.Step) => API.Run();\n",
                ),
            },
        )
        alias_lock = alias_ws / "lock.json"
        packages.lock_package(root, alias_ws, "client", "v1", alias_lock)
        alias_report = check_locked_release_effects(
            root, alias_ws, alias_lock, lower_modules=False, replay_rocq=replay_rocq,
        )
        alias_corr = cast("JsonObject", alias_report["effect_correspondence"])
        cross_edges = cast("list[JsonObject]", alias_corr["cross_module_call_targets"])
        if not any(
            e["caller_module"] == "Client"
            and e["target_module"] == "Transfer.Left"
            and e["target_declaration"] == "Step"
            and e["target_package"] == "transfer"
            for e in cross_edges
        ):
            raise AssertionError(f"alias resolution did not bind canonical Transfer.Left.Step target: {cross_edges}")

        # Swap Left -> Right in Client's bound: must refuse
        alias_client_path = alias_client_dir / "module.hf"
        alias_client_src = alias_client_path.read_text(encoding="utf-8")
        alias_client_path.write_text(alias_client_src.replace("Transfer.Left", "Transfer.Right"), encoding="utf-8")
        packages.lock_package(root, alias_ws, "client", "v1", alias_lock)
        try:
            check_locked_release_effects(root, alias_ws, alias_lock, lower_modules=False, replay_rocq=False)
        except HoldFastError as err:
            if "transitively invokes 'Step'" not in err.message:
                raise AssertionError(f"unexpected alias mismatch error: {err}") from err
            alias_mismatch_refusal = err.message
        else:
            raise AssertionError("same-spelled callable from Transfer.Right unexpectedly satisfied Transfer.Left bound")
        alias_client_path.write_text(alias_client_src, encoding="utf-8")

        # Reject recursive argument remapping and unresolved indirect effects.
        alias_helpers_path = alias_provider / "Helpers.hf"
        alias_helpers_src = alias_helpers_path.read_text(encoding="utf-8")
        recursive_or_indirect_refusals: dict[str, str] = {}
        for label, extra_fn in (
            ("indirect", "internal u32 Indirect(Fn() -> (Fn(u32 value) -> u32) factory) => (factory())(3u32);\n"),
            ("recursive", "internal Nat Recur(Nat n, in Nat a, in Nat b) decreases n "
             "=> match (n) { 0 => a, Succ(k) => Recur(k, in b, in a), };\n"),
        ):
            alias_helpers_path.write_text(alias_helpers_src + extra_fn, encoding="utf-8")
            packages.lock_package(root, alias_ws, "client", "v1", alias_lock)
            try:
                check_locked_release_effects(root, alias_ws, alias_lock, lower_modules=False, replay_rocq=False)
            except HoldFastError as err:
                if "needs explicit effects" not in err.message:
                    raise AssertionError(f"unexpected {label} refusal: {err}") from err
                recursive_or_indirect_refusals[label] = err.message
            else:
                raise AssertionError(f"unannotated {label} helper unexpectedly passed")

        # 6. Lower standalone synchronous release module and bind digests to effect correspondence
        sync_ws = workspace / "sync_ws"
        standalone_src = """module StandaloneRelease;
private u32 Inspect(ref u32 value) => value;
private Unit Store(ref u32 destination, u32 value) {
    destination = value;
    return;
}
public bool CopyValue(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    let observed = Inspect(ref input);
    Store(ref destination, observed);
    return true;
}
"""
        _write_package(
            sync_ws,
            "standalone",
            "v1",
            {},
            {"StandaloneRelease": ("module.hf", standalone_src)},
        )
        sync_lock = sync_ws / "lock.json"
        packages.lock_package(root, sync_ws, "standalone", "v1", sync_lock)
        sync_report = check_locked_release_effects(
            root, sync_ws, sync_lock, lower_modules=True, replay_rocq=replay_rocq,
        )
        sync_corr = cast("JsonObject", sync_report["effect_correspondence"])
        sync_mod = cast("JsonObject", cast("JsonObject", sync_corr["modules"])["StandaloneRelease"])
        if sync_mod.get("lowering_scope") != "standalone-sync-c11":
            raise AssertionError(f"expected standalone-sync-c11 lowering scope, got: {sync_mod}")
        for key in ("lowered_c_sha256", "source_map_sha256", "resolved_calls"):
            if key not in sync_mod:
                raise AssertionError(f"missing {key!r} on lowered release correspondence entry")

        # Execute the lowered C module under -O0/-O2
        sync_parsed = json.loads(
            packages.checked_modules(root, sync_ws, sync_lock)[2]["StandaloneRelease"].syntax
        )
        lowered_mod = sync_lowering.lower_module(standalone_src.encode("utf-8"), sync_parsed)
        c_exec = sync_lowering.verify_lowered_c(
            lowered_mod,
            """#include <stdio.h>
int main(void) {
    unsigned int inp = 42U;
    unsigned int dst = 0U;
    int ok = CopyValue(&inp, &dst);
    printf("ok=%d inp=%u dst=%u\\n", ok, inp, dst);
    return 0;
}
""",
        )
        if c_exec["stdout"] != "ok=1 inp=42 dst=42\n":
            raise AssertionError(f"unexpected standalone lowered C output: {c_exec['stdout']!r}")

        copy_service = _qualify_copy_service_client(root, workspace / "independent", replay_rocq=replay_rocq)

    return {
        "schema": 1,
        "item": "Q25ey",
        "accepted": replay_rocq,
        "rocq_verified": replay_rocq,
        "rocq": rocq_report,
        "direct_correspondence_sha256": initial_report["correspondence_sha256"],
        "refactored_correspondence_sha256": refactored_report["correspondence_sha256"],
        "widened_updated_correspondence_sha256": widened_updated_report["correspondence_sha256"],
        "alias_correspondence_sha256": alias_report["correspondence_sha256"],
        "copy_service": copy_service,
        "standalone_sync_correspondence": {
            "correspondence_sha256": sync_report["correspondence_sha256"],
            "lowering_scope": sync_mod["lowering_scope"],
            "lowered_c_sha256": sync_mod["lowered_c_sha256"],
            "source_map_sha256": sync_mod["source_map_sha256"],
            "resolved_calls": sync_mod["resolved_calls"],
            "c_stdout": c_exec["stdout"],
        },
        "refusals": {
            "stale_lock": stale_refusal,
            "stale_receipt": stale_receipt_refusal,
            "write_and_restore": write_restore_refusal,
            "widened_bound": widened_refusal,
            "omitted_export_bound": omitted_bound_refusal,
            "internal_access": internal_access_refusal,
            "alias_mismatch": alias_mismatch_refusal,
            **recursive_or_indirect_refusals,
        },
        "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
    }


def main(argv: list[str] | None = None) -> int:
    _ = argv
    root = Path(__file__).resolve().parents[2]
    report = qualify_release_effects(root, replay_rocq=True)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
