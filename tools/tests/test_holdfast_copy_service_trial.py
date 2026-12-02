# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25bb copy-service HoldFast core, Rocq laws, C11 ABI, faults, and contract evolution."""

from __future__ import annotations

from typing import cast

from tests.harness import TOOLS, Case, ensure
from toolchain import (
    copy_service_trial,
    elaborate,
    gallina_module_name,
    parser,
    retained_native_caller,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import sha256_bytes

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _host_assets_and_profiles() -> None:
    hf_path = ROOT / copy_service_trial.COPY_SERVICE_EXAMPLE
    laws_path = ROOT / copy_service_trial.COPY_SERVICE_LAWS_V
    ensure(hf_path.is_file(), f"missing {hf_path}")
    ensure(laws_path.is_file(), f"missing {laws_path}")

    laws_text = laws_path.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(laws_text)
    ensure(not solver_ledger.ledger(laws_text), "copy_service_laws.v must declare zero axioms")
    ensure(len(copy_service_trial.COPY_SERVICE_THEOREMS) >= 10, "expected at least 10 Rocq theorems")

    metrics = copy_service_trial._count_source_metrics(hf_path.read_text(encoding="utf-8"))
    ensure(metrics["source_lines"] > 0 and metrics["annotation_count"] > 0, f"unexpected metrics: {metrics}")
    for key in ("Q35*", "Q39", "M7.1", "Q25am", "Q25an", "Q25ao", "Q25ap", "Q25aq"):
        ensure(key in copy_service_trial.PENDING_EXTERNAL_PRODUCERS, f"missing pending producer {key}")


def _copy_service_hf_elaborate_lower_and_rocqchk() -> None:
    hf_bytes = (ROOT / copy_service_trial.COPY_SERVICE_EXAMPLE).read_bytes()
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, hf_bytes, surface=True)
    checked = elaborate.elaborate(hf_bytes, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    ensure(not solver_ledger.ledger(checked.gallina), "examples/copy_service.hf must have zero solver axioms")

    rocq_mod = gallina_module_name(checked.module)
    exports = solver_ledger.math_exports(checked.gallina)
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("CopyService.v", checked.gallina.encode("utf-8"))],
        audit_imports=("CopyService",),
        theorem_refs=[f"{rocq_mod}.{exp}" for exp in exports],
        module_name=rocq_mod,
        audit_filename="AuditCopyService.v",
        prefix="holdfast-copy-svc-test-",
    )
    ensure(not axioms, f"rocqchk reported axioms on examples/copy_service.hf: {axioms}")

    lowered = sync_lowering.lower_module(hf_bytes, parsed, checked=checked)
    ensure(lowered.module_name == "Examples.CopyService", f"unexpected module name: {lowered.module_name}")
    ensure(lowered.receipt["schema"] == 1, f"unexpected receipt schema: {lowered.receipt['schema']!r}")
    ensure(len(lowered.source_map) > 0, "expected non-empty source_map")
    exec_sigs = cast("list[dict[str, object]]", lowered.receipt["executable_signatures"])
    names = {str(item["name"]) for item in exec_sigs}
    for required in (
        "RingOccupancy",
        "ViewValid",
        "SlotIndex",
        "PayloadLimit",
        "CanTransitionSlot",
        "InitGeneration",
        "CanSubmit",
        "Submit",
        "CanTake",
        "Take",
        "CopyStagedPrefix",
    ):
        ensure(required in names, f"missing lowered function {required}")


def _rocq_copy_service_laws_zero_axioms() -> None:
    laws_bytes = (ROOT / copy_service_trial.COPY_SERVICE_LAWS_V).read_bytes()
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("copy_service_laws.v", laws_bytes)],
        audit_imports=("copy_service_laws",),
        theorem_refs=[f"CopyServiceLaws.{name}" for name in copy_service_trial.COPY_SERVICE_THEOREMS],
        module_name="CopyServiceLaws",
        audit_filename="AuditCopyServiceLaws.v",
        prefix="holdfast-copy-laws-test-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _frozen_c_client_and_fault_controls() -> None:
    hf_bytes = (ROOT / copy_service_trial.COPY_SERVICE_EXAMPLE).read_bytes()
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, hf_bytes, surface=True)
    checked = elaborate.elaborate(hf_bytes, parsed)
    lowered = sync_lowering.lower_module(hf_bytes, parsed, checked=checked)

    c_exec = copy_service_trial.run_frozen_c_client(ROOT, lowered)
    expected_sha = sha256_bytes((ROOT / copy_service_trial.COPY_CLIENT_C).read_bytes())
    ensure(c_exec["client_c_sha256"] == expected_sha, "frozen client C digest mismatch")
    opts = cast("dict[str, dict[str, object]]", c_exec["optimizations"])
    ensure(opts["-O0"]["returncode"] == 0 and opts["-O2"]["returncode"] == 0, f"frozen C client failed: {opts}")

    for fault_name, expected_exit in copy_service_trial._EXPECTED_FAULT_EXITS.items():
        fault_run = copy_service_trial.run_frozen_c_client(ROOT, lowered, mutate_fault=fault_name)
        f_opts = cast("dict[str, dict[str, object]]", fault_run["optimizations"])
        ensure(
            f_opts["-O0"]["returncode"] == expected_exit and f_opts["-O2"]["returncode"] == expected_exit,
            f"fault {fault_name!r} expected exit {expected_exit}, got {f_opts}",
        )


def _package_evolution_and_developer_value() -> None:
    evolution = copy_service_trial.run_package_evolution_protocol(ROOT, replay_rocq=True)
    ref = cast("dict[str, object]", evolution["preserving_refactor"])
    ensure(ref["verdict"] == "compatible-source-verified", f"refactor failed: {ref}")
    ensure(ref["baseline_lock_sha256"] != ref["candidate_lock_sha256"], "expected fresh candidate lock digest")
    ensure(ref["candidate_client_replayed"] is True and ref["kernel_assumptions"] == [], f"bad replay: {ref}")
    effects = cast("dict[str, object]", evolution["release_effects"])
    ensure(effects["lock_sha256"] == ref["candidate_lock_sha256"], "effect receipt used a different lock")
    ensure(effects["rocq_replayed"] is True and effects["rocq_axioms"] == [], "effect evidence did not replay")
    correspondence = cast("dict[str, object]", effects["effect_correspondence"])
    modules = cast("dict[str, dict[str, object]]", correspondence["modules"])
    declarations = {
        decl["name"]: decl
        for module in modules.values()
        for decl in cast("list[dict[str, object]]", module["declarations"])
    }
    ensure(declarations["StageSlotWord"]["effect_mode"] == "inferred", "sibling helper did not infer effects")
    provider = declarations["StageCopyByte"]
    ensure(
        provider["effect_mode"] == "explicit" and provider["reads"] == ["src"] and provider["writes"] == ["dst"],
        f"wrong staged byte footprint: {provider}",
    )
    edges = cast("list[dict[str, object]]", correspondence["cross_module_call_targets"])
    call_edges = {(edge["caller_declaration"], edge["target_declaration"]) for edge in edges if edge["via"] == "body_call"}
    ensure(
        {("ObserveStageWord", "StagePrefixWord"), ("StagePrefixWord", "StageSlotWord")} <= call_edges,
        f"wrong cross-package staged word call path: {call_edges}",
    )

    stale = cast("dict[str, object]", evolution["stale_lock_refusal"])
    ensure(stale["verdict"] == "refused-stale-or-invalid", f"stale lock not refused: {stale}")

    weak = cast("dict[str, object]", evolution["weakened_law_refusal"])
    ensure(weak["verdict"] == "breaking-contract-change", f"weakened law not flagged: {weak}")
    ensure(weak["candidate_client_replayed"] is False, f"weakened law should fail opaque replay: {weak}")

    tight = cast("dict[str, object]", evolution["tightened_limit_exclusion"])
    ensure(tight["verdict"] == "breaking-contract-change", f"tightened limit not flagged: {tight}")
    ensure(
        tight["dropped_witnesses"] == ["query-geometry-boundary-64"],
        f"boundary witness not dropped: {tight}",
    )

    trans = cast("dict[str, object]", evolution["transitive_premise_injection"])
    ensure(trans["verdict"] == "trust-policy-violation", f"transitive premise not flagged: {trans}")
    ensure(trans["unchanged_signature_trust_expanded"] is True, f"trust expansion flag missing: {trans}")
    ensure(
        trans["dependency_path"] == ["copy-client", "copy-service", "copy-limits"],
        f"unexpected dependency path: {trans}",
    )


def _full_qualify_copy_service_report() -> None:
    report = copy_service_trial.qualify_copy_service(ROOT, replay_rocq=True)
    ensure(report["schema"] == 1 and report["item"] == "Q25bb" and report["accepted"] is True, f"bad report: {report}")
    ensure(report["rocq_laws_verified"] is True and report["rocq_laws_axioms"] == [], f"bad laws status: {report}")
    measurements = cast("dict[str, object]", report["measurements"])
    for key in (
        "source_lines",
        "annotation_count",
        "rocq_laws_theorem_count",
        "cold_replay_seconds",
        "incremental_replay_seconds",
        "lowered_c_bytes",
        "source_map_count",
    ):
        ensure(key in measurements, f"missing measurement {key}")
    ensure(cast("int", measurements["rocq_laws_theorem_count"]) >= 10, f"bad theorem count: {measurements}")


def _retained_native_caller() -> None:
    report = retained_native_caller.qualify(ROOT)
    ensure(report["endpoint"] == "host-native-development", f"incorrect endpoint: {report}")
    providers = cast("dict[str, dict[str, object]]", report["providers"])
    original, reordered = providers["original"], providers["reordered"]
    for provider in (original, reordered):
        ensure(provider["caller_object_sha256"] == report["caller_object_sha256"], "caller object changed")
        ensure(provider["exit_code"] == 0 and provider["kernel_assumptions"] == [], f"failed replay: {provider}")
    for subject in ("gallina_sha256", "provider_object_sha256", "image_sha256"):
        ensure(original[subject] != reordered[subject], f"private layout change did not affect {subject}")
    refusals = cast("dict[str, str]", report["refusals"])
    ensure(refusals.keys() == {"wrong_abi", "redirected_call", "stale_image"}, f"wrong refusals: {refusals}")


def cases() -> list[Case]:
    return [
        Case("Q25bb copy-service assets, kernel profile, and pending producers", _host_assets_and_profiles),
        Case(
            "Q25bb examples/copy_service.hf elaboration, zero-axiom rocqchk, and C11 lowering",
            _copy_service_hf_elaborate_lower_and_rocqchk,
            lane="toolchain",
        ),
        Case(
            "Q25bb CopyServiceLaws 12 Rocq 9.3.0 theorems under rocqchk",
            _rocq_copy_service_laws_zero_axioms,
            lane="toolchain",
        ),
        Case(
            "Q25bb frozen q25bb-copy-client.c -O0/-O2 pass and 4 caught fault controls",
            _frozen_c_client_and_fault_controls,
            lane="toolchain",
        ),
        Case(
            "Q25eg frozen native caller object links and runs with two layouts and refuses wrong bindings",
            _retained_native_caller,
            lane="toolchain",
        ),
        Case(
            "Q25bb locked package evolution, opaque replay, boundary, and transitive trust path",
            _package_evolution_and_developer_value,
            lane="toolchain",
        ),
        Case(
            "Q25bb full qualify_copy_service schema-1 report and measurements",
            _full_qualify_copy_service_report,
            lane="toolchain",
        ),
    ]
