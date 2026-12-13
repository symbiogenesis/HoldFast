# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25bb copy-service HoldFast core, Rocq laws, C11 ABI, faults, and contract evolution."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import (
    copy_service_trial,
    elaborate,
    first_slice,
    gallina_module_name,
    parser,
    retained_native_caller,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.cli import holdfast_copy_trial
from toolchain.commands import BY_NAME
from toolchain.hashing import file_sha256, sha256_bytes

INDEPENDENT_CASES = True
ROOT = TOOLS.parent
FREEHOLD_CCOMP = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP
_ADAPTER_FOOTPRINT = """\
#include <assert.h>
#include <string.h>
#include "vos_copy_service.h"

static vos_copy_ring ring;
static uint8_t *const scratch = ring.backing + VOS_COPY_IO_BASE;
static const uint8_t sentinel = 0xCCu;

static void check_scratch_suffix(size_t start)
{
    for (size_t i = start; i < VOS_COPY_IO_BYTES; ++i) {
        assert(scratch[i] == sentinel);
    }
}

int main(void)
{
    const uint8_t source[] = {1, 2, 3, 4};
    const uint8_t untouched[] = {5, 6, 7, 8};
    uint8_t destination[] = {5, 6, 7, 8};
    uint32_t signal = 17u, request = 19u;
    size_t length = 23u;
    assert(vos_copy_init_generation(&ring, 1u) == 1);
    memset(scratch, sentinel, VOS_COPY_IO_BYTES);

    assert(vos_copy_take(&ring, destination, sizeof(destination), &length, &request) == 0);
    assert(vos_copy_submit(&ring, 2u, 7u, 0u, source, sizeof(source), 3u, &signal) == 0);
    assert(vos_copy_submit(&ring, 1u, 7u, 0u, source, 2u, 3u, &signal) == 0);
    assert(vos_copy_submit(&ring, 1u, 7u, 2u, source, sizeof(source), 3u, &signal) == 0);
    check_scratch_suffix(0);

    assert(vos_copy_submit(&ring, 1u, 7u, 0u, source, sizeof(source), 3u, &signal) == 1);
    assert(memcmp(scratch, source, 3u) == 0);
    check_scratch_suffix(3u);
    memset(scratch, sentinel, VOS_COPY_IO_BYTES);

    assert(vos_copy_submit(&ring, 1u, 7u, 0u, source, sizeof(source), 3u, &signal) == 0);
    assert(vos_copy_take(&ring, destination, 2u, &length, &request) == 0);
    assert(length == 23u && request == 19u);
    assert(memcmp(destination, untouched, sizeof(destination)) == 0);
    check_scratch_suffix(0);

    assert(vos_copy_take(&ring, destination, sizeof(destination), &length, &request) == 1);
    assert(length == 3u && request == 7u);
    assert(memcmp(destination, source, length) == 0 && destination[length] == untouched[length]);
    check_scratch_suffix(length);
    return 0;
}
"""


def _host_assets_and_profiles() -> None:
    ensure(BY_NAME["holdfast-copy-trial"].guest_only([]), "the native baseline must run in WSL on Windows")
    for option in ("--freehold-git-dir", "--verifiedos-git-dir"):
        with patch.object(holdfast_copy_trial, "_replay", return_value={}) as replay, redirect_stdout(StringIO()):
            status = holdfast_copy_trial.main([option, "repo.git", "--prepared-header", "config.h", "--cc", sys.executable])
            ensure(status == 0, f"copy-service replay failed with {option}")
            replay.assert_called_once_with(Path("repo.git").resolve(), Path("config.h").resolve(), Path(sys.executable).resolve())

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
    pending = copy_service_trial.PENDING_EXTERNAL_PRODUCERS
    for key in ("Q35*", "Q39", "Q43", "M7.1", "Q25am", "Q25an", "Q25ao", "Q25ap", "Q25aq"):
        ensure(key in pending, f"missing pending producer {key}")
    ensure(
        "Q39-i qualified the locked purecap compiler" in pending["Q39"]
        and "Q39-ii still requires passing Host CI and cold Guest CI" in pending["Q39"],
        "copy-service trial omitted the qualified compiler or its remaining hosted verdict",
    )
    ensure(
        "Q43-i qualified unchanged complete-tier compiler reuse locally" in pending["Q43"]
        and "Q43-ii still requires passing Host CI and cold Guest CI" in pending["Q43"],
        "copy-service trial omitted the remaining hosted compiler reuse verdict",
    )
    ensure(
        "M7.1d-i qualified the standalone copy-service product" in pending["M7.1"]
        and "authenticated installed image and capability wiring" in pending["M7.1"]
        and "qualified per-case cycles" in pending["M7.1"]
        and "installed per-class storage peaks" in pending["M7.1"]
        and "independent exact-image admission (M7.1c and Q2c)" in pending["M7.1"],
        "copy-service trial omitted the standalone product or its remaining installed evidence",
    )


def _compiler_identity_stability() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-copy-compiler-identity-") as tmp:
        path = Path(tmp)
        compiler = path / "ccomp"
        compiler.write_bytes(b"first compiler revision")
        digest = file_sha256(compiler)
        source = path / "client.c"
        fresh = path / "out"
        with patch("toolchain.compiler_diff.compile_c") as compile_c:
            result = copy_service_trial._compile_bound_ccomp(compiler, digest, source, fresh)
            ensure(result is compile_c.return_value, "unchanged compiler result must be preserved")
            compiler.write_bytes(b"second compiler revision")
            try:
                copy_service_trial._compile_bound_ccomp(compiler, digest, source, fresh)
            except ValueError as error:
                ensure("before compilation" in str(error), str(error))
            else:
                raise AssertionError("changed compiler accepted before compilation")
            ensure(compile_c.call_count == 1, "stale compiler was invoked")

            def change_revision(*_args: object) -> object:
                compiler.write_bytes(b"third compiler revision")
                return compile_c.return_value

            compile_c.side_effect = change_revision
            try:
                copy_service_trial._compile_bound_ccomp(compiler, file_sha256(compiler), source, fresh)
            except ValueError as error:
                ensure("during compilation" in str(error), str(error))
            else:
                raise AssertionError("compiler change during compilation accepted")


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

    with tempfile.TemporaryDirectory(prefix="holdfast-copy-footprint-") as temporary:
        directory = Path(temporary)
        adapter = copy_service_trial._render_vos_copy_service_header(lowered.c_source)
        (directory / "vos_copy_service.h").write_text(adapter, encoding="utf-8")
        (directory / "footprint.c").write_text(_ADAPTER_FOOTPRINT, encoding="utf-8")
        for opt in ("-O0", "-O2"):
            subprocess.run(
                ["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror", "footprint.c", "-o", "footprint"],
                cwd=directory, capture_output=True, text=True, check=True, timeout=60,
            )
            result = subprocess.run(
                [str(directory / "footprint")],
                cwd=directory, capture_output=True, text=True, check=False, timeout=60,
            )
            ensure(result.returncode == 0, f"adapter footprint failed at {opt}: {result.stderr}")


def _adapter_footprint_control_and_mutations() -> None:
    hf_bytes = (ROOT / copy_service_trial.COPY_SERVICE_EXAMPLE).read_bytes()
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, hf_bytes, surface=True)
    checked = elaborate.elaborate(hf_bytes, parsed)
    lowered = sync_lowering.lower_module(hf_bytes, parsed, checked=checked)

    fp_exec = copy_service_trial.run_adapter_footprint_control(lowered)
    opts = cast("dict[str, dict[str, object]]", fp_exec["optimizations"])
    ensure(opts["-O0"]["returncode"] == 0 and opts["-O2"]["returncode"] == 0, f"footprint control failed: {opts}")
    ensure(
        fp_exec["checks"] == list(copy_service_trial._FOOTPRINT_OBSERVATION_CHECKS),
        f"unexpected footprint checks: {fp_exec['checks']}",
    )

    for fault_name, expected_exit in copy_service_trial._EXPECTED_FOOTPRINT_FAULT_EXITS.items():
        fault_run = copy_service_trial.run_adapter_footprint_control(lowered, mutate_fault=fault_name)
        f_opts = cast("dict[str, dict[str, object]]", fault_run["optimizations"])
        ensure(
            f_opts["-O0"]["returncode"] == expected_exit and f_opts["-O2"]["returncode"] == expected_exit,
            f"footprint fault {fault_name!r} expected exit {expected_exit}, got {f_opts}",
        )


def _is_sha256_hex(value: object) -> bool:
    return isinstance(value, str) and len(value) == 64 and all(ch in "0123456789abcdef" for ch in value)


def _compcert_target_replay_binding() -> None:
    if not FREEHOLD_CCOMP.is_file():
        return
    expected_ccomp_sha = file_sha256(FREEHOLD_CCOMP)
    report = copy_service_trial.qualify_copy_service(ROOT, ccomp_path=FREEHOLD_CCOMP, replay_rocq=False)
    ensure(
        report["pending_external_producers"] == dict(copy_service_trial.PENDING_EXTERNAL_PRODUCERS),
        "pending_external_producers must stay intact",
    )
    c_exec = cast("dict[str, object]", report["frozen_c_client"])
    compcert = cast("dict[str, object]", c_exec["compcert"])
    ensure(compcert["available"] is True, f"expected CompCert available: {compcert}")
    ensure(compcert["ccomp_sha256"] == expected_ccomp_sha, f"ccomp_sha256 mismatch: {compcert}")
    ensure(_is_sha256_hex(c_exec["adapter_sha256"]), f"invalid adapter_sha256: {c_exec}")
    ensure(_is_sha256_hex(compcert["assembly_sha256"]), f"invalid assembly_sha256: {compcert}")
    ensure(_is_sha256_hex(compcert["footprint_assembly_sha256"]), f"invalid footprint_assembly_sha256: {compcert}")
    ensure(cast("int", compcert["assembly_line_count"]) > 100, f"unexpected assembly line count: {compcert}")
    ensure(
        cast("int", compcert["footprint_assembly_line_count"]) > 100,
        f"unexpected footprint assembly line count: {compcert}",
    )

    replay = cast("dict[str, object]", report["revised_adapter_target_replay"])
    ensure(replay["replay_mode"] == "compcert-3.17-replayed", f"unexpected replay mode: {replay}")
    ensure(replay["compcert_replayed"] is True and replay["host_only"] is False, f"unexpected replay flags: {replay}")
    ensure(replay["installed_admission_claimed"] is False, f"unexpected admission claim: {replay}")
    ensure(replay["ccomp_sha256"] == expected_ccomp_sha, f"replay ccomp_sha256 mismatch: {replay}")
    ensure(replay["adapter_sha256"] == c_exec["adapter_sha256"], f"replay adapter_sha256 mismatch: {replay}")
    ensure(replay["assembly_sha256"] == compcert["assembly_sha256"], f"replay assembly_sha256 mismatch: {replay}")
    ensure(
        replay["footprint_assembly_sha256"] == compcert["footprint_assembly_sha256"],
        f"replay footprint_assembly_sha256 mismatch: {replay}",
    )
    fp_controls = cast("dict[str, object]", replay["footprint_controls"])
    positive = cast("dict[str, object]", fp_controls["positive"])
    ensure(positive["passed"] is True, f"positive footprint control failed: {positive}")
    negatives = cast("dict[str, dict[str, object]]", fp_controls["negative_controls"])
    ensure(
        set(negatives) == set(copy_service_trial._EXPECTED_FOOTPRINT_FAULT_EXITS)
        and all(entry["caught"] is True for entry in negatives.values()),
        f"uncaught negative footprint controls: {negatives}",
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
    source = cast("dict[str, object]", report["source_example"])
    binding = cast("dict[str, object]", source["live_id_binding"])
    ensure(binding["rocq_replayed"] is True and source["rocq_axioms"] == [], "live ID binding did not replay")
    ensure(binding["laws_sha256"] == file_sha256(ROOT / copy_service_trial.COPY_SERVICE_LAWS_V),
           "live ID binding names different ring laws")
    ensure(binding["theorems"] == [
        "CopyLiveIdBinding.authored_live_id_scan_exact",
        "CopyLiveIdBinding.authored_live_id_scan_membership",
    ], "missing source-to-queue membership evidence")
    ensure(
        report["pending_external_producers"] == dict(copy_service_trial.PENDING_EXTERNAL_PRODUCERS),
        "pending_external_producers must stay intact",
    )
    replay = cast("dict[str, object]", report["revised_adapter_target_replay"])
    ensure(replay["installed_admission_claimed"] is False, f"unexpected admission claim: {replay}")
    ensure(replay["replay_mode"] in ("host-only", "compcert-3.17-replayed"), f"bad replay mode: {replay}")
    if replay["compcert_replayed"] is False:
        ensure(replay["host_only"] is True and replay["replay_mode"] == "host-only", f"bad host-only mode: {replay}")
        ensure(replay["ccomp_sha256"] is None and replay["assembly_sha256"] is None, f"unexpected digests: {replay}")
        ensure(replay["footprint_assembly_sha256"] is None, f"unexpected footprint digest: {replay}")
    fp_controls = cast("dict[str, object]", replay["footprint_controls"])
    ensure(cast("dict[str, object]", fp_controls["positive"])["passed"] is True, f"bad footprint positive: {fp_controls}")
    negatives = cast("dict[str, dict[str, object]]", fp_controls["negative_controls"])
    ensure(
        set(negatives) == set(copy_service_trial._EXPECTED_FOOTPRINT_FAULT_EXITS)
        and all(entry["caught"] is True for entry in negatives.values()),
        f"bad footprint negatives: {negatives}",
    )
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
    inputs = cast("dict[str, str]", report["caller_input_sha256"])
    ensure(inputs.keys() == {"caller.c", "q25bb-copy-client.c", "q25bb-copy-client.h", "vos_copy_service.h"},
           f"missing frozen caller input: {inputs}")
    for fixture in (copy_service_trial.COPY_CLIENT_C, copy_service_trial.COPY_CLIENT_H):
        ensure(inputs[fixture.name] == sha256_bytes((ROOT / fixture).read_bytes()), f"wrong frozen pin for {fixture}")
    ensure(inputs["vos_copy_service.h"] == report["abi_sha256"], "caller ABI pin differs from the compiled header")
    providers = cast("dict[str, dict[str, object]]", report["providers"])
    original, reordered = providers["original"], providers["reordered"]
    frozen_provider = (ROOT / copy_service_trial.COPY_SERVICE_EXAMPLE).read_bytes()
    ensure(original["source_sha256"] == sha256_bytes(frozen_provider), "wrong pin for the authored provider")
    for provider in (original, reordered):
        ensure(provider["caller_object_sha256"] == report["caller_object_sha256"], "caller object changed")
        ensure(provider["exit_code"] == 0 and provider["kernel_assumptions"] == [], f"failed replay: {provider}")
    for subject in ("lock_sha256", "source_sha256", "gallina_sha256", "lowered_c_sha256", "provider_c_sha256",
                    "provider_object_sha256", "image_sha256"):
        ensure(original[subject] != reordered[subject], f"private layout change did not affect {subject}")
    refusals = cast("dict[str, str]", report["refusals"])
    ensure(refusals.keys() == {"wrong_abi", "redirected_call", "stale_image", "stale_lock"}, f"wrong refusals: {refusals}")
    ensure(refusals["stale_lock"] == "stale package lock: inputs for copy-service@original changed",
           f"wrong stale provider refusal: {refusals['stale_lock']}")


def cases() -> list[Case]:
    return [
        Case("Q25bb copy-service assets, kernel profile, and pending producers", _host_assets_and_profiles),
        Case("Q25bb copy-service compiler identity remains stable across compilations", _compiler_identity_stability),
        Case(
            "Q25bb examples/copy_service.hf elaboration, zero-axiom rocqchk, and C11 lowering",
            _copy_service_hf_elaborate_lower_and_rocqchk,
            lane="toolchain",
        ),
        Case(
            "Q25bb CopyServiceLaws including represented live ID membership under rocqchk",
            _rocq_copy_service_laws_zero_axioms,
            lane="toolchain",
        ),
        Case(
            "Q25bb frozen q25bb-copy-client.c -O0/-O2 pass, 4 fault controls, and bounded adapter footprint",
            _frozen_c_client_and_fault_controls,
            lane="toolchain",
        ),
        Case(
            "Q25bb revised adapter footprint observation positive and negative mutation detection",
            _adapter_footprint_control_and_mutations,
            lane="toolchain",
        ),
        Case(
            "Q25bb revised adapter CompCert 3.17 target replay and digest binding",
            _compcert_target_replay_binding,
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
