# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25bs fixed-capacity aligned bump arena and async device trial."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import arena_systems_trial, model_check, parser, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _static_rocq_profile_and_theorem_list_case() -> None:
    rocq_source = arena_systems_trial.ARENA_SYSTEMS_TRIAL_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "arena_systems_trial.v must declare zero axioms")
    ensure("Admitted" not in rocq_source, "Admitted forbidden in arena_systems_trial.v")
    expected_theorems = (
        "alloc_aligned_disjoint_and_bounded",
        "exhaustion_preserves_state",
        "end_alloc_retains_backing",
        "unavailable_device_refuses_submission",
        "refused_submission_preserves_state",
        "overlapping_device_submission_preserves_state",
        "successful_device_submission_records_disjoint_extent",
        "u32_device_submission_generation_increases_without_wrap",
        "u32_device_submission_exhaustion_preserves_state",
        "device_grant_lifetime_is_generation_scoped",
        "reset_refused_while_grant_live",
        "reset_requires_quiescence_and_release_gate",
        "u32_device_generation_stays_exhausted_after_reset",
        "late_completion_preserves_reissued_grant",
        "canonical_16byte_workload_peaks",
        "premature_reset_violates_disjoint_grant",
        "alloc_refused_while_grant_live",
        "release_gate_refused_unless_quiescent",
        "reset_enables_disjoint_backing_reuse_and_preserves_peaks",
    )
    ensure(
        expected_theorems == arena_systems_trial.ARENA_SYSTEMS_THEOREMS,
        f"unexpected ARENA_SYSTEMS_THEOREMS: {arena_systems_trial.ARENA_SYSTEMS_THEOREMS!r}",
    )


def _rocq_arena_proofs_case() -> None:
    rocq_source = arena_systems_trial.ARENA_SYSTEMS_TRIAL_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "arena_systems_trial.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("arena_systems_trial.v", rocq_source.encode("utf-8"))],
        audit_imports=("arena_systems_trial",),
        theorem_refs=[
            f"ArenaSystemsTrial.{name}" for name in arena_systems_trial.ARENA_SYSTEMS_THEOREMS
        ],
        module_name="ArenaSystemsTrial",
        audit_filename="AuditArenaSystemsTrialTest.v",
        prefix="holdfast-arena-proofs-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms!r}")


def _arena_lifecycle_model_check_case() -> None:
    report = arena_systems_trial._run_model_check(ROOT)
    source = (ROOT / "examples" / "arena_lifecycle.hf").read_bytes()
    expected_sha = sha256_bytes(source)
    ensure(report["machine"] == "ArenaLifecycle", f"unexpected machine: {report!r}")
    ensure(report["verdict"] == "safe", f"ArenaLifecycle model check failed: {report!r}")
    ensure(report["states_explored"] == 15, f"unexpected state count: {report!r}")
    ensure(report["transitions_evaluated"] == 14, f"unexpected transition count: {report!r}")
    ensure(report["source_sha256"] == expected_sha, f"source_sha256 mismatch: {report!r}")
    reach = cast("dict[str, object]", report["reach"])
    ensure(reach["condition"] == ["resetRefused=true", "staleCompletion=true"]
           and reach["status"] == "reachable" and reach["matching_states"] == 1,
           f"missing combined reset and completion scenario: {reach!r}")
    ensure(report["deadlock_free"] == {
        "condition": ["staleCompletion=false"], "matching_states": 12, "status": "deadlock-free",
    }, f"unexpected pre-completion deadlock check: {report!r}")
    with parser.cached_build(ROOT) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)
    replay = model_check.replay(source, tree, "ArenaLifecycle", canonical_bytes(reach["recording"]))
    ensure(replay["status"] == "prefix-checked" and replay["events"] == 6, f"bad arena witness: {replay!r}")


def _arena_lifecycle_query_refusals() -> None:
    source = (ROOT / "examples" / "arena_lifecycle.hf").read_bytes()
    with tempfile.TemporaryDirectory() as tmp, parser.cached_build(ROOT) as compiled:
        path = Path(tmp) / "examples" / "arena_lifecycle.hf"
        path.parent.mkdir()
        for status, change in (
            ("unreachable-state", source.replace(b"next deviceGrant = false;",
                                                b"next deviceGrant = false; next resetRefused = false;")),
            ("deadlock", source.replace(b"&& !staleCompletion)", b"&& !staleCompletion && cancelled)")),
        ):
            path.write_bytes(change)
            tree = parser.parse_source(compiled, change, surface=True)
            safety = model_check.check(change, tree, "ArenaLifecycle")
            ensure(safety["status"] == "safe", f"{status} control lost ordinary safety: {safety!r}")
            with (
                patch.object(parser, "cached_build", return_value=contextlib.nullcontext(compiled)),
                raises(ValueError) as failure,
            ):
                arena_systems_trial.qualify_arena_trial(Path(tmp), replay_rocq=False)
            ensure(f"model check failed ({status})" in str(failure.exception), str(failure.exception))


def _device_usage_byte_union_case() -> None:
    capacity = 16
    for cursor in range(capacity + 1):
        live_bytes = cursor // 2
        for start in range(capacity + 1):
            for end in range(start, capacity + 1):
                observation = f"{cursor}:{live_bytes}:{start}:{end - start}"
                expected = {
                    "live_payload_bytes": live_bytes + end - start,
                    "backing_consumed_bytes": sum(i < cursor or start <= i < end for i in range(capacity)),
                }
                actual = arena_systems_trial._device_usage(observation)
                ensure(actual == expected, f"incorrect arena footprint for {observation}: {actual!r}")


def _c11_oracle_and_fault_controls_case() -> None:
    ccomp = (
        arena_systems_trial.FREEHOLD_CCOMP_PATH
        if arena_systems_trial.FREEHOLD_CCOMP_PATH.is_file()
        else None
    )
    report = arena_systems_trial.qualify_arena_trial(ROOT, ccomp_path=ccomp, replay_rocq=True)
    ensure(report.get("accepted") is True, f"qualify_arena_trial failed: {report!r}")
    ensure(report.get("production_admission") is False, "production_admission must stay False")

    blockers = cast("dict[str, str]", report["open_admission_blockers"])
    ensure(
        "Q25ej" in blockers and "Q25am-Q25aq" in blockers,
        f"open_admission_blockers must note Q25ej and Q25am-Q25aq: {blockers!r}",
    )

    mc = cast("dict[str, object]", report["model_check"])
    ensure(mc["verdict"] == "safe", f"unexpected model_check verdict: {mc!r}")
    ensure(mc["states_explored"] == 15 and mc["transitions_evaluated"] == 14, f"unexpected counts: {mc!r}")

    rocq = cast("dict[str, object]", report["rocq"])
    ensure(rocq["verified"] is True and rocq["axioms"] == [], f"unexpected Rocq report: {rocq!r}")
    ensure(rocq["publication_theorems"] == [
        "issued", "completion_exact", "confirmed_retirement", "stable_until_completion", "blocked",
        "reissue", "staged_bytes", "joint_reuse", "cancelled_transfer",
    ], "incomplete publication proof audit")
    ensure(rocq["inputs_sha256"] == {
        name: sha256_bytes((TOOLS / "rocq" / name).read_bytes())
        for name in ("arena_systems_trial.v", "mutation_cell_laws.v", "publication_dma.v")
    }, "inconsistent arena, publication or device proof source")
    dma = cast("dict[str, object]", report["publication_dma"])
    controls = cast("list[dict[str, object]]", dma["fault_controls"])
    ensure([(c["name"], c["exit_code"]) for c in controls] == [
        ("ignore_generation", 41), ("ignore_event", 42), ("ignore_view", 43),
        ("skip_confirmation", 44), ("copy_tail", 45),
    ], f"wrong device control: {controls!r}")
    ensure(set(cast("dict[str, object]", dma["optimizations"])) == {"-O0", "-O2"} and
           dma["freestanding_c11_checked"] is True, "missing device replay")
    if ccomp is not None:
        ensure(cast("dict[str, object]", dma["compcert_sail"])["exit_code"] == 0, "device compilation failed")

    workload = cast("dict[str, object]", report["workload"])
    ensure(workload["first_alloc_offset"] == 0, f"unexpected first_alloc_offset: {workload!r}")
    ensure(workload["second_alloc_offset"] == 8, f"unexpected second_alloc_offset: {workload!r}")
    ensure(workload["padding_bytes"] == 5, f"unexpected padding_bytes: {workload!r}")
    ensure(workload["exhausted_attempted_end"] == 17, f"unexpected exhausted_attempted_end: {workload!r}")
    ensure(workload["cursor_after_workload"] == 9, f"unexpected cursor_after_workload: {workload!r}")
    ensure(workload["live_bytes_after_end_first"] == 1, f"unexpected live_bytes_after_end_first: {workload!r}")
    ensure(workload["peak_live_payload_bytes"] == 4, f"unexpected peak_live_payload_bytes: {workload!r}")
    ensure(workload["peak_backing_consumed_bytes"] == 9, f"unexpected peak_backing_consumed_bytes: {workload!r}")
    ensure(workload["admitted_memory_budget_bytes"] == 16, f"unexpected admitted_memory_budget_bytes: {workload!r}")
    ensure(workload["reissued_generation"] == 2, f"unexpected reissued_generation: {workload!r}")
    ensure(workload["reissued_grant_live_after_late_completion"] is True, f"unexpected grant state: {workload!r}")
    ensure(workload["alloc_while_grant_live_rc"] == 3, f"unexpected alloc_while_grant_live_rc: {workload!r}")
    ensure(workload["release_gate_while_grant_live_rc"] == 3, f"unexpected release_gate_while_grant_live_rc: {workload!r}")
    ensure(workload["release_gate_while_unquiesced_rc"] == 4, f"unexpected release_gate_while_unquiesced_rc: {workload!r}")
    ensure(workload["double_end_alloc_rc"] == 2, f"unexpected double_end_alloc_rc: {workload!r}")
    ensure(workload["post_reset_first_offset"] == 0, f"unexpected post_reset_first_offset: {workload!r}")
    ensure(workload["post_reset_slots_filled"] == 4, f"unexpected post_reset_slots_filled: {workload!r}")
    ensure(workload["post_reset_cursor"] == 12, f"unexpected post_reset_cursor: {workload!r}")
    ensure(workload["post_reset_peak_live_bytes"] == 12, f"unexpected post_reset_peak_live_bytes: {workload!r}")
    ensure(workload["post_reset_peak_backing_bytes"] == 12, f"unexpected post_reset_peak_backing_bytes: {workload!r}")
    ensure(workload["slot_table_exhausted_rc"] == 1, f"unexpected slot_table_exhausted_rc: {workload!r}")
    ensure(workload["invalid_align_zero_rc"] == 2, f"unexpected invalid_align_zero_rc: {workload!r}")
    ensure(workload["invalid_align_three_rc"] == 2, f"unexpected invalid_align_three_rc: {workload!r}")

    def usage(live: int, backing: int) -> dict[str, int]:
        return {"live_payload_bytes": live, "backing_consumed_bytes": backing}

    device = report["device_workload"]
    ensure(device == {
        "peak_live_payload_bytes": 9,
        "peak_backing_consumed_bytes": 9,
        "state_usage": {
            "before_submission": usage(1, 9),
            "overlap_refused": usage(1, 9),
            "cancelled": usage(9, 9),
            "completed": usage(1, 9),
            "reissued": usage(8, 8),
            "stale_completion": usage(8, 8),
        },
        "right_boundary_usage": usage(8, 16),
    }, f"unexpected device footprint: {device!r}")

    c11 = cast("dict[str, object]", report["c11_oracle"])
    ensure(c11["freestanding_c11_checked"] is True, "expected freestanding C11 check")
    opts = cast("dict[str, dict[str, object]]", c11["optimizations"])
    ensure("-O0" in opts and "-O2" in opts, f"expected -O0 and -O2 results: {opts!r}")
    ensure(opts["-O0"]["returncode"] == 0 and opts["-O2"]["returncode"] == 0, f"nonzero C11 exit: {opts!r}")
    ensure(
        opts["-O0"]["stdout_sha256"] == opts["-O2"]["stdout_sha256"],
        "Q25bs C11 oracle output differed between -O0 and -O2",
    )
    ensure(
        "peak_live=4 peak_back=9 budget=16" in str(c11["stdout"]),
        f"missing canonical peaks in C11 stdout: {c11['stdout']!r}",
    )
    ensure(
        "sub_fail=6 sub_misaligned=2 sub_out_of_bounds=2 gen1=1 cancel=1 sub_busy=3 "
        "reset_ref=3 comp1=0 reset_unquiesced=4" in str(c11["stdout"]),
        f"missing submission and quiescence refusals in C11 stdout: {c11['stdout']!r}",
    )
    ensure(
        "sub_overlap=8 left_grant=0:8:8 right_grant=9:7:1" in str(c11["stdout"]),
        f"missing overlap refusal and boundary grants in C11 stdout: {c11['stdout']!r}",
    )
    ensure(
        "max_gen=4294967295 sub_generation_exhausted=9" in str(c11["stdout"]),
        f"missing generation-boundary observations in C11 stdout: {c11['stdout']!r}",
    )
    ensure(
        "alloc_grant_live=3 gate_grant_live=3 gate_unquiesced=4 double_end=2 "
        "reuse_off0=0 reuse_slots=4 reuse_cur=12 reuse_peak_live=12 reuse_peak_back=12 "
        "slot_exh=1 align0=2 align3=2" in str(c11["stdout"]),
        f"missing reuse and live-grant guard observations in C11 stdout: {c11['stdout']!r}",
    )

    faults = cast("list[dict[str, object]]", c11["fault_controls"])
    expected_faults = [
        "exhaustion_mutates_cursor",
        "reset_with_live_grant",
        "late_completion_releases_new_grant",
        "ended_alloc_shrinks_backing",
        "refused_submission_mutates_backing",
        "accepts_overlapping_submission",
        "wraps_device_generation",
        "omits_cancelled_grant",
        "alloc_while_grant_live",
        "release_gate_while_active",
    ]
    ensure([str(f["name"]) for f in faults] == expected_faults, f"unexpected fault list: {faults!r}")
    ensure(all(f.get("caught") is True for f in faults), f"uncaught fault control: {faults!r}")
    exit_codes = [int(cast("int", f["exit_code"])) for f in faults]
    ensure(
        exit_codes == [11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
        f"fault controls must reach their specific nonzero exits: {faults!r}",
    )

    compcert = cast("dict[str, object]", c11["compcert_sail"])
    if ccomp is not None:
        ensure(compcert.get("available") is True, f"expected CompCert available: {compcert!r}")
        ensure(compcert.get("exit_code") == 0, f"CompCert compilation failed: {compcert!r}")
    else:
        ensure(isinstance(compcert.get("available"), bool), f"invalid compcert report: {compcert!r}")

    with raises(ValueError, msg="missing explicit ccomp_path must be refused"):
        arena_systems_trial.qualify_arena_trial(
            ROOT,
            ccomp_path=ROOT / "nonexistent-ccomp-binary",
            replay_rocq=False,
        )


def _cli_main_case() -> None:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = arena_systems_trial.main(["--root", str(ROOT), "--no-rocq"])
    ensure(rc == 0, f"arena_systems_trial.main returned {rc}")
    payload = json.loads(buf.getvalue())
    ensure(payload["item"] == "Q25bs" and payload["accepted"] is True, f"unexpected CLI payload: {payload!r}")
    ensure(payload["production_admission"] is False, "CLI payload must preserve production_admission=False")
    model = payload["model_check"]
    ensure(model["reach"]["recording"]["source_sha256"] == model["source_sha256"]
           and model["deadlock_free"]["status"] == "deadlock-free", "CLI lost the lifecycle query evidence")


def cases() -> list[Case]:
    return [
        Case(
            "Q25bs Rocq minimal CIC profile and theorem inventory",
            _static_rocq_profile_and_theorem_list_case,
            lane="any",
        ),
        Case(
            "Q25bs Rocq ArenaSystemsTrial 19 zero-axiom proofs and rocqchk",
            _rocq_arena_proofs_case,
            lane="toolchain",
        ),
        Case(
            "Q25bs ArenaLifecycle safety, combined scenario and deadlock check",
            _arena_lifecycle_model_check_case,
            lane="toolchain",
        ),
        Case(
            "Q25bs rejects missing lifecycle scenarios and premature deadlocks independently",
            _arena_lifecycle_query_refusals,
            lane="toolchain",
        ),
        Case(
            "Q25bs charged backing agrees with a byte-by-byte union",
            _device_usage_byte_union_case,
        ),
        Case(
            "Q25bs freestanding C11 -O0/-O2, CompCert 3.17, and 10 fault controls",
            _c11_oracle_and_fault_controls_case,
            lane="toolchain",
        ),
        Case(
            "Q25bs CLI main JSON report execution",
            _cli_main_case,
            lane="toolchain",
        ),
    ]
