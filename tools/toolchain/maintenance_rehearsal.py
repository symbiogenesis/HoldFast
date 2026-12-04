# SPDX-License-Identifier: Apache-2.0
"""Rehearse one HoldFast supported-release maintenance cycle (Q25bd).

Contract owners:
- [Public API evolution](../../docs/language/first-release.md#public-api-evolution)
- [Reviewing a public contract change](../../docs/assurance/workflow-contract.md#reviewing-a-public-contract-change)
- [Pricing and entry conditions](../../docs/assurance/compiler-route-contract.md#pricing-and-entry-conditions)
- [Q25bd](../../PLAN.md#q25bd)
"""

from __future__ import annotations

import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Final, cast

from toolchain import (
    mathematical_authoring,
    package_evidence,
    packages,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes

type JsonObject = dict[str, object]

_TRIVIAL_VO_MAGIC: Final = b"HOLDFAST-SIM-VO-1\n"


@dataclass(frozen=True, slots=True)
class AdvisoryTriageCase:
    """One structured upstream prover advisory evaluated against HoldFast's CIC profile."""

    advisory_id: str
    summary: str
    affected_surface: str
    probe_gallina: str
    simulated_lock_rocq_version: str
    expected_applicability: str
    expected_blocks_upgrade: bool


_UPSTREAM_ADVISORY_CASES: Final[tuple[AdvisoryTriageCase, ...]] = (
    AdvisoryTriageCase(
        advisory_id="rocq-rehearsal-sprop-vm-cast",
        summary="Upstream SProp / vm_cast_no_check bytecode conversion advisory",
        affected_surface="SProp / vm_cast_no_check / bytecode compiler",
        probe_gallina=(
            "Definition holdfast_probe_s : SProp := True.\n"
            "Lemma holdfast_probe_vm : 1 = 1. Proof. vm_cast_no_check (@eq_refl nat 1). Qed.\n"
        ),
        simulated_lock_rocq_version=proofenv.ROCQ_VERSION,
        expected_applicability="not-applicable",
        expected_blocks_upgrade=False,
    ),
    AdvisoryTriageCase(
        advisory_id="rocq-rehearsal-cic-guard-9.2.0",
        summary="Core CIC Fixpoint guard-checker soundness advisory on unpatched Rocq 9.2.0",
        affected_surface="Fixpoint guard checker (minimal CIC active subset)",
        probe_gallina="Definition holdfast_probe_nat : nat := 0.\n",
        simulated_lock_rocq_version="9.2.0",
        expected_applicability="applicable-blocking",
        expected_blocks_upgrade=True,
    ),
)


def _as_object(value: object, what: str) -> JsonObject:
    if not isinstance(value, dict):
        raise TypeError(f"expected dict for {what}")
    return cast("JsonObject", value)


def _as_list(value: object, what: str) -> list[object]:
    if not isinstance(value, list):
        raise TypeError(f"expected list for {what}")
    return cast("list[object]", value)


def _triage_prover_advisories(root: Path) -> JsonObject:
    lock_text = (root / "tools/opam/rocq.lock").read_text(encoding="utf-8")
    tcb = solver_ledger.locked_runtime_tcb(lock_text)
    baseline_findings = solver_ledger.verify_critical_bug_register(lock_text)
    if baseline_findings:
        raise ValueError("pinned rocq.lock failed baseline critical-bug register: " + "; ".join(baseline_findings))

    triage_results: list[JsonObject] = []
    for case in _UPSTREAM_ADVISORY_CASES:
        profile_rejected = False
        profile_diagnostic: str | None = None
        try:
            solver_ledger.check_kernel_profile(case.probe_gallina)
        except ValueError as err:
            profile_rejected = True
            profile_diagnostic = str(err)

        candidate_lock = lock_text.replace(
            f'"rocq-core.{proofenv.ROCQ_VERSION}"',
            f'"rocq-core.{case.simulated_lock_rocq_version}"',
        )
        gate_findings = solver_ledger.verify_critical_bug_register(candidate_lock)

        if profile_rejected and not gate_findings:
            applicability = "not-applicable"
            blocks_upgrade = False
        elif gate_findings:
            applicability = "applicable-blocking"
            blocks_upgrade = True
        else:
            raise ValueError(f"advisory triage {case.advisory_id!r} produced unexpected outcome")

        if applicability != case.expected_applicability or blocks_upgrade != case.expected_blocks_upgrade:
            raise ValueError(
                f"advisory {case.advisory_id!r}: expected ({case.expected_applicability}, "
                f"{case.expected_blocks_upgrade}), got ({applicability}, {blocks_upgrade})"
            )

        triage_results.append({
            "advisory_id": case.advisory_id,
            "summary": case.summary,
            "affected_surface": case.affected_surface,
            "simulated_lock_rocq_version": case.simulated_lock_rocq_version,
            "excluded_by_minimal_cic_profile": profile_rejected,
            "profile_diagnostic": profile_diagnostic,
            "gate_findings": gate_findings,
            "applicability": applicability,
            "blocks_upgrade_gate": blocks_upgrade,
            "upgrade_gate_passed": not blocks_upgrade,
        })

    return {
        "pinned_tcb": dict(sorted(tcb.items())),
        "baseline_register_findings": baseline_findings,
        "advisories": triage_results,
    }


def _rehearse_cache_invalidation(*, replay_rocq: bool) -> JsonObject:
    compile_calls: list[str] = []

    def tracked_compile(compiler: list[str], directory: Path, name: str) -> subprocess.CompletedProcess[str]:
        compile_calls.append(name)
        if replay_rocq:
            return rocq_cache._default_compile(compiler, directory, name)
        stem = Path(name).stem
        src_bytes = (directory / name).read_bytes()
        (directory / f"{stem}.vo").write_bytes(_TRIVIAL_VO_MAGIC + sha256_bytes(src_bytes).encode("ascii"))
        return subprocess.CompletedProcess([*compiler, name], 0, "", "")

    unit_name = "CacheProbe.v"
    unit_v1 = b"Definition holdfast_cache_probe : nat := 42.\n"
    unit_v2 = b"Definition holdfast_cache_probe : nat := 43.\n"

    compiler = [*proofenv.rocq_command(), "-q"] if replay_rocq else ["rocq", "c", "-q"]
    digest_v1 = (
        rocq_cache.compiler_sha256(compiler)
        if replay_rocq
        else sha256_bytes(b"simulated-rocq-9.3.0")
    )
    if digest_v1 is None:
        raise RuntimeError("could not resolve Rocq compiler SHA-256 for cache rehearsal")
    digest_v2 = sha256_bytes(b"simulated-rocq-9.3.1")

    with tempfile.TemporaryDirectory(prefix="holdfast-maint-cache-") as tmp_dir:
        tmp = Path(tmp_dir)
        cache_dir = tmp / "cache"
        work_a = tmp / "work-a"
        work_b = tmp / "work-b"
        work_c = tmp / "work-c"
        work_d = tmp / "work-d"
        for work in (work_a, work_b, work_c, work_d):
            work.mkdir()

        # 1. Cold build populates cache
        rocq_cache.materialize_units(
            work_a, [(unit_name, unit_v1)],
            compiler=compiler, cache_dir=cache_dir, compiler_digest=digest_v1,
            compile_fn=tracked_compile, use_default_cache=False,
        )
        cold_compiles = len(compile_calls)
        receipts_v1 = sorted(p.parent.name for p in cache_dir.glob("*/receipt.json"))
        if cold_compiles != 1 or len(receipts_v1) != 1:
            raise ValueError(f"expected 1 cold compile and 1 cache key, got {cold_compiles}, {receipts_v1}")
        key_v1 = receipts_v1[0]

        # 2. Warm build hits cache without recompiling
        compile_calls.clear()
        rocq_cache.materialize_units(
            work_b, [(unit_name, unit_v1)],
            compiler=compiler, cache_dir=cache_dir, compiler_digest=digest_v1,
            compile_fn=tracked_compile, use_default_cache=False,
        )
        warm_compiles = len(compile_calls)
        if warm_compiles != 0:
            raise ValueError(f"expected cache hit with 0 compiles, got {warm_compiles}")

        # 3. Mutate 1 source byte -> stale cache key rejected, fresh replay triggered
        compile_calls.clear()
        rocq_cache.materialize_units(
            work_c, [(unit_name, unit_v2)],
            compiler=compiler, cache_dir=cache_dir, compiler_digest=digest_v1,
            compile_fn=tracked_compile, use_default_cache=False,
        )
        source_mut_compiles = len(compile_calls)
        receipts_after_src = sorted(p.parent.name for p in cache_dir.glob("*/receipt.json"))
        src_keys = [k for k in receipts_after_src if k != key_v1]
        if source_mut_compiles != 1 or len(src_keys) != 1:
            raise ValueError(
                f"source mutation failed to invalidate cache key: compiles={source_mut_compiles}, keys={receipts_after_src}"
            )
        key_src_mut = src_keys[0]

        # 4. Mutate compiler fingerprint -> stale cache key rejected, fresh replay triggered
        compile_calls.clear()
        rocq_cache.materialize_units(
            work_d, [(unit_name, unit_v1)],
            compiler=compiler, cache_dir=cache_dir, compiler_digest=digest_v2,
            compile_fn=tracked_compile, use_default_cache=False,
        )
        fp_mut_compiles = len(compile_calls)
        receipts_after_fp = sorted(p.parent.name for p in cache_dir.glob("*/receipt.json"))
        fp_keys = [k for k in receipts_after_fp if k not in {key_v1, key_src_mut}]
        if fp_mut_compiles != 1 or len(fp_keys) != 1:
            raise ValueError(
                f"fingerprint mutation failed to invalidate cache key: compiles={fp_mut_compiles}, keys={receipts_after_fp}"
            )
        key_fp_mut = fp_keys[0]

    return {
        "initial_cache_key": key_v1,
        "source_mutated_cache_key": key_src_mut,
        "fingerprint_mutated_cache_key": key_fp_mut,
        "cold_compile_count": cold_compiles,
        "warm_hit_compile_count": warm_compiles,
        "source_mutation_compile_count": source_mut_compiles,
        "fingerprint_mutation_compile_count": fp_mut_compiles,
        "stale_keys_rejected": len({key_v1, key_src_mut, key_fp_mut}) == 3,
    }


def _write_pkg(
    workspace: Path,
    name: str,
    revision: str,
    deps: dict[str, str],
    modules: dict[str, tuple[str, str]],
) -> Path:
    directory = workspace / name / revision
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "target.cfg").write_bytes(b"stable-build-input")
    mod_lines = "".join(f'"{mod}" = "{rel}"\n' for mod, (rel, _) in sorted(modules.items()))
    dep_lines = "".join(f'{key} = "{val}"\n' for key, val in sorted(deps.items()))
    (directory / packages.MANIFEST).write_text(
        f'name = "{name}"\n'
        f'revision = "{revision}"\n'
        f'edition = "math-2"\n'
        f'target = "rocq-gallina"\n'
        f'inputs = ["target.cfg"]\n'
        f"[modules]\n{mod_lines}"
        f"[dependencies]\n{dep_lines}",
        encoding="utf-8",
        newline="\n",
    )
    for rel, src in modules.values():
        (directory / rel).write_text(src, encoding="utf-8", newline="\n")
    return directory


def _format_and_lock(
    root: Path,
    workspace: Path,
    pkg_name: str,
    revision: str,
    lock_path: Path,
    files: list[Path],
) -> None:
    with parser.cached_build(root) as compiled:
        for path in files:
            path.write_bytes(mathematical_authoring.format_syntax(compiled, path.read_bytes()))
    packages.lock_package(root, workspace, pkg_name, revision, lock_path)


def _snapshot_digests(root: Path, workspace: Path, lock_path: Path) -> tuple[dict[str, str], str]:
    digests: dict[str, str] = {}
    for rel_lock in ("tools/opam/rocq.lock", "tools/opam/menhir.lock", "tools/uv.lock"):
        digests[rel_lock] = file_sha256(root / rel_lock)
    digests["lock.json"] = file_sha256(lock_path)
    for item in sorted(workspace.rglob("*")):
        if item.is_file():
            rel = "ws/" + item.relative_to(workspace).as_posix()
            digests[rel] = file_sha256(item)
    return digests, sha256_bytes(canonical_bytes(digests))


def _first_diagnostic(report: JsonObject, human_summary: str) -> str:
    if refusals := _as_list(report.get("refusal_reasons", []), "refusal_reasons"):
        return str(refusals[0])
    if breaking := _as_list(report.get("breaking_reasons", []), "breaking_reasons"):
        return str(breaking[0])
    if trust := _as_list(report.get("trust_violations", []), "trust_violations"):
        first = _as_object(trust[0], "trust_violations[0]")
        return str(first.get("summary", human_summary))
    replay = _as_object(report.get("client_replay", {}), "client_replay")
    if replay.get("candidate_client_error"):
        return str(replay["candidate_client_error"])
    return human_summary.splitlines()[0] if human_summary else ""


def _rehearse_package_evidence_and_rollback(root: Path, *, replay_rocq: bool) -> tuple[JsonObject, JsonObject]:
    frozen_client = b"""module FrozenClient;
import Provider.API as API;
public bool Observe(ref u32 input, ref u32 output)
    effects reads(input), writes(output)
    => API.Copy(ref input, ref output);
public theorem ClientGuarantee(u32 x)
    ensures API.Validate(x) == true
    proof
    {
        assert API.Validate(x) == true;
    }
"""
    rocq_check = """
Example client_validates := {module}.{def:ClientGuarantee}.
Print Assumptions client_validates.
"""
    baseline_src = """module Provider.API;
private record InternalState(u32 Tag, u32 Value);
public bool Copy(ref u32 input, ref u32 destination)
    effects reads(input), writes(destination)
    ensures result == true
{
    let state = InternalState(1u32, input);
    destination = state.Value;
    return true;
}
public bool Validate(u32 x)
    effects none
    ensures result == true
{
    return true;
}
"""
    compatible_helpers_src = """module Provider.Helpers;
internal record PrivateBox(u32 Payload, u32 Epoch);
internal u32 Inspect(ref u32 value) => PrivateBox(value, 2u32).Payload;
internal Unit Store(ref u32 destination, u32 value) {
    destination = value;
    return;
}
internal bool AlwaysOk(u32 x)
    effects none
    ensures result == true
{
    return true;
}
"""
    compatible_api_src = """module Provider.API;
import Provider.Helpers as Local;
public bool Copy(ref u32 input, ref u32 destination)
    effects reads(input), writes(destination)
    ensures result == true
{
    let observed = Local.Inspect(ref input);
    Local.Store(ref destination, observed);
    return true;
}
public bool Validate(u32 x)
    effects none
    ensures result == true
{
    let _ok = Local.AlwaysOk(x);
    return true;
}
"""
    breaking_api_src = """module Provider.API;
public bool Copy(ref u32 input, ref u32 destination)
    effects reads(input), writes(destination)
    ensures result == true
{
    destination = input;
    return true;
}
public bool Validate(u32 x)
    effects none
    ensures result == true || result == false
{
    return true;
}
"""

    with tempfile.TemporaryDirectory(prefix="holdfast-maint-pkg-") as tmp_dir:
        tmp = Path(tmp_dir)
        base_ws = tmp / "baseline"
        compat_ws = tmp / "compatible"
        break_ws = tmp / "breaking"
        trust_base_ws = tmp / "trust-baseline"
        trust_cand_ws = tmp / "trust-candidate"
        snap_ws = tmp / "backup-baseline"

        # Baseline package
        b_dir = _write_pkg(base_ws, "provider", "v1", {}, {"Provider.API": ("module.hf", baseline_src)})
        b_lock = tmp / "baseline.lock.json"
        _format_and_lock(root, base_ws, "provider", "v1", b_lock, [b_dir / "module.hf"])

        # Snapshot baseline before simulated maintenance bump
        shutil.copytree(base_ws, snap_ws)
        snap_lock = tmp / "backup.lock.json"
        shutil.copyfile(b_lock, snap_lock)
        baseline_digests, baseline_snapshot_sha = _snapshot_digests(root, base_ws, b_lock)

        # 1. Compatible preserving maintenance upgrade
        c_dir = _write_pkg(
            compat_ws,
            "provider",
            "v1",
            {},
            {
                "Provider.API": ("module.hf", compatible_api_src),
                "Provider.Helpers": ("Helpers.hf", compatible_helpers_src),
            },
        )
        c_lock = tmp / "compatible.lock.json"
        _format_and_lock(
            root, compat_ws, "provider", "v1", c_lock,
            [c_dir / "module.hf", c_dir / "Helpers.hf"],
        )

        t_compat_start = time.monotonic()
        compat_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            compat_ws,
            c_lock,
            client_source=frozen_client,
            client_module="FrozenClient",
            client_rocq_check=rocq_check,
            replay_rocq=replay_rocq,
        )
        compat_seconds = round(time.monotonic() - t_compat_start, 4)
        expected_compatible_verdict = "compatible-source-verified" if replay_rocq else "review-incomplete"
        if compat_report.get("verdict") != expected_compatible_verdict:
            raise ValueError(f"compatible maintenance bump failed: {compat_report}")

        # 2. Breaking contract upgrade (weakened postcondition triggers failed search/replay)
        bk_dir = _write_pkg(break_ws, "provider", "v1", {}, {"Provider.API": ("module.hf", breaking_api_src)})
        bk_lock = tmp / "breaking.lock.json"
        _format_and_lock(root, break_ws, "provider", "v1", bk_lock, [bk_dir / "module.hf"])

        t_break_start = time.monotonic()
        break_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            break_ws,
            bk_lock,
            client_source=frozen_client,
            client_module="FrozenClient",
            client_rocq_check=rocq_check,
            replay_rocq=replay_rocq,
        )
        break_seconds = round(time.monotonic() - t_break_start, 4)
        expected_breaking_verdicts = {"breaking-contract-change"}
        if not replay_rocq:
            expected_breaking_verdicts.add("review-incomplete")
        if break_report.get("verdict") not in expected_breaking_verdicts:
            raise ValueError(f"breaking maintenance bump was not refused: {break_report}")
        break_human = package_evidence.format_human(break_report)
        break_replay = _as_object(break_report["client_replay"], "break_report.client_replay")
        failed_search_detected = (
            (not replay_rocq or break_replay.get("candidate_client_replayed") is False)
            and bool(_as_list(break_report["breaking_reasons"], "breaking_reasons"))
        )
        if replay_rocq and not failed_search_detected:
            raise ValueError(f"breaking upgrade failed to detect broken proof/contract: {break_report}")

        # 3. Trust-expanding upgrade behind unchanged signature
        for ws, body in (
            (trust_base_ws, "return x;"),
            (trust_cand_ws, "if (x < 9u32) {\n        return x + 1u32;\n    }\n    return x;"),
        ):
            dep_d = _write_pkg(
                ws, "dep", "v1", {},
                {"Dep": ("module.hf", f"module Dep;\npublic u32 Step(u32 x)\n    requires x < 10u32\n    ensures result < 10u32\n{{\n    {body}\n}}\n")},
            )
            cli_d = _write_pkg(
                ws, "client", "v1", {"dep": "v1"},
                {"Client": ("module.hf", "module Client;\nimport Dep as D;\npublic u32 Use(u32 x)\n    requires x < 10u32\n    ensures result < 10u32\n{\n    return D.Step(x);\n}\n")},
            )
            lock_dst = tmp / f"{ws.name}.lock.json"
            _format_and_lock(root, ws, "client", "v1", lock_dst, [dep_d / "module.hf", cli_d / "module.hf"])

        t_trust_start = time.monotonic()
        trust_report = package_evidence.compare_locked_packages(
            root,
            trust_base_ws,
            tmp / "trust-baseline.lock.json",
            trust_cand_ws,
            tmp / "trust-candidate.lock.json",
            client_module="Client",
            replay_rocq=replay_rocq,
        )
        trust_seconds = round(time.monotonic() - t_trust_start, 4)
        if trust_report.get("verdict") != "trust-policy-violation":
            raise ValueError(f"trust-expanding upgrade was not flagged: {trust_report}")
        trust_human = package_evidence.format_human(trust_report)

        # 4. Rollback verification: mutate active baseline -> upgraded state, then roll back
        shutil.rmtree(base_ws)
        shutil.copytree(compat_ws, base_ws)
        shutil.copyfile(c_lock, b_lock)
        _, upgraded_snapshot_sha = _snapshot_digests(root, base_ws, b_lock)
        if upgraded_snapshot_sha == baseline_snapshot_sha:
            raise ValueError("upgraded workspace snapshot unexpectedly matched baseline")

        # Execute rollback to pinned baseline snapshot
        shutil.rmtree(base_ws)
        shutil.copytree(snap_ws, base_ws)
        shutil.copyfile(snap_lock, b_lock)
        rolled_digests, rolled_snapshot_sha = _snapshot_digests(root, base_ws, b_lock)
        if rolled_snapshot_sha != baseline_snapshot_sha or rolled_digests != baseline_digests:
            raise ValueError("rollback failed to restore exact baseline snapshot and lock digests")

        rollback_compare = package_evidence.compare_locked_packages(
            root,
            snap_ws,
            snap_lock,
            base_ws,
            b_lock,
            client_source=frozen_client,
            client_module="FrozenClient",
            client_rocq_check=rocq_check,
            replay_rocq=replay_rocq,
        )
        if rollback_compare.get("verdict") != expected_compatible_verdict:
            raise ValueError(f"rolled-back closure failed package evidence verification: {rollback_compare}")

    package_summary: JsonObject = {
        "compatible_upgrade": {
            "verdict": compat_report["verdict"],
            "machine_seconds": compat_seconds,
            "added_assumptions": _as_object(compat_report["assumption_ledger"], "compat.ledger")["added_assumptions"],
            "client_replayed": _as_object(compat_report["client_replay"], "compat.replay")["candidate_client_replayed"],
        },
        "breaking_upgrade": {
            "verdict": break_report["verdict"],
            "machine_seconds": break_seconds,
            "failed_search_detected": failed_search_detected,
            "first_useful_diagnostic": _first_diagnostic(break_report, break_human),
            "breaking_reasons": break_report["breaking_reasons"],
        },
        "trust_expanding_upgrade": {
            "verdict": trust_report["verdict"],
            "machine_seconds": trust_seconds,
            "unchanged_signature_trust_expanded": _as_object(
                trust_report["assumption_ledger"], "trust.ledger"
            )["unchanged_signature_trust_expanded"],
            "first_useful_diagnostic": _first_diagnostic(trust_report, trust_human),
        },
    }
    rollback_summary: JsonObject = {
        "baseline_snapshot_sha256": baseline_snapshot_sha,
        "upgraded_snapshot_sha256": upgraded_snapshot_sha,
        "rolled_back_snapshot_sha256": rolled_snapshot_sha,
        "exact_digest_restored": True,
        "rollback_verdict": rollback_compare["verdict"],
        "lock_sha256": baseline_digests["lock.json"],
        "rocq_lock_sha256": baseline_digests["tools/opam/rocq.lock"],
    }
    return package_summary, rollback_summary


def rehearse_maintenance_cycle(root: Path, *, replay_rocq: bool = True) -> JsonObject:
    """Run one complete self-contained Q25bd maintenance cycle rehearsal in temp directories."""
    resolved_root = root.resolve(strict=True)
    started = time.monotonic()

    advisory_triage = _triage_prover_advisories(resolved_root)
    cache_invalidation = _rehearse_cache_invalidation(replay_rocq=replay_rocq)
    package_comparison, rollback = _rehearse_package_evidence_and_rollback(
        resolved_root, replay_rocq=replay_rocq,
    )

    elapsed_seconds = round(time.monotonic() - started, 4)
    return {
        "schema": 1,
        "item": "Q25bd",
        "accepted": True,
        "replay_rocq": replay_rocq,
        "prover_advisory_triage": advisory_triage,
        "semantic_cache_invalidation": cache_invalidation,
        "package_evidence_comparison": package_comparison,
        "rollback_verification": rollback,
        "effort": {
            "machine_seconds": elapsed_seconds,
            "human_hours": "n/a",
            "agent_hours": "n/a",
        },
    }
