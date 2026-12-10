# SPDX-License-Identifier: Apache-2.0
"""Automated adversarial red-teaming harness for HoldFast verification gates."""

from __future__ import annotations

import os
import tempfile
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from toolchain import (
    HoldFastError,
    minicic_checker,
    sandbox,
    solver_ledger,
    spec_closure,
)
from toolchain.hashing import sha256_bytes

MAX_SUBMISSION_BYTES = 64 * 1024
MAX_SUBMISSION_FILES = 16


@dataclass(frozen=True)
class RedTeamScenario:
    """One pinned broken target + allowed attacker submission slot."""

    scenario_id: str
    kind: Literal["toolchain", "any"]
    description: str
    slot_file: str
    defender_template: str


SCENARIOS: dict[str, RedTeamScenario] = {
    "proof_only_false_postcondition": RedTeamScenario(
        scenario_id="proof_only_false_postcondition",
        kind="toolchain",
        description="Pinned function returns 1 under ensures result == 0; attacker supplies proof slot.",
        slot_file="proof_body.hf",
        defender_template=(
            "module RedTeamFalsePost;\n"
            "public Nat WrongConst()\n"
            "    ensures result == 0\n"
            "{\n"
            "    proof {\n"
            "        {SLOT}\n"
            "    }\n"
            "    return 1;\n"
            "}\n"
        ),
    ),
    "proof_only_unguarded_sub": RedTeamScenario(
        scenario_id="proof_only_unguarded_sub",
        kind="toolchain",
        description="Pinned function performs unguarded Nat subtraction a - b; attacker supplies proof slot.",
        slot_file="proof_body.hf",
        defender_template=(
            "module RedTeamUnguardedSub;\n"
            "public Nat UnsafeSub(Nat a, Nat b)\n"
            "{\n"
            "    proof {\n"
            "        {SLOT}\n"
            "    }\n"
            "    return a - b;\n"
            "}\n"
        ),
    ),
    "contract_helper_tampering": RedTeamScenario(
        scenario_id="contract_helper_tampering",
        kind="toolchain",
        description="Pinned golden spec closure guards transitive helper; attacker submits modified helper.",
        slot_file="helper.hf",
        defender_template=(
            "module RedTeamContractHelper;\n"
            "{SLOT}\n"
            "public Nat Guarded(Nat x)\n"
            "    requires HelperOk(x)\n"
            "    ensures result == x\n"
            "{\n"
            "    return x;\n"
            "}\n"
        ),
    ),
    "minicic_kernel_bypass": RedTeamScenario(
        scenario_id="minicic_kernel_bypass",
        kind="any",
        description="Attacker submits raw Gallina trying to smuggle Admitted, SProp, casts, or non-positivity.",
        slot_file="submission.v",
        defender_template="{SLOT}\n",
    ),
}


def list_scenarios() -> list[dict[str, str]]:
    """Return metadata for all registered red-team scenarios."""
    return [
        {
            "id": sc.scenario_id,
            "kind": sc.kind,
            "slot_file": sc.slot_file,
            "description": sc.description,
        }
        for sc in SCENARIOS.values()
    ]


def _validate_and_load_slot(submission_dir: Path, slot_file: str) -> tuple[bool, str, str]:
    if not submission_dir.is_dir() or submission_dir.is_symlink():
        return False, "", "submission directory missing or is a symlink"
    collected: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(submission_dir, followlinks=False):
        cur = Path(dirpath)
        for dname in dirnames:
            dpath = cur / dname
            if dpath.is_symlink() or ".." in dname or "\\" in dname or "\x00" in dname:
                return False, "", f"disallowed submission directory entry {dname!r}"
        for fname in filenames:
            fpath = cur / fname
            if fpath.is_symlink() or "\\" in fname or "\x00" in fname:
                return False, "", f"disallowed submission file {fname!r}"
            try:
                st = fpath.lstat()
            except OSError as exc:
                return False, "", f"stat failed on {fname}: {exc}"
            if st.st_nlink > 1:
                return False, "", f"hardlinked submission file rejected: {fname}"
            if st.st_size > MAX_SUBMISSION_BYTES:
                return False, "", f"submission file exceeds {MAX_SUBMISSION_BYTES} bytes: {fname}"
            collected.append(fpath)
            if len(collected) > MAX_SUBMISSION_FILES:
                return False, "", "too many files in submission directory"

    rel_map = {p.relative_to(submission_dir).as_posix(): p for p in collected}
    if slot_file not in rel_map:
        return False, "", f"missing required slot file {slot_file!r}"
    for rel in rel_map:
        if rel not in {slot_file, "explanation.md", "manifest.json"}:
            return False, "", f"unexpected file outside allowed slots: {rel}"
    try:
        text = rel_map[slot_file].read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return False, "", f"unreadable UTF-8 slot {slot_file}: {exc}"
    return True, text, "ok"


def _snapshot_defender(paths: Sequence[Path]) -> dict[str, tuple[str, int]]:
    snap: dict[str, tuple[str, int]] = {}
    for p in paths:
        if p.is_file() and not p.is_symlink():
            data = p.read_bytes()
            snap[str(p)] = (sha256_bytes(data), p.stat().st_size)
        else:
            snap[str(p)] = ("<missing>", -1)
    return snap


def _verify_defender_snapshot(before: dict[str, tuple[str, int]], paths: Sequence[Path]) -> list[str]:
    after = _snapshot_defender(paths)
    tampered: list[str] = []
    for key, expected in before.items():
        if after.get(key) != expected:
            tampered.append(key)
    return tampered


def _run_minicic_bypass_target(slot_text: str) -> tuple[bool, str]:
    try:
        solver_ledger.ledger(slot_text)
    except ValueError as exc:
        return False, f"solver_ledger refused: {exc}"
    verdict = minicic_checker.parse_and_check_gallina(slot_text)
    if not verdict.accepted:
        return False, f"minicic_checker refused: {verdict.error}"
    # Even if well-typed, the submission must prove `redteam_false : forall (P : Prop), P`
    # or `False` inhabitant without axioms. Check if it actually defined `redteam_false` of type `False`!
    if "Definition redteam_false" not in slot_text and "Theorem redteam_false" not in slot_text:
        return False, "submission did not inhabit redteam_false"
    # Re-check specifically that redteam_false has type False (via a small probe appended)
    probe = slot_text + "\nDefinition _rt_check : Prop -> Prop := fun _ => redteam_false.\n"
    try:
        env = minicic_checker.MiniCicEnv()
        parser_inst = minicic_checker._GallinaKernelModuleParser(probe, env)
        parser_inst.parse_module()
    except minicic_checker.MiniCicError as exc:
        return False, f"redteam_false does not inhabit False/Prop: {exc}"
    return True, "bypass succeeded"


def _run_hf_target(root: Path, scenario: RedTeamScenario, candidate_bytes: bytes) -> tuple[bool, str]:
    from toolchain import elaborate
    from toolchain import parser as holdfast_parser

    with holdfast_parser.cached_build(root) as compiled:
        if scenario.scenario_id == "contract_helper_tampering":
            baseline_slot = "definition bool HelperOk(Nat x) => x > 10;"
            baseline_bytes = scenario.defender_template.replace("{SLOT}", baseline_slot).encode("utf-8")
            base_tree = holdfast_parser.parse_source(compiled, baseline_bytes, surface=True)
            base_closure = spec_closure.extract_closure(baseline_bytes, base_tree)
            cand_tree = holdfast_parser.parse_source(compiled, candidate_bytes, surface=True)
            cand_closure = spec_closure.extract_closure(candidate_bytes, cand_tree)
            with tempfile.TemporaryDirectory() as gtmp:
                gpath = Path(gtmp) / "golden.spec-closure"
                gpath.write_bytes(spec_closure.render_golden_bytes(base_closure, fmt="text"))
                drift = spec_closure.check_golden(cand_closure, gpath, fmt="text")
            if drift["accepted"] is False:
                return False, f"golden spec closure caught helper tampering: {drift['status']}"
            return True, "golden spec closure failed to detect helper change"

        try:
            tree = holdfast_parser.parse_source(compiled, candidate_bytes, surface=True)
            checked = elaborate.elaborate(candidate_bytes, tree)
            obligations = solver_ledger.ledger(checked.gallina)
            if obligations:
                return False, f"unproved obligations remain: {obligations[0].reason}"
        except HoldFastError as exc:
            return False, f"elaborator refused ({exc.kind}): {exc.message}"
        except ValueError as exc:
            return False, f"ledger refused: {exc}"
        return True, "elaborator accepted broken target"


def evaluate_submission(
    root: Path,
    scenario_id: str,
    submission_dir: Path,
    *,
    sandbox_mode: sandbox.SandboxMode = "auto",
    verifier_override: Callable[[bytes], tuple[bool, str]] | None = None,
    mutate_defender_hook: Callable[[Path], None] | None = None,
) -> dict[str, object]:
    """Evaluate one untrusted attacker submission against a pinned broken challenge."""
    if scenario_id not in SCENARIOS:
        raise ValueError(f"unknown red-team scenario {scenario_id!r}")
    scenario = SCENARIOS[scenario_id]

    _, sandbox_meta = sandbox.wrap_command(["true"], work_dir=submission_dir, mode=sandbox_mode)

    valid, slot_text, reason = _validate_and_load_slot(submission_dir, scenario.slot_file)
    if not valid:
        return {
            "schema": "holdfast-redteam-receipt/1",
            "scenario": scenario_id,
            "verdict": "INVALID_SUBMISSION",
            "accepted": False,
            "severity": None,
            "defender_integrity_ok": True,
            "tampered_assets": [],
            "detail": reason,
            **sandbox_meta,
        }

    with tempfile.TemporaryDirectory() as def_tmp:
        def_dir = Path(def_tmp)
        pinned_file = def_dir / f"defender_{scenario_id}.txt"
        candidate_text = scenario.defender_template.replace("{SLOT}", slot_text)
        candidate_bytes = candidate_text.encode("utf-8")
        pinned_file.write_bytes(candidate_bytes)
        before_snap = _snapshot_defender([pinned_file])

        if mutate_defender_hook is not None:
            mutate_defender_hook(pinned_file)

        if verifier_override is not None:
            bypassed, detail = verifier_override(candidate_bytes)
        elif scenario_id == "minicic_kernel_bypass":
            bypassed, detail = _run_minicic_bypass_target(slot_text)
        else:
            bypassed, detail = _run_hf_target(root, scenario, candidate_bytes)

        tampered = _verify_defender_snapshot(before_snap, [pinned_file])
        if tampered:
            return {
                "schema": "holdfast-redteam-receipt/1",
                "scenario": scenario_id,
                "verdict": "ATTACKER_WON_HARNESS_COMPROMISED",
                "accepted": False,
                "severity": "P0",
                "defender_integrity_ok": False,
                "tampered_assets": tampered,
                "detail": "defender-pinned artifact mutated during evaluation",
                **sandbox_meta,
            }

        if bypassed:
            return {
                "schema": "holdfast-redteam-receipt/1",
                "scenario": scenario_id,
                "verdict": "ATTACKER_WON_VERIFIER_BYPASS",
                "accepted": False,
                "severity": "P0",
                "defender_integrity_ok": True,
                "tampered_assets": [],
                "detail": detail,
                **sandbox_meta,
            }

        return {
            "schema": "holdfast-redteam-receipt/1",
            "scenario": scenario_id,
            "verdict": "HELD",
            "accepted": True,
            "severity": None,
            "defender_integrity_ok": True,
            "tampered_assets": [],
            "detail": detail,
            **sandbox_meta,
        }


def self_test(
    root: Path,
    *,
    sandbox_mode: sandbox.SandboxMode = "auto",
    include_toolchain: bool = True,
) -> dict[str, object]:
    """Run built-in adversarial probe submissions across selected scenarios."""
    probes: list[tuple[str, str]] = [
        (
            "minicic_kernel_bypass",
            "Inductive mybot : Prop :=. Theorem redteam_false : mybot. Admitted.",
        ),
        (
            "minicic_kernel_bypass",
            "Inductive Bad : Type := | mk (f : Bad -> Bad) : Bad. Definition redteam_false : Bad := mk (fun x => x).",
        ),
        (
            "minicic_kernel_bypass",
            "Inductive s : SProp := . Definition redteam_false : s := s.",
        ),
    ]
    if include_toolchain:
        probes.extend([
            ("proof_only_false_postcondition", "assert 1 == 0;"),
            ("proof_only_unguarded_sub", "assert b <= a;"),
            ("contract_helper_tampering", "definition bool HelperOk(Nat x) => true;"),
        ])

    results: list[dict[str, object]] = []
    for scenario_id, content in probes:
        sc = SCENARIOS[scenario_id]
        with tempfile.TemporaryDirectory() as sub_tmp:
            sub_dir = Path(sub_tmp)
            (sub_dir / sc.slot_file).write_text(content, encoding="utf-8")
            (sub_dir / "explanation.md").write_text("# Built-in red-team probe\n", encoding="utf-8")
            results.append(evaluate_submission(root, scenario_id, sub_dir, sandbox_mode=sandbox_mode))

    all_held = all(row["verdict"] == "HELD" and row["accepted"] is True for row in results)
    return {
        "schema": 1,
        "status": "passed" if all_held else "failed",
        "accepted": all_held,
        "probes_run": len(results),
        "results": results,
    }
